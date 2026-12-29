"""List Lean files under ChessBound/ and ChessSolve/ not reached from defaultTargets.

usage: python3 tools/reach.py [ROOT]
"""

import argparse
import os
from pathlib import Path, PurePosixPath
import sys
import tomllib


def _skip_ws_and_comments(text: str, idx: int) -> int:
    n = len(text)
    while idx < n:
        if text[idx].isspace():
            idx += 1
        elif text.startswith("--", idx):
            nl = text.find("\n", idx + 2)
            idx = n if nl == -1 else nl + 1
        elif text.startswith("/-", idx):
            idx += 2
            depth = 1
            while idx < n and depth > 0:
                if text.startswith("/-", idx):
                    depth += 1
                    idx += 2
                elif text.startswith("-/", idx):
                    depth -= 1
                    idx += 2
                else:
                    idx += 1
        else:
            break
    return idx


def _read_word(text: str, idx: int) -> tuple[str, int]:
    n = len(text)
    start = idx
    while (
        idx < n
        and not text[idx].isspace()
        and text[idx] not in '.()[]{};,"«»'
        and not text.startswith(("--", "/-"), idx)
    ):
        idx += 1
    return text[start:idx], idx


def _read_module(text: str, idx: int) -> tuple[list[str] | None, int]:
    n = len(text)
    parts: list[str] = []
    while True:
        if idx < n and text[idx] == "«":
            end = text.find("»", idx + 1)
            if end == -1:
                return None, idx
            parts.append(text[idx + 1 : end])
            idx = end + 1
        else:
            part, idx = _read_word(text, idx)
            if not part:
                return None, idx
            parts.append(part)
        if idx < n and text[idx] == ".":
            idx += 1
        else:
            break
    return parts, idx


def _starts_import_clause(text: str, idx: int) -> bool:
    word, j = _read_word(text, idx)
    if word == "public":
        k = _skip_ws_and_comments(text, j)
        word, j = _read_word(text, k)
    if word == "meta":
        k = _skip_ws_and_comments(text, j)
        word, j = _read_word(text, k)
    return word == "import"


def parse_imports(text: str) -> list[list[str]]:
    """Return imported module paths from the Lean file header."""
    if text.startswith("\ufeff"):
        text = text[1:]
    n = len(text)
    i = 0
    imports: list[list[str]] = []
    saw_module = False
    saw_prelude = False
    saw_import = False

    while True:
        i = _skip_ws_and_comments(text, i)
        if i >= n:
            break
        word, j = _read_word(text, i)
        if not saw_import and not saw_prelude and not saw_module and word == "module":
            saw_module = True
            i = j
            continue
        if not saw_import and not saw_prelude and word == "prelude":
            saw_prelude = True
            i = j
            continue
        if word == "public":
            k = _skip_ws_and_comments(text, j)
            word, j = _read_word(text, k)
        if word == "meta":
            k = _skip_ws_and_comments(text, j)
            word, j = _read_word(text, k)
        if word != "import":
            break
        saw_import = True
        i = _skip_ws_and_comments(text, j)
        if i >= n:
            break
        escaped_first = text[i] == "«"
        parts, next_i = _read_module(text, i)
        if not parts:
            break
        if not escaped_first and parts in (["all"], ["runtime"]):
            k = _skip_ws_and_comments(text, next_i)
            if k < n and not _starts_import_clause(text, k):
                w2, _ = _read_word(text, k)
                if text[k] == "«" or w2:
                    parts2, next_i2 = _read_module(text, k)
                    if parts2:
                        parts, next_i = parts2, next_i2
        imports.append(parts)
        i = next_i

    return imports


def split_module_name(name: str) -> list[str] | None:
    if not name:
        return None
    if "«" not in name:
        return name.split(".")
    parts, idx = _read_module(name, 0)
    if not parts or idx != len(name):
        return None
    return parts


def _valid_parts(parts: list[str] | None) -> bool:
    return bool(parts) and all(
        p and p not in (".", "..") and "/" not in p and "\\" not in p and "\x00" not in p
        for p in parts
    )


def _norm_rel_dir(base: str, sub: str = ".") -> PurePosixPath | None:
    if "\\" in base or "\\" in sub:
        return None
    p = PurePosixPath(base) / PurePosixPath(sub)
    if p.is_absolute():
        return None
    norm: list[str] = []
    for part in p.parts:
        if part in ("", "."):
            continue
        if part == "..":
            if not norm:
                return None
            norm.pop()
        else:
            norm.append(part)
    return PurePosixPath(*norm) if norm else PurePosixPath(".")


def find_unreached(root: Path) -> list[str]:
    if not root.is_dir():
        sys.exit(f"{root}: not a directory")
    root_resolved = root.resolve()
    lakefile = root / "lakefile.toml"
    if not lakefile.is_file() or not lakefile.resolve().is_relative_to(root_resolved):
        sys.exit(f"{lakefile}: file not found")
    try:
        with open(lakefile, "rb") as fh:
            cfg = tomllib.load(fh)
    except (OSError, tomllib.TOMLDecodeError) as exc:
        sys.exit(f"{lakefile}: {exc}")

    pkg_src_raw = cfg.get("srcDir", ".")
    if not isinstance(pkg_src_raw, str):
        sys.exit(f"{lakefile}: srcDir must be a string")
    pkg_src = _norm_rel_dir(pkg_src_raw)
    if pkg_src is None:
        sys.exit(f"{lakefile}: srcDir escapes repository root")

    libs: dict[str, tuple[PurePosixPath, list[str]]] = {}
    raw_libs = cfg.get("lean_lib", [])
    if not isinstance(raw_libs, list):
        sys.exit(f"{lakefile}: lean_lib must be a list of tables")
    for lib in raw_libs:
        if not isinstance(lib, dict) or not isinstance(lib.get("name"), str):
            sys.exit(f"{lakefile}: invalid lean_lib entry")
        name = lib["name"]
        sub_raw = lib.get("srcDir", ".")
        if not isinstance(sub_raw, str):
            sys.exit(f"{lakefile}: lean_lib.srcDir must be a string")
        lib_src = _norm_rel_dir(pkg_src.as_posix(), sub_raw)
        if lib_src is None:
            sys.exit(f"{lakefile}: lean_lib.srcDir escapes repository root")
        roots = lib.get("roots", [name])
        if not isinstance(roots, list) or not all(isinstance(r, str) for r in roots):
            sys.exit(f"{lakefile}: lean_lib.roots must be a list of strings")
        libs[name] = (lib_src, roots)

    exes: dict[str, tuple[PurePosixPath, list[str]]] = {}
    raw_exes = cfg.get("lean_exe", [])
    if not isinstance(raw_exes, list):
        sys.exit(f"{lakefile}: lean_exe must be a list of tables")
    for exe in raw_exes:
        if not isinstance(exe, dict) or not isinstance(exe.get("name"), str):
            sys.exit(f"{lakefile}: invalid lean_exe entry")
        name = exe["name"]
        sub_raw = exe.get("srcDir", ".")
        if not isinstance(sub_raw, str):
            sys.exit(f"{lakefile}: lean_exe.srcDir must be a string")
        exe_src = _norm_rel_dir(pkg_src.as_posix(), sub_raw)
        if exe_src is None:
            sys.exit(f"{lakefile}: lean_exe.srcDir escapes repository root")
        exe_root = exe.get("root", name)
        if not isinstance(exe_root, str):
            sys.exit(f"{lakefile}: lean_exe.root must be a string")
        exes[name] = (exe_src, [exe_root])

    default_targets = cfg.get("defaultTargets", [])
    if not isinstance(default_targets, list) or not all(
        isinstance(t, str) for t in default_targets
    ):
        sys.exit(f"{lakefile}: defaultTargets must be a list of strings")

    src_dirs: list[PurePosixPath] = []
    for d in [pkg_src, *(s for s, _ in libs.values())]:
        if d not in src_dirs:
            src_dirs.append(d)

    def resolve_module(parts: list[str] | None, dirs: list[PurePosixPath]) -> list[str]:
        if not _valid_parts(parts):
            return []
        assert parts is not None
        found: list[str] = []
        mod_rel = PurePosixPath(*parts[:-1], parts[-1] + ".lean")
        for d in dirs:
            rel_posix = (d / mod_rel).as_posix()
            candidate = root / rel_posix
            if candidate.is_file() and candidate.resolve().is_relative_to(root_resolved):
                found.append(rel_posix)
        return found

    pkg_name = cfg.get("name")
    stack: list[str] = []
    for raw_target in default_targets:
        target = raw_target
        if isinstance(pkg_name, str) and target.startswith(f"@{pkg_name}/"):
            target = target[len(pkg_name) + 2 :]
        elif target.startswith("@/"):
            target = target[2:]
        if target in libs:
            lib_src, mod_names = libs[target]
            for mod_name in mod_names:
                stack.extend(resolve_module(split_module_name(mod_name), [lib_src]))
        elif target in exes:
            exe_src, mod_names = exes[target]
            for mod_name in mod_names:
                stack.extend(resolve_module(split_module_name(mod_name), [exe_src]))
        else:
            mod_name = target[1:] if target.startswith("+") else target
            stack.extend(resolve_module(split_module_name(mod_name), src_dirs))

    reached: set[str] = set()
    while stack:
        rel_posix = stack.pop()
        if rel_posix in reached:
            continue
        reached.add(rel_posix)
        text = (root / rel_posix).read_text(encoding="utf-8", errors="replace")
        for mod_parts in parse_imports(text):
            for dep in resolve_module(mod_parts, src_dirs):
                if dep not in reached:
                    stack.append(dep)

    unreached: list[str] = []
    for folder_name in ("ChessBound", "ChessSolve"):
        folder = root / folder_name
        if not folder.is_dir():
            continue
        for dirpath, _, filenames in os.walk(folder):
            dp = Path(dirpath)
            for filename in filenames:
                if filename.endswith(".lean"):
                    rel_posix = (dp / filename).relative_to(root).as_posix()
                    if rel_posix not in reached:
                        unreached.append(rel_posix)

    unreached.sort()
    return unreached


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="List Lean files under ChessBound/ and ChessSolve/ not reached from defaultTargets."
    )
    parser.add_argument(
        "root",
        nargs="?",
        default=".",
        help="root folder of the repository to check (default: current folder)",
    )
    args = parser.parse_args(argv)
    unreached = find_unreached(Path(args.root))
    for path in unreached:
        print(path)
    return 1 if unreached else 0


if __name__ == "__main__":
    raise SystemExit(main())
