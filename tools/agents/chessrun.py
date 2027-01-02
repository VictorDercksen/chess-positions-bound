#!/usr/bin/env python3
"""Start Codex or Antigravity on one work item and report progress to Chess mission control.

  chessrun.py start codex --item S14 --prompt-file prompt.md --repo ~/chess/chess-agents/repo
  chessrun.py start agy   --item C2-001 --prompt-file prompt.md --repo ...
  chessrun.py list
  chessrun.py stop RUN_ID

Each run gets its own git worktree and branch. Progress goes to ~/chess-agents/runs/RUN_ID/status.json,
the full log to log.jsonl beside it. A finished run is committed to its branch. Nothing is pushed.
"""
import argparse, json, os, re, signal, subprocess, sys, threading, time
from datetime import datetime, timezone
from pathlib import Path

RUNS = Path(os.environ.get("CHESS_RUNS", "~/chess-agents/runs")).expanduser()
RETRY = int(os.environ.get("CHESS_RETRY_SECONDS", "1800"))
MAX_WAITS = 48
LIMIT = re.compile(r"usage limit|rate limit|quota|too many requests|\b429\b|resource.?exhausted", re.I)
SECRET = re.compile(r"(sk-|gh[pousr]_|github_pat_|AIza|ya29\.|eyJ)[\w.\-]{12,}")
NAMES = {"codex": "Codex", "agy": "Antigravity"}


def now():
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def short(text, n=180):
    text = SECRET.sub("[removed]", " ".join(str(text).split()))
    return text if len(text) <= n else text[: n - 1] + "…"


class Status:
    def __init__(self, folder, data):
        self.folder, self.data, self.lock = folder, data, threading.Lock()

    def save(self, **change):
        with self.lock:
            self.data.update(change)
            tmp = self.folder / "status.tmp"
            tmp.write_text(json.dumps(self.data, ensure_ascii=False))
            tmp.replace(self.folder / "status.json")

    def step(self, text, bad=False):
        item = {"at": now(), "text": short(text)}
        if bad:
            item["bad"] = True
        self.save(step=item["text"], beat=now(), steps=(self.data["steps"] + [item])[-60:])


def command(agent, prompt, session, model):
    if agent == "codex":
        cmd = ["codex", "exec", "--json", "--sandbox", "workspace-write"]
        if model:
            cmd += ["-m", model]
        return cmd + (["resume", session, prompt] if session else [prompt])
    cmd = ["agy", "--output-format", "stream-json"]
    if model:
        cmd += ["--model", model]
    if session:
        cmd += ["--conversation", session]
    return cmd + ["-p", prompt]


def read_codex(e, st, info):
    kind, item = e.get("type", ""), e.get("item") or {}
    if kind == "thread.started":
        info["session"] = e.get("thread_id")
    elif kind == "item.started" and item.get("type") == "command_execution":
        st.step("Running: " + item.get("command", ""))
    elif kind == "item.completed":
        t = item.get("type")
        if t == "agent_message":
            info["last"] = item.get("text", "")
            st.step(info["last"])
        elif t == "command_execution" and item.get("exit_code") not in (0, None):
            st.step(f"Exit {item['exit_code']}: {item.get('command', '')}", bad=True)
        elif t == "file_change":
            st.step("Changed " + ", ".join(Path(c.get("path", "")).name for c in item.get("changes", [])[:6]))
    elif kind == "turn.completed":
        u = e.get("usage") or {}
        info["in"] += u.get("input_tokens", 0)
        info["out"] += u.get("output_tokens", 0)
    elif kind in ("turn.failed", "error"):
        info["error"] = (e.get("error") or {}).get("message") or e.get("message") or "failed"


def read_agy(e, st, info):
    kind = e.get("event", "")
    p = next((e[k] for k in (kind, "payload") if isinstance(e.get(k), dict)), e)
    info["session"] = p.get("conversation_id") or info["session"]
    if kind == "step_update" and p.get("step_type") == "tool" and p.get("state") == "ACTIVE":
        st.step("Using " + str(p.get("tool_name") or "a tool"))
    elif kind == "result":
        u = p.get("usage") or {}
        info["in"] += u.get("input_tokens", 0) or 0
        info["out"] += u.get("output_tokens", 0) or 0
        if p.get("error"):
            err = p["error"]
            info["error"] = err.get("message", str(err)) if isinstance(err, dict) else str(err)
        elif p.get("response"):
            info["last"] = p["response"]
            st.step(info["last"])


def attempt(agent, prompt, info, st, folder, tree, model):
    info["error"], info["denied"] = None, None
    proc = subprocess.Popen(command(agent, prompt, info["session"], model), cwd=tree, stdin=subprocess.DEVNULL,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, errors="replace")
    tail = []

    def errors():
        with open(folder / "stderr.log", "a") as f:
            for line in proc.stderr:
                f.write(line)
                tail.append(line.strip())
                del tail[:-20]
                if agent == "agy" and re.search(r"denied|permission", line, re.I):
                    info["denied"] = line.strip()

    def beat():
        while proc.poll() is None:
            st.save(beat=now())
            time.sleep(30)

    reader = threading.Thread(target=errors, daemon=True)
    reader.start()
    threading.Thread(target=beat, daemon=True).start()
    with open(folder / "log.jsonl", "a") as log:
        for line in proc.stdout:
            log.write(line)
            log.flush()
            try:
                event = json.loads(line)
            except ValueError:
                continue
            if isinstance(event, dict):
                (read_codex if agent == "codex" else read_agy)(event, st, info)
    code = proc.wait()
    reader.join(5)
    if code and not info["error"]:
        info["error"] = next((t for t in reversed(tail) if t), f"ended with exit code {code}")
    return info["error"] is None


def git(tree, *args):
    return subprocess.run(["git", "-C", str(tree), *args], capture_output=True, text=True)


def work(folder):
    job = json.loads((folder / "job.json").read_text())
    agent, tree = job["agent"], job["tree"]
    st = Status(folder, json.loads((folder / "status.json").read_text()))
    st.save(pid=os.getpid())
    signal.signal(signal.SIGTERM, lambda *_: (st.save(state="failed", ended=now(), step="Stopped by hand"), os.killpg(0, signal.SIGKILL)))
    info = {"session": None, "last": "", "error": None, "denied": None, "in": 0, "out": 0}
    prompt, ok = job["prompt"], False
    try:
        for _ in range(MAX_WAITS):
            ok = attempt(agent, prompt, info, st, folder, tree, job.get("model"))
            if info["in"] or info["out"]:
                st.save(usage=f"{info['in']:,} tokens in, {info['out']:,} out")
            if ok or not LIMIT.search(info["error"] or ""):
                break
            st.step("Usage limit reached. Tries again at " + datetime.fromtimestamp(time.time() + RETRY).strftime("%H:%M"), bad=True)
            st.save(state="waiting")
            time.sleep(RETRY)
            st.save(state="working")
            prompt = "Continue the task from where you stopped." if info["session"] else job["prompt"]
    except FileNotFoundError:
        info["error"] = f"{agent} is not installed or not on the PATH"
    except Exception as e:
        ok, info["error"] = False, f"The runner stopped: {e}"
    git(tree, "add", "-A")
    if git(tree, "diff", "--cached", "--quiet").returncode:
        saved = git(tree, "commit", "-m", f"{job['item']}: work by {NAMES[agent]}{'' if ok else ' (unfinished)'}\n\nAgent: {NAMES[agent]}, {job.get('model') or 'model not shown'}")
        st.step("Saved the work on branch " + job["branch"] if saved.returncode == 0 else "Could not commit: " + saved.stderr, bad=saved.returncode != 0)
    if not ok:
        st.step(info["error"] or "Failed", bad=True)
        st.save(state="failed", ended=now(), result=short(info["error"], 400))
    elif info["denied"]:
        st.step("An action was refused for lack of permission: " + info["denied"], bad=True)
        st.save(state="blocked", result=short(info["last"], 400))
    else:
        st.save(state="done", ended=now(), step="Finished. The result still needs its check", result=short(info["last"], 400))
    (folder / "last_message.md").write_text(info["last"])


def start(a):
    if not re.fullmatch(r"[A-Za-z0-9-]{1,20}", a.item):
        sys.exit("The item id may hold only letters, digits and dashes")
    repo = Path(a.repo).expanduser().resolve()
    run = datetime.now().strftime("%Y%m%d-%H%M%S") + f"-{a.item}-{a.agent}"
    folder, tree = RUNS / run, repo.parent / "worktrees" / run
    branch = a.branch or f"work/{a.item}"
    git(repo, "fetch", "origin")
    made = git(repo, "worktree", "add", "-b", branch, str(tree), a.base)
    if made.returncode:
        sys.exit("Could not make the branch: " + made.stderr.strip())
    folder.mkdir(parents=True)
    (folder / "job.json").write_text(json.dumps({"agent": a.agent, "item": a.item, "branch": branch, "tree": str(tree),
                                                 "model": a.model, "prompt": Path(a.prompt_file).expanduser().read_text()}))
    Status(folder, {"name": NAMES[a.agent], "item": a.item, "state": "working", "step": "Starting", "where": a.where,
                    "started": now(), "beat": now(), "branch": branch, "steps": []}).save()
    cmd = [sys.executable, str(Path(__file__).resolve()), "_work", str(folder)]
    if sys.platform == "darwin":
        cmd = ["caffeinate", "-i", *cmd]
    with open(folder / "runner.log", "w") as out:
        subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=out, stderr=out, start_new_session=True)
    print(run)


def show():
    for f in sorted(RUNS.glob("*/status.json")):
        d = json.loads(f.read_text())
        print(f.parent.name, d["state"], d["beat"], d["step"], sep="  ")


def stop(run):
    d = json.loads((RUNS / run / "status.json").read_text())
    if d["state"] not in ("working", "waiting"):
        sys.exit("This run has already ended")
    line = subprocess.run(["ps", "-o", "command=", "-p", str(d["pid"])], capture_output=True, text=True).stdout
    if run not in line:
        sys.exit("Its process is gone")
    os.kill(d["pid"], signal.SIGTERM)


if __name__ == "__main__":
    if sys.argv[1:2] == ["_work"]:
        work(Path(sys.argv[2]))
        sys.exit()
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    s = p.add_subparsers(dest="cmd", required=True)
    q = s.add_parser("start")
    q.add_argument("agent", choices=NAMES)
    q.add_argument("--item", required=True)
    q.add_argument("--prompt-file", required=True)
    q.add_argument("--repo", required=True)
    q.add_argument("--base", default="origin/main")
    q.add_argument("--branch")
    q.add_argument("--model")
    q.add_argument("--where", default="MacBook Pro")
    s.add_parser("list")
    s.add_parser("stop").add_argument("run")
    a = p.parse_args()
    start(a) if a.cmd == "start" else show() if a.cmd == "list" else stop(a.run)
