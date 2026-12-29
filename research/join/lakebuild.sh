#!/bin/bash
# lakebuild.sh DIR [TARGET..] : complete `lake build` from an empty clone of the branch r6j into DIR (must not exist, or be a clone made by this script:
# then it goes on). Targets: default ChessBound.LinesMainB (final theorem of stage B; A: ChessBound.LinesMain, C: ChessBound.LinesMainC); `all` = the whole project (default target of the lakefile, with the older theorems).
# J = number of modules at the same time (default 1). Detached start: setsid nohup ./lakebuild.sh DIR > DIR.log 2>&1 &
# Disk: DEDUP=1 (default) runs dedup.py beside the build: a finished .olean with the same bytes as the one in use here is replaced by a hard link to it.
D=$1; shift; T=${*:-ChessBound.LinesMainB}; [ "$T" = all ] && T=
S=$(cd "$(dirname "$0")" && pwd)
export PATH=/home/claude/toolchain/lean-4.37.1-linux/bin:$PATH LEAN_NUM_THREADS=${J:-1} MIMALLOC_PURGE_DELAY=0
unset LEAN_PATH
if [ -e "$D" ]; then [ -e "$D/.lakebuild" ] || { echo "$D exists and is not a clone of this script"; exit 1; }
else git clone -q --single-branch --branch ${B:-r6j} /home/claude/chess-positions-bound "$D" || exit 1; [ -e "$D/.lake" ] && exit 1; date '+%F %T' > "$D/.lakebuild"; fi
cd "$D" || exit 1
echo "$(date '+%F %T') commit $(git rev-parse HEAD), changed files: $(git status --porcelain --untracked-files=no | wc -l), .olean at the start: $(find .lake -name '*.olean' 2>/dev/null | wc -l)"
P=; if [ "${DEDUP:-1}" = 1 ]; then python3 "$S/dedup.py" "$D" & P=$!; fi
nice -n 10 lake build $T; R=$?
[ -n "$P" ] && { touch "$D/.dedup_end"; wait $P; }
echo "$(date '+%F %T') lake build exit $R"
if [ $R = 0 ]; then for x in "LinesMain reachable_card_lines" "LinesMainB reachable_card_lines_b" "LinesMainC reachable_card_lines_c"; do set -- $x
 [ -e .lake/build/lib/lean/ChessBound/$1.olean ] || continue
 printf "import ChessBound.$1\n#check @Chess.$2\n#print axioms Chess.$2\n" > .lake/ax.lean; lake env lean .lake/ax.lean; done
fi
exit $R"
if [ $R = 0 ] && [ -e .lake/build/lib/lean/ChessBound/LinesMain.olean ]; then
 printf 'import ChessBound.LinesMain\n#check @Chess.reachable_card_lines\n#print axioms Chess.reachable_card_lines\n' > .lake/ax.lean; lake env lean .lake/ax.lean
fi
exit $R
