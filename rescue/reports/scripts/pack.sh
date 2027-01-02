#!/bin/bash
# pack.sh: compress results for the rescue branch (no computation)
O=/home/claude/wt-rescue/rescue; cd /home/claude; S=$O/archives/not-included-programs.txt
pk(){ # name, outdir ; file list on stdin (NUL)
 tar --null --no-recursion -T - -cf - | xz -T2 -4 | split -b 45M -d -a 2 - $2/$1.tar.xz.part && echo "$1 $(ls $2/$1.tar.xz.part* | wc -l) parts $(date +%H:%M)" >> /tmp/pack.log; }
lst(){ find "$@" \( -type f -o -type l \) -not -path '*/src-nanoda/*' -not -path '*/src-lean4export/*' -not -path '*/__pycache__/*' | grep -vxF -f $S | sort | tr '\n' '\0'; }
L=wt-r6/.lake/build/lib/lean/ChessBound
for r in 0 1 2 3 4 5 6 7; do f=$(ls $L/R7S$r* 2>/dev/null); [ -n "$f" ] && echo "$f" | tr '\n' '\0' | pk r6-S1-row$r $O/olean; done
ls $L/* | grep -vE '/(R7S[0-7]|R7P[0-9])' | tr '\n' '\0' | pk r6-rest $O/olean
for w in wt-r6e wt-low2 wt-r7t; do find $w/.lake/build/lib -type f | sort | tr '\n' '\0' | pk ${w#wt-} $O/olean; done
for r in 0 1 2 3 4 5 6 7; do f=$(ls $L/R7P$r* 2>/dev/null); [ -n "$f" ] && echo "$f" | tr '\n' '\0' | pk r6-oldS2-row$r $O/olean; done
for t in r6 r6b tableT6 tableT8 tableT low2 join nanoda7 nanoda lowlean lower v2 v3 v4 check_v1 check_v2 check_v3 check_v4 check_lower lean5 joint exact kernel cegar special dcheck table lastmove; do lst r3/tracks/$t | pk tracks-$t $O/archives; done
lst r3/bench r3/holdout | pk bench $O/archives
find work -type f -not -name '*.png' -not -name '*.olean' | sort | while read f; do file -b "$f" | grep -q '^ELF' || printf '%s\0' "$f"; done | pk work $O/archives
echo ALLDONE >> /tmp/pack.log
