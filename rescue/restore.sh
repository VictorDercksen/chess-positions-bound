#!/bin/bash
# restore.sh TARGET [name ...]: checks the sums, joins the parts and unpacks. Without names: everything.
# The archives hold paths relative to /home/claude (wt-r6/.lake/..., r3/tracks/..., work/...), so TARGET is normally /home/claude.
set -eo pipefail
H=$(cd "$(dirname "$0")" && pwd); T=${1:?target directory}; shift; mkdir -p "$T"
(cd "$H" && sha256sum --quiet -c SHA256SUMS)
L=0; N=(); for a in "$@"; do [ "$a" = links ] && L=1 || N+=("$a"); done; [ $# = 0 ] && L=1; [ $# = 0 ] && N=($(cd "$H"; ls olean archives | sed -n 's/\.tar\.xz\.part[0-9]*$//p' | sort -u))
for n in "${N[@]}"; do d=$H/olean; ls $d/$n.tar.xz.part* >/dev/null 2>&1 || d=$H/archives
  cat $d/$n.tar.xz.part* | tar -xJf - -C "$T" 2> >(grep -v "saved as a file\|some links" >&2); echo "unpacked $n"; done
# links between the compiled folders and inside the tracks (list olean/links.tsv), only with TARGET alone or the name "links"
T=$(cd "$T" && pwd)
if [ "$L" = 1 ]; then while IFS=$'\t' read -r p l; do mkdir -p "$T/$(dirname "$p")"; rm -f "$T/$p"; ln -s "${l/#\/home\/claude/$T}" "$T/$p"; done < "$H/olean/links.tsv"; echo "links made"; fi
