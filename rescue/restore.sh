#!/bin/bash
# restore.sh TARGET [name ...]: checks the sums, joins the parts and unpacks. Without names: everything.
# The archives hold paths relative to /home/claude (wt-r6/.lake/..., r3/tracks/..., work/...), so TARGET is normally /home/claude.
set -eo pipefail
H=$(cd "$(dirname "$0")" && pwd); T=${1:?target directory}; shift; mkdir -p "$T"
(cd "$H" && sha256sum --quiet -c SHA256SUMS)
N=("$@"); [ $# = 0 ] && N=($(cd "$H"; ls olean archives | sed -n 's/\.tar\.xz\.part[0-9]*$//p' | sort -u))
for n in "${N[@]}"; do d=$H/olean; ls $d/$n.tar.xz.part* >/dev/null 2>&1 || d=$H/archives
  cat $d/$n.tar.xz.part* | tar -xJf - -C "$T"; echo "unpacked $n"; done
