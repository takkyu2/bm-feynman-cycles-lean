#!/bin/bash
# The Lean 4.36 comparator uses --clearenv for every sandboxed child.
# Preserve every sandbox flag, mount and command. Log a read-only checksum
# of the last argument to each replay, then add only deterministic limits.
set -euo pipefail
flags=()
while (( $# )) && [[ $1 != -- ]]; do
  flags+=("$1")
  shift
done
[[ $# -ge 2 && $1 == -- ]] || exit 64
program=${2##*/}
case $program in
  con-ron|leanchecker)
    export_file=${!#}
    [[ -f $export_file && ! -L $export_file ]] || exit 65
    checksum=$(sha256sum < "$export_file")
    printf 'Replay input %s bytes=%s sha256=%s\n' "$program" \
      "$(wc -c < "$export_file")" "${checksum%% *}" >&2
    ;;
esac
exec /opt/palomar/bin/bwrap "${flags[@]}" \
  --setenv LEAN_NUM_THREADS 1 --setenv LEAN_IMPORT_WORKERS 1 \
  --setenv OMP_NUM_THREADS 1 --setenv OPENBLAS_NUM_THREADS 1 \
  --setenv MKL_NUM_THREADS 1 --setenv PYTHONHASHSEED 0 "$@"
