#!/usr/bin/env bash
# Linux. Start with only the pinned public dependency checkouts restored.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/environment.sh
for path in .lake/build .lake/config .lake/lakefile.olean; do
  [[ ! -e $path && ! -L $path ]] || { echo "Project cache found at $path" >&2; exit 2; }
done
[[ ! -L .lake && ! -L .lake/packages ]]
for lib in .lake/packages/*; do
  [[ -d $lib/.git && ! -L $lib && ! -s $lib/.git/objects/info/alternates ]]
  for name in Cycles Solution.olean Challenge.olean; do
    [[ ! -e $lib/.lake/build/lib/lean/$name ]] || { echo "Foreign $name in $lib" >&2; exit 2; }
  done
done
echo "Clean project with public dependencies only"
date -u +%FT%TZ
prefix=$(lean --print-prefix)
sha256sum "$prefix"/bin/{lean,lake,leanexport,leanchecker} "$PALOMAR/checker-revisions.json"
git --version
free -h
df -h .
uptime
before=$(python3 -B scripts/audit.py fingerprint)
python3 -Bu scripts/measure.py full timeout --kill-after=30s 3600s bash scripts/verify.sh
after=$(python3 -B scripts/audit.py fingerprint)
[[ "$before" == "$after" ]] || { echo "Source tree changed during verification" >&2; exit 1; }
echo "Clean replay finished, proof inputs unchanged"
