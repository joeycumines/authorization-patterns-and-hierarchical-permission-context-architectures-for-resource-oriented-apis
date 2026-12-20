#!/bin/sh
# Run from any directory after proof/extract.sh. Keep each entry point in
# its own process so the previous reduction's cache can be released.
set -eu
CDPATH='' cd -- "$(dirname "$0")"
export CI=1 LEAN_NUM_THREADS=1
timeout=timeout
if [ "$(uname)" = Darwin ]; then timeout=gtimeout; fi
"$timeout" -k 5 600 lake --no-cache build Suite.Catalog Aeneas.Bounded.Reduction
for check in GroupStackCheck SuiteCatalogCheck SuiteEtagCheck SuiteReadCheck; do
  echo "$check"
  memory=16000
  if [ "$check" = GroupStackCheck ]; then memory=4096; fi
  "$timeout" -k 5 600 lake --no-cache env /usr/bin/time -l lean -s 262144 -M "$memory" "$check.lean"
done
