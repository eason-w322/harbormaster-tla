#!/usr/bin/env bash
# Re-runs every TLC check in this repo and compares each result with the
# expected one. Usage:  ./run_all.sh [SpecName ...]
# With no arguments it runs all specs. Set TLA_JAR to the path of tla2tools.jar
# if it is not found automatically. Exit code 0 means every result matched.

ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT/harbormaster" || exit 2

# Find tla2tools.jar
JAR="${TLA_JAR:-}"
if [ -z "$JAR" ]; then
  for c in "$ROOT/tla2tools.jar" "$HOME/tla2tools.jar" \
           "$HOME"/.vscode/extensions/tlaplus.vscode-ide-*/tools/tla2tools.jar \
           "$HOME"/Library/Application\ Support/Code/User/globalStorage/tlaplus.vscode-ide/tools/tla2tools.jar; do
    [ -f "$c" ] && JAR="$c" && break
  done
fi
if [ -z "$JAR" ] || [ ! -f "$JAR" ]; then
  echo "Cannot find tla2tools.jar. Download it from the TLA+ releases page and run:"
  echo "  TLA_JAR=/path/to/tla2tools.jar ./run_all.sh"
  exit 2
fi
command -v java >/dev/null || { echo "java not found"; exit 2; }

# Spec name : expected result (PASS, or FAIL:<invariant that must be violated>)
SPECS="RDCommit:PASS
RDCommitFaults:PASS
Rollback:PASS
Auditor:PASS
WorkerRestartBug:FAIL:ReadsMatch
WorkerRestartFix:PASS
WorkerRestartFixAttack:PASS"

WANT="$*"
TMP="$(mktemp -d)"; trap 'rm -rf "$TMP"' EXIT
bad=0; rows=""

while IFS=: read -r name kind inv; do
  [ -n "$WANT" ] && ! echo " $WANT " | grep -q " $name " && continue
  printf "Running %-24s " "$name ..."
  start=$(date +%s)
  java -XX:+UseParallelGC -cp "$JAR" tlc2.TLC -workers auto -metadir "$TMP/$name" \
       -cleanup -config "$name.cfg" "$name.tla" > "$TMP/$name.out" 2>&1
  secs=$(( $(date +%s) - start ))
  states=$(grep -E "distinct states found" "$TMP/$name.out" | tail -1 | sed -E 's/.*, ([0-9,]+) distinct.*/\1/')
  if grep -q "No error has been found" "$TMP/$name.out"; then got="PASS"
  elif grep -qE "Invariant [A-Za-z0-9_]+ is violated" "$TMP/$name.out"; then
    got="FAIL:$(grep -oE 'Invariant [A-Za-z0-9_]+ is violated' "$TMP/$name.out" | head -1 | awk '{print $2}')"
  else got="ERROR"; fi
  want="$kind"; [ "$kind" = "FAIL" ] && want="FAIL:$inv"
  if [ "$got" = "$want" ]; then ok="ok"; else ok="MISMATCH"; bad=1; fi
  echo "$got (${secs}s) $ok"
  rows="$rows$(printf '%-24s %-22s %-22s %-12s %s' "$name" "$want" "$got" "${states:--}" "$ok")\n"
  [ "$got" = "ERROR" ] && { echo "--- TLC output (tail) ---"; tail -15 "$TMP/$name.out"; }
done <<< "$SPECS"

echo
printf '%-24s %-22s %-22s %-12s %s\n' Spec Expected Got States Status
printf "$rows"
echo
[ "$bad" = 0 ] && echo "All results match the expected ones." || echo "Some results differ from the expected ones."
exit $bad
