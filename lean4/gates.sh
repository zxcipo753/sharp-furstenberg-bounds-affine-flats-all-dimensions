#!/usr/bin/env bash
set -euo pipefail
test "$(uname -s)" = Linux
test "$(pwd -P)" = /root/lean_work/PUB112_Furstenberg_kFlats_L242
export LEAN_NUM_THREADS=6 LAKE_JOBS=6 RAYON_NUM_THREADS=6
export PATH="/root/.elan/toolchains/leanprover--lean4---v4.35.0/bin:$PATH"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
mkdir -p logs
exec > logs/stages.log 2>&1
run() {
  local key="$1"
  shift
  echo "$(date -u +%FT%TZ) $key $*"
  "$@" >"logs/$key.log" 2>&1 || { tail -40 "logs/$key.log"; exit 1; }
  echo "$(date -u +%FT%TZ) $key PASS"
}
test ! -e KFlats.ndjson
test ! -e KFlats.ndjson.xz
{
  date -u +%FT%TZ
  hostname
  grep Cpus_allowed_list /proc/$$/status
  ps -o ni= -p $$
  env | grep -E '^(CUDA_VISIBLE_DEVICES|LEAN_NUM_THREADS|LAKE_JOBS|RAYON_NUM_THREADS|OMP_NUM_THREADS|MKL_NUM_THREADS|OPENBLAS_NUM_THREADS)=' | sort
  lake --version
  git -C .lake/packages/mathlib rev-parse HEAD
} >logs/environment.log
grep -Fx 56a005855ea17e0b0958f73ec801ae140b0a1679 logs/environment.log
for t in lean lake leanexport leanchecker leanchecker-paranoid nanoda_bin; do
  sha256sum "$(command -v "$t")" | sed 's|  .*/|  |'
done >logs/tools.sha256
run version lean --version
grep 'version 4.35.0,' logs/version.log
grep '  [./]*verify.py$' SHA256.before | sha256sum -c -
run finite python3 -I -B verify.py
grep '^PASS. Finite arithmetic and model checks only.' logs/finite.log
if grep -Enw 'sorry|admit|axiom|unsafe|implemented_by|extern|native_decide|partial|opaque|dbg_trace|sorryAx|run_tac|run_cmd|structure|class' KFlats.lean KFlats/*.lean; then exit 1; fi
python3 - <<'PY'
from pathlib import Path
import re
names = ['KFlats.' + n for file in sorted(Path('KFlats').glob('*.lean'))
         for n in re.findall(r'^(?:theorem|def|abbrev) (\S+)', file.read_text(), re.M)]
assert len(set(names)) == len(names) > 0
Path('roots.txt').write_text(''.join(n+'\n' for n in names))
for tag,cmd in [('Axioms','#print axioms'),('Statements','#check')]:
    Path('logs/'+tag+'.lean').write_text('module\nimport KFlats\n'+''.join(cmd+' '+n+'\n' for n in names))
PY
sha256sum KFlats.lean KFlats/*.lean logs/*.lean roots.txt lakefile.toml lean-toolchain lake-manifest.json nanoda_config.json gates.sh SHA256.before verify.py >logs/inputs.sha256
if test -d .lake/build; then mv .lake/build ".lake/dev-$(date +%s)"; fi
run build lake --wfail build
run checker lake env leanchecker --verbose
run axioms lake env lean -j 6 logs/Axioms.lean
run statements lake env lean -j 6 logs/Statements.lean
echo "$(date -u +%FT%TZ) lake env leanexport KFlats -- (roots.txt)"
lake env leanexport KFlats -- $(cat roots.txt) >KFlats.ndjson 2>logs/export.log
head -1 KFlats.ndjson >logs/header.json
grep -F '"name":"lean4export","version":"3.1.0"' logs/header.json
sha256sum KFlats.ndjson >logs/export.sha256
echo "$(date -u +%FT%TZ) export PASS"
run paranoid lake env leanchecker-paranoid --from-export KFlats.ndjson
sha256sum -c logs/export.sha256
run nanoda lake env nanoda_bin nanoda_config.json
sha256sum -c logs/export.sha256
sha256sum -c logs/inputs.sha256 >logs/unchanged.log
xz -T6 -3 -c KFlats.ndjson >KFlats.ndjson.xz
test "$(xz -dc KFlats.ndjson.xz | sha256sum | cut -d ' ' -f1)" = "$(cut -d ' ' -f1 logs/export.sha256)"
sha256sum KFlats.ndjson.xz >logs/compressed.sha256
sha256sum -c logs/compressed.sha256
xz -t KFlats.ndjson.xz
rm KFlats.ndjson
echo "$(date -u +%FT%TZ) compression PASS"
