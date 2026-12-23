#!/usr/bin/env bash
# Repite la comprobación completa. Necesita Lean 4.33.0, git y Rust (cargo).
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .comprobacion
LEAN_LIB="$(lean --print-prefix)/lib/lean"

echo "1. Lean comprueba el fichero"
lean -o .comprobacion/IgnoranciaFertil.olean IgnoranciaFertil.lean | tee .comprobacion/axiomas.txt
python3 - <<'PY'
import re, sys
t = open('.comprobacion/axiomas.txt', encoding='utf-8').read()
r = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", t)
libres = re.findall(r"'([^']+)' does not depend on any axioms", t)
otros = {a.strip() for _, s in r for a in s.split(',')} - {'propext', 'Classical.choice', 'Quot.sound'}
nombres = [n for n, _ in r] + libres
if len(nombres) != 55 or otros or 'Ignorancia.ignorancia_fertil' not in nombres:
    sys.exit(f'FALLO: {len(nombres)} resultados, axiomas inesperados: {otros}')
open('.comprobacion/nombres.txt', 'w').write('\n'.join(nombres))
print(f'{len(nombres)} resultados, solo con los tres axiomas habituales de Lean')
PY

echo "2. El núcleo de Lean vuelve a revisar el fichero compilado"
LEAN_PATH="$PWD/.comprobacion:$LEAN_LIB" leanchecker IgnoranciaFertil

echo "3. nanoda, un comprobador independiente, revisa las mismas demostraciones"
[ -d .comprobacion/lean4export ] || git clone -q --depth 1 --branch v4.33.0 https://github.com/leanprover/lean4export .comprobacion/lean4export
[ -d .comprobacion/nanoda ] || git clone -q https://github.com/ammkrn/nanoda_lib .comprobacion/nanoda
git -C .comprobacion/nanoda checkout -q 7aa17cf6d5aca6a298db935f5a317076db2d1e25
(cd .comprobacion/lean4export && lake build lean4export)
(cd .comprobacion/nanoda && cargo build --release --locked)
LEAN_PATH="$PWD/.comprobacion:$LEAN_LIB" .comprobacion/lean4export/.lake/build/bin/lean4export IgnoranciaFertil -- $(cat .comprobacion/nombres.txt) > .comprobacion/exportado.ndjson
cat > .comprobacion/nanoda.json <<'J'
{"export_file_path": ".comprobacion/exportado.ndjson", "use_stdin": false, "num_threads": 2, "stack_size_bytes": 268435456,
 "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true,
 "nat_extension": true, "string_extension": true, "pp_to_stdout": true, "print_success_message": true}
J
.comprobacion/nanoda/target/release/nanoda_bin .comprobacion/nanoda.json
echo "Todo comprobado."
