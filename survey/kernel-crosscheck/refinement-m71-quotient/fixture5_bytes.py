import ast,re
from pathlib import Path
root=Path(__file__).resolve().parent
b=(root/'fixture5/FixtureLet.ndjson').read_bytes()
found=re.search(r'^def letBytes : List Nat := (\[[^\n]*\])$',(root/'ZetaFixture.lean').read_text(),re.M)
assert found and bytes(ast.literal_eval(found[1]))==b
print('Exact independent stock FixtureLet export bytes bound to Lean letBytes')
