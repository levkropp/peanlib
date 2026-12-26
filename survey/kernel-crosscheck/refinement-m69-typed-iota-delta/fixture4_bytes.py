import ast,re
from pathlib import Path
root=Path(__file__).resolve().parent
b=(root/'fixture4/FixtureDelta.ndjson').read_bytes()
found=re.search(r'^def deltaBytes : List Nat := (\[[^\n]*\])$',(root/'DeltaFixture.lean').read_text(),re.M)
assert found and bytes(ast.literal_eval(found[1]))==b
print('Exact independent stock FixtureDelta export bytes bound to Lean deltaBytes')
