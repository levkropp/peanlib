from pathlib import Path
import sys
p=Path(sys.argv[1])
s=p.read_text()
s=s[:s.index('private theorem ltSucc')].replace('import Mathlib.Data.Int.SuccPred\n','import Mathlib.Order.Monotone.Basic\n')
s=s.replace('Int.succ (value a b)','(value a b+Int.ofNat 1)').replace('Int.pred (value a b)','(value a b+Int.negSucc 0)')
s+='end Peanlib.IntArchimedean\n#print axioms Peanlib.IntArchimedean.preorderCF\n'
Path('IntArchPreorder.lean').write_text(s)
