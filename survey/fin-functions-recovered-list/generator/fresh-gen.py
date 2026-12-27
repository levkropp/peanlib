from pathlib import Path
import re
root=Path('../peanlib-release-cloud')
template=(root/'survey/fin-functions-v220/host/GroupListRingFoldFreshRaw.lean').read_text()
head=template[:template.index('run_cmd liftTermElabM')].replace('import ListRingFold\n','import ListRingMore\n').replace('import Mathlib.Algebra.BigOperators.Fin','import Mathlib.Algebra.BigOperators.Ring.List\nimport Mathlib.Algebra.Order.BigOperators.Group.List')
block=template[template.index('run_cmd liftTermElabM'):template.index('\n\nrun_cmd liftTermElabM')]
for name,mode in [('sum_zipWith_distrib_left','raw'),('sum_le_foldr_max','normalized')]:
    s=block.replace('Commute.list_sum_right','List.'+name).replace('Peanlib.ListRingFold.exact_Commute_list_sum_right','Peanlib.ListRingMore.exact_'+name)
    if mode=='normalized':
        s=s.replace('unless rawDeps.isEmpty','unless rawDeps == #["propext"]')
        s=re.sub(r'  let checked := dst .*?  IO.println', '  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false\n  let .ok _ := Kernel.check env {} assignment | throwError "fresh raw typed let invalid"\n  IO.println', s, flags=re.S)
    Path('FreshListRingMore'+mode+'.lean').write_text(head+s+'\n')
