from pathlib import Path
import json
w=Path('int-tranche-two');w.mkdir(exist_ok=True);(w/'host').mkdir(exist_ok=True)
rows=[]
for sa,sb,source,eqgoal in [
 ('nonneg','nonneg','Int.natAbs_inj_of_nonneg_of_nonneg','a = b'),
 ('nonpos','nonpos','Int.natAbs_inj_of_nonpos_of_nonpos','a = b'),
 ('nonneg','nonpos','Int.natAbs_inj_of_nonneg_of_nonpos','a = -b'),
 ('nonpos','nonneg','Int.natAbs_inj_of_nonpos_of_nonneg','-a = b')]:
 ka='0 ≤ a' if sa=='nonneg' else 'a ≤ 0';kb='0 ≤ b' if sb=='nonneg' else 'b ≤ 0'
 name='int_two_'+source.split('.')[-1]
 theorem=f"""theorem {name} {{a b : Int}} (ha : {ka}) (hb : {kb}) :
    a.natAbs = b.natAbs ↔ {eqgoal} := by
  have hA := natAbs_cast_{sa}_cf ha
  have hB := natAbs_cast_{sb}_cf hb
  constructor
"""
 if sa==sb=='nonpos':
  theorem+='''  · intro h
    exact int_tranche_int_neg_eq_neg a b (hA.symm.trans ((congrArg Int.ofNat h).trans hB))
  · intro h
    exact int_tranche_int_ofnat_injective (hA.trans ((congrArg (fun z : Int => -z) h).trans hB.symm))
'''
 else:
  theorem+='''  · intro h
    exact hA.symm.trans ((congrArg Int.ofNat h).trans hB)
  · intro h
    exact int_tranche_int_ofnat_injective (hA.trans (h.trans hB.symm))
'''
 rows.append(dict(source=source,id=name,shared='int_tranche_int_ofnat_injective',supporting=['int_tranche_int_neg_eq_neg'] if sa==sb=='nonpos' else [],theorem=theorem))
(w/'ports.json').write_text(json.dumps(rows,indent=2)+'\n')

