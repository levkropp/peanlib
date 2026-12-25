from pathlib import Path
import json
p=Path('signed-bit-ext-next/auto/proposals.json');rs=json.loads(p.read_text());P='parity_auto_b08834f2b77d044a'
rs.append(dict(source='Int.testBit_lnot',id=P,alias='sbitext_auto_int_testbit_lnot',normalizedType='∀ (n:Int) (k:Nat), itest (Int.lnot n) k=Bool.not (itest n k)',theorem=f'theorem sbitext_auto_int_testbit_lnot : ∀ (n:Int) (k:Nat), itest (Int.lnot n) k=Bool.not (itest n k) := by\n  exact signedTestBitLnotArithmeticCF Replay_{P}.exportedNegative'))
p.write_text(json.dumps(rs,indent=2)+'\n')
S='divext_auto_8023228f2c6e6f69';out='''import IntBitExtSupport
import ExtReplay_8023228f2c6e6f69
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.SignedBits
'''
rows=[]
for src,raw,clean,f,cap in [('or','lor','Lor','or','Or'),('and','land','Land','and','And'),('diff','ldiff','Ldiff','(fun x y=>x&&!y)','Diff'),('xor','xor','Xor','xor','Xor')]:
 t=f'∀ (a b:Int), cleanIBitwise {f} a b=cleanI{clean} a b'
 point='sbitreview_'+src+'_pointwise'; bridge='sbitreview_'+src+'_function_iff'
 out+=f'''\ntheorem {point} : {t} :=
  clean{cap}PointwiseEqCF Replay_{S}.exportedNegative Replay_{P}.exportedNegative
theorem {bridge} : Int.bitwise {f}=Int.{raw} ↔ ({t}) := by
  constructor
  · intro h a b
    exact congrFun (congrFun h a) b
  · intro h
    funext a b
    exact h a b
'''
 rows.append(dict(source='Int.bitwise_'+src,pointwise='Peanlib.SignedBits.'+point,pointwiseType=t,bridge='Peanlib.SignedBits.'+bridge))
out+='\nend Peanlib.SignedBits\n'
for r in rows:out+=f'#print axioms {r["pointwise"]}\n#print axioms {r["bridge"]}\n'
Path('signed-bit-ext-next/host/IntBitFunctionReview.lean').write_text(out)
Path('signed-bit-ext-next/auto/review.json').write_text(json.dumps(rows,indent=2)+'\n')
