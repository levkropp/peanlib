import json,pathlib
p=pathlib.Path('signed-pointwise-next/auto/proposals.json');rs=[];id='divext_auto_8023228f2c6e6f69';rep='Replay_'+id+'.exportedNegative'
def add(name,t,body):
 alias='sbitpoint_auto_'+name.replace('.','_').lower()
 rs.append(dict(source=name,id=id,alias=alias,normalizedType=t,theorem='theorem '+alias+' : '+t+' := by\n'+body))
add('Int.testBit_bitwise','∀ (f:Bool→Bool→Bool) (m n:Int) (k:Nat), itest (cleanIBitwise f m n) k=f (itest m k) (itest n k)',f'  exact signedPointwiseCF {rep}')
for name,clean,op in [('lor','Lor','itest m k || itest n k'),('land','Land','itest m k && itest n k'),('ldiff','Ldiff','itest m k && !(itest n k)'),('lxor','Xor','xor (itest m k) (itest n k)')]:
 add('Int.testBit_'+name,f'∀ (m n:Int) (k:Nat), itest (cleanI{clean} m n) k=({op})',f'  exact signed{clean}PointCF {rep}')
p.write_text(json.dumps(rs,indent=2)+'\n')
