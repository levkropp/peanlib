import json,pathlib
p=pathlib.Path('signed-bit-next/auto/proposals.json');rs=[]
P='parity_auto_b08834f2b77d044a';S='divext_auto_8023228f2c6e6f69'
def add(name,id,t,body,normal=True):
 alias='sbit_auto_'+name.replace('.','_').lower()
 rs.append(dict(source=name,id=id,alias=alias,normalizedType=t if normal else None,theorem='theorem '+alias+' : '+t+' := by\n'+body))
for n,b in [(0,'false'),(1,'true'),(2,'false')]:
 add('Int.bodd_'+['zero','one','two'][n],P,f'ibodd ({n}:Int)={b}',f'  exact boolFromNatCF (ntestToNatCF Replay_{P}.exportedNegative {n})')
add('Int.bodd_coe',P,'∀ n:Nat, ibodd (n:Int)=ntest n 0',f'''  intro n
  apply boolFromNatCF
  exact (ntestToNatCF Replay_{P}.exportedNegative n).trans (ntestToNatCF Replay_{P}.exportedNegative n).symm''')
add('Int.bodd_add_div2',P,'∀ n:Int, cond (ibodd n) 1 0 + 2*Int.div2 n=n',f'  exact signedBoddAddDiv2CF Replay_{P}.exportedNegative')
add('Int.bit_decomp',P,'∀ n:Int, Int.bit (ibodd n) (Int.div2 n)=n',f'''  intro n
  exact (signedBitValCF _ _).trans ((intAddCommCF _ _).trans (signedBoddAddDiv2CF Replay_{P}.exportedNegative n))''')
add('Int.bodd_bit',S,'∀ (b:Bool) (n:Int), ibodd (Int.bit b n)=b',f'  exact signedBoddBitCF Replay_{S}.exportedNegative')
add('Int.testBit_bit_zero',S,'∀ (b:Bool) (n:Int), itest (Int.bit b n) 0=b',f'  exact signedBoddBitCF Replay_{S}.exportedNegative')
add('Int.testBit_bit_succ',S,'∀ (m:Nat) (b:Bool) (n:Int), itest (Int.bit b n) m.succ=itest n m',f'  intro m b n\n  exact signedTestBitSuccCF Replay_{S}.exportedNegative b n m')
add('Int.div2_bit',S,'∀ (b:Bool) (n:Int), Int.div2 (Int.bit b n)=n',f'  exact signedDiv2BitCF Replay_{S}.exportedNegative',False)
p.write_text(json.dumps(rs,indent=2)+'\n')
