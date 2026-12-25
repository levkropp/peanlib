import json,pathlib
p=pathlib.Path('signed-shift-next/auto/proposals.json');rs=[];id='divext_auto_8023228f2c6e6f69';rep='Replay_'+id+'.exportedNegative'
def row(name,t,b):
 alias='sshift_auto_'+name.replace('.','_').replace("'","_prime").lower()
 rs.append(dict(source=name,id=id,alias=alias,normalizedType=None,theorem='theorem '+alias+' : '+t+' := by\n'+b))
row('Int.shiftLeft_neg','∀ (m n:Int), m <<< (-n)=m >>> n',f'  exact shiftNegLRCF {rep}')
row('Int.shiftRight_neg','∀ (m n:Int), m >>> (-n)=m <<< n',f'  exact shiftNegRLCF {rep}')
row('Int.shiftLeft_natCast','∀ (m n:Nat), (m:Int) <<< (n:Int)=((m<<<n:Nat):Int)',f'''  intro m n
  exact (shiftLeftPosCertCF {rep} (Int.ofNat m) n).trans ((leftStepsOfNatCF m n).trans (congrArg Int.ofNat (natShiftFalseCF m n)))''')
row('Int.shiftRight_natCast','∀ (m n:Nat), (m:Int) >>> (n:Int)=((m>>>n:Nat):Int)',f'''  intro m n
  exact (shiftRightPosCertCF {rep} (Int.ofNat m) n).trans (rightStepsOfNatCF m n)''')
row('Int.shiftLeft_negSucc','∀ (m n:Nat), Int.negSucc m <<< (n:Int)=Int.negSucc (Nat.shiftLeft\' true m n)',f'''  intro m n
  exact (shiftLeftPosCertCF {rep} (Int.negSucc m) n).trans (leftStepsNegSuccCF m n)''')
row('Int.shiftRight_negSucc','∀ (m n:Nat), Int.negSucc m >>> (n:Int)=Int.negSucc (m>>>n)',f'''  intro m n
  exact (shiftRightPosCertCF {rep} (Int.negSucc m) n).trans (rightStepsNegSuccCF m n)''')
row("Int.shiftRight_add'","∀ (m:Int) (n k:Nat), m >>> ((n:Int)+(k:Int))=(m >>> (n:Int)) >>> (k:Int)",f'  exact shiftRightAddNatCF {rep}')
row('Int.shiftLeft_natCast_right','∀ (m:Int) (n:Nat), m <<< (n:Int)=m<<<n',f'  exact shiftNatLeftFromGraphCF {rep}')
row('Int.shiftRight_natCast_right','∀ (m:Int) (n:Nat), m >>> (n:Int)=m>>>n',f'  exact shiftNatRightFromGraphCF {rep}')
row("Int.shiftLeft_add'","∀ (m:Int) (n:Nat) (k:Int), m <<< ((n:Int)+k)=(m <<< (n:Int)) <<< k",f'  exact shiftAddSignCF {rep}')
row('Int.shiftLeft_sub','∀ (m:Int) (n:Nat) (k:Int), m <<< ((n:Int)-k)=(m <<< (n:Int)) >>> k',f'  exact shiftSubSignCF {rep}')
row("Int.zero_shiftLeft'","∀ (n:Int), (0:Int)<<<n=0",f'  exact shiftLeftZeroCF {rep}')
row("Int.zero_shiftRight'","∀ (n:Int), (0:Int)>>>n=0",f'  exact shiftRightZeroCF {rep}')
p.write_text(json.dumps(rs,indent=2)+'\n')
