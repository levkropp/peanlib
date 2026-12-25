import json,pathlib
p=pathlib.Path('signed-pow-bit-next/auto/proposals.json');rs=json.loads(p.read_text());new=rs[0]['id'];rep='Replay_'+new+'.exportedNegative';S='divext_auto_8023228f2c6e6f69';P='parity_auto_b08834f2b77d044a';s='Replay_'+S+'.exportedNegative';par='Replay_'+P+'.exportedNegative'
def row(r,t,b,norm):
 r.update(normalizedType=t if norm else None,theorem='theorem '+r['alias']+' : '+t+' := by\n'+b)
row(rs[0],'∀ (m:Int) (n:Nat), m<<<(n:Int)=m*Int.ofNat (Nat.pow 2 n)',f'  exact signedShiftPowCF {rep}',True)
row(rs[1],'∀ (n:Nat), (1:Int)<<<(n:Int)=Int.ofNat (Nat.pow 2 n)',f'  exact oneShiftPowCF {rep}',True)
row(rs[2],'∀ (b:Bool) (n:Int), Int.bit b n=2*n+cond b 1 0',f'  exact bitValPACF {rep}',False)
row(rs[3],'Int.bit false 0=0',f'  exact bitValPACF {rep} false 0',False)
def add(n,t,b):
 r=dict(source=n,id=S,alias='sbitpow_auto_'+n.replace('.','_').lower());row(r,t,b,False);rs.append(r)
add('Int.div2_val','∀ (n:Int), Int.div2 n=n/2',f'''  intro n
  have E : Int.bit (ibodd n) (Int.div2 n)=n :=
    (signedBitValCF _ _).trans ((intAddCommCF _ _).trans (signedBoddAddDiv2CF {par} n))
  have Q := (signedDiv2BitCF {s} (ibodd n) (Int.div2 n)).symm.trans (signedDiv2CF (Int.bit (ibodd n) (Int.div2 n)))
  rw [E] at Q
  exact Q''')
add('Int.bit_coe_nat','∀ (b:Bool) (n:Nat), Int.bit b (n:Int)=(Nat.bit b n:Int)',f'''  intro b n
  apply itestExtCF {par}
  intro k
  cases k with
  | zero =>
    change itest (Int.bit b (Int.ofNat n)) 0=ntest (Nat.bit b n) 0
    rw [signedTestBitZeroCF {s},ntestBitZeroCF {s}]
  | succ k =>
    change itest (Int.bit b (Int.ofNat n)) k.succ=ntest (Nat.bit b n) k.succ
    rw [signedTestBitSuccCF {s},ntestBitSuccCF {s}]
    rfl''')
add('Int.bit_negSucc','∀ (b:Bool) (n:Nat), Int.bit b (Int.negSucc n)=Int.negSucc (Nat.bit (!b) n)',f'''  intro b n
  apply itestExtCF {par}
  intro k
  cases k with
  | zero =>
    change itest (Int.bit b (Int.negSucc n)) 0=Bool.not (ntest (Nat.bit (!b) n) 0)
    rw [signedTestBitZeroCF {s},ntestBitZeroCF {s}]
    cases b <;> rfl
  | succ k =>
    change itest (Int.bit b (Int.negSucc n)) k.succ=Bool.not (ntest (Nat.bit (!b) n) k.succ)
    rw [signedTestBitSuccCF {s},ntestBitSuccCF {s}]
    rfl''')
p.write_text(json.dumps(rs,indent=2)+'\n')
