import pathlib,json
w=pathlib.Path('zmod-xgcd-next/auto');id='zxgcd_auto_458331cfd9516096';C='Replay_'+id+'.exportedNegative';sid='divext_auto_8023228f2c6e6f69';S='Replay_'+sid+'.exportedNegative'
deps={}
for line in pathlib.Path('zmod-xgcd-next/RawTypeAudit.txt').read_text().splitlines():
 if line.startswith('RAW_TYPE '):
  n,d=line[len('RAW_TYPE '):].rsplit(': ',1);deps[n]=[s.strip() for s in d[1:-1].split(',') if s.strip()]
rs=[]
def row(n,t,b,pin=id):
 alias='zxgcd_auto_'+n.replace('.','_').replace("'",'_prime').lower();rs.append(dict(source=n,id=pin,alias=alias,normalizedType=t if deps[n] else None,rawDeps=deps[n],theorem='theorem '+alias+' : '+t+' := by\n'+b))
ne='[h : @NeZero Nat ⟨0⟩ n]';hn='(@NeZero.ne Nat ⟨0⟩ n h)'
row('Nat.gcd_eq_gcd_ab','∀ (x y:Nat), Int.ofNat (Nat.gcd x y)=(x:Int)*Nat.gcdA x y+(y:Int)*Nat.gcdB x y',f'  exact intGcdBezoutCF {C}')
row('Nat.xgcdAux_val','∀ (x y:Nat), Nat.xgcdAux x 1 0 y 0 1=(Nat.gcd x y,Nat.xgcd x y)',f'  exact natXgcdInitialCF {C}')
row('Nat.exists_mul_mod_eq_gcd','∀ (k n:Nat), Nat.gcd n k<k→∃ m:Nat,m<k∧n*m%k=Nat.gcd n k',f'  exact natExistsMulModGcdCF {S} {C}')
row('ZMod.inv_zero','∀ (n:Nat), zinv n (zzero n)=zzero n',f'  exact zinvZeroCF {S}',sid)
row('ZMod.mul_inv_eq_gcd','∀ (n:Nat) (a:ZMod n), zmul n a (zinv n a)=zcast n (Nat.gcd a.val n)',f'  exact zmulInvGcdCF {S} {C}')
row('ZMod.inv_one','∀ (n:Nat), zinv n (zone n)=zone n',f'  exact zinvOneCF {S} {C}')
row('ZMod.isUnit_iff_coprime','∀ (m n:Nat), zunit n (zcast n m)↔Nat.gcd m n=1',f'  intro m n\n  exact zunitNatCF {S} {C} n m')
row('ZMod.coprime_mod_iff_coprime','∀ (m n:Nat), Nat.gcd (m%n) n=1↔Nat.gcd m n=1',f'  exact zmodCoprimeModCF {S} {C}')
row('ZMod.isUnit_prime_iff_not_dvd','∀ (n p:Nat), znatPrime p→(zunit n (zcast n p)↔¬p∣n)',f'  exact zmodPrimeUnitCF {S} {C}')
row('ZMod.isUnit_prime_of_not_dvd','∀ (n p:Nat), znatPrime p→(¬p∣n)→zunit n (zcast n p)',f'  intro n p hp\n  exact (zmodPrimeUnitCF {S} {C} n p hp).mpr')
row('ZMod.prime_natCast_not_isUnit_pow','∀ (p d:Nat), znatPrime p→0<d→¬zunit (Nat.pow p d) (zcast (Nat.pow p d) p)',f'  exact zprimePowNonUnitCF {S} {C}')
row('ZMod.coe_mul_inv_eq_one','∀ (n x:Nat), Nat.gcd x n=1→zmul n (zcast n x) (zinv n (zcast n x))=zone n',f'  exact zmodNatMulInvCF {S} {C}')
row('ZMod.mul_val_inv','∀ (m n:Nat), Nat.gcd m n=1→zmul n (zcast n m) (zcast n (zinv n (zcast n m)).val)=zone n',f'  exact zmodNatMulValInvCF {S} {C}')
row('ZMod.val_inv_mul','∀ (m n:Nat), Nat.gcd m n=1→zmul n (zcast n (zinv n (zcast n m)).val) (zcast n m)=zone n',f'  exact zmodValInvMulCF {S} {C}')
row('ZMod.coe_unitOfCoprime',f'∀ (n x:Nat) (h:Nat.gcd x n=1), (zunitOfNatCF {S} {C} n x h).val=zcast n x',f'  exact zcoeUnitNatCF {S} {C}')
row('ZMod.val_coe_unit_coprime','∀ (n:Nat) (u:zunits n), Nat.gcd u.val.val n=1',f'  exact zvalUnitCoprimeCF {S} {C}')
row('ZMod.inv_coe_unit','∀ (n:Nat) (u:zunits n), zinv n u.val=u.inv',f'  exact zinvUnitCF {S} {C}')
row('ZMod.mul_inv_of_unit','∀ (n:Nat) (a:ZMod n), zunit n a→zmul n a (zinv n a)=zone n',f'  exact zmulInvUnitCF {S} {C}')
row('ZMod.inv_mul_of_unit','∀ (n:Nat) (a:ZMod n), zunit n a→zmul n (zinv n a) a=zone n',f'  exact zinvMulUnitCF {S} {C}')
row('ZMod.inv_eq_of_mul_eq_one','∀ (n:Nat) (a b:ZMod n), zmul n a b=zone n→zinv n a=b',f'  exact zinvEqCF {S} {C}')
row('ZMod.inv_neg_one','∀ (n:Nat), zinv n (zneg n (zone n))=zneg n (zone n)',f'  exact zinvNegOneCF {S} {C}')
row('ZMod.inv_mul_eq_one_of_isUnit','∀ (n:Nat) (a:ZMod n), zunit n a→∀ (b:ZMod n), zmul n (zinv n a) b=zone n↔a=b',f'  intro n a ha b\n  exact zinvMulEqOneIffCF {S} {C} n a b ha')
row('ZMod.isUnit_inv','∀ (n:Nat) (a:Int), zunit n (zint n a)→zunit n (zinv n (zint n a))',f'  exact zinvIsUnitCF {S} {C}')
row('ZMod.coe_int_mul_inv_eq_one','∀ (n:Nat) (a:Int), icoprimeX a (n:Int)→zmul n (zint n a) (zinv n (zint n a))=zone n',f'  exact zmodIntMulInvCF {S} {C}')
row('ZMod.coe_int_inv_mul_eq_one','∀ (n:Nat) (a:Int), icoprimeX a (n:Int)→zmul n (zinv n (zint n a)) (zint n a)=zone n',f'  exact zmodIntInvMulCF {S} {C}')
row('ZMod.coe_int_mul_val_inv',f'∀ (n:Nat) {ne} (a:Int), icoprimeX a (n:Int)→zmul n (zint n a) (zcast n (zinv n (zint n a)).val)=zone n',f'  intro n h a\n  exact zmodIntMulValInvCF {S} {C} n {hn} a')
row('ZMod.coe_int_val_inv_mul',f'∀ (n:Nat) {ne} (a:Int), icoprimeX a (n:Int)→zmul n (zcast n (zinv n (zint n a)).val) (zint n a)=zone n',f'  intro n h a\n  exact zmodIntValInvMulCF {S} {C} n {hn} a')
row('ZMod.coe_unitOfIsCoprime',f'∀ (n:Nat) (a:Int) (h:icoprimeX a (n:Int)), (zunitOfIntCF {S} {C} n a h).val=zint n a',f'  exact zcoeUnitIntCF {S} {C}')
row('ZMod.coe_int_isUnit_iff_isCoprime','∀ (a:Int) (n:Nat), zunit n (zint n a)↔icoprimeX (n:Int) a',f'  intro a n\n  exact (zunitIntCoprimeCF {S} n a).trans (icoprimeCommXCF a (n:Int))',sid)
(w/'proposals.json').write_text(json.dumps(rs,indent=2)+'\n')
