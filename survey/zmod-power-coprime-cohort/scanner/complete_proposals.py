import pathlib,json
w=pathlib.Path('zmod-power-coprime-next/auto');id='divext_auto_8023228f2c6e6f69';S='Replay_'+id+'.exportedNegative'
rs=[]
def row(n,t,b):
 alias='zpowcop_auto_'+n.replace('.','_').lower();rs.append(dict(source=n,id=id,alias=alias,normalizedType=t,rawDeps=['propext','Quot.sound'],theorem='theorem '+alias+' : '+t+' := by\n'+b))
row('ZMod.eq_zero_iff_gcd_ne_one','∀ (a:Int) (p:Nat) [hp:Fact (znatPrime p)], zint p a=zzero p↔a.gcd (p:Int)≠1',f'  intro a p hp\n  exact zmodPrimeGcdCF {S} a p hp.out')
row('ZMod.ne_zero_of_gcd_eq_one','∀ (a:Int) (p:Nat), znatPrime p→a.gcd (p:Int)=1→zint p a≠zzero p',f'  intro a p hp h z\n  exact (zmodPrimeGcdCF {S} a p hp).mp z h')
row('ZMod.eq_zero_of_gcd_ne_one','∀ (a:Int) (p:Nat), znatPrime p→a.gcd (p:Int)≠1→zint p a=zzero p',f'  intro a p hp\n  exact (zmodPrimeGcdCF {S} a p hp).mpr')
row('ZMod.val_pow','∀ (k n:Nat) (a:ZMod n) [h:Fact (1<n)], Nat.pow a.val k<n→(zpow n k a).val=Nat.pow a.val k',f'  intro k n a h\n  exact zmodPowSmallCF {S} n k a h.out')
row('ZMod.val_pow_le','∀ (k n:Nat) [h:Fact (1<n)] (a:ZMod n), (zpow n k a).val≤Nat.pow a.val k',f'  intro k n h a\n  exact zmodPowLeCF {S} n k a h.out')
row('ZMod.natCast_pow_eq_zero_of_le','∀ (p m n:Nat), n≤m→zpow (Nat.pow p n) m (zcast (Nat.pow p n) p)=zzero (Nat.pow p n)',f'  exact zmodNatPowZeroCF {S}')
(w/'proposals.json').write_text(json.dumps(rs,indent=2)+'\n')
