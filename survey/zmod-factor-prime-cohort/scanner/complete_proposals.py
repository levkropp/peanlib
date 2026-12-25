import pathlib,json
w=pathlib.Path('zmod-factor-next/auto');id='zxgcd_auto_458331cfd9516096';C='Replay_'+id+'.exportedNegative';sid='divext_auto_8023228f2c6e6f69';S='Replay_'+sid+'.exportedNegative'
deps={}
for line in pathlib.Path('zmod-factor-next/RawTypeAudit.txt').read_text().splitlines():
 if line.startswith('RAW_TYPE '):
  n,d=line[len('RAW_TYPE '):].rsplit(': ',1);deps[n]=[s.strip() for s in d[1:-1].split(',') if s.strip()]
rs=[]
def row(n,t,b,pin=id):
 alias='zfactor_auto_'+n.replace('.','_').replace("'",'_prime').lower();rs.append(dict(source=n,id=pin,alias=alias,normalizedType=t if deps[n] else None,rawDeps=deps[n],theorem='theorem '+alias+' : '+t+' := by\n'+b))
row('ZMod.cast_descFactorial','∀ (n p:Nat), n≤p→zcast p (Nat.descFactorial (p-1) n)=zmul p (zpow p n (zneg p (zone p))) (zcast p (Nat.factorial n))',f'  intro n p h\n  exact zmodDescFactCF {S} p n h',sid)
row('ZMod.isUnit_natCast_iff_not_dvd_pow','∀ (p d a:Nat), znatPrime p→0<d→(zunit (Nat.pow p d) (zcast (Nat.pow p d) a)↔¬p∣a)',f'  exact zunitPrimePowerCF {S} {C}')
row("ZMod.val_unit'",'∀ (a:ZMod 0), zunit 0 a↔a.val=1',f'  exact zvalUnitZeroCF {S} {C}')
row('ZMod.eq_one_of_isUnit_natCast','∀ (a:Nat), zunit 0 (zcast 0 a)→a=1',f'  exact zunitNatZeroCF {S} {C}')
row('ZMod.val_ofNat','∀ (n a:Nat) [h:a.AtLeastTwo], (zcast n a).val=a%n',f'  intro n a h\n  exact zcastValPACF {S} n a',sid)
row('Nat.Prime.dvd_mul','∀ (p a b:Nat), znatPrime p→(p∣a*b↔p∣a∨p∣b)',f'  exact primeDvdMulIffXCF {S} {C}')
row('Nat.Prime.not_dvd_mul','∀ (p a b:Nat), znatPrime p→(¬p∣a)→(¬p∣b)→¬p∣a*b',f'  intro p a b hp ha hb h\n  cases primeDvdMulXCF {S} {C} p a b hp h with\n  | inl e => exact ha e\n  | inr e => exact hb e')
row('Nat.Prime.coprime_iff_not_dvd','∀ (p n:Nat), znatPrime p→(Nat.gcd p n=1↔¬p∣n)',f'  exact primeCoprimeIffXCF {S} {C}')
row('Nat.Prime.dvd_mul_of_dvd_ne','∀ (p q n:Nat), p≠q→znatPrime p→znatPrime q→p∣n→q∣n→p*q∣n',f'  exact primeDvdMulDistinctXCF {S} {C}')
(w/'proposals.json').write_text(json.dumps(rs,indent=2)+'\n')
