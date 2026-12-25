import pathlib,json
w=pathlib.Path('zmod-map-next/auto');id='zxgcd_auto_458331cfd9516096';C='Replay_'+id+'.exportedNegative';sid='divext_auto_8023228f2c6e6f69';S='Replay_'+sid+'.exportedNegative'
deps={}
for line in pathlib.Path('zmod-map-next/RawTypeAudit.txt').read_text().splitlines():
 if line.startswith('RAW_TYPE '):
  n,d=line[len('RAW_TYPE '):].rsplit(': ',1);deps[n]=[s.strip() for s in d[1:-1].split(',') if s.strip()]
rs=[]
def row(n,t,b,pin=id):
 alias='zmap_auto_'+n.replace('.','_').replace("'",'_prime').lower();rs.append(dict(source=n,id=pin,alias=alias,normalizedType=t if deps[n] else None,rawDeps=deps[n],theorem='theorem '+alias+' : '+t+' := by\n'+b))
me='[h : @NeZero Nat ⟨0⟩ m]';hm='(@NeZero.ne Nat ⟨0⟩ m h)'
row('ZMod.castHom_surjective','∀ (n m:Nat), m∣n→∀ b:ZMod m,∃ a:ZMod n,zcastZ n m a=b',f'  exact zcastSurjectiveCF {S}',sid)
row('ZMod.unitsMap_val',f'∀ (n m:Nat) (h:n∣m) (a:zunits m), (zunitsMap {S} m n h a).val=zcastZ m n a.val',f'  intro n m h a\n  exact zunitsMapValCF {S} m n h a',sid)
row('ZMod.isUnit_cast_of_dvd','∀ (n m:Nat), n∣m→∀ (a:zunits m), zunit n (zcastZ m n a.val)',f'  intro n m h a\n  exact zunitCastDvdCF {S} m n h a',sid)
row('ZMod.unitsMap_surjective',f'∀ (n m:Nat) {me} (hdiv:n∣m) (u:zunits n),∃ v:zunits m,zunitsMap {S} m n hdiv v=u',f'  intro n m h hdiv u\n  exact zunitsMapSurjectiveCF {S} {C} m n {hm} hdiv u')
row('ZMod.eq_unit_mul_divisor','∀ (n:Nat) (a:ZMod n),∃ d:Nat,d∣n∧∃ u:ZMod n,zunit n u∧a=zmul n u (zcast n d)',f'  exact zmodUnitMulDivisorCF {S} {C}')
(w/'proposals.json').write_text(json.dumps(rs,indent=2)+'\n')
