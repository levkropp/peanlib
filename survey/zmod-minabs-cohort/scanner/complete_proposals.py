import pathlib,json
w=pathlib.Path('zmod-minabs-next/auto');id=json.loads((w/'proposals.json').read_text())[0]['id'];H='Replay_'+id+'.exportedNegative';sid='divext_auto_8023228f2c6e6f69';S='Replay_'+sid+'.exportedNegative'
deps={}
for line in pathlib.Path('zmod-minabs-next/RawTypeAudit.txt').read_text().splitlines():
 if line.startswith('RAW_TYPE '):
  n,d=line[len('RAW_TYPE '):].rsplit(': ',1);deps[n]=[s.strip() for s in d[1:-1].split(',') if s.strip()]
rs=[]
def row(n,t,b,pin=sid):
 alias='zmin_auto_'+n.replace('.','_').lower();rs.append(dict(source=n,id=pin,alias=alias,normalizedType=t if deps[n] else None,rawDeps=deps[n],theorem='theorem '+alias+' : '+t+' := by\n'+b))
ne='[h : @NeZero Nat ⟨0⟩ n]';hn='(@NeZero.ne Nat ⟨0⟩ n h)'
row('ZMod.valMinAbs_def_zero','∀ (x:ZMod 0), zmin 0 x=x',f'  intro x\n  exact zminCoerceCF {S} 0 x')
row('ZMod.coe_valMinAbs','∀ (n:Nat) (x:ZMod n), zint n (zmin n x)=x',f'  exact zminCoerceCF {S}')
row('ZMod.injective_valMinAbs','∀ (n:Nat) (a b:ZMod n), zmin n a=zmin n b→a=b',f'  intro n a b h\n  exact zminInjectiveCF {S} n h')
row('ZMod.valMinAbs_inj','∀ (n:Nat) (a b:ZMod n), zmin n a=zmin n b↔a=b',f'  intro n a b\n  exact ⟨zminInjectiveCF {S} n,congrArg (zmin n)⟩')
row('ZMod.valMinAbs_nonneg_iff',f'∀ (n:Nat) {ne} (a:ZMod n), 0≤zmin n a↔a.val≤n/2',f'  intro n h a\n  exact zminNonnegPACF {H} {S} n {hn} a',id)
row('ZMod.valMinAbs_zero','∀ (n:Nat), zmin n (zzero n)=0',f'  exact zminZeroPACF {S}')
row('ZMod.valMinAbs_eq_zero','∀ (n:Nat) (a:ZMod n), zmin n a=0↔a=zzero n',f'  exact zminEqZeroCF {S}')
row('ZMod.natAbs_valMinAbs_le',f'∀ (n:Nat) {ne} (a:ZMod n), (zmin n a).natAbs≤n/2',f'  intro n h a\n  exact zminAbsBoundCF {H} n {hn} a',id)
row('ZMod.valMinAbs_natAbs_eq_min',f'∀ (n:Nat) {ne} (a:ZMod n), (zmin n a).natAbs=Nat.min a.val (n-a.val)',f'  intro n h a\n  exact zminAbsMinCF {H} n {hn} a',id)
row('ZMod.valMinAbs_natCast_of_le_half','∀ (n a:Nat), a≤n/2 → zmin n (zcast n a)=Int.ofNat a',f'  exact zminNatLeHalfCF {S}')
row('ZMod.valMinAbs_natCast_of_half_lt','∀ (n a:Nat), n/2<a → a<n → zmin n (zcast n a)=Int.ofNat a-(n:Int)',f'  exact zminNatHalfLtCF {S}')
row('ZMod.valMinAbs_natCast_eq_self',f'∀ (n a:Nat) {ne}, zmin n (zcast n a)=Int.ofNat a↔a≤n/2',f'  intro n a h\n  exact zminNatEqSelfCF {S} {H} n a {hn}',id)
row('ZMod.natCast_natAbs_valMinAbs',f'∀ (n:Nat) {ne} (a:ZMod n), zcast n (zmin n a).natAbs=(if a.val≤n/2 then a else zneg n a)',f'  intro n h a\n  exact zminAbsCastCF {S} n {hn} a')
row('ZMod.valMinAbs_mem_Ioc',f'∀ (n:Nat) {ne} (a:ZMod n), -(n:Int)<zmin n a*2 ∧ zmin n a*2≤(n:Int)',f'  intro n h a\n  exact zminRangeCF {H} n {hn} a',id)
(w/'proposals.json').write_text(json.dumps(rs,indent=2)+'\n')
