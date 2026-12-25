import pathlib,json
w=pathlib.Path('zmod-represent-next/auto');id='zminbound_auto_f6039f2ff7e9e3b0';H='Replay_'+id+'.exportedNegative';sid='divext_auto_8023228f2c6e6f69';S='Replay_'+sid+'.exportedNegative'
deps={}
for line in pathlib.Path('zmod-represent-next/RawTypeAudit.txt').read_text().splitlines():
 if line.startswith('RAW_TYPE '):
  n,d=line[len('RAW_TYPE '):].rsplit(': ',1);deps[n]=[s.strip() for s in d[1:-1].split(',') if s.strip()]
rs=[]
def row(n,t,b,pin=sid):
 alias='zrep_auto_'+n.replace('.','_').replace("'",'_prime').lower();rs.append(dict(source=n,id=pin,alias=alias,normalizedType=t if deps[n] else None,rawDeps=deps[n],theorem='theorem '+alias+' : '+t+' := by\n'+b))
ne='[h : @NeZero Nat ⟨0⟩ n]';hn='(@NeZero.ne Nat ⟨0⟩ n h)';me='[h : @NeZero Nat ⟨0⟩ m]';hm='(@NeZero.ne Nat ⟨0⟩ m h)'
row('ZMod.cast_id','∀ (n:Nat) (a:ZMod n), zcastZ n n a=a',f'  exact zcastIdCF {S}')
row('ZMod.cast_injective_of_le',f'∀ (m n:Nat) {me}, m≤n→∀ (a b:ZMod m), zcastZ m n a=zcastZ m n b→a=b',f'  intro m n h le\n  exact zcastInjectiveCF {S} m n {hm} le')
row('ZMod.cast_zmod_eq_zero_iff_of_le',f'∀ (m n:Nat) {me}, m≤n→∀ (a:ZMod m), zcastZ m n a=zzero n↔a=zzero m',f'  intro m n h le a\n  exact zcastEqZeroCF {S} m n {hm} le a')
row('ZMod.cast_cast_zmod_of_le',f'∀ (m n:Nat) {me}, m≤n→∀ (a:ZMod m), zcastZ n m (zcastZ m n a)=a',f'  intro m n h le a\n  exact zcastCastCF {S} m n {hm} le a')
row('ZMod.val_injective',f'∀ (n:Nat) {ne} (a b:ZMod n), a.val=b.val→a=b',f'  intro n h\n  exact zmodValInjCF {S} n {hn}')
row('ZMod.natCast_toNat','∀ (n:Nat) (a:Int), 0≤a→zcast n a.toNat=zint n a',f'  exact natCastToNatCF {S}')
row('ZMod.natCast_eq_iff',f'∀ (n a:Nat) (z:ZMod n) {ne}, zcast n a=z↔∃ k:Nat,a=z.val+n*k',f'  intro n a z h\n  exact zcastNatEqDecompCF {S} n a z {hn}')
row('ZMod.cast_add_eq_ite','∀ (n:Nat) (a b:ZMod n), zout n (zadd n a b)=if (n:Int)≤zout n a+zout n b then zout n a+zout n b-(n:Int) else zout n a+zout n b',f'  exact castAddIteCF {S}')
row('ZMod.natAbs_min_of_le_div_two','∀ (n:Nat) (x y:Int), zint n x=zint n y→x.natAbs≤n/2→x.natAbs≤y.natAbs',f'  exact zmodNatAbsMinCF {S} {H}',id)
row("ZMod.natCast_self'",'∀ (n:Nat), zadd n.succ (zcast n.succ n) (zone n.succ)=zzero n.succ',f'  exact zmodCastAddSelfSuccCF {S}')
row('ZMod.one_eq_zero_iff','∀ (n:Nat), zone n=zzero n↔n=1',f'  exact zmodOneZeroCF {S}')
row('ZMod.subsingleton_iff','∀ (n:Nat), Subsingleton (ZMod n)↔n=1',f'  exact zmodSubsingletonCF {S}')
row('ZMod.nontrivial_iff','∀ (n:Nat), Nontrivial (ZMod n)↔n≠1',f'  exact zmodNontrivialCF {S}')
row('ZMod.val_neg_one','∀ (n:Nat), (zneg n.succ (zone n.succ)).val=n',f'  exact zmodValNegOneCF {S}')
row('ZMod.neg_one_ne_one','∀ (n:Nat) [h:Fact (2<n)], zneg n (zone n)≠zone n',f'  intro n h\n  exact zmodNegOneNeOneCF {S} n h.out')
row('ZMod.neg_eq_self_iff','∀ (n:Nat) (a:ZMod n), zneg n a=a↔a=zzero n∨2*a.val=n',f'  exact znegSelfIffCF {S}')
row('ZMod.neg_eq_self_mod_two','∀ (a:ZMod 2), zneg 2 a=a',f'  exact zmodTwoNegCF {S}')
row('ZMod.natAbs_mod_two','∀ (a:Int), zcast 2 a.natAbs=zint 2 a',f'  exact zmodNatAbsTwoCF {S}')
row('ZMod.intCast_abs_mod_two','∀ (a:Int), zint 2 (iabsCF a)=zint 2 a',f'  exact zmodAbsTwoCF {S}')
row('ZMod.ne_neg_self','∀ (n:Nat), (∃ k:Nat,n=2*k+1)→∀ (a:ZMod n), a≠zzero n→a≠zneg n a',f'  exact zmodNeNegOddCF {S}')
row('ZMod.add_self_eq_zero_iff_eq_zero','∀ (n:Nat), (∃ k:Nat,n=2*k+1)→∀ (a:ZMod n), zadd n a a=zzero n↔a=zzero n',f'  exact zmodAddSelfOddCF {S}')
(w/'proposals.json').write_text(json.dumps(rs,indent=2)+'\n')
