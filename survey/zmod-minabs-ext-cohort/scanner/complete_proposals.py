import pathlib,json
w=pathlib.Path('zmod-minabs-ext-next/auto');id='zminbound_auto_f6039f2ff7e9e3b0';H='Replay_'+id+'.exportedNegative';sid='divext_auto_8023228f2c6e6f69';S='Replay_'+sid+'.exportedNegative'
deps={}
for line in pathlib.Path('zmod-minabs-ext-next/RawTypeAudit.txt').read_text().splitlines():
 if line.startswith('RAW_TYPE '):
  n,d=line[len('RAW_TYPE '):].rsplit(': ',1);deps[n]=[s.strip() for s in d[1:-1].split(',') if s.strip()]
rs=[]
def row(n,t,b,pin=id):
 alias='zminext_auto_'+n.replace('.','_').lower();rs.append(dict(source=n,id=pin,alias=alias,normalizedType=t if deps[n] else None,rawDeps=deps[n],theorem='theorem '+alias+' : '+t+' := by\n'+b))
ne='[h : @NeZero Nat ⟨0⟩ n]';hn='(@NeZero.ne Nat ⟨0⟩ n h)'
row('ZMod.valMinAbs_def_pos',f'∀ (n:Nat) {ne} (x:ZMod n), zmin n x=if x.val≤n/2 then Int.ofNat x.val else Int.ofNat x.val-(n:Int)',f'  intro n h x\n  exact zminPosAnyPACF {S} n {hn} x',sid)
row('ZMod.valMinAbs_mul_two_eq_iff','∀ (n:Nat) (a:ZMod n), zmin n a*2=(n:Int)↔2*a.val=n',f'  exact zminDoubleEqCF {H}')
row('ZMod.valMinAbs_spec',f'∀ (n:Nat) {ne} (x:ZMod n) (y:Int), zmin n x=y↔x=zint n y ∧ (-(n:Int)<y*2 ∧ y*2≤(n:Int))',f'  intro n h x y\n  exact zminSpecCF {S} {H} n {hn} x y')
row('ZMod.eq_neg_of_valMinAbs_eq_neg_valMinAbs','∀ (n:Nat) (a b:ZMod n), zmin n a= -zmin n b→a=zneg n b',f'  exact zminEqNegCF {S}',sid)
row('ZMod.val_eq_ite_valMinAbs',f'∀ (n:Nat) {ne} (a:ZMod n), Int.ofNat a.val=zmin n a+Int.ofNat (if a.val≤n/2 then 0 else n)',f'  intro n h a\n  exact valEqIteMinPACF {S} n {hn} a',sid)
row('ZMod.valMinAbs_neg_of_ne_half','∀ (n:Nat) (a:ZMod n), 2*a.val≠n→zmin n (zneg n a)= -zmin n a',f'  exact intNegNonHalfCF {S} {H}')
row('ZMod.natAbs_valMinAbs_neg','∀ (n:Nat) (a:ZMod n), (zmin n (zneg n a)).natAbs=(zmin n a).natAbs',f'  exact zminAbsNegCF {S} {H}')
row('ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs','∀ (n:Nat) (a b:ZMod n), (zmin n a).natAbs=(zmin n b).natAbs↔a=b∨a=zneg n b',f'  exact zminAbsEqSignCF {S} {H}')
row('ZMod.abs_valMinAbs_eq_abs_valMinAbs','∀ (n:Nat) (a b:ZMod n), iabsCF (zmin n a)=iabsCF (zmin n b)↔a=b∨a=zneg n b',f'  exact zminAbsEqCF {S} {H}')
row('ZMod.natAbs_valMinAbs_add_le','∀ (n:Nat) (a b:ZMod n), (zmin n (zadd n a b)).natAbs≤(zmin n a+zmin n b).natAbs',f'  exact zminSumBoundCF {S} {H}')
(w/'proposals.json').write_text(json.dumps(rs,indent=2)+'\n')
