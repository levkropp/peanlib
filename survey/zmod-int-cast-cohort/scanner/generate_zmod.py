import pathlib,json
p=pathlib.Path('zmod-int-next/auto/proposals.json');rs=[];S='divext_auto_8023228f2c6e6f69';P='modeq_auto_0c884883ada34103';H='Replay_'+S+'.exportedNegative';D='Replay_'+P+'.exportedNegative'
def row(n,t,b,id=S):
 alias='zmodint_auto_'+n.replace('.','_').replace("'","_prime").lower()
 rs.append(dict(source=n,id=id,alias=alias,normalizedType=t,rawDeps=['propext','Quot.sound'],theorem='theorem '+alias+' : '+t+' := by\n'+b))
row('ZMod.intCast_eq_intCast_iff','∀ (a b:Int) (c:Nat), zint c a=zint c b ↔ Int.ModEq (c:Int) a b',f'  intro a b c\n  exact signedCastEqCF {H} c a b')
row("ZMod.intCast_eq_intCast_iff'","∀ (a b:Int) (c:Nat), zint c a=zint c b ↔ a%(c:Int)=b%(c:Int)",f'  intro a b c\n  exact signedCastEqCF {H} c a b')
row('ZMod.val_intCast','∀ (n:Nat) (a:Int) [NeZero n], Int.ofNat (zint n a).val=a%(n:Int)',f'  intro n a h\n  exact signedCastValCF {H} n (NeZero.ne n) a')
row('ZMod.intCast_zmod_eq_zero_iff_dvd','∀ (a:Int) (b:Nat), zint b a=zzero b ↔ (b:Int)∣a',f'  intro a b\n  exact signedCastDvdCF {H} b a')
# exact signed congruence/divisibility proof from prior verified Modeq arithmetic export
proof=pathlib.Path('peanlib-public/survey/int-modeq-auto-cohort/host/ModeqPort_0c884883ada34103.lean').read_text().split('\n  exact ',1)[1].split('\nend Peanlib',1)[0]
row('ZMod.intCast_eq_intCast_iff_dvd_sub','∀ (a b:Int) (c:Nat), zint c a=zint c b ↔ (c:Int)∣b-a',f'''  intro a b c
  let F : ∀ x0 x1 x2:Int, Int.ModEq x0 x1 x2 ↔ x0∣x2-x1 := fun x0 x1 x2 => {proof}
  exact (signedCastEqCF {H} c a b).trans (F c a b)''',P)
row('ZMod.coe_intCast','∀ (n:Nat) (a:Int), zout n (zint n a)=a%(n:Int)',f'  exact signedCastOutCF {H}')
row('ZMod.intCast_zmod_cast','∀ (n:Nat) (a:ZMod n), zint n (zout n a)=a',f'  exact castRightInverseCF {H}')
row('ZMod.intCast_rightInverse','∀ (n:Nat), Function.RightInverse (zout n) (zint n)',f'  exact castRightInverseCF {H}')
row('ZMod.intCast_surjective','∀ (n:Nat), Function.Surjective (zint n)',f'  intro n a\n  exact ⟨zout n a,castRightInverseCF {H} n a⟩')
row('ZMod.intCast_eq_iff','∀ (p:Nat) (n:Int) (z:ZMod p) [NeZero p], zint p n=z ↔ ∃ k:Int,n=Int.ofNat z.val+(p:Int)*k',f'  intro p n z h\n  exact signedCastEqDecompCF {H} p (NeZero.ne p) n z')
row('ZMod.intCast_mod','∀ (a:Int) (b:Nat), zint b (a%(b:Int))=zint b a',f'  intro a b\n  exact signedCastModCF {H} b a')
row('ZMod.natCast_eq_natCast_iff','∀ (a b c:Nat), zcast c a=zcast c b ↔ Nat.ModEq c a b',f'  intro a b c\n  exact natCastEqCF {H} c a b')
row("ZMod.natCast_eq_natCast_iff'","∀ (a b c:Nat), zcast c a=zcast c b ↔ a%c=b%c",f'  intro a b c\n  exact natCastEqCF {H} c a b')
p.write_text(json.dumps(rs,indent=2)+'\n')
