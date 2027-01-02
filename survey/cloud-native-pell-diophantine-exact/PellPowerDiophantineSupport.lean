import PellPowerBoundSupport
namespace PellMatHost.CheckedPellPowerDiophantine
open PellMatHost.CheckedPellRecurrence PellMatHost.Compare PellMatHost.CheckedPellSolution PellMatHost.CheckedPellPowerDifference
abbrev nMod (m a b:Nat) := nEx fun u=>nEx fun v=>a+m*u=b+m*v
abbrev nSub (a b c:Nat) := nPair (nle b a→b+c=a) (nle a b→c=0)
structure DiophantineCert : Prop where
 total : ∀ a d n, nEx fun x=>nEx fun y=>nPell a d n x y
 powTotal : ∀ b n,nEx fun z=>nTrace b n z
 forward : ∀ b k w d a y p, nle 1 b→nle 1 k→nle b w→nle k w→(w+1)*(w+1)=d+1→nPell (w+1) d w a y→nTrace b k p→
   nPair (nle 2 a) (nPair (nle b a) (nPair (nDvd w y) (nPair (a*a=d*(y*y)+1) (nle (p+DNeg b).succ (DPos a b)))))
 congr : ∀ a d b k x y p t c, a*a=d+1→nPell a d k x y→nTrace b k p→a=b+c→DPos a b=t+DNeg b→nMod t x (y*c+p)
 backward : ∀ b k w d z a da t c x y m p,
   nle 1 b→nle 1 k→nle b w→nle k w→(w+1)*(w+1)=d+1→a*a=d*((w*z)*(w*z))+1→nle 2 a→a*a=da+1→nSub a b c→DPos a b=t+DNeg b→nle m.succ t→nPell a da k x y→nMod t x (y*c+m)→nTrace b k p→p=m
theorem actualTrace (C:DiophantineCert) (a:Nat) (a1:1<a) (n:Nat) : nPell a (a*a-1) n (xnClean a a1 n) (ynClean a a1 n) :=
  (pellIff C.total a (a*a-1) n _ _).mpr rfl
theorem cancelLe {a b c:Nat} (h:a+c≤b+c) : a≤b := by
 induction c with
 | zero => exact h
 | succ c ih => exact ih (Nat.le_of_succ_le_succ h)
theorem cancelLt {a b c:Nat} (h:a+c<b+c) : a<b := by
 have h' : a.succ+c≤b+c := by rw [Nat.succ_add]; exact h
 exact cancelLe h'
theorem subFromSq {a d y:Nat} (h:a*a=d*(y*y)+1) : a*a-d*y*y=1 := by
 have e : d*y*y+1=a*a := (congrArg (·+1) (PellMatHost.Compare.mulAssoc d y y)).trans h.symm
 exact (PellMatHost.Compare.readSub e).symm
abbrev FullRHS (m b k:Nat) : Prop :=
 k=0 ∧ m=1 ∨ 0<k ∧ (b=0 ∧ m=0 ∨
  0<b ∧ ∃ (w a t z:Nat) (a1:1<a), sameMod t (xnClean a a1 k) (ynClean a a1 k*(a-b)+m) ∧
  2*a*b=t+(b*b+1) ∧ m<t ∧ b≤w ∧ k≤w ∧ a*a-((w+1)*(w+1)-1)*(w*z)*(w*z)=1)
theorem fwdCF (C:DiophantineCert) (b k:Nat) : FullRHS (Nat.pow b k) b k := by
 cases k with
 | zero => exact Or.inl ⟨rfl,rfl⟩
 | succ k =>
   let kk:=k+1
   have hk:0<kk := Nat.succ_pos _
   apply Or.inr
   refine ⟨hk,?_⟩
   cases b with
   | zero => exact Or.inl ⟨rfl,rfl⟩
   | succ b =>
     let bb:=b+1
     have hb:0<bb := Nat.succ_pos _
     apply Or.inr
     refine ⟨hb,?_⟩
     obtain ⟨w,bw,kw⟩ : ∃ w,bb≤w ∧ kk≤w :=
       match Nat.le_total bb kk with
       | .inl h => ⟨kk,h,Nat.le_refl _⟩
       | .inr h => ⟨bb,Nat.le_refl _,h⟩
     have wp:0<w := Nat.lt_of_lt_of_le hb bw
     have w1:1<w+1 := Nat.succ_lt_succ wp
     let a:=xnClean (w+1) w1 w
     let y:=ynClean (w+1) w1 w
     let p:=Nat.pow bb kk
     let d:=(w+1)*(w+1)-1
     let t:=DPos a bb-DNeg bb
     let c:=a-bb
     have cf:=C.forward bb kk w d a y p ((nltIff _ _).mpr hb) ((nltIff _ _).mpr hk) ((nleIff _ _).mpr bw) ((nleIff _ _).mpr kw) (paramCF (w+1) w1) (actualTrace C (w+1) w1 w) (realizePow C.powTotal bb kk)
     have f:1<a ∧ bb≤a ∧ w∣y ∧ a*a=d*(y*y)+1 ∧ p+DNeg bb<DPos a bb :=
       (nAndIff (nltIff 1 a) (nAndIff (nleIff bb a) (nAndIff (nDvdIff w y) (nAndIff Iff.rfl (nltIff _ _))))).mp cf
     obtain ⟨z,ze⟩ := f.2.2.1
     have tLe:DNeg bb≤DPos a bb := Nat.le_trans (Nat.le_add_left (DNeg bb) p) (Nat.le_of_lt f.2.2.2.2)
     have teq:DPos a bb=t+DNeg bb := (PellMatHost.Compare.addSub tLe).symm.trans (Nat.add_comm _ _)
     have ceq:a=bb+c := (PellMatHost.Compare.addSub f.2.1).symm
     have mt:p<t := cancelLt (show p+DNeg bb<t+DNeg bb from teq ▸ f.2.2.2.2)
     have hmod : sameMod t (xnClean a f.1 kk) (ynClean a f.1 kk*c+p) :=
       (nModEqIff _ _ _).mp (C.congr a (a*a-1) bb kk _ _ p t c (paramCF a f.1) (actualTrace C a f.1 kk) (realizePow C.powTotal bb kk) ceq teq)
     have zp:a*a-d*(w*z)*(w*z)=1 := by
       have hp:=subFromSq f.2.2.2.1
       exact ze ▸ hp
     exact ⟨w,a,t,z,f.1,hmod,teq,mt,bw,kw,zp⟩
theorem bwdCF (C:DiophantineCert) {m b k:Nat} (rhs:FullRHS m b k) : Nat.pow b k=m := by
 cases rhs with
 | inl h =>
   obtain ⟨hk,hm⟩ := h
   rw [hk,hm]; rfl
 | inr h =>
   obtain ⟨hk,h⟩ := h
   cases h with
   | inl e =>
     obtain ⟨hb,hm⟩ := e
     rw [hb,hm]
     cases k with
     | zero => exact False.elim (Nat.not_lt_zero _ hk)
     | succ n => rfl
   | inr h =>
     obtain ⟨hb,w,a,t,z,a1,tm,ta,mt,bw,kw,zp⟩ := h
     let d:=(w+1)*(w+1)-1
     have w1:1<w+1 := Nat.succ_lt_succ (Nat.lt_of_lt_of_le hb bw)
     exact C.backward b k w d z a (a*a-1) t (a-b) _ _ m (Nat.pow b k)
       ((nltIff _ _).mpr hb) ((nltIff _ _).mpr hk) ((nleIff _ _).mpr bw) ((nleIff _ _).mpr kw)
       (paramCF (w+1) w1) (sqFromSub zp) ((nltIff _ _).mpr a1) (paramCF a a1) ((nsubIff _ _ _).mpr rfl) ta ((nltIff _ _).mpr mt)
       (actualTrace C a a1 k) ((nModEqIff _ _ _).mpr tm) (realizePow C.powTotal b k)
theorem fullCF (C:DiophantineCert) {m b k:Nat} : Nat.pow b k=m ↔ FullRHS m b k :=
 ⟨fun h=> h ▸ fwdCF C b k,bwdCF C⟩
end PellMatHost.CheckedPellPowerDiophantine
#print axioms PellMatHost.CheckedPellPowerDiophantine.fwdCF
#print axioms PellMatHost.CheckedPellPowerDiophantine.bwdCF
#print axioms PellMatHost.CheckedPellPowerDiophantine.fullCF
