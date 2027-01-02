import PellPowerDiophantineSupport
namespace PellMatHost.CheckedPellMatiyasevic
open PellMatHost.CheckedPellRecurrence PellMatHost.Compare PellMatHost.CheckedPellSolution PellMatHost.CheckedPellPowerDiophantine
abbrev nMod (m a b:Nat) := nEx fun u=>nEx fun v=>a+m*u=b+m*v
abbrev nCop (a b:Nat) := ∀ d,nDvd d a→nDvd d b→d=1
abbrev norm (d x y:Nat) := x*x=d*(y*y)+1
abbrev crtLimit (u y:Nat) := 2*(u*(4*y))
abbrev innerIndex (k y:Nat) := k*y
abbrev outerIndex (k y:Nat) := 2*(k*y)
structure MatCert : Prop where
 total : ∀ a d n,nEx fun x=>nEx fun y=>nPell a d n x y
 zero : ∀ a d x y,nPell a d 0 x y→nPair (x=1) (y=0)
 ybound : ∀ a d,nle 2 a→∀ n x y,nPell a d n x y→nle n y
 crt : ∀ u y a,nle 1 u→nle 1 y→nCop u (4*y)→nEx fun b=>
   nPair (nle 2 b) (nPair (nle b.succ (crtLimit u y)) (nPair (nMod u b a) (nMod (4*y) b 1)))
 forward : ∀ a d k x y hx hy u v,nle 2 a→a*a=d+1→nle 1 k→nPell a d k x y→
   nPell a d (innerIndex k y) hx hy→nPell a d (outerIndex k y) u v→
   nPair (nle k y) (nPair (nle 1 y) (nPair (nle 1 u) (nPair (nle 1 v) (nPair (nDvd (y*y) v) (nPair (nCop u (4*y)) (nPair (norm d x y) (norm d u v)))))))
 cross : ∀ a d k x y u b e s t,nle 2 b→a*a=d+1→b*b=e+1→nPell a d k x y→nPell b e k s t→nMod (4*y) b 1→nMod u b a→
   nPair (norm e s t) (nPair (nMod u s x) (nMod (4*y) t k))
 backward : ∀ a d k x y u v b e s t,nle 2 a→a*a=d+1→nle k y→norm d x y→norm d u v→norm e s t→nle 2 b→b*b=e+1→nMod (4*y) b 1→nMod u b a→nle 1 v→nDvd (y*y) v→nMod u s x→nMod (4*y) t k→nPell a d k x y
theorem actualTrace (C:MatCert) (a:Nat) (a1:1<a) (n:Nat) : nPell a (a*a-1) n (xnClean a a1 n) (ynClean a a1 n) :=
 (pellIff C.total a (a*a-1) n _ _).mpr rfl
theorem crtCF (C:MatCert) (u y a:Nat) (hu:0<u) (hy:0<y) (hc:Nat.Coprime u (4*y)) :
    ∃ b, 1<b ∧ sameMod u b a ∧ sameMod (4*y) b 1 := by
 let p:Nat→Prop := fun b=>1<b ∧ sameMod u b a ∧ sameMod (4*y) b 1
 have dec:∀ b, Decidable (p b) := fun b=>inferInstanceAs (Decidable (1<b ∧ b%u=a%u ∧ b%(4*y)=1%(4*y)))
 cases boundedDec p dec (crtLimit u y) with
 | inl q =>
   obtain ⟨b,_,hb⟩ := q
   exact ⟨b,hb⟩
 | inr no =>
   exact False.elim (C.crt u y a ((nltIff _ _).mpr hu) ((nltIff _ _).mpr hy) ((nCoprimeIff _ _).mpr hc) (fun b q =>
     have r : 1<b ∧ b<crtLimit u y ∧ sameMod u b a ∧ sameMod (4*y) b 1 :=
       (nAndIff (nltIff _ _) (nAndIff (nltIff _ _) (nAndIff (nModEqIff _ _ _) (nModEqIff _ _ _)))).mp q
     no b (Nat.le_of_lt r.2.1) ⟨r.1,r.2.2.1,r.2.2.2⟩))
abbrev MatLHS (a k x y:Nat) : Prop := ∃ a1:1<a,xnClean a a1 k=x ∧ ynClean a a1 k=y
abbrev MatRHS (a k x y:Nat) : Prop :=
 1<a ∧ k≤y ∧ (x=1 ∧ y=0 ∨
 ∃ u v s t b:Nat,
 x*x-(a*a-1)*y*y=1 ∧ u*u-(a*a-1)*v*v=1 ∧
 s*s-(b*b-1)*t*t=1 ∧ 1<b ∧ sameMod (4*y) b 1 ∧
 sameMod u b a ∧ 0<v ∧ y*y∣v ∧ sameMod u s x ∧ sameMod (4*y) t k)
theorem forwardCF (C:MatCert) {a k x y:Nat} (h:MatLHS a k x y) : MatRHS a k x y := by
 obtain ⟨a1,hx,hy⟩ := h
 rw [← hx,← hy]
 let x:=xnClean a a1 k
 let y:=ynClean a a1 k
 let d:=a*a-1
 have hg:=actualTrace C a a1 k
 have ky:k≤y := (nleIff _ _).mp (C.ybound a d ((nltIff _ _).mpr a1) k x y hg)
 refine ⟨a1,ky,?_⟩
 cases Nat.decEq k 0 with
 | isTrue e =>
   apply Or.inl
   subst k
   exact ⟨rfl,rfl⟩
 | isFalse e =>
   have kp:0<k := by
     cases k with
     | zero => exact False.elim (e rfl)
     | succ n => exact Nat.succ_pos _
   apply Or.inr
   let hX:=xnClean a a1 (innerIndex k y)
   let hY:=ynClean a a1 (innerIndex k y)
   let u:=xnClean a a1 (outerIndex k y)
   let v:=ynClean a a1 (outerIndex k y)
   have f:=C.forward a d k x y hX hY u v ((nltIff _ _).mpr a1) (paramCF a a1) ((nltIff _ _).mpr kp) hg (actualTrace C a a1 (innerIndex k y)) (actualTrace C a a1 (outerIndex k y))
   have q : k≤y ∧ 0<y ∧ 0<u ∧ 0<v ∧ y*y∣v ∧ Nat.Coprime u (4*y) ∧ norm d x y ∧ norm d u v :=
     (nAndIff (nleIff _ _) (nAndIff (nltIff _ _) (nAndIff (nltIff _ _) (nAndIff (nltIff _ _) (nAndIff (nDvdIff _ _) (nAndIff (nCoprimeIff _ _) (nAndIff Iff.rfl Iff.rfl))))))).mp f
   obtain ⟨_,yp,up,vp,yv,cop,hxy,huv⟩ := q
   obtain ⟨b,b1,ba,bm⟩ := crtCF C u y a up yp cop
   let s:=xnClean b b1 k
   let t:=ynClean b b1 k
   let e:=b*b-1
   have r:=C.cross a d k x y u b e s t ((nltIff _ _).mpr b1) (paramCF a a1) (paramCF b b1) hg (actualTrace C b b1 k) ((nModEqIff _ _ _).mpr bm) ((nModEqIff _ _ _).mpr ba)
   have r' : norm e s t ∧ sameMod u s x ∧ sameMod (4*y) t k :=
     (nAndIff Iff.rfl (nAndIff (nModEqIff _ _ _) (nModEqIff _ _ _))).mp r
   exact ⟨u,v,s,t,b,subFromSq hxy,subFromSq huv,subFromSq r'.1,b1,bm,ba,vp,yv,r'.2.1,r'.2.2⟩
theorem backwardCF (C:MatCert) {a k x y:Nat} (h:MatRHS a k x y) : MatLHS a k x y := by
 obtain ⟨a1,ky,or⟩ := h
 refine ⟨a1,?_⟩
 cases or with
 | inl p =>
   obtain ⟨hx,hy⟩ := p
   have kz:k=0 := Nat.eq_zero_of_le_zero (hy ▸ ky)
   rw [kz,hx,hy]
   exact ⟨rfl,rfl⟩
 | inr p =>
   obtain ⟨u,v,s,t,b,hxy,huv,hst,b1,bm,ba,vp,yv,sx,tk⟩ := p
   have tr:=C.backward a (a*a-1) k x y u v b (b*b-1) s t
     ((nltIff _ _).mpr a1) (paramCF a a1) ((nleIff _ _).mpr ky) (sqFromSub hxy) (sqFromSub huv) (sqFromSub hst)
     ((nltIff _ _).mpr b1) (paramCF b b1) ((nModEqIff _ _ _).mpr bm) ((nModEqIff _ _ _).mpr ba)
     ((nltIff _ _).mpr vp) ((nDvdIff _ _).mpr yv) ((nModEqIff _ _ _).mpr sx) ((nModEqIff _ _ _).mpr tk)
   have r:=readPell tr
   exact ⟨(congrArg Prod.fst r).symm,(congrArg Prod.snd r).symm⟩
theorem fullCF (C:MatCert) {a k x y:Nat} : MatLHS a k x y ↔ MatRHS a k x y :=
 ⟨forwardCF C,backwardCF C⟩
end PellMatHost.CheckedPellMatiyasevic
#print axioms PellMatHost.CheckedPellMatiyasevic.crtCF
#print axioms PellMatHost.CheckedPellMatiyasevic.forwardCF
#print axioms PellMatHost.CheckedPellMatiyasevic.backwardCF
#print axioms PellMatHost.CheckedPellMatiyasevic.fullCF
