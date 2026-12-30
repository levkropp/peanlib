import PowOrderPort
import Mathlib.Dynamics.PeriodicPts.Lemmas
namespace Peanlib.CloudPeriodReach
open Peanlib.CloudNatCastMapPrime Function
universe u v
variable {A:Type u} {B:Type v} {f fa:A→A} {fb:B→B} {x y:A} {m n:Nat}
private theorem iterAdd (f:A→A) (a b:Nat) (x:A) : f^[a+b] x=f^[a] (f^[b] x) := by
  refine propagate (fun j=>∀ z:A,f^[a+j] z=f^[a] (f^[j] z)) ?_ ?_ b x
  · intro z;exact rfl
  · intro j h z;exact h (f z)
private theorem iterComm (f:A→A) (n:Nat) (x:A) : f (f^[n] x)=f^[n] (f x) := by
  refine propagate (fun k=>∀ z:A,f (f^[k] z)=f^[k] (f z)) ?_ ?_ n x
  · intro z; rfl
  · intro k h z;exact h (f z)
private theorem iterMul (f:A→A) (m n:Nat) (x:A) : (f^[m])^[n] x=f^[m*n] x := by
  refine propagate (fun k=>∀ z:A,(f^[m])^[k] z=f^[m*k] z) ?_ ?_ n x
  · intro z;rw [Nat.mul_zero];rfl
  · intro k h z
    change (f^[m])^[k] (f^[m] z)=f^[m*(k+1)] z
    rw [h,Nat.mul_succ,iterAdd]
private theorem iterSemi {g:A→B} (h:Semiconj g fa fb) (n:Nat) (x:A) : g (fa^[n] x)=fb^[n] (g x) := by
  refine propagate (fun k=>∀ z:A,g (fa^[k] z)=fb^[k] (g z)) ?_ ?_ n x
  · intro z;rfl
  · intro k ih z
    change g (fa^[k] (fa z))=fb^[k] (fb (g z))
    rw [ih,show g (fa z)=fb (g z) from h z]
private theorem subAdd : ∀ a b:Nat, a≤b→b-a+a=b
  | 0,b,_=>by rw [Nat.sub_zero,Nat.add_zero]
  | a+1,0,h=>False.elim (Nat.not_succ_le_zero _ h)
  | a+1,b+1,h=>by rw [Nat.succ_sub_succ_eq_sub,Nat.add_succ,subAdd a b (Nat.le_of_succ_le_succ h)]
private theorem subZero : ∀ a b:Nat,a≤b→a-b=0
  | 0,b,_=>Nat.zero_sub b
  | a+1,0,h=>False.elim (Nat.not_succ_le_zero _ h)
  | a+1,b+1,h=>by rw [Nat.succ_sub_succ_eq_sub,subZero a b (Nat.le_of_succ_le_succ h)]
theorem fixedIter (hf:IsFixedPt f x) (n:Nat) : IsFixedPt f^[n] x := by
  refine propagate (fun k=>f^[k] x=x) ?_ ?_ n
  · rfl
  · intro k h
    change f^[k] (f x)=x
    rw [show f x=x from hf,h]
theorem fixedPeriodic (hf:IsFixedPt f x) (n:Nat) : IsPeriodicPt f n x := fixedIter hf n
theorem idPeriodic (n:Nat) (x:A) : IsPeriodicPt id n x := fixedIter (show IsFixedPt (id:A→A) x from rfl) n
theorem periodMap (hx:IsPeriodicPt fa n x) {g:A→B} (h:Semiconj g fa fb) : IsPeriodicPt fb n (g x) := by
  change fb^[n] (g x)=g x
  rw [←iterSemi h n x,show fa^[n] x=x from hx]
theorem periodApplyIter (hx:IsPeriodicPt f n x) (m:Nat) : IsPeriodicPt f n (f^[m] x) := by
  change f^[n] (f^[m] x)=f^[m] x
  rw [←iterAdd,Nat.add_comm n m,iterAdd,show f^[n] x=x from hx]
theorem periodApply (hx:IsPeriodicPt f n x) : IsPeriodicPt f n (f x) := periodApplyIter hx 1
theorem periodAdd (hn:IsPeriodicPt f n x) (hm:IsPeriodicPt f m x) : IsPeriodicPt f (n+m) x := by
  change f^[n+m] x=x
  rw [iterAdd,show f^[m] x=x from hm];exact hn
theorem leftOfAdd (hn:IsPeriodicPt f (n+m) x) (hm:IsPeriodicPt f m x) : IsPeriodicPt f n x := by
  change f^[n+m] x=x at hn
  rw [iterAdd,show f^[m] x=x from hm] at hn;exact hn
theorem rightOfAdd (hn:IsPeriodicPt f (n+m) x) (hm:IsPeriodicPt f n x) : IsPeriodicPt f m x := by
  rw [Nat.add_comm] at hn;exact leftOfAdd hn hm
theorem periodSub (hm:IsPeriodicPt f m x) (hn:IsPeriodicPt f n x) : IsPeriodicPt f (m-n) x := by
  obtain h|h:=Nat.le_total n m
  · have he:IsPeriodicPt f ((m-n)+n) x := (subAdd n m h).symm ▸ hm
    exact leftOfAdd he hn
  · rw [subZero m n h];rfl
theorem periodMul (hm:IsPeriodicPt f m x) (n:Nat) : IsPeriodicPt f (m*n) x := by
  change f^[m*n] x=x
  rw [←iterMul]
  exact fixedIter hm n
theorem constMul (hm:IsPeriodicPt f m x) (n:Nat) : IsPeriodicPt f (n*m) x := by
  rw [Nat.mul_comm];exact periodMul hm n
theorem transDvd (hm:IsPeriodicPt f m x) {n:Nat} (hn:m∣n) : IsPeriodicPt f n x := by
  obtain ⟨k,e⟩:=hn;rw [e];exact periodMul hm k
theorem periodIter (hf:IsPeriodicPt f n x) (m:Nat) : IsPeriodicPt f^[m] n x := by
  change (f^[m])^[n] x=x
  rw [iterMul,Nat.mul_comm]
  exact periodMul hf m
private theorem iterComp {g:A→A} (hc:Function.Commute f g) (n:Nat) (x:A) : (f∘g)^[n] x=f^[n] (g^[n] x) := by
  refine propagate (fun k=>∀ z:A,(f∘g)^[k] z=f^[k] (g^[k] z)) ?_ ?_ n x
  · intro z;rfl
  · intro k ih z
    change (f∘g)^[k] (f (g z))=f^[k] (f (g^[k] (g z)))
    rw [ih]
    have hs:Semiconj f g g:=hc
    rw [←iterSemi hs k (g z)]
theorem periodComp {g:A→A} (hc:Function.Commute f g) (hf:IsPeriodicPt f n x) (hg:IsPeriodicPt g n x) : IsPeriodicPt (f∘g) n x := by
  change (f∘g)^[n] x=x;rw [iterComp hc,show g^[n] x=x from hg];exact hf
theorem leftOfComp {g:A→A} (hc:Function.Commute f g) (hfg:IsPeriodicPt (f∘g) n x) (hg:IsPeriodicPt g n x) : IsPeriodicPt f n x := by
  change (f∘g)^[n] x=x at hfg
  rw [iterComp hc,show g^[n] x=x from hg] at hfg;exact hfg
theorem eqSame (hx:IsPeriodicPt f n x) (hy:IsPeriodicPt f n y) (hn:0<n) (h:f x=f y) : x=y := by
  cases n with
  | zero=>exact False.elim (Nat.not_lt_zero _ hn)
  | succ k=>
    have hx' : f^[k] (f x)=x := (iterAdd f k 1 x).symm.trans hx
    have hy' : f^[k] (f y)=y := (iterAdd f k 1 y).symm.trans hy
    exact hx'.symm.trans ((congrArg (fun z:A=>f^[k] z) h).trans hy')
theorem eqPeriodic (hx:IsPeriodicPt f m x) (hy:IsPeriodicPt f n y) (hm:0<m) (hn:0<n) (h:f x=f y) : x=y :=
  eqSame (periodMul hx n) (constMul hy m) (Nat.mul_pos hm hn) h
theorem mapsPeriod {g:A→B} (h:Semiconj g fa fb) (n:Nat) : Set.MapsTo g (ptsOfPeriod fa n) (ptsOfPeriod fb n) :=
  fun _ hx=>periodMap hx h
theorem bijPeriod (f:A→A) {n:Nat} (hn:0<n) : Set.BijOn f (ptsOfPeriod f n) (ptsOfPeriod f n) := by
  refine ⟨fun _ hx=>periodApply hx,fun _ hx _ hy h=>eqSame hx hy hn h,?_⟩
  intro x hx
  cases n with
  | zero=>exact False.elim (Nat.not_lt_zero _ hn)
  | succ k=>
    refine ⟨f^[k] x,periodApplyIter hx k,?_⟩
    change f (f^[k] x)=x
    rw [iterComm f k x];exact hx
theorem rangePeriodic : periodicPts f⊆Set.range f := by
  intro x hx
  obtain ⟨n,hn,h⟩:=hx
  cases n with
  | zero=>exact False.elim (Nat.not_lt_zero _ hn)
  | succ k=>
    refine ⟨f^[k] x,?_⟩
    rw [iterComm f k x];exact h
private theorem eqIterPeriod (f:A→A) {r:Nat} (hr:0<r) (k:Nat) (p q:A)
    (hp:IsPeriodicPt f r p) (hq:IsPeriodicPt f r q) (h:f^[k] p=f^[k] q) : p=q := by
  refine propagate (fun j=>∀ p q:A,IsPeriodicPt f r p→IsPeriodicPt f r q→f^[j] p=f^[j] q→p=q) ?_ ?_ k p q hp hq h
  · intro p q hp hq e;exact e
  · intro j ih p q hp hq e
    have he:f^[j] (f p)=f^[j] (f q):=e
    exact eqSame hp hq hr (ih (f p) (f q) (periodApply hp) (periodApply hq) he)
theorem periodFromShift (hx:x∈periodicPts f) (hm:IsPeriodicPt f m (f^[n] x)) : IsPeriodicPt f m x := by
  obtain ⟨r,hr,hx⟩:=hx
  change f^[m] x=x
  have h : f^[n] (f^[m] x)=f^[n] x := by
    rw [←iterAdd,Nat.add_comm n m,iterAdd];exact hm
  exact eqIterPeriod f hr n (f^[m] x) x (periodApplyIter hx m) hx h
theorem mapsAnyPeriodic {g:A→B} (h:Semiconj g fa fb) : Set.MapsTo g (periodicPts fa) (periodicPts fb) := by
  intro x hx
  obtain ⟨n,hn,hx⟩:=hx
  exact ⟨n,hn,periodMap hx h⟩
private theorem fmSplitFuel (m:Nat) (hm:0<m) (fuel n:Nat) (hn:n<fuel) : m*Nat.div.go m hm fuel n hn+Nat.modCore.go m hm fuel n hn=n := by
  induction fuel generalizing n with
  | zero=>exact False.elim (Nat.not_lt_zero _ hn)
  | succ k ih=>
    rw [Nat.div.go,Nat.modCore.go]
    by_cases h:m≤n
    · rw [dif_pos h,dif_pos h,Nat.mul_succ,Nat.add_comm (_*_),Nat.add_assoc]
      exact (congrArg (Nat.add m) (ih _ (Nat.div_rec_fuel_lemma hm h hn))).trans ((Nat.add_comm _ _).trans (subAdd _ _ h))
    · rw [dif_neg h,dif_neg h];exact Nat.zero_add _
private theorem fmSplitCore {m:Nat} (hm:0<m) (n:Nat) : m*(n/m)+Nat.modCore n m=n := by
  change m*Nat.div n m+Nat.modCore n m=n
  unfold Nat.div Nat.modCore
  rw [dif_pos hm,dif_pos hm]
  exact fmSplitFuel m hm _ n _
private theorem fmRemSmallCF {m n:Nat} (h:n<m) : Nat.modCore n m=n := by
  have hm:0<m:=Nat.lt_of_le_of_lt (Nat.zero_le n) h
  unfold Nat.modCore
  rw [dif_pos hm,Nat.modCore.go,dif_neg (Nat.not_le_of_lt h)]
private theorem fmSplitNat {m:Nat} (hm:0<m) (n:Nat) : m*(n/m)+n%m=n := by
  have e:n%m=Nat.modCore n m:=by
    cases n with
    | zero=>exact (fmRemSmallCF hm).symm
    | succ n=>
      change (if m≤n.succ then Nat.modCore n.succ m else n.succ)=_
      by_cases h:m≤n.succ
      · exact if_pos h
      · exact (if_neg h).trans (fmRemSmallCF (Nat.lt_of_not_ge h)).symm
  exact (congrArg (Nat.add (m*(n/m))) e).trans (fmSplitCore hm n)
private theorem fmModZeroCF (n:Nat) : n%0=n := by
  cases n with
  | zero=>rfl
  | succ n=>
    change (if 0≤n.succ then Nat.modCore n.succ 0 else n.succ)=n.succ
    unfold Nat.modCore
    rw [if_pos (Nat.zero_le _),dif_neg (Nat.not_lt_zero _)]
theorem modIter (h:IsPeriodicPt f n x) (m:Nat) : f^[m%n] x=f^[m] x := by
  cases n with
  | zero=>rw [fmModZeroCF]
  | succ n=>
    have split:=fmSplitNat (Nat.zero_lt_succ n) m
    have e : IsPeriodicPt f (n.succ*(m/n.succ)) x := periodMul h (m/n.succ)
    calc
      f^[m%n.succ] x=f^[m%n.succ] (f^[n.succ*(m/n.succ)] x) := congrArg (fun z:A=>f^[m%n.succ] z) e.symm
      _=f^[m%n.succ+n.succ*(m/n.succ)] x := (iterAdd f _ _ _).symm
      _=f^[m] x := congrArg (fun j:Nat=>f^[j] x) ((Nat.add_comm _ _).trans split)
theorem periodMod (hm:IsPeriodicPt f m x) (hn:IsPeriodicPt f n x) : IsPeriodicPt f (m%n) x := (modIter hn m).trans hm
theorem directedPeriod (f:A→A) : Directed (· ⊆ ·) (fun n:ℕ+=>ptsOfPeriod f n) := by
  intro m n
  refine ⟨⟨m.val*n.val,Nat.mul_pos m.pos n.pos⟩,?_ ,?_⟩
  · intro x hx;exact periodMul hx n.val
  · intro x hx;exact constMul hx m.val
theorem bijAnyPeriodic (f:A→A) : Set.BijOn f (periodicPts f) (periodicPts f) := by
  refine ⟨fun _ hx=>mapsAnyPeriodic (g:=f) (fun _=>rfl) hx,?_,?_⟩
  · intro x hx y hy h
    obtain ⟨m,hm,hx⟩:=hx
    obtain ⟨n,hn,hy⟩:=hy
    exact eqPeriodic hx hy hm hn h
  · intro x hx
    obtain ⟨n,hn,h⟩:=hx
    cases n with
    | zero=>exact False.elim (Nat.not_lt_zero _ hn)
    | succ k=>
      refine ⟨f^[k] x,⟨k+1,hn,periodApplyIter h k⟩,?_⟩
      rw [iterComm f k x];exact h
end Peanlib.CloudPeriodReach
