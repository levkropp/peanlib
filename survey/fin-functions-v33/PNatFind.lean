import NatFindPA
import Mathlib.Data.PNat.Find
namespace Peanlib.PNatFind
open Peanlib.FinTableBase
def pred (p:PNat→Prop) (n:Nat) : Prop := ∃ (m:PNat) (_:n=m.val),p m
theorem predIff (p:PNat→Prop) (n:Nat) : (∃ h:0<n,p ⟨n,h⟩) ↔ pred p n := by
  constructor
  · intro h; obtain ⟨pos,hp⟩:=h; exact ⟨⟨n,pos⟩,rfl,hp⟩
  · intro h; obtain ⟨m,e,hp⟩:=h; cases e; exact ⟨m.prop,hp⟩
instance dec {p:PNat→Prop} [D:DecidablePred p] : DecidablePred (pred p) := fun n=> @decidable_of_iff' (pred p n) (∃ h:0<n,p ⟨n,h⟩) (predIff p n).symm (@exists_prop_decidable (0<n) (fun h=>p ⟨n,h⟩) (Nat.decLt 0 n) (fun h=>D ⟨n,h⟩))
theorem witness (p:PNat→Prop) (h:∃ n,p n) : ∃ n,pred p n := by
  obtain ⟨m,hm⟩:=h; exact ⟨m.val,m,rfl,hm⟩
noncomputable def findX (p:PNat→Prop) [DecidablePred p] (h:∃ n,p n) :
    { n // p n ∧ ∀ m:PNat,m.val<n.val→¬p m } := by
  let k := Peanlib.NatFindClean.findX (pred p) (witness p h)
  have hp : 0<k.val := by obtain ⟨m,e,_⟩:=k.prop.1; exact e.symm ▸ m.prop
  refine ⟨⟨k.val,hp⟩,?_,?_⟩
  · obtain ⟨m,e,hm⟩:=k.prop.1
    have eq : (⟨k.val,hp⟩:PNat)=m := Subtype.ext e
    exact eq.symm ▸ hm
  · intro m hm pm; exact k.prop.2 m.val hm ⟨m,rfl,pm⟩
noncomputable def find (p:PNat→Prop) [DecidablePred p] (h:∃ n,p n) : PNat := (findX p h).val
end Peanlib.PNatFind
#print axioms Peanlib.PNatFind.predIff
#print axioms Peanlib.PNatFind.dec
#print axioms Peanlib.PNatFind.findX
#print axioms Peanlib.PNatFind.find
namespace Peanlib.PNatFind
abbrev Cert := Peanlib.FinPredicate.Cert
theorem spec (c:Cert) (p:PNat→Prop) [DecidablePred p] (h:∃ n,p n) : p (find p h) := by
  have k := Peanlib.NatFindPA.spec c (pred p) (witness p h)
  obtain ⟨m,e,hm⟩:=k
  exact (Subtype.ext (show (find p h).val=m.val from e)).symm ▸ hm
theorem minLe (c:Cert) (p:PNat→Prop) [DecidablePred p] (h:∃ n,p n) (m:PNat) (hm:p m) : (find p h).val≤m.val :=
  Peanlib.NatFindPA.leOfPos c (pred p) (witness p h) m.val ⟨m,rfl,hm⟩
theorem min (c:Cert) (p:PNat→Prop) [DecidablePred p] (h:∃ n,p n) (m:PNat) (hm:m.val<(find p h).val) : ¬p m :=
  fun hp=>Nat.not_lt_of_ge (minLe c p h m hp) hm
theorem eqIff (c:Cert) (p:PNat→Prop) [DecidablePred p] (h:∃ n,p n) (m:PNat) :
    find p h=m ↔ p m ∧ ∀ n:PNat,n.val<m.val→¬p n := by
  constructor
  · intro e; subst m; exact ⟨spec c p h,min c p h⟩
  · intro hm
    exact Subtype.ext (Nat.le_antisymm (minLe c p h m hm.1) (Nat.le_of_not_gt (fun hl=>hm.2 _ hl (spec c p h))))
theorem ltIff (c:Cert) (p:PNat→Prop) [DecidablePred p] (h:∃ n,p n) (n:PNat) :
    (find p h).val<n.val ↔ ∃ m:PNat,m.val<n.val ∧ p m :=
  ⟨fun hh=>⟨_,hh,spec c p h⟩,fun ⟨m,hm,hp⟩=>Nat.lt_of_le_of_lt (minLe c p h m hp) hm⟩
theorem leIff (c:Cert) (p:PNat→Prop) [DecidablePred p] (h:∃ n,p n) (n:PNat) :
    (find p h).val≤n.val ↔ ∃ m:PNat,m.val≤n.val ∧ p m :=
  ⟨fun hh=>⟨_,hh,spec c p h⟩,fun ⟨m,hm,hp⟩=>Nat.le_trans (minLe c p h m hp) hm⟩
theorem leFind (c:Cert) (p:PNat→Prop) [DecidablePred p] (h:∃ n,p n) (n:PNat) :
    n.val≤(find p h).val ↔ ∀ m:PNat,m.val<n.val→¬p m :=
  ⟨fun hn m hm=>min c p h m (Nat.lt_of_lt_of_le hm hn),fun hh=>Nat.le_of_not_gt (fun hn=>hh _ hn (spec c p h))⟩
theorem ltFind (c:Cert) (p:PNat→Prop) [DecidablePred p] (h:∃ n,p n) (n:PNat) :
    n.val<(find p h).val ↔ ∀ m:PNat,m.val≤n.val→¬p m :=
  ⟨fun hn m hm=>min c p h m (Nat.lt_of_le_of_lt hm hn),fun hh=>Nat.lt_of_not_ge (fun hn=>hh _ hn (spec c p h))⟩
def oneCF : PNat := ⟨1,Nat.succ_pos _⟩
theorem eqOne (c:Cert) (p:PNat→Prop) [DecidablePred p] (h:∃ n,p n) : find p h=oneCF ↔ p oneCF :=
  ⟨fun e=>e ▸ spec c p h,fun hp=>Subtype.ext (Nat.le_antisymm (minLe c p h oneCF hp) (find p h).prop)⟩
theorem oneLt (c:Cert) (p:PNat→Prop) [DecidablePred p] (h:∃ n,p n) : 1<(find p h).val ↔ ¬p oneCF :=
  ⟨fun hl=>min c p h oneCF hl,fun hp=>Nat.lt_of_not_ge (fun hl=>hp ((eqOne c p h).mp (Subtype.ext (Nat.le_antisymm hl (find p h).prop))))⟩
theorem mono (c:Cert) (p q:PNat→Prop) [DecidablePred p] [DecidablePred q] (h:∀ n,q n→p n) (hp:∃ n,p n) (hq:∃ n,q n) :
    (find p hp).val≤(find q hq).val := minLe c p hp _ (h _ (spec c q hq))
def succCF (n:PNat) : PNat := ⟨n.val+1,Nat.succ_pos _⟩
theorem compSucc (c:Cert) (p:PNat→Prop) [DecidablePred p] (h:∃ n,p n) (h2:∃ n,p (succCF n)) (h1:¬p oneCF) :
    find p h=succCF (find (fun n=>p (succCF n)) h2) := by
  apply (eqIff c p h _).mpr
  constructor
  · exact spec c (fun n=>p (succCF n)) h2
  · intro n hn hp
    cases e:n.val with
    | zero => exact Nat.not_lt_zero _ (Eq.mp (congrArg (fun z:Nat=>0<z) e) n.prop)
    | succ k =>
      cases k with
      | zero => exact h1 ((Subtype.ext e : n=oneCF) ▸ hp)
      | succ j =>
        let m:PNat:=⟨j+1,Nat.succ_pos _⟩
        have he : n=succCF m := Subtype.ext e
        have hl : m.val<(find (fun n=>p (succCF n)) h2).val := Nat.lt_of_succ_lt_succ (Eq.mp (congrArg (fun z:Nat=>z<(succCF (find (fun n=>p (succCF n)) h2)).val) e) hn)
        exact min c (fun n=>p (succCF n)) h2 m hl (he ▸ hp)
end Peanlib.PNatFind
#print axioms Peanlib.PNatFind.pred
#print axioms Peanlib.PNatFind.witness
#print axioms Peanlib.PNatFind.spec
#print axioms Peanlib.PNatFind.minLe
#print axioms Peanlib.PNatFind.min
#print axioms Peanlib.PNatFind.eqIff
#print axioms Peanlib.PNatFind.ltIff
#print axioms Peanlib.PNatFind.leIff
#print axioms Peanlib.PNatFind.leFind
#print axioms Peanlib.PNatFind.ltFind
#print axioms Peanlib.PNatFind.oneCF
#print axioms Peanlib.PNatFind.eqOne
#print axioms Peanlib.PNatFind.oneLt
#print axioms Peanlib.PNatFind.mono
#print axioms Peanlib.PNatFind.succCF
#print axioms Peanlib.PNatFind.compSucc

open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let .ok true := Kernel.isDefEq env {} (mkConst `PNat.decidablePredExistsNat) (mkConst `Peanlib.PNatFind.dec) | throwError "kernel rejected decision"
  let .ok true := Kernel.isDefEq env {} (mkConst `PNat.find) (mkConst `Peanlib.PNatFind.find) | throwError "kernel rejected PNat.find"
  IO.println "kernel PNat.find definitional identity"

