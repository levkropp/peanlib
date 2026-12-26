import Replay
import Mathlib.NumberTheory.Divisors
import Lean.Elab.Command
import Lean.Util.CollectAxioms
namespace Peanlib.DivisorExtSemantic
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev P (a b:Prop) := (a→b→False)→False
abbrev L (a b:Nat) := (∀ k:Nat,a+k=b→False)→False
abbrev Dvd (d n:Nat) := (∀ k:Nat,d*k=n→False)→False
abbrev D (n d:Nat) := P (n≠0) (Dvd d n)
abbrev M (n d:Nat) := P (L 1 d) (P (L d n) (Dvd d n))
abbrev E (a b d:Nat) := P (M a d→M b d) (M b d→M a d)
abbrev EqM (a b:Nat) := ∀ d:Nat,E a b d
abbrev Bounds := ∀ n d:Nat,D n d→M n d
abbrev Active := ∀ n d:Nat,M n d→D n d
abbrev Injective := ∀ a b:Nat,EqM a b→a=b
abbrev Inj := ∀ a b:Nat,P (EqM a b→a=b) (a=b→EqM a b)
abbrev Filter := ∀ n m:Nat,n≠0→Dvd m n→∀ d:Nat,P (P (M n d) (Dvd d m)→M m d) (M m d→P (M n d) (Dvd d m))
abbrev Bundle := P Bounds (P Active (P Injective (P Inj Filter)))
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty := mkConst `Peanlib.DivisorExtSemantic.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "divisor extensional PA bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.DivisorExtSemantic.laws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})

theorem bounds : Bounds := fun n d h no=>laws (fun v _=>v n d h no)
theorem active : Active := fun n d h no=>laws (fun _ r=>r (fun v _=>v n d h no))
theorem codedInjective : Injective := fun a b h=>Nat.decEq a b |> fun dec=>@Decidable.byContradiction (a=b) dec (fun no=>laws (fun _ r=>r (fun _ s=>s (fun v _=>no (v a b h)))))
theorem codedInj : Inj := fun a b no=>laws (fun _ r=>r (fun _ s=>s (fun _ t=>t (fun v _=>v a b no))))
theorem codedFilter : Filter := fun n m hn hm d no=>laws (fun _ r=>r (fun _ s=>s (fun _ t=>t (fun _ v=>v n m hn hm d no))))

theorem pairIff {a b:Prop} : P a b↔a∧b := by
  constructor
  · intro h;exact ⟨Classical.byContradiction (fun no=>h (fun x _=>no x)),Classical.byContradiction (fun no=>h (fun _ x=>no x))⟩
  · intro h no;exact no h.1 h.2

theorem dvdIff {d n:Nat}:Dvd d n↔d∣n := by
  constructor
  · intro h;apply Classical.byContradiction;intro no;exact h (fun k e=>no ⟨k,e.symm⟩)
  · intro h no;obtain ⟨k,e⟩:=h;exact no k e.symm

theorem memToM {d n:Nat} (h:d∈n.divisors):M n d := by
  have hh:=Nat.mem_divisors.mp h
  exact bounds n d (fun no=>no hh.2 (dvdIff.mpr hh.1))
theorem mToMem {d n:Nat} (h:M n d):d∈n.divisors := by
  have hh:=pairIff.mp (active n d h)
  exact Nat.mem_divisors.mpr ⟨dvdIff.mp hh.2,hh.1⟩

theorem eqMOfEq {a b:Nat} (h:a.divisors=b.divisors):EqM a b := by
  intro d no
  exact no (fun p=>memToM (h ▸ mToMem p)) (fun p=>memToM (h.symm ▸ mToMem p))
theorem eqOfEqM {a b:Nat} (h:EqM a b):a.divisors=b.divisors := by
  apply Finset.ext;intro d
  have hh:=pairIff.mp (h d)
  exact ⟨fun e=>mToMem (hh.1 (memToM e)),fun e=>mToMem (hh.2 (memToM e))⟩

abbrev RawInjective := Function.Injective Nat.divisors
abbrev RawInj := ∀ {a b:Nat},a.divisors=b.divisors↔a=b
abbrev RawFilter := ∀ {n m:Nat},n≠0→m∣n→{d∈n.divisors | d∣m}=m.divisors

theorem rawInjectiveToCoded (h:RawInjective):Injective := fun _ _ e=>h (eqOfEqM e)
theorem codedInjectiveToRaw (h:Injective):RawInjective := by intro a b e;exact h a b (eqMOfEq e)
theorem semanticInjective : RawInjective↔Injective := ⟨rawInjectiveToCoded,codedInjectiveToRaw⟩

theorem rawInjToCoded (h:RawInj):Inj := fun a b no=>no (fun e=>(h (a:=a) (b:=b)).mp (eqOfEqM e)) (fun e=>eqMOfEq ((h (a:=a) (b:=b)).mpr e))
theorem codedInjToRaw (h:Inj):RawInj := by
  intro a b;have hh:=pairIff.mp (h a b)
  exact ⟨fun e=>hh.1 (eqMOfEq e),fun e=>eqOfEqM (hh.2 e)⟩
theorem semanticInj : RawInj↔Inj := ⟨rawInjToCoded,codedInjToRaw⟩

theorem rawFilterToCoded (h:RawFilter):Filter := by
  intro n m hn hm d no
  have he:=h hn (dvdIff.mp hm)
  apply no
  · intro e
    have he' := pairIff.mp e
    have mem:d∈{d∈n.divisors | d∣m}:=Finset.mem_filter.mpr ⟨mToMem he'.1,dvdIff.mp he'.2⟩
    exact memToM (he ▸ mem)
  · intro e q
    have mem:d∈{d∈n.divisors | d∣m}:=he.symm ▸ mToMem e
    have hh:=Finset.mem_filter.mp mem
    exact q (memToM hh.1) (dvdIff.mpr hh.2)
theorem codedFilterToRaw (h:Filter):RawFilter := by
  intro n m hn hm
  apply Finset.ext;intro d
  have hh:=pairIff.mp (h n m hn (dvdIff.mpr hm) d)
  constructor
  · intro e;have he:=Finset.mem_filter.mp e
    exact mToMem (hh.1 (fun no=>no (memToM he.1) (dvdIff.mpr he.2)))
  · intro e;have he:=pairIff.mp (hh.2 (memToM e))
    exact Finset.mem_filter.mpr ⟨mToMem he.1,dvdIff.mp he.2⟩
theorem semanticFilter : RawFilter↔Filter := ⟨rawFilterToCoded,codedFilterToRaw⟩
#print axioms codedInjective
#print axioms codedInj
#print axioms codedFilter
#print axioms semanticInjective
#print axioms semanticInj
#print axioms semanticFilter
end Peanlib.DivisorExtSemantic

