import Replay
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.PrimeFin
import Lean.Elab.Command
import Lean.Util.CollectAxioms
namespace Peanlib.DivisorPrimeSemantic
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev P (a b:Prop):=(a→b→False)→False
abbrev O (a b:Prop):=(a→False)→b
abbrev Ex (f:Nat→Prop):=(∀ k:Nat,f k→False)→False
abbrev L (a b:Nat):=Ex fun k=>a+k=b
abbrev Dvd (d n:Nat):=Ex fun k=>d*k=n
abbrev D (n d:Nat):=P (n≠0) (Dvd d n)
abbrev M (n d:Nat):=P (L 1 d) (P (L d n) (Dvd d n))
abbrev Pr (n:Nat):=P (L 2 n) (∀ d:Nat,Dvd d n→O (d=1) (d=n))
abbrev R (n d:Nat):=P (M n d) (L d.succ n)
abbrev PF (n d:Nat):=P (Pr d) (M n d)
abbrev I (a b:Prop):=P (a→b) (b→a)
abbrev ProperSet (n:Nat):=∀ d:Nat,I (R n d) (d=1)
abbrev Empty (n:Nat):=∀ d:Nat,¬PF n d
abbrev Bounds := ∀ n d:Nat,D n d→M n d
abbrev Active := ∀ n d:Nat,M n d→D n d
abbrev PrimeDiv := ∀ n:Nat,Pr n→∀ d:Nat,I (M n d) (O (d=1) (d=n))
abbrev PrimeProper := ∀ n:Nat,Pr n→ProperSet n
abbrev ProperPrime := ∀ n:Nat,I (ProperSet n) (Pr n)
abbrev PrimeFactors := ∀ n:Nat,Pr n→∀ d:Nat,I (PF n d) (d=n)
abbrev FilterPrime := ∀ n d:Nat,I (PF n d) (P (M n d) (Pr d))
abbrev FilterDvd := ∀ n m:Nat,n≠0→Dvd m n→∀ d:Nat,I (P (PF n d) (Dvd d m)) (PF m d)
abbrev Zero := Empty 0
abbrev One := Empty 1
abbrev EqEmpty := ∀ n:Nat,I (Empty n) (O (n=0) (n=1))
abbrev Bundle := P Bounds (P Active (P PrimeDiv (P PrimeProper (P ProperPrime (P PrimeFactors (P FilterPrime (P FilterDvd (P Zero (P One EqEmpty)))))))))
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty:=mkConst `Peanlib.DivisorPrimeSemantic.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "prime divisor PA bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.DivisorPrimeSemantic.laws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem bounds : Bounds := fun n d h no=>laws (fun v _=>v n d h no)
theorem active : Active := fun n d h no=>laws (fun _ tail0=>tail0 (fun v _=>v n d h no))
theorem codedPrimeDiv : PrimeDiv := fun n hp d no=>laws (fun _ tail0=>tail0 (fun _ tail1=>tail1 (fun v _=>v n hp d no)))
theorem codedPrimeProper : PrimeProper := fun n hp d no=>laws (fun _ tail0=>tail0 (fun _ tail1=>tail1 (fun _ tail2=>tail2 (fun v _=>v n hp d no))))
theorem codedProperPrime : ProperPrime := fun n no=>laws (fun _ tail0=>tail0 (fun _ tail1=>tail1 (fun _ tail2=>tail2 (fun _ tail3=>tail3 (fun v _=>v n no)))))
theorem codedPrimeFactors : PrimeFactors := fun n hp d no=>laws (fun _ tail0=>tail0 (fun _ tail1=>tail1 (fun _ tail2=>tail2 (fun _ tail3=>tail3 (fun _ tail4=>tail4 (fun v _=>v n hp d no))))))
theorem codedFilterPrime : FilterPrime := fun n d no=>laws (fun _ tail0=>tail0 (fun _ tail1=>tail1 (fun _ tail2=>tail2 (fun _ tail3=>tail3 (fun _ tail4=>tail4 (fun _ tail5=>tail5 (fun v _=>v n d no)))))))
theorem codedFilterDvd : FilterDvd := fun n m hn hm d no=>laws (fun _ tail0=>tail0 (fun _ tail1=>tail1 (fun _ tail2=>tail2 (fun _ tail3=>tail3 (fun _ tail4=>tail4 (fun _ tail5=>tail5 (fun _ tail6=>tail6 (fun v _=>v n m hn hm d no))))))))
theorem codedZero : Zero := fun d h=>laws (fun _ tail0=>tail0 (fun _ tail1=>tail1 (fun _ tail2=>tail2 (fun _ tail3=>tail3 (fun _ tail4=>tail4 (fun _ tail5=>tail5 (fun _ tail6=>tail6 (fun _ tail7=>tail7 (fun v _=>v d h)))))))))
theorem codedOne : One := fun d h=>laws (fun _ tail0=>tail0 (fun _ tail1=>tail1 (fun _ tail2=>tail2 (fun _ tail3=>tail3 (fun _ tail4=>tail4 (fun _ tail5=>tail5 (fun _ tail6=>tail6 (fun _ tail7=>tail7 (fun _ tail8=>tail8 (fun v _=>v d h))))))))))
theorem codedEqEmpty : EqEmpty := fun n no=>laws (fun _ tail0=>tail0 (fun _ tail1=>tail1 (fun _ tail2=>tail2 (fun _ tail3=>tail3 (fun _ tail4=>tail4 (fun _ tail5=>tail5 (fun _ tail6=>tail6 (fun _ tail7=>tail7 (fun _ tail8=>tail8 (fun _ v=>v n no))))))))))

theorem pairIff {a b:Prop}:P a b↔a∧b := by
  constructor
  · intro h;exact ⟨Classical.byContradiction (fun no=>h (fun x _=>no x)),Classical.byContradiction (fun no=>h (fun _ x=>no x))⟩
  · intro h no;exact no h.1 h.2

theorem orIff {a b:Prop}:O a b↔a∨b := by
  constructor
  · intro h;by_cases ha:a;exact .inl ha;exact .inr (h ha)
  · intro h no;exact h.elim (fun x=>False.elim (no x)) id

theorem dvdIff {d n:Nat}:Dvd d n↔d∣n := by
  constructor
  · intro h;apply Classical.byContradiction;intro no;exact h (fun k e=>no ⟨k,e.symm⟩)
  · intro h no;obtain ⟨k,e⟩:=h;exact no k e.symm

theorem leIff {a b:Nat}:L a b↔a≤b := by
  constructor
  · intro h;apply Classical.byContradiction;intro no;exact h (fun k e=>no (e ▸ Nat.le_add_right a k))
  · intro h no;obtain ⟨k,e⟩:=Nat.le.dest h;exact no k e

theorem primeIff {n:Nat}:Pr n↔Nat.Prime n := by
  constructor
  · intro h;have hh:=pairIff.mp h;exact Nat.prime_def.mpr ⟨leIff.mp hh.1,fun d hd=>orIff.mp (hh.2 d (dvdIff.mpr hd))⟩
  · intro h no;have hh:=Nat.prime_def.mp h;exact no (leIff.mpr hh.1) (fun d hd=>orIff.mpr (hh.2 d (dvdIff.mp hd)))

theorem memM {d n:Nat}:d∈n.divisors↔M n d := by
  constructor
  · intro h;have hh:=Nat.mem_divisors.mp h;exact bounds n d (fun no=>no hh.2 (dvdIff.mpr hh.1))
  · intro h;have hh:=pairIff.mp (active n d h);exact Nat.mem_divisors.mpr ⟨dvdIff.mp hh.2,hh.1⟩
theorem memR {d n:Nat}:d∈n.properDivisors↔R n d := by
  constructor
  · intro h no;have hh:=Nat.mem_properDivisors.mp h
    exact no (memM.mp (Nat.mem_divisors.mpr ⟨hh.1,Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hh.2)⟩)) (leIff.mpr hh.2)
  · intro h;have hh:=pairIff.mp h;exact Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp (memM.mpr hh.1)).1,leIff.mp hh.2⟩
theorem memPF {d n:Nat}:d∈n.primeFactors↔PF n d := by
  constructor
  · intro h no;have hh:=Nat.mem_primeFactors.mp h;exact no (primeIff.mpr hh.1) (memM.mp (Nat.mem_divisors.mpr ⟨hh.2.1,hh.2.2⟩))
  · intro h;have hh:=pairIff.mp h;have m:=Nat.mem_divisors.mp (memM.mpr hh.2);exact Nat.mem_primeFactors.mpr ⟨primeIff.mp hh.1,m.1,m.2⟩

theorem eqSetIff {s t:Finset Nat} {f g:Nat→Prop} (hs:∀ d,d∈s↔f d) (ht:∀ d,d∈t↔g d) : s=t↔∀ d,I (f d) (g d) := by
  constructor
  · intro h d no;exact no (fun e=>(ht d).mp (h ▸ (hs d).mpr e)) (fun e=>(hs d).mp (h.symm ▸ (ht d).mpr e))
  · intro h;apply Finset.ext;intro d;have hh:=pairIff.mp (h d);exact ⟨fun e=>(ht d).mpr (hh.1 ((hs d).mp e)),fun e=>(hs d).mpr (hh.2 ((ht d).mp e))⟩

theorem divPairEq (n:Nat):n.divisors=({1,n}:Finset Nat)↔∀ d,I (M n d) (O (d=1) (d=n)) :=
  eqSetIff (fun _=>memM) (fun d=>((Finset.mem_insert.trans (or_congr Iff.rfl Finset.mem_singleton))).trans orIff.symm)
theorem properEq (n:Nat):n.properDivisors=({1}:Finset Nat)↔ProperSet n := eqSetIff (fun _=>memR) (fun _=>Finset.mem_singleton)
theorem primeFactorsEq (n:Nat):n.primeFactors=({n}:Finset Nat)↔∀ d,I (PF n d) (d=n) := eqSetIff (fun _=>memPF) (fun _=>Finset.mem_singleton)
theorem filterPrimeEq (n:Nat):n.primeFactors=n.divisors.filter Nat.Prime↔∀ d,I (PF n d) (P (M n d) (Pr d)) :=
  eqSetIff (fun _=>memPF) (fun d=>Finset.mem_filter.trans ((and_congr memM primeIff.symm).trans pairIff.symm))
theorem filterDvdEq (n m:Nat):{d∈n.primeFactors | d∣m}=m.primeFactors↔∀ d,I (P (PF n d) (Dvd d m)) (PF m d) :=
  eqSetIff (fun d=>Finset.mem_filter.trans ((and_congr memPF dvdIff.symm).trans pairIff.symm)) (fun _=>memPF)
theorem emptyEq (n:Nat):n.primeFactors=∅↔Empty n := by
  constructor
  · intro h d hd;have e:=memPF.mpr hd;rw [h] at e;exact Finset.notMem_empty _ e
  · intro h;apply Finset.ext;intro d;exact ⟨fun e=>False.elim (h d (memPF.mp e)),fun e=>False.elim (Finset.notMem_empty _ e)⟩

abbrev RawPrimeDiv := ∀ {n:Nat},Nat.Prime n→n.divisors={1,n}
abbrev RawPrimeProper := ∀ {n:Nat},Nat.Prime n→n.properDivisors={1}
abbrev RawProperPrime := ∀ {n:Nat},n.properDivisors={1}↔Nat.Prime n
abbrev RawPrimeFactors := ∀ {n:Nat},Nat.Prime n→n.primeFactors={n}
abbrev RawFilterPrime := ∀ n:Nat,n.primeFactors=n.divisors.filter Nat.Prime
abbrev RawFilterDvd := ∀ {m n:Nat},n≠0→m∣n→{d∈n.primeFactors | d∣m}=m.primeFactors
abbrev RawZero := Nat.primeFactors 0=∅
abbrev RawOne := Nat.primeFactors 1=∅
abbrev RawEqEmpty := ∀ {n:Nat},n.primeFactors=∅↔n=0∨n=1

theorem rawPrimeDivToCoded (h:RawPrimeDiv):PrimeDiv := fun n hp=>(divPairEq n).mp (h (primeIff.mp hp))
theorem codedPrimeDivToRaw (h:PrimeDiv):RawPrimeDiv := by intro n hp;exact (divPairEq n).mpr (h n (primeIff.mpr hp))
theorem semanticPrimeDiv : RawPrimeDiv↔PrimeDiv := ⟨rawPrimeDivToCoded,codedPrimeDivToRaw⟩
theorem rawPrimeProperToCoded (h:RawPrimeProper):PrimeProper := fun n hp=>(properEq n).mp (h (primeIff.mp hp))
theorem codedPrimeProperToRaw (h:PrimeProper):RawPrimeProper := by intro n hp;exact (properEq n).mpr (h n (primeIff.mpr hp))
theorem semanticPrimeProper : RawPrimeProper↔PrimeProper := ⟨rawPrimeProperToCoded,codedPrimeProperToRaw⟩
theorem rawProperPrimeToCoded (h:RawProperPrime):ProperPrime := fun n no=>no (fun e=>primeIff.mpr ((h (n:=n)).mp ((properEq n).mpr e))) (fun e=>(properEq n).mp ((h (n:=n)).mpr (primeIff.mp e)))
theorem codedProperPrimeToRaw (h:ProperPrime):RawProperPrime := by
  intro n;have hh:=pairIff.mp (h n)
  exact ⟨fun e=>primeIff.mp (hh.1 ((properEq n).mp e)),fun e=>(properEq n).mpr (hh.2 (primeIff.mpr e))⟩
theorem semanticProperPrime : RawProperPrime↔ProperPrime := ⟨rawProperPrimeToCoded,codedProperPrimeToRaw⟩
theorem rawPrimeFactorsToCoded (h:RawPrimeFactors):PrimeFactors := fun n hp=>(primeFactorsEq n).mp (h (primeIff.mp hp))
theorem codedPrimeFactorsToRaw (h:PrimeFactors):RawPrimeFactors := by intro n hp;exact (primeFactorsEq n).mpr (h n (primeIff.mpr hp))
theorem semanticPrimeFactors : RawPrimeFactors↔PrimeFactors := ⟨rawPrimeFactorsToCoded,codedPrimeFactorsToRaw⟩
theorem rawFilterPrimeToCoded (h:RawFilterPrime):FilterPrime := fun n=>(filterPrimeEq n).mp (h n)
theorem codedFilterPrimeToRaw (h:FilterPrime):RawFilterPrime := fun n=>(filterPrimeEq n).mpr (h n)
theorem semanticFilterPrime : RawFilterPrime↔FilterPrime := ⟨rawFilterPrimeToCoded,codedFilterPrimeToRaw⟩
theorem rawFilterDvdToCoded (h:RawFilterDvd):FilterDvd := fun n m hn hm=>(filterDvdEq n m).mp (h hn (dvdIff.mp hm))
theorem codedFilterDvdToRaw (h:FilterDvd):RawFilterDvd := by intro m n hn hm;exact (filterDvdEq n m).mpr (h n m hn (dvdIff.mpr hm))
theorem semanticFilterDvd : RawFilterDvd↔FilterDvd := ⟨rawFilterDvdToCoded,codedFilterDvdToRaw⟩
theorem rawZeroToCoded (h:RawZero):Zero := (emptyEq 0).mp h
theorem codedZeroToRaw (h:Zero):RawZero := (emptyEq 0).mpr h
theorem semanticZero : RawZero↔Zero := ⟨rawZeroToCoded,codedZeroToRaw⟩
theorem rawOneToCoded (h:RawOne):One := (emptyEq 1).mp h
theorem codedOneToRaw (h:One):RawOne := (emptyEq 1).mpr h
theorem semanticOne : RawOne↔One := ⟨rawOneToCoded,codedOneToRaw⟩
theorem rawEqEmptyToCoded (h:RawEqEmpty):EqEmpty := fun n no=>no (fun e=>orIff.mpr ((h (n:=n)).mp ((emptyEq n).mpr e))) (fun e=>(emptyEq n).mp ((h (n:=n)).mpr (orIff.mp e)))
theorem codedEqEmptyToRaw (h:EqEmpty):RawEqEmpty := by
  intro n;have hh:=pairIff.mp (h n)
  exact ⟨fun e=>orIff.mp (hh.1 ((emptyEq n).mp e)),fun e=>(emptyEq n).mpr (hh.2 (orIff.mpr e))⟩
theorem semanticEqEmpty : RawEqEmpty↔EqEmpty := ⟨rawEqEmptyToCoded,codedEqEmptyToRaw⟩
end Peanlib.DivisorPrimeSemantic
