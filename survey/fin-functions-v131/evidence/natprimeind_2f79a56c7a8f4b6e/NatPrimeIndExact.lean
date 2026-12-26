import NatMinFacAuxExact
import Mathlib.Data.Nat.Factorization.Induction
namespace Peanlib.NatPrimeIndExact
open Peanlib.LucasMinFac
abbrev TailLaw := ∀ p q:Nat, NLt 1 p → NLt 0 q → NLt q (p*q)
abbrev Cert := NPair MinSearchLaws TailLaw
@[instance_reducible] def natMonoid : Monoid Nat where
  mul := Nat.mul
  mul_assoc := mulAssoc
  one := 1
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  npow := fun m n => Nat.pow n m
  npow_zero := Nat.pow_zero
  npow_succ := fun n x => Nat.pow_succ x n
abbrev PrimeCF (n:Nat) := @Irreducible Nat natMonoid n
abbrev UnitCF (n:Nat) := @IsUnit Nat natMonoid n

theorem tailLT (c:Cert) {p q:Nat} (hp:1<p) (hq:0<q):q<p*q := (nLtIff _ _).mp (fun no=>c (fun _ t=>t p q ((nLtIff _ _).mpr hp) ((nLtIff _ _).mpr hq) no))
theorem unitOne : UnitCF 1 := ⟨⟨1,1,rfl,rfl⟩,rfl⟩
theorem unitEq (c:Cert) {n:Nat} (h:UnitCF n):n=1 := by
  obtain ⟨u,rfl⟩:=h
  have e : u.val*u.inv=1:=u.val_inv
  cases hn:u.val with
  | zero => rw [hn,Nat.zero_mul] at e; exact False.elim (Nat.noConfusion e)
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      cases hi:u.inv with
      | zero => rw [hi,Nat.mul_zero] at e; exact False.elim (Nat.noConfusion e)
      | succ k =>
        have h:=tailLT c (p:=n.succ.succ) (q:=k.succ) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))) (Nat.succ_pos k)
        rw [hn,hi] at e; rw [e] at h
        exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le k)) h)

theorem primeGraph (c:Cert) {n:Nat} (hn:2≤n):PrimePA (cleanMinFac n) := by
  intro no
  apply c
  intro laws _
  apply laws
  intro _ next
  apply next
  intro _ next
  apply next
  intro _ next
  apply next
  intro _ prime
  exact prime n (cleanMinFac n) (leastFromSearch laws n hn) no

theorem factorGraph (c:Cert) {n:Nat} (hn:2≤n):LeastFactorPA n (cleanMinFac n) := fun no=>c (fun laws _=>leastFromSearch laws n hn no)
theorem primeLower {p:Nat} (h:PrimePA p):1<p := (nLtIff _ _).mp (fun no=>h (fun lo _=>lo no))
theorem primeEq {p a:Nat} (h:PrimePA p) (hd:a∣p) (h1:a≠1):a=p := Decidable.byContradiction (fun no=>h (fun _ only=>no (only a (dvdGraphPA hd) h1)))
theorem primeNative (c:Cert) {p:Nat} (h:PrimePA p):PrimeCF p := by
  have hp:=primeLower h
  refine ⟨fun u=>Nat.ne_of_gt hp (unitEq c u),?_⟩
  intro a b e
  change p=a*b at e
  by_cases ha:a=1
  · exact Or.inl (ha.symm ▸ unitOne)
  · have ae:=primeEq h (show a∣p from ⟨b,e⟩) ha
    apply Or.inr
    have bn:b=1:=by
      cases b with
      | zero => rw [Nat.mul_zero] at e; exact False.elim (Nat.ne_of_gt (Nat.lt_trans (Nat.succ_pos 0) hp) e)
      | succ b =>
        cases b with
        | zero => rfl
        | succ b =>
          have hb:=tailLT c (p:=b.succ.succ) (q:=a) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le b))) (ae.symm ▸ Nat.lt_trans (Nat.succ_pos 0) hp)
          rw [Nat.mul_comm,←e,ae] at hb
          exact False.elim (Nat.lt_irrefl _ hb)
    exact bn.symm ▸ unitOne

theorem inductPrime (c:Cert) {motive:Nat→Prop} (zero:motive 0) (one:motive 1) (step:∀ p a,PrimeCF p→motive a→motive (p*a)) :∀ n,motive n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact zero
    | succ n =>
      cases n with
      | zero => exact one
      | succ n =>
        have hn:2≤n.succ.succ:=Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
        let p:=cleanMinFac n.succ.succ
        have fac:=Peanlib.NatMinFacAuxExact.leastNative (factorGraph c hn)
        obtain ⟨q,e⟩:=fac.2.1
        have hq:0<q:=by cases q with | zero=>rw [Nat.mul_zero] at e; exact False.elim (Nat.noConfusion e) | succ q=>exact Nat.succ_pos _
        have hlt:q<n.succ.succ:= e.symm ▸ tailLT c fac.1 hq
        exact Eq.mp (congrArg motive e.symm) (step p q (primeNative c (primeGraph c hn)) (ih q hlt))

theorem composite (c:Cert) {motive:Nat→Prop} (zero:motive 0) (one:motive 1) (prime:∀ p,PrimeCF p→motive p)
    (mul:∀ a,2≤a→motive a→∀ b,2≤b→motive b→motive (a*b)) (n:Nat):motive n := by
  apply inductPrime c zero one _ n
  intro p a hp ha
  have hp2:2≤p:=by
    cases p with
    | zero =>
      have h:¬ UnitCF 0:=fun u=>Nat.noConfusion (unitEq c u)
      exact False.elim ((hp.isUnit_or_isUnit (a:=0) (b:=0) rfl).elim h h)
    | succ p => cases p with | zero=>exact False.elim (hp.not_isUnit unitOne) | succ p=>exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
  cases a with
  | zero => rw [Nat.mul_zero]; exact zero
  | succ a =>
    cases a with
    | zero => rw [Nat.mul_one]; exact prime p hp
    | succ a => exact mul p hp2 (prime p hp) _ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) ha
end Peanlib.NatPrimeIndExact
#print axioms Peanlib.NatPrimeIndExact.inductPrime
#print axioms Peanlib.NatPrimeIndExact.composite
open Lean Elab Command in
run_cmd liftTermElabM do
 let env ← getEnv
 let .ok true := Kernel.isDefEq env {} (mkConst `Nat.Prime) (mkConst `Peanlib.NatPrimeIndExact.PrimeCF) | throwError "native Prime clean conversion failed"
 IO.println "kernel native Prime clean identity"


