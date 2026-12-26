import Replay
import Mathlib.NumberTheory.ADEInequality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms
namespace Peanlib.ADEClassSemantic
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev Prod (p q r:Nat) := p*q*r
abbrev Pairs (p q r:Nat) := p*q+p*r+q*r
abbrev H (p q r:Nat) := Prod p q r<Pairs p q r
abbrev NEx (P:Nat→Prop) := (∀ x,P x→False)→False
abbrev NPair (P Q:Prop) := (P→Q→False)→False
abbrev NOr (P Q:Prop) := (P→False)→Q
abbrev NLt (n m:Nat) := NEx fun k=>n.succ+k=m
abbrev HN (p q r:Nat) := NLt (Prod p q r) (Pairs p q r)
abbrev PatN (a b c:Nat) := NOr (a=1) (NOr (NPair (a=2) (b=2)) (NOr (NPair (a=2) (NPair (b=3) (c=3))) (NOr (NPair (a=2) (NPair (b=3) (c=4))) (NPair (a=2) (NPair (b=3) (c=5))))))
abbrev PermN (p q r a b c:Nat) := NOr (NPair (p=a) (NPair (q=b) (r=c))) (NOr (NPair (p=a) (NPair (q=c) (r=b))) (NOr (NPair (p=b) (NPair (q=a) (r=c))) (NOr (NPair (p=b) (NPair (q=c) (r=a))) (NOr (NPair (p=c) (NPair (q=a) (r=b))) (NPair (p=c) (NPair (q=b) (r=a)))))))
abbrev AdmN (p q r:Nat) := NEx fun a=>NEx fun b=>NEx fun c=>NPair (PermN p q r a b c) (PatN a b c)
abbrev Coded := ∀ p q r:Nat,NLt 0 p→NLt 0 q→NLt 0 r→NPair (HN p q r→AdmN p q r) (AdmN p q r→HN p q r)
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "PA proof missing"
  let ty:=mkConst `Peanlib.ADEClassSemantic.Coded
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "complete PA classification formula mismatch"
  addDecl (.thmDecl {name:=`Peanlib.ADEClassSemantic.codedTarget,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
abbrev Pat (a b c:Nat) := a=1 ∨ (a=2∧b=2) ∨ (a=2∧b=3∧c=3) ∨ (a=2∧b=3∧c=4) ∨ (a=2∧b=3∧c=5)
abbrev Perm6 (p q r a b c:Nat) := (p=a∧q=b∧r=c) ∨ (p=a∧q=c∧r=b) ∨ (p=b∧q=a∧r=c) ∨ (p=b∧q=c∧r=a) ∨ (p=c∧q=a∧r=b) ∨ (p=c∧q=b∧r=a)
abbrev Adm (p q r:Nat) := ∃ a b c,Perm6 p q r a b c ∧ Pat a b c
abbrev Ordinary := ∀ p q r:Nat,0<p→0<q→0<r→(H p q r ↔ Adm p q r)
abbrev Raw := ∀ p q r:PNat,1 < ADEInequality.sumInv {p,q,r} ↔ ADEInequality.Admissible {p,q,r}
theorem nPairIff (P Q:Prop) : NPair P Q ↔ P∧Q := by
  classical
  constructor
  · intro h; by_contra hn; exact h (fun p q=>hn ⟨p,q⟩)
  · intro h f; exact f h.1 h.2
theorem nOrIff (P Q:Prop) : NOr P Q ↔ P∨Q := by
  classical
  constructor
  · intro h
    by_cases hp:P
    · exact Or.inl hp
    · exact Or.inr (h hp)
  · intro h np; exact h.elim (fun p=>False.elim (np p)) id
theorem nExIff (P:Nat→Prop) : NEx P ↔ ∃ x,P x := by
  classical
  constructor
  · intro h; by_contra nh; exact h (fun x hx=>nh ⟨x,hx⟩)
  · intro h no; obtain ⟨x,hx⟩:=h; exact no x hx
theorem nLtIff (n m:Nat) : NLt n m ↔ n<m := by
  unfold NLt
  rw [nExIff]
  exact ⟨fun ⟨_,e⟩=>Nat.le.intro e,Nat.le.dest⟩
theorem admIff (p q r:Nat) : AdmN p q r ↔ Adm p q r := by
  simp only [AdmN,Adm,PermN,Perm6,PatN,Pat,nExIff,nPairIff,nOrIff]
theorem codeIff : Coded ↔ Ordinary := by
  constructor
  · intro h p q r hp hq hr
    have E:=(nPairIff _ _).mp (h p q r ((nLtIff _ _).mpr hp) ((nLtIff _ _).mpr hq) ((nLtIff _ _).mpr hr))
    exact ⟨fun c=>(admIff _ _ _).mp (E.1 ((nLtIff _ _).mpr c)),fun a=>(nLtIff _ _).mp (E.2 ((admIff _ _ _).mpr a))⟩
  · intro h p q r hp hq hr
    have E:=h p q r ((nLtIff _ _).mp hp) ((nLtIff _ _).mp hq) ((nLtIff _ _).mp hr)
    exact (nPairIff _ _).mpr ⟨fun c=>(admIff _ _ _).mpr (E.mp ((nLtIff _ _).mp c)),fun a=>(nLtIff _ _).mpr (E.mpr ((admIff _ _ _).mp a))⟩
theorem rawSumIff (p q r:PNat) : 1<ADEInequality.sumInv {p,q,r} ↔ H p.val q.val r.val := by
  rw [ADEInequality.sumInv_pqr]
  change (1:Rat) < (p.val:Rat)⁻¹+(q.val:Rat)⁻¹+(r.val:Rat)⁻¹ ↔ p.val*q.val*r.val < p.val*q.val+p.val*r.val+q.val*r.val
  let a:Rat:=p.val; let b:Rat:=q.val; let c:Rat:=r.val
  have ha:0<a:=by change (0:Rat)<(p.val:Rat); exact_mod_cast p.2
  have hb:0<b:=by change (0:Rat)<(q.val:Rat); exact_mod_cast q.2
  have hc:0<c:=by change (0:Rat)<(r.val:Rat); exact_mod_cast r.2
  have hd:0<a*b*c:=mul_pos (mul_pos ha hb) hc
  have e:(a⁻¹+b⁻¹+c⁻¹)*(a*b*c)=a*b+a*c+b*c := by
    field_simp [ne_of_gt ha,ne_of_gt hb,ne_of_gt hc]
    ring
  constructor
  · intro h
    change 1<a⁻¹+b⁻¹+c⁻¹ at h
    have L:=mul_lt_mul_of_pos_right h hd
    rw [one_mul,e] at L
    change (p.val:Rat)*(q.val:Rat)*(r.val:Rat)<(p.val:Rat)*(q.val:Rat)+(p.val:Rat)*(r.val:Rat)+(q.val:Rat)*(r.val:Rat) at L
    exact_mod_cast L
  · intro h
    have L:a*b*c < a*b+a*c+b*c:=by
      change (p.val:Rat)*(q.val:Rat)*(r.val:Rat)<(p.val:Rat)*(q.val:Rat)+(p.val:Rat)*(r.val:Rat)+(q.val:Rat)*(r.val:Rat)
      exact_mod_cast h
    change 1<a⁻¹+b⁻¹+c⁻¹
    apply lt_of_mul_lt_mul_right (a:=a*b*c) _ (le_of_lt hd)
    rw [one_mul,e]
    exact L
end Peanlib.ADEClassSemantic
#print axioms Peanlib.ADEClassSemantic.codedTarget
#print axioms Peanlib.ADEClassSemantic.rawSumIff


