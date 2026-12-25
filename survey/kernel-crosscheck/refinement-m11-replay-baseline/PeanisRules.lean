import Replay
open Peanis
namespace CheckerRules
theorem scopedBot :
  (fun (n s : Nat) => Form.scoped n s Form.bot) = (fun (_ _ : Nat) => true) := rfl
theorem scopedEq :
  (fun (n s : Nat) (a b : Term) => Form.scoped n s (.eq a b)) =
  (fun (n _ : Nat) (a b : Term) => Term.scoped n a && Term.scoped n b) := rfl
theorem scopedMem :
  (fun (n s : Nat) (a : Term) (i : Nat) => Form.scoped n s (.mem a i)) =
  (fun (n s : Nat) (a : Term) (i : Nat) => Term.scoped n a && decide (i < s)) := rfl
theorem scopedImp :
  (fun (n s : Nat) (a b : Form) => Form.scoped n s (.imp a b)) =
  (fun (n s : Nat) (a b : Form) => Form.scoped n s a && Form.scoped n s b) := rfl
theorem scopedAllN :
  (fun (n s : Nat) (a : Form) => Form.scoped n s (.allN a)) =
  (fun (n s : Nat) (a : Form) => Form.scoped (n + 1) s a) := rfl
theorem scopedAllS :
  (fun (n s : Nat) (a : Form) => Form.scoped n s (.allS a)) =
  (fun (n s : Nat) (a : Form) => Form.scoped n (s + 1) a) := rfl
theorem termVar :
  (fun (n i : Nat) => Term.scoped n (.var i)) =
  (fun (n i : Nat) => decide (i < n)) := rfl
theorem termZero :
  (fun (n : Nat) => Term.scoped n .zero) = (fun (_ : Nat) => true) := rfl
theorem termSucc :
  (fun (n : Nat) (a : Term) => Term.scoped n (.succ a)) =
  (fun (n : Nat) (a : Term) => Term.scoped n a) := rfl
theorem termAdd :
  (fun (n : Nat) (a b : Term) => Term.scoped n (.add a b)) =
  (fun (n : Nat) (a b : Term) => Term.scoped n a && Term.scoped n b) := rfl
theorem termMul :
  (fun (n : Nat) (a b : Term) => Term.scoped n (.mul a b)) =
  (fun (n : Nat) (a b : Term) => Term.scoped n a && Term.scoped n b) := rfl
theorem firstImp :
  (fun (a b : Form) => Form.firstOrder (.imp a b)) =
  (fun (a b : Form) => a.firstOrder && b.firstOrder) := rfl
theorem firstAllN :
  (fun (a : Form) => Form.firstOrder (.allN a)) = (fun (a : Form) => a.firstOrder) := rfl
theorem firstAllS :
  (fun (a : Form) => Form.firstOrder (.allS a)) = (fun (_ : Form) => false) := rfl
theorem firstMem :
  (fun (a : Term) (i : Nat) => Form.firstOrder (.mem a i)) = (fun (_ : Term) (_ : Nat) => false) := rfl
theorem firstEq :
  (fun (a b : Term) => Form.firstOrder (.eq a b)) = (fun (_ _ : Term) => true) := rfl
theorem firstBot : Form.firstOrder .bot = true := rfl
theorem permitsPA :
  (fun (p : Form) => Theory.permits Theory.pa p) = (fun (p : Form) => p.firstOrder) := rfl
theorem passedMk :
  (fun (s : ReplayBlock.State) (b : Bool) => ReplayBlock.Block.passed ⟨s,b⟩) =
  (fun (_ : ReplayBlock.State) (b : Bool) => b) := rfl
theorem restMk :
  (fun (s : ReplayBlock.State) (b : Bool) => ReplayBlock.Block.rest ⟨s,b⟩) =
  (fun (s : ReplayBlock.State) (_ : Bool) => s) := rfl
theorem ctxMk :
  (fun (xs : List Form) (p : Proof) => ReplayBlock.State.ctx ⟨xs,p⟩) =
  (fun (xs : List Form) (_ : Proof) => xs) := rfl
theorem certMk :
  (fun (xs : List Form) (p : Proof) => ReplayBlock.State.cert ⟨xs,p⟩) =
  (fun (_ : List Form) (p : Proof) => p) := rfl
theorem takeZero :
  (fun (m : Theory) (s : ReplayBlock.State) => ReplayBlock.take m s 0) =
  (fun (_ : Theory) (s : ReplayBlock.State) => (⟨s,true⟩ : ReplayBlock.Block)) := rfl
theorem takeIntro :
  (fun (m : Theory) (xs : List Form) (q : Form) (body arg : Proof) (n : Nat) =>
    ReplayBlock.take m ⟨xs,.app q (.intro body) arg⟩ n.succ) =
  (fun (m : Theory) (xs : List Form) (q : Form) (body arg : Proof) (n : Nat) =>
    (⟨ReplayBlock.Block.rest (ReplayBlock.take m ⟨q::xs,body⟩ n),
      m.permits q && check m xs q arg && ReplayBlock.Block.passed (ReplayBlock.take m ⟨q::xs,body⟩ n)⟩ : ReplayBlock.Block)) := rfl
#print axioms takeIntro
#print axioms scopedBot
#print axioms scopedEq
#print axioms scopedMem
#print axioms scopedImp
#print axioms scopedAllN
#print axioms scopedAllS
#print axioms termVar
#print axioms termZero
#print axioms termSucc
#print axioms termAdd
#print axioms termMul
#print axioms firstImp
#print axioms firstAllN
#print axioms firstAllS
#print axioms firstMem
#print axioms firstEq
#print axioms firstBot
#print axioms permitsPA
#print axioms passedMk
#print axioms restMk
#print axioms ctxMk
#print axioms certMk
#print axioms takeZero
end CheckerRules