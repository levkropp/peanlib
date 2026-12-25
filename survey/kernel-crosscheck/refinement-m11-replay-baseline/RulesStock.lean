import Replay
namespace StockRules
theorem boolFalse.{u} :
  (fun (m : Bool → Sort u) (a : m false) (b : m true) => @Bool.rec m a b false) =
  (fun (m : Bool → Sort u) (a : m false) (_ : m true) => a) := rfl
theorem boolTrue.{u} :
  (fun (m : Bool → Sort u) (a : m false) (b : m true) => @Bool.rec m a b true) =
  (fun (m : Bool → Sort u) (_ : m false) (b : m true) => b) := rfl
theorem decideFalse.{u} :
  (fun (p : Prop) (m : Decidable p → Sort u)
        (f : (h : ¬p) → m (.isFalse h))
        (t : (h : p) → m (.isTrue h)) (h : ¬p) =>
      @Decidable.rec p m f t (.isFalse h)) =
  (fun (p : Prop) (m : Decidable p → Sort u)
        (f : (h : ¬p) → m (.isFalse h))
        (_ : (h : p) → m (.isTrue h)) (h : ¬p) => f h) := rfl
theorem decideTrue.{u} :
  (fun (p : Prop) (m : Decidable p → Sort u)
        (f : (h : ¬p) → m (.isFalse h))
        (t : (h : p) → m (.isTrue h)) (h : p) =>
      @Decidable.rec p m f t (.isTrue h)) =
  (fun (p : Prop) (m : Decidable p → Sort u)
        (_ : (h : ¬p) → m (.isFalse h))
        (t : (h : p) → m (.isTrue h)) (h : p) => t h) := rfl
theorem natZero.{u} :
  (fun (m : Nat → Sort u) (z : m 0)
        (s : (n : Nat) → m n → m n.succ) => @Nat.rec m z s 0) =
  (fun (m : Nat → Sort u) (z : m 0)
        (_ : (n : Nat) → m n → m n.succ) => z) := rfl
theorem natSucc.{u} :
  (fun (m : Nat → Sort u) (z : m 0)
        (s : (n : Nat) → m n → m n.succ) (n : Nat) =>
      @Nat.rec m z s n.succ) =
  (fun (m : Nat → Sort u) (z : m 0)
        (s : (n : Nat) → m n → m n.succ) (n : Nat) => s n (@Nat.rec m z s n)) := rfl
theorem decideIsTrue :
  (fun (p : Prop) (h : p) => @Decidable.decide p (.isTrue h)) =
  (fun (p : Prop) (_ : p) => true) := rfl
theorem decideIsFalse :
  (fun (p : Prop) (h : ¬p) => @Decidable.decide p (.isFalse h)) =
  (fun (p : Prop) (_ : ¬p) => false) := rfl
theorem boolAndFalse :
  (fun (b : Bool) => false && b) = (fun (_ : Bool) => false) := rfl
theorem boolAndTrue :
  (fun (b : Bool) => true && b) = (fun (b : Bool) => b) := rfl
theorem boolOrFalse :
  (fun (b : Bool) => false || b) = (fun (b : Bool) => b) := rfl
theorem boolOrTrue :
  (fun (b : Bool) => true || b) = (fun (_ : Bool) => true) := rfl
theorem decideTrueEqTrue : decide (true = true) = true := rfl
theorem decideFalseEqTrue : decide (false = true) = false := rfl
theorem decideTrueEqFalse : decide (true = false) = false := rfl
theorem decideFalseEqFalse : decide (false = false) = true := rfl
theorem ofNatNat :
  (fun (n : Nat) => @OfNat.ofNat Nat n (instOfNatNat n)) =
  (fun (n : Nat) => n) := rfl
theorem hAddNat :
  (fun (a b : Nat) => a + b) = (fun (a b : Nat) => Nat.add a b) := rfl
theorem natAddZero :
  (fun (a : Nat) => Nat.add a Nat.zero) = (fun (a : Nat) => a) := rfl
theorem natAddSucc :
  (fun (a b : Nat) => Nat.add a (Nat.succ b)) =
  (fun (a b : Nat) => Nat.succ (Nat.add a b)) := rfl
#print axioms ofNatNat
#print axioms hAddNat
#print axioms natAddZero
#print axioms natAddSucc
#print axioms decideIsTrue
#print axioms decideIsFalse
#print axioms boolAndFalse
#print axioms boolAndTrue
#print axioms boolOrFalse
#print axioms boolOrTrue
#print axioms decideTrueEqTrue
#print axioms decideFalseEqTrue
#print axioms decideTrueEqFalse
#print axioms decideFalseEqFalse
#print axioms boolFalse
#print axioms boolTrue
#print axioms decideFalse
#print axioms decideTrue
#print axioms natZero
#print axioms natSucc
end StockRules