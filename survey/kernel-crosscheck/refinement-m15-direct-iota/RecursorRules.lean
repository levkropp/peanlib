import Replay
open Peanis
namespace ActualRules
theorem termVar.{u} :
  (fun (m : Term → Sort u) (v : (i : Nat) → m (.var i)) (z : m .zero) (s : (x : Term) → m x → m (.succ x)) (a : (x y : Term) → m x → m y → m (.add x y)) (b : (x y : Term) → m x → m y → m (.mul x y)) (i : Nat) => @Term.rec m v z s a b (.var i)) =
  (fun (m : Term → Sort u) (v : (i : Nat) → m (.var i)) (z : m .zero) (s : (x : Term) → m x → m (.succ x)) (a : (x y : Term) → m x → m y → m (.add x y)) (b : (x y : Term) → m x → m y → m (.mul x y)) (i : Nat) => v i) := rfl

theorem termZero.{u} :
  (fun (m : Term → Sort u) (v : (i : Nat) → m (.var i)) (z : m .zero) (s : (x : Term) → m x → m (.succ x)) (a : (x y : Term) → m x → m y → m (.add x y)) (b : (x y : Term) → m x → m y → m (.mul x y)) => @Term.rec m v z s a b Term.zero) =
  (fun (m : Term → Sort u) (v : (i : Nat) → m (.var i)) (z : m .zero) (s : (x : Term) → m x → m (.succ x)) (a : (x y : Term) → m x → m y → m (.add x y)) (b : (x y : Term) → m x → m y → m (.mul x y)) => z) := rfl

theorem termSucc.{u} :
  (fun (m : Term → Sort u) (v : (i : Nat) → m (.var i)) (z : m .zero) (s : (x : Term) → m x → m (.succ x)) (a : (x y : Term) → m x → m y → m (.add x y)) (b : (x y : Term) → m x → m y → m (.mul x y)) (x : Term) => @Term.rec m v z s a b (.succ x)) =
  (fun (m : Term → Sort u) (v : (i : Nat) → m (.var i)) (z : m .zero) (s : (x : Term) → m x → m (.succ x)) (a : (x y : Term) → m x → m y → m (.add x y)) (b : (x y : Term) → m x → m y → m (.mul x y)) (x : Term) => s x (@Term.rec m v z s a b x)) := rfl

theorem termAdd.{u} :
  (fun (m : Term → Sort u) (v : (i : Nat) → m (.var i)) (z : m .zero) (s : (x : Term) → m x → m (.succ x)) (a : (x y : Term) → m x → m y → m (.add x y)) (b : (x y : Term) → m x → m y → m (.mul x y)) (x y : Term) => @Term.rec m v z s a b (.add x y)) =
  (fun (m : Term → Sort u) (v : (i : Nat) → m (.var i)) (z : m .zero) (s : (x : Term) → m x → m (.succ x)) (a : (x y : Term) → m x → m y → m (.add x y)) (b : (x y : Term) → m x → m y → m (.mul x y)) (x y : Term) => a x y (@Term.rec m v z s a b x) (@Term.rec m v z s a b y)) := rfl

theorem termMul.{u} :
  (fun (m : Term → Sort u) (v : (i : Nat) → m (.var i)) (z : m .zero) (s : (x : Term) → m x → m (.succ x)) (a : (x y : Term) → m x → m y → m (.add x y)) (b : (x y : Term) → m x → m y → m (.mul x y)) (x y : Term) => @Term.rec m v z s a b (.mul x y)) =
  (fun (m : Term → Sort u) (v : (i : Nat) → m (.var i)) (z : m .zero) (s : (x : Term) → m x → m (.succ x)) (a : (x y : Term) → m x → m y → m (.add x y)) (b : (x y : Term) → m x → m y → m (.mul x y)) (x y : Term) => b x y (@Term.rec m v z s a b x) (@Term.rec m v z s a b y)) := rfl

theorem formBot.{u} :
  (fun (m : Form → Sort u) (bot : m .bot) (eq : (a b : Term) → m (.eq a b)) (mem : (a : Term) → (i : Nat) → m (.mem a i)) (imp : (a b : Form) → m a → m b → m (.imp a b)) (allN : (p : Form) → m p → m (.allN p)) (allS : (p : Form) → m p → m (.allS p)) => @Form.rec m bot eq mem imp allN allS Form.bot) =
  (fun (m : Form → Sort u) (bot : m .bot) (eq : (a b : Term) → m (.eq a b)) (mem : (a : Term) → (i : Nat) → m (.mem a i)) (imp : (a b : Form) → m a → m b → m (.imp a b)) (allN : (p : Form) → m p → m (.allN p)) (allS : (p : Form) → m p → m (.allS p)) => bot) := rfl

theorem formEq.{u} :
  (fun (m : Form → Sort u) (bot : m .bot) (eq : (a b : Term) → m (.eq a b)) (mem : (a : Term) → (i : Nat) → m (.mem a i)) (imp : (a b : Form) → m a → m b → m (.imp a b)) (allN : (p : Form) → m p → m (.allN p)) (allS : (p : Form) → m p → m (.allS p)) (a b : Term) => @Form.rec m bot eq mem imp allN allS (.eq a b)) =
  (fun (m : Form → Sort u) (bot : m .bot) (eq : (a b : Term) → m (.eq a b)) (mem : (a : Term) → (i : Nat) → m (.mem a i)) (imp : (a b : Form) → m a → m b → m (.imp a b)) (allN : (p : Form) → m p → m (.allN p)) (allS : (p : Form) → m p → m (.allS p)) (a b : Term) => eq a b) := rfl

theorem formMem.{u} :
  (fun (m : Form → Sort u) (bot : m .bot) (eq : (a b : Term) → m (.eq a b)) (mem : (a : Term) → (i : Nat) → m (.mem a i)) (imp : (a b : Form) → m a → m b → m (.imp a b)) (allN : (p : Form) → m p → m (.allN p)) (allS : (p : Form) → m p → m (.allS p)) (a : Term) (i : Nat) => @Form.rec m bot eq mem imp allN allS (.mem a i)) =
  (fun (m : Form → Sort u) (bot : m .bot) (eq : (a b : Term) → m (.eq a b)) (mem : (a : Term) → (i : Nat) → m (.mem a i)) (imp : (a b : Form) → m a → m b → m (.imp a b)) (allN : (p : Form) → m p → m (.allN p)) (allS : (p : Form) → m p → m (.allS p)) (a : Term) (i : Nat) => mem a i) := rfl

theorem formImp.{u} :
  (fun (m : Form → Sort u) (bot : m .bot) (eq : (a b : Term) → m (.eq a b)) (mem : (a : Term) → (i : Nat) → m (.mem a i)) (imp : (a b : Form) → m a → m b → m (.imp a b)) (allN : (p : Form) → m p → m (.allN p)) (allS : (p : Form) → m p → m (.allS p)) (a b : Form) => @Form.rec m bot eq mem imp allN allS (.imp a b)) =
  (fun (m : Form → Sort u) (bot : m .bot) (eq : (a b : Term) → m (.eq a b)) (mem : (a : Term) → (i : Nat) → m (.mem a i)) (imp : (a b : Form) → m a → m b → m (.imp a b)) (allN : (p : Form) → m p → m (.allN p)) (allS : (p : Form) → m p → m (.allS p)) (a b : Form) => imp a b (@Form.rec m bot eq mem imp allN allS a) (@Form.rec m bot eq mem imp allN allS b)) := rfl

theorem formAllN.{u} :
  (fun (m : Form → Sort u) (bot : m .bot) (eq : (a b : Term) → m (.eq a b)) (mem : (a : Term) → (i : Nat) → m (.mem a i)) (imp : (a b : Form) → m a → m b → m (.imp a b)) (allN : (p : Form) → m p → m (.allN p)) (allS : (p : Form) → m p → m (.allS p)) (p : Form) => @Form.rec m bot eq mem imp allN allS (.allN p)) =
  (fun (m : Form → Sort u) (bot : m .bot) (eq : (a b : Term) → m (.eq a b)) (mem : (a : Term) → (i : Nat) → m (.mem a i)) (imp : (a b : Form) → m a → m b → m (.imp a b)) (allN : (p : Form) → m p → m (.allN p)) (allS : (p : Form) → m p → m (.allS p)) (p : Form) => allN p (@Form.rec m bot eq mem imp allN allS p)) := rfl

theorem formAllS.{u} :
  (fun (m : Form → Sort u) (bot : m .bot) (eq : (a b : Term) → m (.eq a b)) (mem : (a : Term) → (i : Nat) → m (.mem a i)) (imp : (a b : Form) → m a → m b → m (.imp a b)) (allN : (p : Form) → m p → m (.allN p)) (allS : (p : Form) → m p → m (.allS p)) (p : Form) => @Form.rec m bot eq mem imp allN allS (.allS p)) =
  (fun (m : Form → Sort u) (bot : m .bot) (eq : (a b : Term) → m (.eq a b)) (mem : (a : Term) → (i : Nat) → m (.mem a i)) (imp : (a b : Form) → m a → m b → m (.imp a b)) (allN : (p : Form) → m p → m (.allN p)) (allS : (p : Form) → m p → m (.allS p)) (p : Form) => allS p (@Form.rec m bot eq mem imp allN allS p)) := rfl

theorem listNil.{v,u} :
  (fun (α : Type u) (m : List α → Sort v) (z : m []) (c : (x : α) → (xs : List α) → m xs → m (x::xs)) => @List.rec α m z c []) =
  (fun (α : Type u) (m : List α → Sort v) (z : m []) (c : (x : α) → (xs : List α) → m xs → m (x::xs)) => z) := rfl

theorem listCons.{v,u} :
  (fun (α : Type u) (m : List α → Sort v) (z : m []) (c : (x : α) → (xs : List α) → m xs → m (x::xs)) (x : α) (xs : List α) => @List.rec α m z c (x::xs)) =
  (fun (α : Type u) (m : List α → Sort v) (z : m []) (c : (x : α) → (xs : List α) → m xs → m (x::xs)) (x : α) (xs : List α) => c x xs (@List.rec α m z c xs)) := rfl

theorem natZero.{u} :
  (fun (m : Nat → Sort u) (z : m Nat.zero) (s : (n : Nat) → m n → m n.succ) => @Nat.rec m z s Nat.zero) =
  (fun (m : Nat → Sort u) (z : m Nat.zero) (s : (n : Nat) → m n → m n.succ) => z) := rfl

theorem natSucc.{u} :
  (fun (m : Nat → Sort u) (z : m Nat.zero) (s : (n : Nat) → m n → m n.succ) (n : Nat) => @Nat.rec m z s n.succ) =
  (fun (m : Nat → Sort u) (z : m Nat.zero) (s : (n : Nat) → m n → m n.succ) (n : Nat) => s n (@Nat.rec m z s n)) := rfl
#print axioms termVar
#print axioms termZero
#print axioms termSucc
#print axioms termAdd
#print axioms termMul
#print axioms formBot
#print axioms formEq
#print axioms formMem
#print axioms formImp
#print axioms formAllN
#print axioms formAllS
#print axioms listNil
#print axioms listCons
#print axioms natZero
#print axioms natSucc
end ActualRules
