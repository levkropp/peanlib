import Replay
open Peanis
namespace SubRules
theorem baseZ : (fun (t:Term) => (Peanis.Sub.mk (@Peanis.push Term t Term.var) (@id Nat)).num 0) = (fun t=>t) := rfl
theorem baseS : (fun (t:Term) (n:Nat) => (Peanis.Sub.mk (@Peanis.push Term t Term.var) (@id Nat)).num n.succ) = (fun _ n=>Term.var n) := rfl
theorem liftZ : (fun (s:Sub) => s.liftN.num 0) = (fun _=>Term.var 0) := rfl
theorem liftS : (fun (s:Sub) (n:Nat) => s.liftN.num n.succ) = (fun s n=>(s.num n).up) := rfl
theorem liftSet : (fun (s:Sub) (n:Nat) => s.liftS.num n) = (fun s n=>s.num n) := rfl
theorem upVar : (fun (n:Nat) => (Term.var n).up) = (fun n=>Term.var n.succ) := rfl
theorem upZero : Term.zero.up = Term.zero := rfl
theorem upSucc : (fun (a:Term) => (Term.succ a).up) = (fun a=>Term.succ a.up) := rfl
theorem upAdd : (fun (a b:Term) => (Term.add a b).up) = (fun a b=>Term.add a.up b.up) := rfl
theorem upMul : (fun (a b:Term) => (Term.mul a b).up) = (fun a b=>Term.mul a.up b.up) := rfl
theorem subVar : (fun (s:Sub) (n:Nat) => (Term.var n).sub s.num) = (fun s n=>s.num n) := rfl
theorem subZero : (fun (s:Sub)=>Term.zero.sub s.num) = (fun _=>Term.zero) := rfl
theorem subSucc : (fun (s:Sub) (a:Term)=>(Term.succ a).sub s.num) = (fun s a=>Term.succ (a.sub s.num)) := rfl
theorem subAdd : (fun (s:Sub) (a b:Term)=>(Term.add a b).sub s.num) = (fun s a b=>Term.add (a.sub s.num) (b.sub s.num)) := rfl
theorem subMul : (fun (s:Sub) (a b:Term)=>(Term.mul a b).sub s.num) = (fun s a b=>Term.mul (a.sub s.num) (b.sub s.num)) := rfl
#print axioms baseZ
#print axioms baseS
#print axioms liftZ
#print axioms liftS
#print axioms liftSet
#print axioms upVar
#print axioms upZero
#print axioms upSucc
#print axioms upAdd
#print axioms upMul
#print axioms subVar
#print axioms subZero
#print axioms subSucc
#print axioms subAdd
#print axioms subMul
end SubRules