import Replay
open Peanis
namespace FormRules
theorem setBase : (fun (t:Term) (n:Nat) => (Peanis.Sub.mk (@Peanis.push Term t Term.var) (@id Nat)).set n) = (fun _ n=>n) := rfl
theorem setLiftN : (fun (s:Sub) (n:Nat)=>s.liftN.set n) = (fun s n=>s.set n) := rfl
theorem setLiftSZ : (fun (s:Sub)=>s.liftS.set 0) = (fun _=>0) := rfl
theorem setLiftSS : (fun (s:Sub) (n:Nat)=>s.liftS.set n.succ) = (fun s n=>(s.set n).succ) := rfl
theorem subBot : (fun (s:Sub)=>Form.bot.sub s) = (fun _=>Form.bot) := rfl
theorem subEq : (fun (s:Sub) (a b:Term)=>(Form.eq a b).sub s) = (fun s a b=>Form.eq (a.sub s.num) (b.sub s.num)) := rfl
theorem subMem : (fun (s:Sub) (a:Term) (n:Nat)=>(Form.mem a n).sub s) = (fun s a n=>Form.mem (a.sub s.num) (s.set n)) := rfl
theorem subImp : (fun (s:Sub) (a b:Form)=>(Form.imp a b).sub s) = (fun s a b=>Form.imp (a.sub s) (b.sub s)) := rfl
theorem subAllN : (fun (s:Sub) (a:Form)=>(Form.allN a).sub s) = (fun s a=>Form.allN (a.sub s.liftN)) := rfl
theorem subAllS : (fun (s:Sub) (a:Form)=>(Form.allS a).sub s) = (fun s a=>Form.allS (a.sub s.liftS)) := rfl
theorem atN : (fun (a:Form) (t:Term)=>a.atN t) = (fun a t=>a.sub (Peanis.Sub.mk (@Peanis.push Term t Term.var) (@id Nat))) := rfl
theorem neg : (fun (a:Form)=>a.neg) = (fun a=>Form.imp a Form.bot) := rfl
#print axioms setBase
#print axioms setLiftN
#print axioms setLiftSZ
#print axioms setLiftSS
#print axioms subBot
#print axioms subEq
#print axioms subMem
#print axioms subImp
#print axioms subAllN
#print axioms subAllS
#print axioms atN
#print axioms neg
end FormRules