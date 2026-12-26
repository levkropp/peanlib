import NatBinaryRecExact
import Mathlib.Data.Nat.EvenOddRec
namespace Peanlib.NatEvenOddRecExact
open Peanlib.NatBinaryRecExact

def eoStep {P:Nat→Sort u} (he:∀ n,P n→P (2*n)) (ho:∀ n,P n→P (2*n+1)) : ∀ b n,P n→P (Nat.bit b n)
 | false,i,hi=>he i hi
 | true,i,hi=>ho i hi

def evenOddCF {P:Nat→Sort u} (h0:P 0) (he:∀ n,P n→P (2*n)) (ho:∀ n,P n→P (2*n+1)) (n:Nat):P n:=binaryRecCF h0 (eoStep he ho) n

theorem evenEq (c:BitCert) {P:Nat→Sort u} (h0:P 0) (he:∀ n,P n→P (2*n)) (ho:∀ n,P n→P (2*n+1)) (h:he 0 h0=h0) (n:Nat):
 evenOddCF h0 he ho (2*n)=he n (evenOddCF h0 he ho n) := recEq c h0 (eoStep he ho) false n (Or.inl h)

theorem oddEq (c:BitCert) {P:Nat→Sort u} (h0:P 0) (he:∀ n,P n→P (2*n)) (ho:∀ n,P n→P (2*n+1)) (h:he 0 h0=h0) (n:Nat):
 evenOddCF h0 he ho (2*n+1)=ho n (evenOddCF h0 he ho n) := recEq c h0 (eoStep he ho) true n (Or.inl h)
end Peanlib.NatEvenOddRecExact
#print axioms Peanlib.NatEvenOddRecExact.eoStep
#print axioms Peanlib.NatEvenOddRecExact.evenOddCF
#print axioms Peanlib.NatEvenOddRecExact.evenEq
#print axioms Peanlib.NatEvenOddRecExact.oddEq
open Lean Elab Command in
run_cmd liftTermElabM do
 let env ← getEnv
 let .ok true := Kernel.isDefEq env {} (mkConst `Nat.evenOddRec [Level.param `u]) (mkConst `Peanlib.NatEvenOddRecExact.evenOddCF [Level.param `u]) | throwError "kernel rejected clean evenOddRec"
 IO.println "kernel Nat evenOddRec definitional identity"