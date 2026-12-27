import FaulhaberBernSpecSupport
namespace Peanlib.FaulhaberOddSupport
open Peanlib.BernoulliMirror Peanlib.BernGraph Peanlib.BernInterpret Peanlib.BernRational Peanlib.FaulhaberGraph Peanlib.FaulhaberNativeSupport Peanlib.FaulhaberPositiveNative Peanlib.FaulhaberSignedSumSupport
open Peanlib.RatCoreBridge Peanlib.RatAdditionBridge Peanlib.RatProductBridge Peanlib.RatSignedNormalizeBridge
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
abbrev LowerOdd (m A B C D:Nat):Prop := ∀ i p q,NL i.succ m→NL 2 i→(Peanlib.FaulhaberGraph.Even i→False)→Entry A B i p→Entry C D i q→p=q
abbrev OddCert := ∀ m:Nat,NX fun F=>NX fun A=>NX fun B=>NX fun C=>NX fun D=>NC (Uniform m F A B C D) (LowerOdd m A B C D)
def cleanOdd (n:Nat):Prop := ∃ z:Nat,n=2*z+1
theorem oddMod {n:Nat}(h:cleanOdd n):n%2=1 := by
  obtain ⟨k,e⟩:=h
  have ee:2*(n/2)+n%2=2*k+1 := (Peanlib.Compare.splitNat (by decide : 0<2) n).trans e
  exact (Peanlib.Compare.splitUnique (Nat.mod_lt n (by decide)) (by decide : 1<2) ee).2
theorem oddNotEven {n:Nat}(h:cleanOdd n):Peanlib.FaulhaberGraph.Even n→False := by
  intro e
  have impossible : (1:Nat)=0 := (oddMod h).symm.trans (evenMod e)
  exact Nat.noConfusion impossible
theorem exactOdd (cert:Cert)(all:OddCert){n:Nat}(h:cleanOdd n)(hlt:1<n):cleanBern n=rzero := by
  apply Decidable.byContradiction; intro no; apply all n.succ
  intro F hF; apply hF; intro A hA; apply hA; intro B hB; apply hB; intro C hC; apply hC; intro D hD; apply hD; intro uni lows
  apply no
  rw [uniformBase cert uni n (Nat.lt_succ_self _)]
  exact eqFracZero (lows n (get A B n) (get C D n) (nleTo (Nat.le_refl _)) (nleTo hlt) (oddNotEven h) (cellRead _ _ _) (cellRead _ _ _))
end Peanlib.FaulhaberOddSupport
#print axioms Peanlib.FaulhaberOddSupport.oddNotEven
#print axioms Peanlib.FaulhaberOddSupport.exactOdd
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `bernoulli'_eq_zero_of_odd
  let proof := `Peanlib.FaulhaberOddSupport.exactOdd
  let some (.thmInfo raw) := env.find? source | throwError "missing raw theorem"
  let some (.thmInfo saved) := env.find? proof | throwError "missing saved"
  let t := match saved.type with | .forallE _ _ (.forallE _ _ tail _) _ => tail | _ => .sort .zero
  let .ok ok := Kernel.isDefEq env {} raw.type t | throwError "kernel defeq error"
  logInfo m!"actual odd-zero conditional original type: {ok}"
