import FaulhaberOddConventionSupport
namespace Peanlib.FaulhaberDoubleSignSupport
open Peanlib.FaulhaberOddConventionSupport Peanlib.FaulhaberOddSupport Peanlib.BernoulliMirror Peanlib.BernGraph Peanlib.BernInterpret Peanlib.BernRational Peanlib.FaulhaberGraph Peanlib.FaulhaberNativeSupport Peanlib.FaulhaberPositiveNative Peanlib.FaulhaberSignedSumSupport
open Peanlib.RatCoreBridge Peanlib.RatAdditionBridge Peanlib.RatProductBridge Peanlib.RatSignedNormalizeBridge Peanlib.RatPowerSupport
open RatCFPriorPeanis.Analysis.Difference
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
abbrev DoubleSign (A B C D TA TB TC TD m:Nat):Prop := ∀ i p q x y,NL i.succ m→Entry A B i p→Entry C D i q→Entry TA TB i x→Entry TC TD i y→NC (x=p) (y=q)
abbrev DoubleSignCert := ∀ m:Nat,NX fun F=>NX fun A=>NX fun B=>NX fun C=>NX fun D=>NX fun SA=>NX fun SB=>NX fun SC=>NX fun SD=>NX fun TA=>NX fun TB=>NX fun TC=>NX fun TD=>NC (Uniform m F A B C D) (NC (Swap A B C D m SA SB) (NC (Swap C D A B m SC SD) (NC (Swap SA SB SC SD m TA TB) (NC (Swap SC SD SA SB m TC TD) (DoubleSign A B C D TA TB TC TD m)))))
def doubleSignRhs (n:Nat):Rat := rmul pc (rpow pcPow (rint (-1)) n) (cleanSignedBern n)
theorem oneSwap {m F A B C D SA SB SC SD i:Nat}(h:0<F)(hi:i<m)(sp:Swap A B C D m SA SB)(sn:Swap C D A B m SC SD):
    rmul pc (rpow pcPow (rint (-1)) i) (frac (value (get A B i) (get C D i)) F)=frac (value (get SA SB i) (get SC SD i)) F := by
  have eP:=swapRead (sp i (get SA SB i) (nleTo hi) (cellRead _ _ _))
  have eN:=swapRead (sn i (get SC SD i) (nleTo hi) (cellRead _ _ _))
  rw [eP,eN]
  exact signMultiply i _ _ F h
theorem exactFromPA (cert:Cert)(all:DoubleSignCert)(n:Nat):cleanBern n=doubleSignRhs n := by
  apply Decidable.byContradiction; intro no; apply all n.succ
  intro F hf; apply hf; intro A ha; apply ha; intro B hb; apply hb; intro C hc; apply hc; intro D hd; apply hd; intro SA hsa; apply hsa; intro SB hsb; apply hsb; intro SC hsc; apply hsc; intro SD hsd; apply hsd; intro TA hta; apply hta; intro TB htb; apply htb; intro TC htc; apply htc; intro TD htd; apply htd; intro uniform rest; apply rest; intro swp rest; apply rest; intro swn rest; apply rest; intro twop rest; apply rest; intro twon ds
  have h:0<F:=Eq.mpr (congrArg (fun x=>0<x) (uniformDen uniform)) (facPos _)
  have hn:n<n.succ:=Nat.lt_succ_self _
  have e:=ds n (get A B n) (get C D n) (get TA TB n) (get TC TD n) (nleTo hn) (cellRead _ _ _) (cellRead _ _ _) (cellRead _ _ _) (cellRead _ _ _)
  apply no; unfold doubleSignRhs cleanSignedBern
  rw [uniformBase cert uniform n hn,oneSwap h hn swp swn,oneSwap h hn twop twon,nleft e,nright e]
end Peanlib.FaulhaberDoubleSignSupport
#print axioms Peanlib.FaulhaberDoubleSignSupport.oneSwap
#print axioms Peanlib.FaulhaberDoubleSignSupport.exactFromPA
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `bernoulli'_eq_bernoulli
  let proof := `Peanlib.FaulhaberDoubleSignSupport.exactFromPA
  let some (.thmInfo raw) := env.find? source | throwError "missing raw theorem"
  let some (.thmInfo saved) := env.find? proof | throwError "missing saved"
  let t := match saved.type with | .forallE _ _ (.forallE _ _ tail _) _ => tail | _ => .sort .zero
  let .ok ok := Kernel.isDefEq env {} raw.type t | throwError "kernel defeq error"
  logInfo m!"actual all-index double sign original type: {ok}"
