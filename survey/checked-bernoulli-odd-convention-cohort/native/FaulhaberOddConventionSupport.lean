import FaulhaberOddSupport
namespace Peanlib.FaulhaberOddConventionSupport
open Peanlib.FaulhaberOddSupport Peanlib.BernoulliMirror Peanlib.BernGraph Peanlib.BernInterpret Peanlib.BernRational Peanlib.FaulhaberGraph Peanlib.FaulhaberNativeSupport Peanlib.FaulhaberPositiveNative Peanlib.FaulhaberSignedSumSupport
open Peanlib.RatCoreBridge Peanlib.RatAdditionBridge Peanlib.RatProductBridge Peanlib.RatSignedNormalizeBridge
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
abbrev Convention (m A B C D SA SB SC SD:Nat):Prop := ∀ i p q u w,NL i.succ m→(i=1→False)→Entry A B i p→Entry C D i q→Entry SA SB i u→Entry SC SD i w→NC (p=u) (q=w)
abbrev ConventionCert := ∀ m:Nat,NX fun F=>NX fun A=>NX fun B=>NX fun C=>NX fun D=>NX fun SA=>NX fun SB=>NX fun SC=>NX fun SD=>NC (Uniform m F A B C D) (NC (Swap A B C D m SA SB) (NC (Swap C D A B m SC SD) (NC (SignedConv SA SB SC SD m F) (NC (LowerOdd m A B C D) (Convention m A B C D SA SB SC SD)))))
theorem oddFromConvention (all:ConventionCert):OddCert := by
  intro m no
  apply all m
  intro F hf; apply hf; intro A ha; apply ha; intro B hb; apply hb; intro C hc; apply hc; intro D hd; apply hd; intro SA hsa; apply hsa; intro SB hsb; apply hsb; intro SC hsc; apply hsc; intro SD hsd; apply hsd; intro uniform rest; apply rest; intro swp rest; apply rest; intro swn rest; apply rest; intro conv rest; apply rest; intro low _
  apply no F; intro no; apply no A; intro no; apply no B; intro no; apply no C; intro no; apply no D; intro no
  exact no uniform low
theorem signedWitness {m F A B C D SA SB SC SD:Nat}(uni:Uniform m F A B C D)(sp:Swap A B C D m SA SB)(sn:Swap C D A B m SC SD)(sc:SignedConv SA SB SC SD m F):SignedUniform m F SA SB SC SD := by
  intro no; apply no A; intro no; apply no B; intro no; apply no C; intro no; apply no D; intro no; apply no uni; intro no; apply no sp; intro no; exact no sn sc
theorem exactConvention (cert:Cert)(all:ConventionCert){n:Nat}(hn:n≠1):cleanSignedBern n=cleanBern n := by
  apply Decidable.byContradiction; intro no; apply all n.succ
  intro F hf; apply hf; intro A ha; apply ha; intro B hb; apply hb; intro C hc; apply hc; intro D hd; apply hd; intro SA hsa; apply hsa; intro SB hsb; apply hsb; intro SC hsc; apply hsc; intro SD hsd; apply hsd; intro uniform rest; apply rest; intro swp rest; apply rest; intro swn rest; apply rest; intro sc rest; apply rest; intro low conv
  have h := conv n (get A B n) (get C D n) (get SA SB n) (get SC SD n) (nleTo (Nat.le_refl _)) hn (cellRead _ _ _) (cellRead _ _ _) (cellRead _ _ _) (cellRead _ _ _)
  apply no
  rw [signedBase cert (signedWitness uniform swp swn sc) n (Nat.lt_succ_self _),uniformBase cert uniform n (Nat.lt_succ_self _),←nleft h,←nright h]
theorem exactSignedOdd (cert:Cert)(all:ConventionCert){n:Nat}(h:cleanOdd n)(hlt:1<n):cleanSignedBern n=rzero := by
  rw [exactConvention cert all (fun e=>Nat.ne_of_lt hlt e.symm)]
  exact exactOdd cert (oddFromConvention all) h hlt
end Peanlib.FaulhaberOddConventionSupport
#print axioms Peanlib.FaulhaberOddConventionSupport.oddFromConvention
#print axioms Peanlib.FaulhaberOddConventionSupport.exactConvention
#print axioms Peanlib.FaulhaberOddConventionSupport.exactSignedOdd
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in #[(`bernoulli_eq_bernoulli'_of_ne_one,`Peanlib.FaulhaberOddConventionSupport.exactConvention),(`bernoulli_eq_zero_of_odd,`Peanlib.FaulhaberOddConventionSupport.exactSignedOdd)] do
    let some (.thmInfo raw) := env.find? source | throwError "missing raw theorem"
    let some (.thmInfo saved) := env.find? proof | throwError "missing saved"
    let t := match saved.type with | .forallE _ _ (.forallE _ _ tail _) _ => tail | _ => .sort .zero
    let .ok ok := Kernel.isDefEq env {} raw.type t | throwError "kernel defeq error"
    logInfo m!"actual full convention original type {source}: {ok}"
