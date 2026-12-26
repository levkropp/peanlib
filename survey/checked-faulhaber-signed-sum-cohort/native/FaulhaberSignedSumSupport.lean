import FaulhaberNativeExactSupport
namespace Peanlib.FaulhaberSignedSumSupport
open Peanlib.FaulhaberGraph Peanlib.FaulhaberNativeSupport Peanlib.FaulhaberNativeExactSupport Peanlib.BernGraph Peanlib.BernRational Peanlib.BernInterpret Peanlib.BernoulliMirror Peanlib.BernRecExactSupport Peanlib.BernConvSupport
open Peanlib.RatCoreBridge Peanlib.RatAdditionBridge Peanlib.RatProductBridge Peanlib.RatDivisionBridge Peanlib.RatSignedNormalizeBridge Peanlib.RatSignedFractionSupport
open Peanlib.RatPowerSupport Peanlib.RatPowerCrossSupport RatCFPriorPeanis.Analysis.Difference
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
abbrev SignedSumCert := ∀ n:Nat,NX fun F=>NX fun A=>NX fun B=>NX fun C=>NX fun D=>NX fun X=>NX fun Y=>NC (SignedUniform n F A B C D) (NC (USum A B n n X) (NC (USum C D n n Y) (NC (n=1→X=Y+F) ((n=1→False)→X=Y))))
def cleanSumSigned (n:Nat):Rat := cleanRange n fun i=>rmul pc (rnat (Nat.choose n i)) (cleanSignedBern i)
def cleanSumSignedTarget (n:Nat):Rat := if n=1 then rnat 1 else rzero
def unative (a b n i:Nat):Nat := chooseNat n i*get a b i
theorem utermVal {a b n i z:Nat}(h:UTerm a b n i z):z=unative a b n i := by
  apply Decidable.byContradiction; intro no; apply h; intro x hx; apply hx; intro c hc; apply hc; intro he rest; apply rest; intro ce e
  exact no (e.trans (by rw [unative,cellValue he,chooseVal ce,Nat.mul_comm]))
theorem usumVal {a b n l z:Nat}(h:USum a b n l z):z=sumTo (unative a b n) l := foldVal (fun _ _ h=>utermVal h) h
theorem signedSumTerm (cert:Cert){n F A B C D:Nat}(h:SignedUniform n F A B C D)(i:Nat)(hi:i<n):
    rmul pc (rnat (Nat.choose n i)) (cleanSignedBern i)=frac (value (unative A B n i) (unative C D n i)) F := by
  rw [signedBase cert h i hi,chooseNative,mulNatFrac]; rfl
theorem signedSumFold (cert:Cert){n F A B C D:Nat}(h:SignedUniform n F A B C D):
    cleanSumSigned n=frac (value (sumTo (unative A B n) n) (sumTo (unative C D n) n)) F := by
  unfold cleanSumSigned
  let f:=fun i:Nat=>rmul pc (rnat (Nat.choose n i)) (cleanSignedBern i)
  rw [← finRangeSum n f]
  change (((Fin.foldr.loop n (fun k xs=>k::xs) n (Nat.le_refl _) []).map (fun k:Fin n=>f k.val)).foldr (radd ac) rzero)=_
  have hp:∀ k:Fin n,k.val<n→f k.val=frac (value (unative A B n k.val) (unative C D n k.val)) F := fun k hk=>signedSumTerm cert h k.val hk
  have z: ((([]:List (Fin n)).map (fun k:Fin n=>f k.val)).foldr (radd ac) rzero)=frac (value 0 0) F := (zeroNum _).symm
  rw [genFold n F (unative A B n) (unative C D n) (fun k:Fin n=>f k.val) n (Nat.le_refl _) hp [] 0 0 z,Nat.add_zero,Nat.add_zero]
theorem eqFracZero {F X Y:Nat}(e:X=Y):frac (value X Y) F=rzero := by
  have ev:value X Y=Int.ofNat 0 := ((RatCFPriorPeanis.Analysis.Difference.eq _ _ _ _).mpr (by rw [e])).trans (pos 0)
  rw [ev]; exact zeroNum _
theorem eqFracOne {F X Y:Nat}(h:0<F)(e:X=Y+F):frac (value X Y) F=rnat 1 := by
  have ev:value X Y=Int.ofNat F := ((RatCFPriorPeanis.Analysis.Difference.eq _ _ _ _).mpr (by rw [e,Nat.add_zero,Nat.add_comm])).trans (pos F)
  rw [ev,natFrac]
  apply divEqCross cross (natNZ h) (natNZ Nat.zero_lt_one)
  change Int.mul (Int.ofNat F) 1=Int.mul 1 (Int.ofNat F)
  exact intMulComm _ _
theorem exactFromPA (cert:Cert)(all:SignedSumCert)(n:Nat):cleanSumSigned n=cleanSumSignedTarget n := by
  apply Decidable.byContradiction; intro no; apply all n
  intro F hF; apply hF; intro A hA; apply hA; intro B hB; apply hB; intro C hC; apply hC; intro D hD; apply hD; intro X hX; apply hX; intro Y hY; apply hY; intro uniform rest
  apply rest; intro p rest; apply rest; intro q rest; apply rest; intro e1 e0
  apply no
  rw [signedSumFold cert uniform,← usumVal p,← usumVal q]
  unfold cleanSumSignedTarget
  by_cases h:n=1
  · rw [if_pos h];exact eqFracOne (Eq.mpr (congrArg (fun v=>0<v) (signedUniformDen uniform)) (facPos _)) (e1 h)
  · rw [if_neg h];exact eqFracZero (e0 h)
end Peanlib.FaulhaberSignedSumSupport
#print axioms Peanlib.FaulhaberSignedSumSupport.utermVal
#print axioms Peanlib.FaulhaberSignedSumSupport.signedSumFold
#print axioms Peanlib.FaulhaberSignedSumSupport.exactFromPA
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw):=env.find? `sum_bernoulli | throwError "missing raw theorem"
  let some (.thmInfo saved):=env.find? `Peanlib.FaulhaberSignedSumSupport.exactFromPA | throwError "missing saved"
  let t := match saved.type with | .forallE _ _ (.forallE _ _ tail _) _ => tail | _ => .sort .zero
  let .ok true := Kernel.isDefEq env {} raw.type t | throwError "exact source type mismatch: {← ppExpr raw.type} vs {← ppExpr t}"
  logInfo "actual sum_bernoulli original theorem kernel-defeq"
