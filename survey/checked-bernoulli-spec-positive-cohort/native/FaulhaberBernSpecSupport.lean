import FaulhaberPositiveNative
import FaulhaberSignedSumSupport
namespace Peanlib.FaulhaberBernSpecSupport
open Peanlib.FaulhaberGraph Peanlib.FaulhaberNativeSupport Peanlib.FaulhaberNativeExactSupport Peanlib.FaulhaberPositiveNative Peanlib.FaulhaberSignedSumSupport
open Peanlib.BernGraph Peanlib.BernRational Peanlib.BernInterpret Peanlib.BernoulliMirror Peanlib.BernRecExactSupport Peanlib.BernConvSupport
open Peanlib.RatCoreBridge Peanlib.RatAdditionBridge Peanlib.RatProductBridge Peanlib.RatDivisionBridge Peanlib.RatSignedNormalizeBridge Peanlib.RatSignedFractionSupport
open RatCFPriorPeanis.Analysis.Difference
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
abbrev SpecCoefficients (n:Nat):Prop := ∀ i:Nat,NL i n→NX fun k=>NX fun a=>NX fun b=>NX fun c=>NC (Sub n i k) (NC (Choose n i a) (NC (Choose n k b) (NC (Choose n.succ i c) (k.succ*c=n.succ*b))))
abbrev PositiveSpecCert := ∀ n:Nat,NX fun F=>NX fun A=>NX fun B=>NX fun C=>NX fun D=>NX fun X=>NX fun Y=>NC (Uniform n.succ F A B C D) (NC (USum A B n.succ n.succ X) (NC (USum C D n.succ n.succ Y) (NC (X=Y+n.succ*F) (SpecCoefficients n))))
abbrev SignedSpecCert := ∀ n:Nat,NX fun F=>NX fun A=>NX fun B=>NX fun C=>NX fun D=>NX fun X=>NX fun Y=>NC (SignedUniform n.succ F A B C D) (NC (USum A B n.succ n.succ X) (NC (USum C D n.succ n.succ Y) (NC (NC (n.succ=1→X=Y+F) ((n.succ=1→False)→X=Y)) (SpecCoefficients n))))
def specCoeffNative (n i:Nat):Rat := rdiv pc (rnat (Nat.choose n (n-i))) (radd ac (rsub ac (rnat n) (rnat i)) rone)
def specTerm (n i:Nat)(b:Rat):Rat := rmul pc (specCoeffNative n i) b
def antiTerm (k:Nat×Nat)(b:Rat):Rat := rmul pc (rdiv pc (rnat (Nat.choose (k.1+k.2) k.2)) (radd ac (rnat k.2) rone)) b
def cleanSpec (n:Nat)(b:Nat→Rat):Rat := cleanRange n.succ (fun i=>specTerm n i (b i))
def cleanAnti (n:Nat)(b:Nat→Rat):Rat := ((List.Nat.antidiagonal n).map (fun k=>antiTerm k (b k.1))).foldr (radd ac) rzero
def cleanSpecPrime (n:Nat):Rat := cleanSpec n cleanBern
def cleanAntiPrime (n:Nat):Rat := cleanAnti n cleanBern
def cleanAntiSigned (n:Nat):Rat := cleanAnti n cleanSignedBern
def cleanAntiSignedTarget (n:Nat):Rat := if n=0 then rnat 1 else rzero
theorem coeffRel {n:Nat}(h:SpecCoefficients n)(i:Nat)(hi:i≤n):
    (n-i+1)*chooseNat n.succ i=n.succ*chooseNat n (n-i) := by
  apply Decidable.byContradiction; intro no
  apply h i (nleTo hi); intro k hk; apply hk; intro a ha; apply ha; intro b hb; apply hb; intro c hc; apply hc; intro hs rest
  apply rest; intro _ rest; apply rest; intro cb rest; apply rest; intro cc e
  have e0:k=n-i := (Peanlib.Compare.nsubIff n i k).mp hs
  exact no (by rw [←e0,←chooseVal cb,←chooseVal cc];exact e)
theorem coeffNative {n:Nat}(h:SpecCoefficients n)(i:Nat)(hi:i≤n):specCoeffNative n i=frac (Int.ofNat (chooseNat n.succ i)) n.succ := by
  unfold specCoeffNative
  rw [subNatAddOne n i hi,natFrac (Nat.choose n (n-i)),natFrac (n-i+1),divRaw pc cross]
  change divSigned (Int.mul (Int.ofNat (Nat.choose n (n-i))) 1) (Int.mul 1 (Int.ofNat (n-i+1))) = _
  rw [intMulOne,intMulComm 1,intMulOne,chooseNative]
  apply divEqCross cross (natNZ (Nat.succ_pos _)) (natNZ (Nat.succ_pos _))
  change Int.mul (Int.ofNat (chooseNat n (n-i))) (Int.ofNat n.succ)=Int.mul (Int.ofNat (chooseNat n.succ i)) (Int.ofNat (n-i+1))
  apply congrArg Int.ofNat
  rw [Nat.mul_comm (chooseNat n (n-i)),Nat.mul_comm (chooseNat n.succ i)]
  exact (coeffRel h i hi).symm
theorem specTermCoord {n F p q i:Nat}{b:Rat}(h:SpecCoefficients n)(hi:i≤n)(hb:b=frac (value p q) F):
    specTerm n i b=frac (value (chooseNat n.succ i*p) (chooseNat n.succ i*q)) (n.succ*F) := by
  unfold specTerm
  rw [coeffNative h i hi,hb,mulRaw pc cross]
  change frac (Int.mul (Int.ofNat (chooseNat n.succ i)) (value p q)) (n.succ*F)=_
  exact congrArg (fun z=>frac z (n.succ*F)) ((intMulComm _ _).trans ((scale (chooseNat n.succ i) p q).symm.trans (congrArg₂ value (Nat.mul_comm p _) (Nat.mul_comm q _))))
theorem antiTermEq (n i:Nat)(b:Rat)(hi:i≤n):antiTerm (i,n-i) b=specTerm n i b := by
  unfold antiTerm specTerm specCoeffNative
  rw [Peanlib.Compare.addSub hi,subNatAddOne n i hi,ratNatSucc]
theorem mapCompose {α β γ:Type}(f:β→γ)(g:α→β)(xs:List α): (xs.map g).map f=xs.map (fun x=>f (g x)) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>exact congrArg (List.cons (f (g x))) ih
theorem antiRange (n:Nat)(b:Nat→Rat):cleanAnti n b=cleanRange n.succ (fun i=>antiTerm (i,n-i) (b i)) := by
  unfold cleanAnti List.Nat.antidiagonal cleanRange
  rw [mapCompose]
theorem specFold {n F A B C D:Nat}(b:Nat→Rat)(h:SpecCoefficients n)
    (hb:∀ i,i≤n→b i=frac (value (get A B i) (get C D i)) F):
    cleanSpec n b=frac (value (sumTo (unative A B n.succ) n.succ) (sumTo (unative C D n.succ) n.succ)) (n.succ*F) := by
  unfold cleanSpec
  let f:=fun i:Nat=>specTerm n i (b i)
  rw [← finRangeSum n.succ f]
  change (((Fin.foldr.loop n.succ (fun k xs=>k::xs) n.succ (Nat.le_refl _) []).map (fun k:Fin n.succ=>f k.val)).foldr (radd ac) rzero)=_
  have hp:∀ k:Fin n.succ,k.val<n.succ→f k.val=frac (value (unative A B n.succ k.val) (unative C D n.succ k.val)) (n.succ*F) := fun k hk=>specTermCoord h (Nat.le_of_lt_succ hk) (hb k.val (Nat.le_of_lt_succ hk))
  have z: ((([]:List (Fin n.succ)).map (fun k:Fin n.succ=>f k.val)).foldr (radd ac) rzero)=frac (value 0 0) (n.succ*F) := (zeroNum _).symm
  rw [genFold n.succ (n.succ*F) (unative A B n.succ) (unative C D n.succ) (fun k:Fin n.succ=>f k.val) n.succ (Nat.le_refl _) hp [] 0 0 z,Nat.add_zero,Nat.add_zero]
theorem antiFold {n F A B C D:Nat}(b:Nat→Rat)(h:SpecCoefficients n)
    (hb:∀ i,i≤n→b i=frac (value (get A B i) (get C D i)) F):
    cleanAnti n b=frac (value (sumTo (unative A B n.succ) n.succ) (sumTo (unative C D n.succ) n.succ)) (n.succ*F) := by
  rw [antiRange]
  let f:=fun i:Nat=>antiTerm (i,n-i) (b i)
  rw [← finRangeSum n.succ f]
  change (((Fin.foldr.loop n.succ (fun k xs=>k::xs) n.succ (Nat.le_refl _) []).map (fun k:Fin n.succ=>f k.val)).foldr (radd ac) rzero)=_
  have hp:∀ k:Fin n.succ,k.val<n.succ→f k.val=frac (value (unative A B n.succ k.val) (unative C D n.succ k.val)) (n.succ*F) := by
    intro k hk;unfold f;rw [antiTermEq n k.val (b k.val) (Nat.le_of_lt_succ hk)];exact specTermCoord h (Nat.le_of_lt_succ hk) (hb k.val (Nat.le_of_lt_succ hk))
  have z: ((([]:List (Fin n.succ)).map (fun k:Fin n.succ=>f k.val)).foldr (radd ac) rzero)=frac (value 0 0) (n.succ*F) := (zeroNum _).symm
  rw [genFold n.succ (n.succ*F) (unative A B n.succ) (unative C D n.succ) (fun k:Fin n.succ=>f k.val) n.succ (Nat.le_refl _) hp [] 0 0 z,Nat.add_zero,Nat.add_zero]
theorem exactPositive (cert:Cert)(all:PositiveSpecCert)(n:Nat):cleanSpecPrime n=rnat 1 := by
  apply Decidable.byContradiction;intro no;apply all n
  intro F hF;apply hF;intro A hA;apply hA;intro B hB;apply hB;intro C hC;apply hC;intro D hD;apply hD;intro X hX;apply hX;intro Y hY;apply hY;intro uniform rest
  apply rest;intro hP rest;apply rest;intro hN rest;apply rest;intro eqn coeffs
  apply no
  unfold cleanSpecPrime
  rw [specFold cleanBern coeffs (fun i hi=>uniformBase cert uniform i (Nat.lt_succ_of_le hi)),←usumVal hP,←usumVal hN]
  exact eqFracOne (Nat.mul_pos (Nat.succ_pos _) (Eq.mpr (congrArg (fun v=>0<v) (uniformDen uniform)) (facPos _))) eqn
theorem exactAntiPositive (cert:Cert)(all:PositiveSpecCert)(n:Nat):cleanAntiPrime n=rnat 1 := by
  apply Decidable.byContradiction;intro no;apply all n
  intro F hF;apply hF;intro A hA;apply hA;intro B hB;apply hB;intro C hC;apply hC;intro D hD;apply hD;intro X hX;apply hX;intro Y hY;apply hY;intro uniform rest
  apply rest;intro hP rest;apply rest;intro hN rest;apply rest;intro eqn coeffs
  apply no
  unfold cleanAntiPrime
  rw [antiFold cleanBern coeffs (fun i hi=>uniformBase cert uniform i (Nat.lt_succ_of_le hi)),←usumVal hP,←usumVal hN]
  exact eqFracOne (Nat.mul_pos (Nat.succ_pos _) (Eq.mpr (congrArg (fun v=>0<v) (uniformDen uniform)) (facPos _))) eqn
theorem exactAntiSigned (cert:Cert)(all:SignedSpecCert)(n:Nat):cleanAntiSigned n=cleanAntiSignedTarget n := by
  apply Decidable.byContradiction;intro no;apply all n
  intro F hF;apply hF;intro A hA;apply hA;intro B hB;apply hB;intro C hC;apply hC;intro D hD;apply hD;intro X hX;apply hX;intro Y hY;apply hY;intro uniform rest
  apply rest;intro hP rest;apply rest;intro hN rest;apply rest;intro eqn coeffs
  apply no
  unfold cleanAntiSigned
  rw [antiFold cleanSignedBern coeffs (fun i hi=>signedBase cert uniform i (Nat.lt_succ_of_le hi)),←usumVal hP,←usumVal hN]
  unfold cleanAntiSignedTarget
  by_cases hn:n=0
  · rw [if_pos hn]
    have p:0<n.succ*F:=Nat.mul_pos (Nat.succ_pos _) (Eq.mpr (congrArg (fun v=>0<v) (signedUniformDen uniform)) (facPos _))
    apply eqFracOne p
    have e:n.succ=1:=congrArg Nat.succ hn
    rw [e,Nat.one_mul];exact nleft eqn e
  · rw [if_neg hn]
    exact eqFracZero (nright eqn (fun e=>hn (Nat.succ.inj e)))
end Peanlib.FaulhaberBernSpecSupport
#print axioms Peanlib.FaulhaberBernSpecSupport.coeffRel
#print axioms Peanlib.FaulhaberBernSpecSupport.exactPositive
#print axioms Peanlib.FaulhaberBernSpecSupport.exactAntiPositive
#print axioms Peanlib.FaulhaberBernSpecSupport.exactAntiSigned
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in #[(`bernoulli'_spec,`Peanlib.FaulhaberBernSpecSupport.exactPositive),(`bernoulli'_spec',`Peanlib.FaulhaberBernSpecSupport.exactAntiPositive),(`bernoulli_spec',`Peanlib.FaulhaberBernSpecSupport.exactAntiSigned)] do
    let some (.thmInfo raw):=env.find? source | throwError "missing raw theorem"
    let some (.thmInfo saved):=env.find? proof | throwError "missing saved"
    let t := match saved.type with | .forallE _ _ (.forallE _ _ tail _) _ => tail | _ => .sort .zero
    let .ok ok := Kernel.isDefEq env {} raw.type t | throwError "kernel defeq error"
    logInfo m!"actual spec original type {source}: {ok}"
