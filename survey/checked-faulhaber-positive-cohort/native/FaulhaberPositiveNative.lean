import FaulhaberNativeExactSupport
namespace Peanlib.FaulhaberPositiveNative
open Peanlib.FaulhaberGraph Peanlib.FaulhaberNativeSupport Peanlib.FaulhaberNativeExactSupport Peanlib.BernGraph Peanlib.BernRational Peanlib.BernInterpret Peanlib.BernoulliMirror Peanlib.BernRecExactSupport Peanlib.BernConvSupport
open Peanlib.RatCoreBridge Peanlib.RatAdditionBridge Peanlib.RatProductBridge Peanlib.RatDivisionBridge Peanlib.RatSignedNormalizeBridge Peanlib.RatSignedFractionSupport Peanlib.RatPowerSupport
open RatCFPriorPeanis.Analysis.Difference
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
abbrev PositivePowerSum (p n z:Nat):Prop := Fold (fun i z=>Pow i.succ p z) n z
abbrev PositiveCert := ∀ p:Nat,NX fun F=>NX fun A=>NX fun B=>NX fun C=>NX fun D=>NC (Uniform p.succ F A B C D)
  (∀ n:Nat,NX fun X=>NX fun Y=>NX fun S=>NC (Poly A B p.succ n p.succ X) (NC (Poly C D p.succ n p.succ Y) (NC (PositivePowerSum p n S) (X=Y+(p.succ*F)*S))))
def cleanIcoL (n p:Nat):Rat := ((List.range' 1 (n.succ-1)).map (fun k=>rpow pcPow (rnat k) p)).foldr (radd ac) rzero
def cleanIcoR (n p:Nat):Rat := cleanRange p.succ fun i=>
  rdiv pc (rmul pc (rmul pc (cleanBern i) (rnat (Nat.choose p.succ i))) (rpow pcPow (rnat n) (p.succ-i))) (radd ac (rnat p) rone)
theorem shiftedPowerVal {p n z:Nat}(h:PositivePowerSum p n z):z=sumTo (fun i=>Nat.pow i.succ p) n := foldVal (fun _ _ h=>powVal h) h
theorem rangePrimeSnoc (a n:Nat):List.range' a n.succ=List.range' a n++[a+n] := by
  induction n generalizing a with
  | zero=>rfl
  | succ n ih=>
    change a::List.range' (a+1) n.succ=(a::List.range' (a+1) n)++[a+n.succ]
    rw [ih]
    have e:a+1+n=a+n.succ := by rw [Nat.add_assoc,Nat.add_comm 1 n]
    rw [e]; rfl
theorem appendAssoc {α:Type}(xs ys zs:List α): (xs++ys)++zs=xs++(ys++zs) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>exact congrArg (List.cons x) ih
theorem rangeLoop (n:Nat)(tail:List Nat):List.range.loop n tail=List.range' 0 n ++ tail := by
  induction n generalizing tail with
  | zero=>rfl
  | succ n ih=>
    change List.range.loop n (n::tail)=List.range' 0 n.succ ++ tail
    rw [ih,rangePrimeSnoc,Nat.zero_add]
    change List.range' 0 n ++ ([n]++tail) = (List.range' 0 n++[n])++tail
    exact (appendAssoc _ _ _).symm
theorem appNil {α:Type}(xs:List α):xs++[]=xs := by induction xs with | nil=>rfl | cons x xs ih=>exact congrArg (List.cons x) ih
theorem rangeEqPrime (n:Nat):List.range n=List.range' 0 n := (rangeLoop n []).trans (appNil _)
theorem mapSuccRangePrime (a n:Nat):(List.range' a n).map Nat.succ=List.range' a.succ n := by
  induction n generalizing a with
  | zero=>rfl
  | succ n ih=>change a.succ::(List.range' (a+1) n).map Nat.succ=a.succ::List.range' (a.succ+1) n
               exact congrArg (List.cons a.succ) (ih (a+1))
theorem rangeSucc (n:Nat):(List.range n).map Nat.succ=List.range' 1 n := (congrArg (List.map Nat.succ) (rangeEqPrime n)).trans (mapSuccRangePrime 0 n)
theorem icoRange (n p:Nat):cleanIcoL n p=cleanRange n (fun i=>rpow pcPow (rnat i.succ) p) := by
  unfold cleanIcoL cleanRange
  change ((List.range' 1 n).map _).foldr _ _=((List.range n).map _).foldr _ _
  rw [mapComp Nat.succ (fun k=>rpow pcPow (rnat k) p),rangeSucc]
theorem positiveL (n p:Nat):cleanIcoL n p=rnat (sumTo (fun i=>Nat.pow i.succ p) n) := by
  rw [icoRange,← finRangeSum n (fun i=>rpow pcPow (rnat i.succ) p)]
  let f:=fun i:Fin n=>rpow pcPow (rnat i.val.succ) p
  change (((Fin.foldr.loop n (fun k xs=>k::xs) n (Nat.le_refl _) []).map f).foldr (radd ac) rzero)=_
  have h:∀ k:Fin n,k.val<n→f k=frac (value (Nat.pow k.val.succ p) 0) 1 := by
    intro k _; unfold f; rw [powNat,pos]; exact natFrac _
  have z : ((([]:List (Fin n)).map f).foldr (radd ac) rzero)=frac (value 0 0) 1 := (zeroNum _).symm
  rw [genFold n 1 (fun i=>Nat.pow i.succ p) (fun _=>0) f n (Nat.le_refl _) h [] 0 0 z,Nat.add_zero,Nat.add_zero,sumZeros,pos,oneFrac]; rfl
theorem uniformDen {m F A B C D:Nat}(h:Uniform m F A B C D):F=facNat m := by
  apply Decidable.byContradiction; intro no; apply h; intro a ha; apply ha; intro b hb; apply hb; intro c hc; apply hc; intro d hd; apply hd; intro _ rest; apply rest; intro _ rest; apply rest; intro _ rest; apply rest; intro hf _
  exact no (factVal hf)
theorem uniformBase (cert:Cert){m F A B C D:Nat}(h:Uniform m F A B C D)(i:Nat)(hi:i<m):cleanBern i=frac (value (get A B i) (get C D i)) F := by
  apply Decidable.byContradiction; intro no; apply h; intro a ha; apply ha; intro b hb; apply hb; intro c hc; apply hc; intro d hd; apply hd; intro valid rest; apply rest; intro bp rest; apply rest; intro bn rest; apply rest; intro hf _
  exact no (scaledBase cert hi valid bp bn hf)
theorem positiveTerm (cert:Cert){m F A B C D:Nat}(h:Uniform m F A B C D)(n i:Nat)(hi:i<m):
    rdiv pc (rmul pc (rmul pc (cleanBern i) (rnat (Nat.choose m i))) (rpow pcPow (rnat n) (m-i))) (rnat m)=
    frac (value (polyNative A B m n i) (polyNative C D m n i)) (F*m) := by
  rw [uniformBase cert h i hi,chooseNative,powNat,mulFracNatRight,mulFracNatRight,divFracNat]; rfl
theorem positiveRH (cert:Cert){m F A B C D:Nat}(h:Uniform m F A B C D)(n:Nat):
    cleanRange m (fun i=>rdiv pc (rmul pc (rmul pc (cleanBern i) (rnat (Nat.choose m i))) (rpow pcPow (rnat n) (m-i))) (rnat m))=
    frac (value (sumTo (polyNative A B m n) m) (sumTo (polyNative C D m n) m)) (F*m) := by
  let f:=fun k:Nat=>rdiv pc (rmul pc (rmul pc (cleanBern k) (rnat (Nat.choose m k))) (rpow pcPow (rnat n) (m-k))) (rnat m)
  rw [← finRangeSum m f]
  change (((Fin.foldr.loop m (fun k xs=>k::xs) m (Nat.le_refl _) []).map (fun k:Fin m=>f k.val)).foldr (radd ac) rzero)=_
  have hp:∀ k:Fin m,k.val<m→ f k.val=frac (value (polyNative A B m n k.val) (polyNative C D m n k.val)) (F*m) := fun k hk=>positiveTerm cert h n k.val hk
  have z : ((([]:List (Fin m)).map (fun k:Fin m=>f k.val)).foldr (radd ac) rzero)=frac (value 0 0) (F*m) := (zeroNum _).symm
  rw [genFold m (F*m) (polyNative A B m n) (polyNative C D m n) (fun k:Fin m=>f k.val) m (Nat.le_refl _) hp [] 0 0 z,Nat.add_zero,Nat.add_zero]
theorem exactFromPositivePA (cert:Cert)(faul:PositiveCert)(n p:Nat):cleanIcoL n p=cleanIcoR n p := by
  apply Decidable.byContradiction; intro no; apply faul p
  intro F hF; apply hF; intro A hA; apply hA; intro B hB; apply hB; intro C hC; apply hC; intro D hD; apply hD; intro uniform rest
  apply rest n; intro X hX; apply hX; intro Y hY; apply hY; intro S hS; apply hS; intro hp rest; apply rest; intro hn rest; apply rest; intro hpow eqn
  apply no
  have e1:=polyVal hp; have e2:=polyVal hn; have e3:=shiftedPowerVal hpow
  unfold cleanIcoR
  rw [ratNatSucc,positiveL,positiveRH cert uniform,← e1,← e2,← e3]
  exact (scaleFinal (Nat.succ_pos _) (Eq.mpr (congrArg (fun v=>0<v) (uniformDen uniform)) (facPos _)) eqn).symm
end Peanlib.FaulhaberPositiveNative
#print axioms Peanlib.FaulhaberPositiveNative.rangeEqPrime
#print axioms Peanlib.FaulhaberPositiveNative.rangeSucc
#print axioms Peanlib.FaulhaberPositiveNative.positiveL
#print axioms Peanlib.FaulhaberPositiveNative.positiveRH
#print axioms Peanlib.FaulhaberPositiveNative.exactFromPositivePA
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw):=env.find? `sum_Ico_pow | throwError "missing raw theorem"
  let some (.thmInfo saved):=env.find? `Peanlib.FaulhaberPositiveNative.exactFromPositivePA | throwError "missing saved type"
  let t := match saved.type with | .forallE _ _ (.forallE _ _ tail _) _ => tail | _ => .sort .zero
  let .ok true := Kernel.isDefEq env {} raw.type t | throwError "full original type not kernel-defeq: {← ppExpr raw.type} vs {← ppExpr t}"
  logInfo "actual sum_Ico_pow original type kernel-defeq"
