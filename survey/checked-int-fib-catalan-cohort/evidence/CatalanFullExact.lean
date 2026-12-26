import CatalanFullReplay
import CatalanTransport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 256000000
set_option maxRecDepth 32768
namespace Peanlib.CatalanFullExact
open Peanlib.IntFib Peanlib.IntFibRec Peanlib.IntFibRecPort Peanlib.IntCassini Peanlib.FibDetInterpret Peanlib.CatalanTransport Peanlib.ENatPowCompare Peanlib.SignedEncoding Peanlib.ZModInt
abbrev N (n:Nat) : Code := ⟨n,0⟩
abbrev S (a b:Code) : Code := rawAdd a (rawNeg b)
abbrev D (p n:Nat) : Code := S (rawMul (N (fibNat p)) (N (fibNat n.succ))) (rawMul (N (fibNat p.succ)) (N (fibNat n)))
abbrev lhsCode (p n r s:Nat) : Code := S (rawMul (D (p+r) (n+s)) (D (p+r) (n+s))) (rawMul (D p n) (D (p+r+r) (n+s+s)))
abbrev rhsCode (r s:Nat) : Code := rawMul (D r s) (D r s)

def lhsValue (p n r s:Nat) : Int := detVal (p+r) (n+s)*detVal (p+r) (n+s)-detVal p n*detVal (p+r+r) (n+s+s)
def rhsValue (r s:Nat) : Int := detVal r s*detVal r s

theorem decodeN (n:Nat) : decode (N n)=Int.ofNat n := Peanis.Analysis.Difference.pos n
theorem decodeD (p n:Nat) : decode (D p n)=detVal p n := by
  unfold D S detVal
  simp only [rawAdd_correct,rawMul_correct,rawNeg_correct,decodeN]
  rfl
theorem decodeLhs (p n r s:Nat) : decode (lhsCode p n r s)=lhsValue p n r s := by
  unfold lhsCode S lhsValue
  simp only [rawAdd_correct,rawMul_correct,rawNeg_correct,decodeN,detVal]
  rfl
theorem decodeRhs (r s:Nat) : decode (rhsCode r s)=rhsValue r s := by
  exact (rawMul_correct (D r s) (D r s)).trans (congrArg₂ Int.mul (decodeD r s) (decodeD r s))

theorem graphValue (p n r s:Nat) :
    (Even (Int.ofNat p) → Even (Int.ofNat n) → lhsValue p n r s=rhsValue r s) ∧
    (Even (Int.ofNat p) → ¬Even (Int.ofNat n) → lhsValue p n r s= -rhsValue r s) ∧
    (¬Even (Int.ofNat p) → Even (Int.ofNat n) → lhsValue p n r s= -rhsValue r s) ∧
    (¬Even (Int.ofNat p) → ¬Even (Int.ofNat n) → lhsValue p n r s=rhsValue r s) := by
  have H:=CatalanFullPA.Replay.exportedNegative p n r s
    (fibNat p) (fibNat p.succ) (fibNat n) (fibNat n.succ)
    (fibNat r) (fibNat r.succ) (fibNat s) (fibNat s.succ)
    (fibNat (p+r)) (fibNat (p+r).succ) (fibNat (n+s)) (fibNat (n+s).succ)
    (fibNat (p+r+r)) (fibNat (p+r+r).succ) (fibNat (n+s+s)) (fibNat (n+s+s).succ)
    (fibReal p) (fibReal p.succ) (fibReal n) (fibReal n.succ)
    (fibReal r) (fibReal r.succ) (fibReal s) (fibReal s.succ)
    (fibReal (p+r)) (fibReal (p+r).succ) (fibReal (n+s)) (fibReal (n+s).succ)
    (fibReal (p+r+r)) (fibReal (p+r+r).succ) (fibReal (n+s+s)) (fibReal (n+s+s).succ)
  have pos (e:Eqv (lhsCode p n r s) (rhsCode r s)) : lhsValue p n r s=rhsValue r s :=
    (decodeLhs _ _ _ _).symm.trans (((eqv_iff _ _).mp e).trans (decodeRhs _ _))
  have neg (e:Eqv (lhsCode p n r s) (rawNeg (rhsCode r s))) : lhsValue p n r s= -rhsValue r s :=
    (decodeLhs _ _ _ _).symm.trans (((eqv_iff _ _).mp e).trans ((rawNeg_correct _).trans (congrArg Int.neg (decodeRhs _ _))))
  refine ⟨?_,?_,?_,?_⟩
  · intro pE nE
    apply pos
    unfold Eqv
    apply Decidable.byContradiction
    intro no
    exact H (fun f _=>no (f ((nEvenIff p).mpr ((castEven p).mp pE)) ((nEvenIff n).mpr ((castEven n).mp nE))))
  · intro pE nO
    apply neg
    unfold Eqv
    apply Decidable.byContradiction
    intro no
    exact H (fun _ rest=>rest (fun f _=>no (f ((nEvenIff p).mpr ((castEven p).mp pE)) (fun e=>nO ((castEven n).mpr ((nEvenIff n).mp e))))))
  · intro pO nE
    apply neg
    unfold Eqv
    apply Decidable.byContradiction
    intro no
    exact H (fun _ rest=>rest (fun _ rest=>rest (fun f _=>no (f (fun e=>pO ((castEven p).mpr ((nEvenIff p).mp e))) ((nEvenIff n).mpr ((castEven n).mp nE))))))
  · intro pO nO
    apply pos
    unfold Eqv
    apply Decidable.byContradiction
    intro no
    exact H (fun _ rest=>rest (fun _ rest=>rest (fun _ f=>no (f (fun e=>pO ((castEven p).mpr ((nEvenIff p).mp e))) (fun e=>nO ((castEven n).mpr ((nEvenIff n).mp e)))))))

theorem oneMul (v:Int) : 1*v=v := (intMulCommXCF 1 v).trans (intMulOneCF v)
theorem negOneMul (v:Int) : (-1)*v= -v := (intNegMulXCF 1 v).trans (congrArg Int.neg (oneMul v))

theorem exact (x a:Int) : Int.pow (iFib (x+a)) 2-iFib x*iFib (x+2*a)=Int.pow (-1) x.natAbs*Int.pow (iFib a) 2 := by
  let p:=(encode x).pos;let n:=(encode x).neg;let r:=(encode a).pos;let s:=(encode a).neg
  have hx:Int.ofNat p-Int.ofNat n=x := encodeDiff x
  have ha:Int.ofNat r-Int.ofNat s=a := encodeDiff a
  have hsum:Int.ofNat (p+r)-Int.ofNat (n+s)=x+a := encodeSum x a
  have hdouble:Int.ofNat (p+r+r)-Int.ofNat (n+s+s)=x+2*a := encodeDoubleSum x a
  have l : lhsValue p n r s=iFib (x+a)*iFib (x+a)-iFib x*iFib (x+2*a) := by
    unfold lhsValue
    rw [detSq (p+r) (n+s),detProduct p n r s,hx,hsum,hdouble]
  have g : rhsValue r s=iFib a*iFib a := by
    unfold rhsValue
    rw [detSq r s,ha]
  have cert:=graphValue p n r s
  simp only [squareCF]
  rw [←l,←g]
  cases cleanDecEven (Int.ofNat p) with
  | isTrue hp =>
    cases cleanDecEven (Int.ofNat n) with
    | isTrue hn =>
      have e:= (absEven x).mpr ⟨hp,hn⟩
      rw [powEven _ e,oneMul]
      exact cert.1 hp hn
    | isFalse hn =>
      have e:¬Even (Int.ofNat x.natAbs) := fun h=>hn ((absEven x).mp h).2
      rw [powOdd _ e,negOneMul]
      exact cert.2.1 hp hn
  | isFalse hp =>
    cases cleanDecEven (Int.ofNat n) with
    | isTrue hn =>
      have e:¬Even (Int.ofNat x.natAbs) := fun h=>hp ((absEven x).mp h).1
      rw [powOdd _ e,negOneMul]
      exact cert.2.2.1 hp hn
    | isFalse hn => exact False.elim (noBothOdd x hp hn)
end Peanlib.CatalanFullExact
#print axioms Peanlib.CatalanFullExact.decodeN
#print axioms Peanlib.CatalanFullExact.decodeD
#print axioms Peanlib.CatalanFullExact.decodeLhs
#print axioms Peanlib.CatalanFullExact.decodeRhs
#print axioms Peanlib.CatalanFullExact.graphValue
#print axioms Peanlib.CatalanFullExact.exact
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let a ← getConstInfo ``Int.fib_add_sq_sub_fib_mul_fib_add_two_mul
  let b ← getConstInfo ``Peanlib.CatalanFullExact.exact
  let .ok true := Kernel.isDefEq (← getEnv) {} a.type b.type | throwError "actual source mismatch: {a.type} vs {b.type}"
  unless (← collectAxioms ``Peanlib.CatalanFullExact.exact).isEmpty do throwError "saved theorem axioms"
  logInfo "exact full PA zero-axiom: Int.fib_add_sq_sub_fib_mul_fib_add_two_mul"
