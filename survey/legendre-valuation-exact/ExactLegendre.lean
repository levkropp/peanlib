import ExactDigitTelescope
import ValMulPAExact
import ValDivPAExact
import ValOnePAExact
import Mathlib.NumberTheory.Padics.PadicVal.Basic
namespace Peanlib.LegendreExact
open Peanlib.ScopeListSum Peanlib.DigitTelescopeExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev cleanPrime := ValMulPA.MathlibView.prime
abbrev cleanFac := ValMulPA.Compare.facNat
abbrev cleanVal := ValMulPA.ValuationView.padicValNat

-- Separately namespace-isolated clean computations are kernel-defeq but
-- elaborator transparency may refuse unfolding their well-founded recursors.
-- Save a stock kernel checked clean-type theorem with the exact original
-- audited proof constant as its value, never using a source theorem.
open Lean Elab Command in
run_cmd liftTermElabM do
  let t ← Elab.Term.elabType (← `(∀ {p:Nat} (n:Nat) [hp:Fact (cleanPrime p)],
    cleanVal p (cleanFac (p*(n/p)))=cleanVal p (cleanFac n)))
  let t ← instantiateMVars t
  addDecl (.thmDecl {name := `Peanlib.LegendreExact.divUnified, levelParams := [], type := t, value := mkConst `ValDivPA.StructuralExtra.exact})
  let u ← Elab.Term.elabType (← `(∀ p:Nat, cleanVal p 1=0))
  let u ← instantiateMVars u
  addDecl (.thmDecl {name := `Peanlib.LegendreExact.oneUnified, levelParams := [], type := u, value := mkConst `ValOnePA.StructuralExtra.exact})

theorem primeLower (p:Nat) (hp:Fact (cleanPrime p)) : 1<p :=
  ((ValMulPA.MathlibView.primeIff p).mpr hp.out).1

theorem valuationStep (p:Nat) (hp:Fact (cleanPrime p)) (n:Nat) :
    cleanVal p (cleanFac n)=cleanVal p (cleanFac (n/p))+n/p := by
  exact (@divUnified p n hp).symm.trans (@ValMulPA.StructuralExtra.exact p (n/p) hp)

theorem qsumShift (p n i:Nat) : qsum p n (i+1)=qsum p (n/p) i+n/p := by
  induction i with
  | zero=>rfl
  | succ i ih=>
    change qsum p n (i+1)+quotientScan p n (i+2)=qsum p (n/p) i+quotientScan p (n/p) (i+1)+n/p
    calc
      _=(qsum p (n/p) i+n/p)+quotientScan p (n/p) (i+1):=
        congrArg₂ Nat.add ih (quotientShift p n (i+1))
      _=qsum p (n/p) i+(n/p+quotientScan p (n/p) (i+1)):=Nat.add_assoc _ _ _
      _=qsum p (n/p) i+(quotientScan p (n/p) (i+1)+n/p):=congrArg (qsum p (n/p) i+·) (Nat.add_comm _ _)
      _=qsum p (n/p) i+quotientScan p (n/p) (i+1)+n/p:=(Nat.add_assoc _ _ _).symm

theorem valQsum (p:Nat) (hp:Fact (cleanPrime p)) (n l:Nat) (h:quotientScan p n l=0) :
    cleanVal p (cleanFac n)=qsum p n l := by
  induction l generalizing n with
  | zero=>
    change n=0 at h
    subst n
    exact oneUnified p
  | succ l ih=>
    have h':quotientScan p (n/p) l=0:=(quotientShift p n l).symm.trans h
    exact (valuationStep p hp n).trans ((congrArg (·+n/p) (ih (n/p) h')).trans (qsumShift p n l).symm)

theorem legendreSumEq {p:Nat} [hp:Fact (cleanPrime p)] (n:Nat) :
    (p-1)*cleanVal p (cleanFac n)+sumNat (cleanDigits p n)=n := by
  have h:=primeLower p hp
  cases p with
  | zero=>exact False.elim (Nat.not_lt_zero _ h)
  | succ p=>cases p with
    | zero=>exact False.elim (Nat.lt_irrefl 1 h)
    | succ p=>
      let b:=p+2
      have v:=valQsum b hp n (cleanDigits b n).length (quotientEnd b n h)
      have t:=telescope (p+1) n (Nat.succ_le_succ (Nat.zero_le p))
      exact (congrArg (fun x=>(p+1)*x+sumNat (cleanDigits b n)) v).trans t

theorem sub_one_mul_padicValNat_factorial {p:Nat} [hp:Fact (cleanPrime p)] (n:Nat) :
    (p-1)*cleanVal p (cleanFac n)=n-sumNat (cleanDigits p n) :=
  readSub ((Nat.add_comm _ _).trans (legendreSumEq n))

theorem sumZeroImp (p:Nat) (hp:1<p) (n:Nat) (h:sumNat (cleanDigits p n)=0) : n=0 := by
  induction n using Nat.strongRecOn with
  | ind n ih=>
    by_cases z:n=0
    · exact z
    · have hn:=Nat.pos_of_ne_zero z
      have step:=cleanDigitsStepEq hp hn
      have e:n%p+sumNat (cleanDigits p (n/p))=0:=(congrArg sumNat step).symm.trans h
      have rem0:=Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right (n%p) _) (Nat.le_of_eq e))
      have tail0:=Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left (sumNat (cleanDigits p (n/p))) _) (Nat.le_of_eq e))
      have q0:=ih (n/p) (digitDecrease hp hn) tail0
      have divEq:=splitNat (Nat.lt_trans (Nat.succ_pos 0) hp) n
      exact divEq.symm.trans (congrArg₂ Nat.add ((congrArg (p*·) q0).trans (Nat.mul_zero p)) rem0)

theorem sub_one_mul_padicValNat_factorial_lt_of_ne_zero (p:Nat) [hp:Fact (cleanPrime p)] {n:Nat} (hn:n≠0) :
    (p-1)*cleanVal p (cleanFac n)<n := by
  have sumPos:0<sumNat (cleanDigits p n):=Nat.pos_of_ne_zero (fun h=>hn (sumZeroImp p (primeLower p hp) n h))
  have h:=Nat.add_lt_add_left sumPos ((p-1)*cleanVal p (cleanFac n))
  rw [Nat.add_zero] at h
  exact Nat.lt_of_lt_of_le h (Nat.le_of_eq (legendreSumEq n))

def cleanIcoSum (p n b:Nat) := sumNat ((List.range' 1 (b-1)).map (fun i=>n/Nat.pow p i))
theorem rangeShiftMap (a k:Nat) : List.range' (a+1) k=(List.range' a k).map Nat.succ := by
  induction k generalizing a with
  | zero=>rfl
  | succ k ih=>exact congrArg (List.cons (a+1)) (ih (a+1))
theorem mapComposeCF (f g:Nat→Nat) (l:List Nat) : (l.map f).map g=l.map (fun x=>g (f x)) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons (g (f a))) ih
theorem icoSumRange (p n b:Nat) : cleanIcoSum p n b=cleanRangeSum p n (b-1) := by
  unfold cleanIcoSum cleanRangeSum
  rw [rangeCF (b-1),rangeShiftMap 0 (b-1),mapComposeCF]

theorem powMonoCF (p:Nat) (hp:1≤p) {i j:Nat} (h:i≤j) : Nat.pow p i≤Nat.pow p j := by
  induction h with
  | refl=>exact Nat.le_refl _
  | step h ih=>exact Nat.le_trans ih (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hp))

theorem divZeroOfLtCF (n m:Nat) (hm:0<m) (h:n<m) : n/m=0 := by
  by_cases z:n/m=0
  · exact z
  · have q:1≤n/m:=Nat.pos_of_ne_zero z
    have e:=splitNat hm n
    have lb:m≤m*(n/m):=Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left m q)
    have contradiction:m≤n:=Nat.le_trans lb (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e))
    exact False.elim (Nat.not_le_of_lt h contradiction)

theorem quotientAtLogBound (p n b:Nat) (hp:1<p) (h:DigitLenPA.Compare.floorLog p n<b) :
    quotientScan p n b=0 := by
  have bp:=Nat.lt_trans (Nat.succ_pos 0) hp
  rw [quotPowCF p n bp b]
  by_cases z:n=0
  · subst n;exact zeroDivCF _ (powPosCF p bp b)
  · have hi:= (DigitLenPA.Compare.floorBounds hp (Nat.pos_of_ne_zero z)).2
    have e:Nat.pow p (DigitLenPA.Compare.floorLog p n).succ≤Nat.pow p b:=powMonoCF p (Nat.le_of_lt hp) h
    exact divZeroOfLtCF n _ (powPosCF p bp b) (Nat.lt_of_lt_of_le hi e)

theorem padicValNat_factorial {p n b:Nat} [hp:Fact (cleanPrime p)] (hnb:DigitLenPA.Compare.floorLog p n<b) :
    cleanVal p (cleanFac n)=cleanIcoSum p n b := by
  have hp1:=primeLower p hp
  have bp:=Nat.lt_trans (Nat.succ_pos 0) hp1
  have terminal:=quotientAtLogBound p n b hp1 hnb
  have eqv:=valQsum p hp n b terminal
  cases b with
  | zero=>exact False.elim (Nat.not_lt_zero _ hnb)
  | succ b=>
    have e:qsum p n (b+1)=qsum p n b:=(congrArg (qsum p n b+·) terminal).trans (Nat.add_zero _)
    exact eqv.trans (e.trans ((qsumRangeCF p n bp b).trans (icoSumRange p n (b+1)).symm))

end Peanlib.LegendreExact
#print axioms Peanlib.LegendreExact.valQsum
#print axioms Peanlib.LegendreExact.sub_one_mul_padicValNat_factorial
#print axioms Peanlib.LegendreExact.sub_one_mul_padicValNat_factorial_lt_of_ne_zero
#print axioms Peanlib.LegendreExact.padicValNat_factorial
