import Mathlib.Data.Nat.Digits.Lemmas
import Lean.Elab.Command
import Lean.Util.CollectAxioms
namespace Peanis.Analysis.Difference
set_option backward.match.sparseCases false

abbrev value := Int.subNatNat

theorem pos (a : Nat) : value a 0 = Int.ofNat a :=
  Int.subNatNat_of_sub_eq_zero (Nat.zero_sub a)

theorem neg (a : Nat) : value 0 (a+1) = Int.negSucc a :=
  Int.subNatNat_of_sub_eq_succ rfl

theorem negative (a : Nat) : value 0 a = Int.negOfNat a := by
  cases a with
  | zero => rfl
  | succ n => exact neg n

theorem as_sub (a b : Nat) : value a b = (a : Int) - (b : Int) := by
  cases b with
  | zero => exact pos a
  | succ _ => rfl

theorem cancel (a b : Nat) : value (a+1) (b+1) = value a b := by
  unfold value Int.subNatNat
  rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

theorem cancel_right (a b c : Nat) : value (a+c) (b+c) = value a b := by
  induction c with
  | zero => rfl
  | succ c ih => exact (cancel (a+c) (b+c)).trans ih

private theorem balance {P : Nat → Nat → Prop}
    (positive : ∀ a, P a 0) (negative : ∀ b, P 0 (b+1))
    (step : ∀ a b, P a b → P (a+1) (b+1)) : ∀ a b, P a b := by
  intro a
  induction a with
  | zero => intro b; cases b with
    | zero => exact positive 0
    | succ b => exact negative b
  | succ a ih => intro b; cases b with
    | zero => exact positive _
    | succ b => exact step _ _ (ih b)

theorem flip : ∀ a b, value b a = -value a b := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [pos,negative]
    rfl
  · intro b
    rw [pos,neg]
    rfl
  · intro a b h
    rw [cancel,cancel,h]

private theorem addNat (c : Nat) : ∀ a b,
    value (a+c) b = value a b + Int.ofNat c := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [pos,pos]
    rfl
  · intro b
    rw [neg,Nat.zero_add]
    rfl
  · intro a b h
    rw [Nat.succ_add,cancel,cancel,h]

private theorem subSucc (d : Nat) : ∀ a b,
    value a (b+(d+1)) = value a b + Int.negSucc d := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [pos,Nat.zero_add]
    rfl
  · intro b
    rw [neg,Nat.succ_add,neg]
    rfl
  · intro a b h
    rw [Nat.succ_add,cancel,cancel,h]

theorem add (a b : Nat) : ∀ c d,
    value (a+c) (b+d) = value a b + value c d := by
  refine balance ?_ ?_ ?_
  · intro c
    rw [pos]
    exact addNat c a b
  · intro d
    rw [neg]
    exact subSucc d a b
  · intro c d h
    rw [Nat.add_succ,Nat.add_succ,cancel,cancel,h]

theorem scale (k : Nat) : ∀ a b,
    value (a*k) (b*k) = value a b * Int.ofNat k := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [Nat.zero_mul,pos,pos]
    rfl
  · intro b
    rw [Nat.zero_mul,neg,negative]
    rfl
  · intro a b h
    rw [Nat.succ_mul,Nat.succ_mul,cancel_right,cancel,h]

private theorem mulNeg (d : Nat) : ∀ a b,
    value (b*(d+1)) (a*(d+1)) = value a b * Int.negSucc d := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [Nat.zero_mul,pos,negative]
    rfl
  · intro b
    rw [Nat.zero_mul,neg,pos]
    rfl
  · intro a b h
    rw [Nat.succ_mul,Nat.succ_mul,cancel_right,cancel,h]

theorem mul (a b : Nat) : ∀ c d,
    value (a*c + b*d) (b*c + a*d) = value a b * value c d := by
  refine balance ?_ ?_ ?_
  · intro c
    rw [pos,Nat.mul_zero,Nat.mul_zero]
    exact scale c a b
  · intro d
    rw [neg,Nat.mul_zero,Nat.mul_zero,Nat.zero_add,Nat.zero_add]
    exact mulNeg d a b
  · intro c d h
    rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,
      Nat.add_add_add_comm (a*c) a, Nat.add_add_add_comm (b*c) b,
      Nat.add_comm b a,cancel_right,cancel,h]

theorem nonneg : ∀ a b, (value a b).NonNeg ↔ b ≤ a := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [pos]
    exact ⟨fun _ => Nat.zero_le _,fun _ => Int.NonNeg.mk a⟩
  · intro b
    rw [neg]
    exact ⟨(fun h => nomatch h),fun h => False.elim (Nat.not_succ_le_zero _ h)⟩
  · intro a b h
    rw [cancel]
    exact h.trans Nat.succ_le_succ_iff.symm

theorem le (a b c d : Nat) : value a b ≤ value c d ↔ a+d ≤ b+c := by
  change (value c d + -value a b).NonNeg ↔ _
  rw [← flip,← add,Nat.add_comm d a,Nat.add_comm c b]
  exact nonneg _ _

theorem eq (a b c d : Nat) : value a b = value c d ↔ a+d = b+c := by
  constructor
  · intro h
    have h₀ : value a b ≤ value a b := (le a b a b).mpr (Nat.le_of_eq (Nat.add_comm _ _))
    have hl : value a b ≤ value c d := h ▸ h₀
    have hr : value c d ≤ value a b := h ▸ h₀
    apply Nat.le_antisymm ((le _ _ _ _).mp hl)
    rw [Nat.add_comm b c,Nat.add_comm a d]
    exact (le _ _ _ _).mp hr
  · intro h
    have e := congrArg (fun u => value u (b+d)) h
    change value (a+d) (b+d) = value (b+c) (b+d) at e
    rw [cancel_right, Nat.add_comm b c, Nat.add_comm b d, cancel_right] at e
    exact e

theorem abs_le (r : Nat) : ∀ a b,
    (value a b).natAbs ≤ r ↔ a ≤ b+r ∧ b ≤ a+r := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [pos,Nat.zero_add]
    exact ⟨fun h => ⟨h,Nat.zero_le _⟩,fun h => h.1⟩
  · intro b
    rw [neg,Nat.zero_add]
    exact ⟨fun h => ⟨Nat.zero_le _,h⟩,fun h => h.2⟩
  · intro a b h
    rw [cancel,Nat.succ_add,Nat.succ_add]
    exact h.trans (and_congr Nat.succ_le_succ_iff.symm Nat.succ_le_succ_iff.symm)

theorem abs_scale (x : Int) (t : Nat) : (x * (t : Int)).natAbs = x.natAbs * t := by
  cases x with
  | ofNat a => rfl
  | negSucc a =>
    change (-Int.ofNat ((a+1)*t)).natAbs = (a+1)*t
    exact Int.natAbs_neg _

end Peanis.Analysis.Difference


/-! Signed arithmetic for Peanlib. No new checker rules. Raw coordinates
represent p−n; the natural equation p*n=0 makes the pair canonical.
All graph predicates below are first-order arithmetic abbreviations.
The theorems in this file are Lean interpretation theorems, not PA certificates. -/
namespace Peanlib.SignedEncoding
open Peanis.Analysis
set_option genInjectivity false

structure Code where
  pos : Nat
  neg : Nat

def Normal (x : Code) : Prop := x.pos * x.neg = 0
def decode (x : Code) : Int := Difference.value x.pos x.neg
def encode : Int → Code
  | .ofNat n => ⟨n,0⟩
  | .negSucc n => ⟨0,n+1⟩

/-- Raw signed difference equality: no integer operation appears. -/
def Eqv (x y : Code) : Prop := x.pos + y.neg = x.neg + y.pos
def Le (x y : Code) : Prop := x.pos + y.neg ≤ x.neg + y.pos
def normalizeGraph (x y : Code) : Prop := Normal y ∧ Eqv x y
def rawNeg (x : Code) : Code := ⟨x.neg,x.pos⟩
def rawAdd (x y : Code) : Code := ⟨x.pos+y.pos,x.neg+y.neg⟩
def rawMul (x y : Code) : Code :=
  ⟨x.pos*y.pos+x.neg*y.neg,x.neg*y.pos+x.pos*y.neg⟩

def negGraph (x y : Code) : Prop := normalizeGraph (rawNeg x) y
def addGraph (x y z : Code) : Prop := normalizeGraph (rawAdd x y) z
def mulGraph (x y z : Code) : Prop := normalizeGraph (rawMul x y) z
def natAbsGraph (x : Code) (a : Nat) : Prop := Normal x ∧ x.pos+x.neg=a

theorem normal_split (p n : Nat) (h : p*n=0) : p=0 ∨ n=0 := by
  cases p with
  | zero => exact Or.inl rfl
  | succ p =>
    cases n with
    | zero => exact Or.inr rfl
    | succ n =>
      have hp : 0 < p.succ * n.succ := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      exact False.elim (Nat.not_lt_zero _ (h ▸ hp))

theorem encode_normal (z : Int) : Normal (encode z) := by
  cases z with
  | ofNat n => exact Nat.mul_zero n
  | negSucc n => exact Nat.zero_mul (n+1)

theorem decode_encode (z : Int) : decode (encode z) = z := by
  cases z with
  | ofNat n => exact Difference.pos n
  | negSucc n => exact Difference.neg n

theorem encode_decode (x : Code) (h : Normal x) : encode (decode x) = x := by
  rcases x with ⟨p,n⟩
  change p*n=0 at h
  rcases normal_split p n h with hp | hn
  · subst p
    cases n with
    | zero => rfl
    | succ n =>
      change encode (Difference.value 0 (n+1)) = _
      rw [Difference.neg]
      rfl
  · subst n
    change encode (Difference.value p 0) = _
    rw [Difference.pos]
    rfl

theorem eqv_iff (x y : Code) : Eqv x y ↔ decode x = decode y :=
  (Difference.eq _ _ _ _).symm

theorem le_iff (x y : Code) : Le x y ↔ decode x ≤ decode y :=
  (Difference.le _ _ _ _).symm

theorem rawNeg_correct (x : Code) : decode (rawNeg x) = -decode x :=
  Difference.flip _ _

theorem rawAdd_correct (x y : Code) : decode (rawAdd x y) = decode x + decode y :=
  Difference.add _ _ _ _

theorem rawMul_correct (x y : Code) : decode (rawMul x y) = decode x * decode y :=
  Difference.mul _ _ _ _

theorem normalizeGraph_iff (x y : Code) :
    normalizeGraph x y ↔ Normal y ∧ decode y = decode x := by
  constructor
  · intro h
    exact ⟨h.1, ((eqv_iff _ _).mp h.2).symm⟩
  · intro h
    exact ⟨h.1, (eqv_iff _ _).mpr h.2.symm⟩

theorem normal_unique {x y : Code} (hx : Normal x) (hy : Normal y) (he : Eqv x y) :
    x = y := by
  calc
    x = encode (decode x) := (encode_decode x hx).symm
    _ = encode (decode y) := congrArg encode ((eqv_iff _ _).mp he)
    _ = y := encode_decode y hy

theorem normalize_total (x : Code) : ∃ y : Code, normalizeGraph x y := by
  exact ⟨encode (decode x), (normalizeGraph_iff _ _).mpr
    ⟨encode_normal _, decode_encode _⟩⟩

theorem normalize_unique {x y z : Code} (hy : normalizeGraph x y) (hz : normalizeGraph x z) :
    y = z := by
  apply normal_unique hy.1 hz.1
  exact (eqv_iff _ _).mpr (((eqv_iff _ _).mp hy.2).symm.trans ((eqv_iff _ _).mp hz.2))

theorem negGraph_iff (x y : Code) :
    negGraph x y ↔ Normal y ∧ decode y = -decode x := by
  unfold negGraph
  refine (normalizeGraph_iff _ _).trans ?_
  exact ⟨fun h => ⟨h.1,h.2.trans (rawNeg_correct x)⟩,
    fun h => ⟨h.1,h.2.trans (rawNeg_correct x).symm⟩⟩

theorem addGraph_iff (x y z : Code) :
    addGraph x y z ↔ Normal z ∧ decode z = decode x + decode y := by
  unfold addGraph
  refine (normalizeGraph_iff _ _).trans ?_
  exact ⟨fun h => ⟨h.1,h.2.trans (rawAdd_correct x y)⟩,
    fun h => ⟨h.1,h.2.trans (rawAdd_correct x y).symm⟩⟩

theorem mulGraph_iff (x y z : Code) :
    mulGraph x y z ↔ Normal z ∧ decode z = decode x * decode y := by
  unfold mulGraph
  refine (normalizeGraph_iff _ _).trans ?_
  exact ⟨fun h => ⟨h.1,h.2.trans (rawMul_correct x y)⟩,
    fun h => ⟨h.1,h.2.trans (rawMul_correct x y).symm⟩⟩

theorem natAbs_correct (x : Code) (h : Normal x) :
    (decode x).natAbs = x.pos+x.neg := by
  rcases x with ⟨p,n⟩
  change p*n=0 at h
  rcases normal_split p n h with hp | hn
  · subst p
    cases n with
    | zero => rfl
    | succ n =>
      change (Difference.value 0 (n+1)).natAbs = 0+(n+1)
      rw [Difference.neg,Nat.zero_add]
      rfl
  · subst n
    change (Difference.value p 0).natAbs = p+0
    rw [Difference.pos,Nat.add_zero]
    rfl

theorem natAbsGraph_iff (x : Code) (a : Nat) :
    natAbsGraph x a ↔ Normal x ∧ (decode x).natAbs = a := by
  constructor
  · intro h
    exact ⟨h.1,(natAbs_correct x h.1).trans h.2⟩
  · intro h
    exact ⟨h.1,(natAbs_correct x h.1).symm.trans h.2⟩

/-- Exact (core Mathlib source type) ordinary interpretation of the
    signed_natabs_surjective PA task. No reference to Int.natAbs_surjective. -/
theorem natAbs_surjective_iff :
    (∀ a : Nat, ∃ p n : Nat, p*n=0 ∧ p+n=a) ↔
      Function.Surjective Int.natAbs := by
  constructor
  · intro h a
    obtain ⟨p,n,hn,he⟩ := h a
    exact ⟨decode ⟨p,n⟩, (natAbs_correct ⟨p,n⟩ hn).trans he⟩
  · intro h a
    obtain ⟨z,hz⟩ := h a
    let c := encode z
    have hc : Normal c := encode_normal z
    exact ⟨c.pos,c.neg,hc,(natAbs_correct c hc).symm.trans
      ((congrArg Int.natAbs (decode_encode z)).trans hz)⟩

/- Rational numerator representation reuses the checker’s existing [p,n,d]
   convention (denominator d+1), without gcd canonicalization or quotient
   assumptions. Equality is an explicit setoid relation by cross products. -/
structure QCode where
  num : Code
  denOffset : Nat
def QCode.den (q : QCode) : Nat := q.denOffset+1
def scaleRaw (x : Code) (d : Nat) : Code := ⟨x.pos*d,x.neg*d⟩
def qEq (x y : QCode) : Prop := Eqv (scaleRaw x.num y.den) (scaleRaw y.num x.den)
def qLe (x y : QCode) : Prop := Le (scaleRaw x.num y.den) (scaleRaw y.num x.den)
theorem scaleRaw_correct (x : Code) (d : Nat) : decode (scaleRaw x d) = decode x * (d : Int) :=
  Difference.scale _ _ _

theorem qEq_iff (x y : QCode) :
    qEq x y ↔ decode x.num * (y.den : Int) = decode y.num * (x.den : Int) := by
  unfold qEq
  refine (eqv_iff _ _).trans ?_
  exact ⟨fun h => (scaleRaw_correct x.num y.den).symm.trans
      (h.trans (scaleRaw_correct y.num x.den)),
    fun h => (scaleRaw_correct x.num y.den).trans
      (h.trans (scaleRaw_correct y.num x.den).symm)⟩

theorem qLe_iff (x y : QCode) :
    qLe x y ↔ decode x.num * (y.den : Int) ≤ decode y.num * (x.den : Int) := by
  unfold qLe
  refine (le_iff _ _).trans ?_
  constructor
  · intro h
    rw [scaleRaw_correct,scaleRaw_correct] at h
    exact h
  · intro h
    rw [scaleRaw_correct,scaleRaw_correct]
    exact h

end Peanlib.SignedEncoding



namespace Peanlib.SignedEncoding
def natCode (n : Nat) : Code := ⟨n,0⟩
theorem natCode_correct (n : Nat) : decode (natCode n) = (n : Int) :=
  Peanis.Analysis.Difference.pos n
theorem neg_correct (x : Code) {a : Int} (h : decode x = a) : decode (rawNeg x) = -a :=
  (rawNeg_correct x).trans (congrArg (fun z : Int => -z) h)
theorem add_correct (x y : Code) {a b : Int} (h : decode x = a) (k : decode y = b) :
    decode (rawAdd x y) = a + b :=
  (rawAdd_correct x y).trans ((congrArg (fun z : Int => z + decode y) h).trans (congrArg (fun z : Int => a+z) k))
theorem mul_correct (x y : Code) {a b : Int} (h : decode x = a) (k : decode y = b) :
    decode (rawMul x y) = a * b :=
  (rawMul_correct x y).trans ((congrArg (fun z : Int => z * decode y) h).trans (congrArg (fun z : Int => a*z) k))
theorem eqBridge (x y : Code) {a b : Int} (h : decode x = a) (k : decode y = b) :
    Eqv x y ↔ a=b :=
  (eqv_iff x y).trans ⟨fun e => h.symm.trans (e.trans k),fun e => h.trans (e.trans k.symm)⟩
end Peanlib.SignedEncoding
namespace Peanlib.NatSignedDigitExact
open Peanlib.SignedEncoding
set_option linter.unusedVariables false

def horn (b:Int) (l:List Nat):Int:=l.foldr (fun d x=>Int.add (Int.ofNat d) (Int.mul b x)) 0
def alternate (l:List Nat):Int:=@List.alternatingSum Int ⟨0⟩ Int.instAdd ⟨Int.neg⟩ (l.map Int.ofNat)
def minusCode:Code:=⟨0,1⟩
def leftCode (a b:Nat) (x:Code):Code:=rawAdd (natCode a) (rawMul minusCode (rawAdd (natCode b) (rawMul minusCode x)))
def rightCode (a b:Nat) (x:Code):Code:=rawAdd (rawAdd (natCode a) (rawNeg (natCode b))) x
abbrev Cert:=∀ a b p n:Nat,Eqv (leftCode a b ⟨p,n⟩) (rightCode a b ⟨p,n⟩)

theorem alternatingTwo (c:Cert) (a b:Nat) (x:Int):(a:Int)+(-1:Int)*((b:Int)+(-1:Int)*x)=(a:Int)+(-(b:Int))+x := by
 let X:=encode x
 let P:=leftCode a b X
 let Q:=rightCode a b X
 have hZ:decode minusCode=(-1:Int):=rfl
 have hP:decode P=(a:Int)+(-1:Int)*((b:Int)+(-1:Int)*x):=
   add_correct _ _ (natCode_correct a) (mul_correct _ _ hZ (add_correct _ _ (natCode_correct b) (mul_correct _ _ hZ (decode_encode x))))
 have hQ:decode Q=(a:Int)+(-(b:Int))+x:=
   add_correct _ _ (add_correct _ _ (natCode_correct a) (neg_correct _ (natCode_correct b))) (decode_encode x)
 exact (eqBridge P Q hP hQ).mp (c a b X.pos X.neg)

theorem alternateIdentity (c:Cert) (l:List Nat):horn (-1:Int) l=alternate l := by
 have gen:∀ n:Nat,∀ l:List Nat,l.length=n→horn (-1:Int) l=alternate l := by
   intro n
   induction n using Nat.strongRecOn with
   | ind n ih=>
     intro l h
     cases l with
     | nil=>rfl
     | cons a tail=>
       cases tail with
       | nil=>
         change (a:Int)+(-1:Int)*0=(a:Int)
         exact (congrArg (fun v=>(a:Int)+v) (Int.mul_zero _)).trans (Int.add_zero _)
       | cons b t=>
         have ht:t.length<n:=by rw [←h];exact Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)
         have E:=ih t.length ht t rfl
         change (a:Int)+(-1:Int)*((b:Int)+(-1:Int)*horn (-1:Int) t)=(a:Int)+(-(b:Int))+alternate t
         exact (alternatingTwo c a b _).trans (congrArg (fun v=>(a:Int)+(-(b:Int))+v) E)
 exact gen l.length l rfl
end Peanlib.NatSignedDigitExact
#print axioms Peanlib.SignedEncoding.rawAdd_correct
#print axioms Peanlib.SignedEncoding.rawMul_correct
#print axioms Peanlib.SignedEncoding.eqBridge
#print axioms Peanlib.NatSignedDigitExact.horn
#print axioms Peanlib.NatSignedDigitExact.alternate
#print axioms Peanlib.NatSignedDigitExact.minusCode
#print axioms Peanlib.NatSignedDigitExact.leftCode
#print axioms Peanlib.NatSignedDigitExact.rightCode
#print axioms Peanlib.NatSignedDigitExact.alternatingTwo
#print axioms Peanlib.NatSignedDigitExact.alternateIdentity