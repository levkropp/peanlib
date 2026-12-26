import FinTableBase
import Mathlib.Data.Bool.Basic
namespace Peanlib.BoolBasicExact
open Peanlib.FinTableBase
abbrev BitLaw:=∀ n:Nat, NLt n 2  →  (¬n=0)  →  n=1
abbrev DistinctLaw:=¬(0:Nat)=1
abbrev SuccLaw:=∀ n:Nat,¬n.succ=0
abbrev MonoLaw:=∀ n m:Nat,NLe n m  →  (¬n=0)  →  ¬m=0
abbrev ZeroLaw:=(0:Nat)=0
abbrev OrderLaw:=NLt 0 1
abbrev Cert:=NPair BitLaw (NPair DistinctLaw (NPair SuccLaw (NPair MonoLaw (NPair ZeroLaw OrderLaw))))
theorem withLaws (c:Cert) (h:BitLaw → DistinctLaw → SuccLaw → MonoLaw → ZeroLaw → OrderLaw → False):False :=
 c (fun bit q=>q (fun dist q=>q (fun succ q=>q (fun mono q=>q (fun z order=>h bit dist succ mono z order)))))
theorem bitNonzero (c:Cert) {n:Nat} (h:n<2) (ne:n≠0):n=1 :=
 Decidable.byContradiction (fun no=>withLaws c (fun bit _ _ _ _ _=>no (bit n ((nLtIff _ _).mpr h) ne)))
theorem distinct01 (c:Cert): (0:Nat)≠1 := fun e=>withLaws c (fun _ d _ _ _ _=>d e)
theorem nonzeroSucc (c:Cert) (n:Nat):n.succ≠0 := fun e=>withLaws c (fun _ _ s _ _ _=>s n e)
theorem monoNonzero (c:Cert) {n m:Nat} (h:n≤m) (e:n≠0):m≠0 := fun no=>withLaws c (fun _ _ _ mono _ _=>mono n m ((nLeIff _ _).mpr h) e no)
theorem zeroEq (c:Cert):(0:Nat)=0 := Decidable.byContradiction (fun no=>withLaws c (fun _ _ _ _ z _=>no z))
theorem bitOrder (c:Cert): (0:Nat)<1 := (nLtIff _ _).mp (fun no=>withLaws c (fun _ _ _ _ _ o=>o no))

theorem bitBound (b:Bool):b.toNat<2 := by cases b <;> decide
theorem fromZero (b:Bool) (h:b.toNat=0):b=false := by cases b <;> first | rfl | exact False.elim (Nat.noConfusion h)
theorem fromOne (b:Bool) (h:b.toNat=1):b=true := by cases b <;> first | rfl | exact False.elim (Nat.noConfusion h)
theorem bitCases (c:Cert) (b:Bool):b=false∨b=true := by
 by_cases h:b.toNat=0
 · exact Or.inl (fromZero b h)
 · exact Or.inr (fromOne b (bitNonzero c (bitBound b) h))
theorem falseNeTrue (c:Cert):false≠true := fun e=>distinct01 c (congrArg Bool.toNat e)
theorem trueNeFalse (c:Cert):true≠false := fun e=>falseNeTrue c e.symm
theorem falseOfNot (c:Cert) (b:Bool) : ¬b=true  →  b=false := by
 rcases bitCases c b with rfl|rfl <;> decide
theorem trueOfNot (c:Cert) (b:Bool) : ¬b=false  →  b=true := by
 rcases bitCases c b with rfl|rfl <;> decide
theorem falseIff (c:Cert) (b:Bool) : (¬b=true) ↔ b=false := by
 rcases bitCases c b with rfl|rfl <;> decide
theorem xorProp (c:Cert) (a b:Bool): (a^^b)=true ↔ Xor (a=true) (b=true) := by
 rcases bitCases c a with rfl|rfl <;> rcases bitCases c b with rfl|rfl <;> decide
theorem notNeId (c:Cert) : Bool.not≠id := fun h=>falseNeTrue c (congrFun h true)
theorem orInL (c:Cert) (a b:Bool): a=true  →  (a||b)=true := by
 rcases bitCases c a with rfl|rfl <;> rcases bitCases c b with rfl|rfl <;> decide
theorem orInR (c:Cert) (a b:Bool): b=true  →  (a||b)=true := by
 rcases bitCases c a with rfl|rfl <;> rcases bitCases c b with rfl|rfl <;> decide
theorem andElimL (c:Cert) (a b:Bool): (a&&b)=true  →  a=true := by
 rcases bitCases c a with rfl|rfl <;> rcases bitCases c b with rfl|rfl <;> decide
theorem andElimR (c:Cert) (a b:Bool): (a&&b)=true  →  b=true := by
 rcases bitCases c a with rfl|rfl <;> rcases bitCases c b with rfl|rfl <;> decide
theorem andIntro (c:Cert) (a b:Bool): a=true  →  b=true  →  (a&&b)=true := by
 rcases bitCases c a with rfl|rfl <;> rcases bitCases c b with rfl|rfl <;> decide
theorem eqNotIff (c:Cert) (a b:Bool): a=(!b) ↔ a≠b := by
 rcases bitCases c a with rfl|rfl <;> rcases bitCases c b with rfl|rfl <;> decide
theorem notEqIff (c:Cert) (a b:Bool): (!a)=b ↔ a≠b := by
 rcases bitCases c a with rfl|rfl <;> rcases bitCases c b with rfl|rfl <;> decide
theorem neNot (c:Cert) (a b:Bool): a≠(!b) ↔ a=b := by
 rcases bitCases c a with rfl|rfl <;> rcases bitCases c b with rfl|rfl <;> decide
theorem notNeSelf (c:Cert) (b:Bool): (!b)≠b := by
 rcases bitCases c b with rfl|rfl <;> decide
theorem selfNeNot (c:Cert) (b:Bool): b≠(!b) := by
 rcases bitCases c b with rfl|rfl <;> decide
theorem eqOrEqNot (c:Cert) (a b:Bool): a=b∨a=(!b) := by
 rcases bitCases c a with rfl|rfl <;> rcases bitCases c b with rfl|rfl <;> decide
theorem notIffNot (c:Cert) (b:Bool): (!b)=true ↔ ¬b=true := by
 rcases bitCases c b with rfl|rfl <;> decide
theorem trueOfNotFalse (c:Cert) (b:Bool): (!b)=false  →  b=true := by
 rcases bitCases c b with rfl|rfl <;> decide
theorem falseOfNotTrue (c:Cert) (b:Bool): (!b)=true  →  b=false := by
 rcases bitCases c b with rfl|rfl <;> decide
theorem xorIffNe (c:Cert) (a b:Bool): (a^^b)=true ↔ a≠b := by
 rcases bitCases c a with rfl|rfl <;> rcases bitCases c b with rfl|rfl <;> decide
theorem ltIff (c:Cert) (a b:Bool): a<b ↔ a=false∧b=true := by
 rcases bitCases c a with rfl|rfl <;> rcases bitCases c b with rfl|rfl <;> decide
theorem ltReflect (c:Cert) (a b:Bool): a<b ↔ a.toNat<b.toNat := by
 rcases bitCases c a with rfl|rfl <;> rcases bitCases c b with rfl|rfl <;> decide
theorem falseLtTrue (c:Cert): false<true := (ltReflect c false true).mpr (bitOrder c)
theorem leIff (c:Cert) (a b:Bool): a≤b ↔ a=true → b=true := by
 rcases bitCases c a with rfl|rfl <;> rcases bitCases c b with rfl|rfl <;> decide
theorem andLeL (c:Cert) (a b:Bool): (a&&b)≤a := by
 rcases bitCases c a with rfl|rfl <;> rcases bitCases c b with rfl|rfl <;> decide
theorem andLeR (c:Cert) (a b:Bool): (a&&b)≤b := by
 rcases bitCases c a with rfl|rfl <;> rcases bitCases c b with rfl|rfl <;> decide
theorem leAnd (c:Cert) (a b d:Bool): a≤b → a≤d → a≤(b&&d) := by
 rcases bitCases c a with rfl|rfl <;> rcases bitCases c b with rfl|rfl <;> rcases bitCases c d with rfl|rfl <;> decide
theorem leftLeOr (c:Cert) (a b:Bool): a≤(a||b) := by
 rcases bitCases c a with rfl|rfl <;> rcases bitCases c b with rfl|rfl <;> decide
theorem rightLeOr (c:Cert) (a b:Bool): b≤(a||b) := by
 rcases bitCases c a with rfl|rfl <;> rcases bitCases c b with rfl|rfl <;> decide
theorem orLe (c:Cert) (a b d:Bool): a≤d → b≤d → (a||b)≤d := by
 rcases bitCases c a with rfl|rfl <;> rcases bitCases c b with rfl|rfl <;> rcases bitCases c d with rfl|rfl <;> decide
theorem ofNatZero (c:Cert): Bool.ofNat 0=false := decide_eq_false (fun h=>h (zeroEq c))
theorem ofNatSucc (c:Cert) (n:Nat): Bool.ofNat (n+1)=true := decide_eq_true (nonzeroSucc c n)
theorem toNatBeqZero (c:Cert) (b:Bool):(b.toNat==0)=(!b) := by rcases bitCases c b with rfl|rfl <;> rfl
theorem toNatBneZero (c:Cert) (b:Bool):(b.toNat != 0)=b := by rcases bitCases c b with rfl|rfl <;> rfl
theorem toNatBeqOne (c:Cert) (b:Bool):(b.toNat==1)=b := by rcases bitCases c b with rfl|rfl <;> rfl
theorem toNatBneOne (c:Cert) (b:Bool):(b.toNat != 1)=(!b) := by rcases bitCases c b with rfl|rfl <;> rfl
theorem ofNatMono (c:Cert) {n m:Nat} (h:n≤m):Bool.ofNat n≤Bool.ofNat m := by
 cases Nat.decEq n 0 with
 | isTrue hn=>
   have dn:Bool.ofNat n=false:=decide_eq_false (fun he=>he hn)
   have d: false≤Bool.ofNat m := by
     rcases bitCases c (Bool.ofNat m) with e|e
     · exact Eq.mp (congrArg (fun x:Bool=>false≤x) e.symm) (by decide : false≤false)
     · exact Eq.mp (congrArg (fun x:Bool=>false≤x) e.symm) (by decide : false≤true)
   exact Eq.mp (congrArg (fun x:Bool=>x≤Bool.ofNat m) dn.symm) d
 | isFalse hn=>
   have dn:Bool.ofNat n=true:=decide_eq_true hn
   have dm:Bool.ofNat m=true:=decide_eq_true (monoNonzero c h hn)
   exact Eq.mp (congrArg (fun x:Bool=>x≤Bool.ofNat m) dn.symm)
     (Eq.mp (congrArg (fun x:Bool=>true≤x) dm.symm) (by decide : true≤true))
theorem toNatMono (c:Cert) (a b:Bool):a≤b → a.toNat≤b.toNat := by
 rcases bitCases c a with rfl|rfl <;> rcases bitCases c b with rfl|rfl <;> decide
theorem ofNatToNat (c:Cert) (b:Bool):Bool.ofNat b.toNat=b := by rcases bitCases c b with rfl|rfl <;> rfl
theorem injectiveIff (c:Cert) {α:Sort u} (f:Bool → α):Function.Injective f ↔ f false≠f true := by
 constructor
 · intro h e;exact falseNeTrue c (h e)
 · intro h a b e
   rcases bitCases c a with rfl|rfl <;> rcases bitCases c b with rfl|rfl
   · rfl
   · exact False.elim (h e)
   · exact False.elim (h e.symm)
   · rfl
theorem kaminski (c:Cert) (f:Bool → Bool) (x:Bool):f (f (f x))=f x := by
 rcases bitCases c x with rfl|rfl <;> rcases bitCases c (f false) with h0|h0 <;> rcases bitCases c (f true) with h1|h1
 · exact (congrArg (fun z=>f (f z)) h0).trans (congrArg f h0)
 · exact (congrArg (fun z=>f (f z)) h0).trans (congrArg f h0)
 · exact (congrArg (fun z=>f (f z)) h0).trans (congrArg f h1)
 · exact (congrArg (fun z=>f (f z)) h0).trans ((congrArg f h1).trans (h1.trans h0.symm))
 · exact (congrArg (fun z=>f (f z)) h1).trans ((congrArg f h0).trans (h0.trans h1.symm))
 · exact (congrArg (fun z=>f (f z)) h1).trans (congrArg f h1)
 · exact (congrArg (fun z=>f (f z)) h1).trans (congrArg f h0)
 · exact (congrArg (fun z=>f (f z)) h1).trans (congrArg f h1)
end Peanlib.BoolBasicExact
#print axioms Peanlib.BoolBasicExact.withLaws
#print axioms Peanlib.BoolBasicExact.bitNonzero
#print axioms Peanlib.BoolBasicExact.distinct01
#print axioms Peanlib.BoolBasicExact.nonzeroSucc
#print axioms Peanlib.BoolBasicExact.monoNonzero
#print axioms Peanlib.BoolBasicExact.zeroEq
#print axioms Peanlib.BoolBasicExact.bitOrder
#print axioms Peanlib.BoolBasicExact.bitBound
#print axioms Peanlib.BoolBasicExact.fromZero
#print axioms Peanlib.BoolBasicExact.fromOne
#print axioms Peanlib.BoolBasicExact.bitCases
#print axioms Peanlib.BoolBasicExact.falseNeTrue
#print axioms Peanlib.BoolBasicExact.trueNeFalse
#print axioms Peanlib.BoolBasicExact.falseOfNot
#print axioms Peanlib.BoolBasicExact.trueOfNot
#print axioms Peanlib.BoolBasicExact.falseIff
#print axioms Peanlib.BoolBasicExact.xorProp
#print axioms Peanlib.BoolBasicExact.notNeId
#print axioms Peanlib.BoolBasicExact.orInL
#print axioms Peanlib.BoolBasicExact.orInR
#print axioms Peanlib.BoolBasicExact.andElimL
#print axioms Peanlib.BoolBasicExact.andElimR
#print axioms Peanlib.BoolBasicExact.andIntro
#print axioms Peanlib.BoolBasicExact.eqNotIff
#print axioms Peanlib.BoolBasicExact.notEqIff
#print axioms Peanlib.BoolBasicExact.neNot
#print axioms Peanlib.BoolBasicExact.notNeSelf
#print axioms Peanlib.BoolBasicExact.selfNeNot
#print axioms Peanlib.BoolBasicExact.eqOrEqNot
#print axioms Peanlib.BoolBasicExact.notIffNot
#print axioms Peanlib.BoolBasicExact.trueOfNotFalse
#print axioms Peanlib.BoolBasicExact.falseOfNotTrue
#print axioms Peanlib.BoolBasicExact.xorIffNe
#print axioms Peanlib.BoolBasicExact.ltIff
#print axioms Peanlib.BoolBasicExact.ltReflect
#print axioms Peanlib.BoolBasicExact.falseLtTrue
#print axioms Peanlib.BoolBasicExact.leIff
#print axioms Peanlib.BoolBasicExact.andLeL
#print axioms Peanlib.BoolBasicExact.andLeR
#print axioms Peanlib.BoolBasicExact.leAnd
#print axioms Peanlib.BoolBasicExact.leftLeOr
#print axioms Peanlib.BoolBasicExact.rightLeOr
#print axioms Peanlib.BoolBasicExact.orLe
#print axioms Peanlib.BoolBasicExact.ofNatZero
#print axioms Peanlib.BoolBasicExact.ofNatSucc
#print axioms Peanlib.BoolBasicExact.toNatBeqZero
#print axioms Peanlib.BoolBasicExact.toNatBneZero
#print axioms Peanlib.BoolBasicExact.toNatBeqOne
#print axioms Peanlib.BoolBasicExact.toNatBneOne
#print axioms Peanlib.BoolBasicExact.ofNatMono
#print axioms Peanlib.BoolBasicExact.toNatMono
#print axioms Peanlib.BoolBasicExact.ofNatToNat
#print axioms Peanlib.BoolBasicExact.injectiveIff
#print axioms Peanlib.BoolBasicExact.kaminski
