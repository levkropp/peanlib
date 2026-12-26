import FinTupleCons
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
namespace Peanlib.FinTupleAntiExact
open Peanlib.FinTableBase Peanlib.FinTupleCons
set_option linter.unusedVariables false
abbrev RangeLaw:=∀ m n:Nat,NLe (m+1) n → NLt m n
abbrev UnshiftLaw:=∀ m n:Nat,NLt (m+1) (n+1) → NLt m n
abbrev Cert:=NPair RangeLaw UnshiftLaw
theorem rangeStep (c:Cert):RangeLaw:=fun m n h no=>c (fun law _=>law m n h no)
theorem ltUnshift (c:Cert):UnshiftLaw:=fun m n h no=>c (fun _ law=>law m n h no)

def antiCF : ∀ k, Nat → List (Fin k→Nat)
 | 0,0 => [![]]
 | 0,_+1 => []
 | k+1,n => (List.Nat.antidiagonal n).flatMap fun ni => (antiCF k ni.2).map fun x=>consCF ni.1 x

theorem rangeLoopPair (c:Cert) (n:Nat) (acc:List Nat) (hacc:∀x∈acc,n≤x) (hpair:acc.Pairwise (·<·)):
 (List.range.loop n acc).Pairwise (·<·) := by
 induction n generalizing acc with
 | zero=>exact hpair
 | succ n ih=>
   apply ih (n::acc)
   · intro x hx
     cases hx with
     | head=>exact Nat.le_refl _
     | tail _ ht=>exact Nat.le_trans (Nat.le_succ _) (hacc _ ht)
   · exact List.Pairwise.cons (fun x hx=>(nLtIff _ _).mp (rangeStep c n x ((nLeIff _ _).mpr (hacc x hx)))) hpair

theorem rangePair (c:Cert) (n:Nat): (List.range n).Pairwise (·<·) := by
 exact rangeLoopPair c n [] (fun x hx=>by cases hx) List.Pairwise.nil

theorem mapMemOrigin {α β:Type*} (f:α→β) (l:List α) (z:β) (h:z∈l.map f):∃x,x∈l∧f x=z := by
 induction l with
 | nil=>cases h
 | cons a l ih=>
   cases h with
   | head=>exact ⟨a,List.Mem.head _,rfl⟩
   | tail _ ht=>obtain ⟨x,hx,e⟩:=ih ht;exact ⟨x,List.Mem.tail _ hx,e⟩

theorem mapPair {α β:Type*} {r:α→α→Prop} {s:β→β→Prop} (f:α→β) (l:List α) (h:l.Pairwise r) (hh:∀a b,r a b→s (f a) (f b)):
 (l.map f).Pairwise s := by
 induction h with
 | nil=>exact List.Pairwise.nil
 | @cons a l head tail ih=>
   apply List.Pairwise.cons
   · intro y hy
     obtain ⟨b,hb,e⟩:=mapMemOrigin f l y hy
     exact e ▸ hh a b (head b hb)
   · exact ih

theorem antiPair (c:Cert) (n:Nat) : (List.Nat.antidiagonal n).Pairwise (fun a b=>a.1<b.1) :=
 mapPair (fun i=> (i,n-i)) (List.range (n+1)) (rangePair c _) (fun _ _ h=>h)

theorem appendMemOrigin {α:Type*} (l r:List α) (a:α) (h:a∈l++r):a∈l∨a∈r := by
 induction l with
 | nil=>exact Or.inr h
 | cons b l ih=>
   cases h with
   | head=>exact Or.inl (List.Mem.head _)
   | tail _ ht=>
     cases ih ht with
     | inl e=>exact Or.inl (List.Mem.tail _ e)
     | inr e=>exact Or.inr e

theorem appendPair {α:Type*} {r:α→α→Prop} (l t:List α) (hl:l.Pairwise r) (ht:t.Pairwise r) (hh:∀a∈l,∀b∈t,r a b): (l++t).Pairwise r := by
 induction hl with
 | nil=>exact ht
 | @cons a l head tail ih=>
   apply List.Pairwise.cons
   · intro b hb
     cases appendMemOrigin l t b hb with
     | inl e=>exact head b e
     | inr e=>exact hh a (List.Mem.head _) b e
   · exact ih (fun a ha b hb=>hh a (List.Mem.tail _ ha) b hb)

theorem flatMemOrigin {α β:Type*} (f:α→List β) (l:List α) (z:β) (h:z∈l.flatMap f):∃x,x∈l∧z∈f x := by
 induction l with
 | nil=>cases h
 | cons a l ih=>
   change z∈f a++l.flatMap f at h
   cases appendMemOrigin (f a) (l.flatMap f) z h with
   | inl e=>exact ⟨a,List.Mem.head _,e⟩
   | inr e=>obtain ⟨x,hx,he⟩:=ih e;exact ⟨x,List.Mem.tail _ hx,he⟩

theorem flatPair {α β:Type*} {r:α→α→Prop} {s:β→β→Prop} (f:α→List β) (l:List α) (hl:l.Pairwise r)
 (hinner:∀a∈l,(f a).Pairwise s) (hbetween:∀a b,r a b→∀x∈f a,∀y∈f b,s x y): (l.flatMap f).Pairwise s := by
 induction hl with
 | nil=>exact List.Pairwise.nil
 | @cons a l head tail ih=>
   change (f a++l.flatMap f).Pairwise s
   apply appendPair (f a) (l.flatMap f) (hinner a (List.Mem.head _)) (ih (fun b hb=>hinner b (List.Mem.tail _ hb)))
   intro x hx y hy
   obtain ⟨b,hb,hby⟩:=flatMemOrigin f l y hy
   exact hbetween a b (head b hb) x hx y hby

theorem tailInjective (k a:Nat) (x y:Fin k→Nat) (h:consCF (α:=fun _=>Nat) a x=consCF (α:=fun _=>Nat) a y):x=y := by
 have e:=congrArg (fun f:Fin (k+1)→Nat => fun i:Fin k=>f i.succ) h
 exact e

theorem headNe (k a b:Nat) (h:a<b) (x y:Fin k→Nat):consCF (α:=fun _=>Nat) a x≠consCF (α:=fun _=>Nat) b y := by
 intro e
 exact Nat.ne_of_lt h (congrFun e (zeroAt k))

theorem antiNodup (c:Cert) (k n:Nat): (antiCF k n).Nodup := by
 induction k generalizing n with
 | zero=>
   cases n with
   | zero=>exact List.Pairwise.cons (fun x hx=>by cases hx) List.Pairwise.nil
   | succ n=>exact List.Pairwise.nil
 | succ k ih=>
   change ((List.Nat.antidiagonal n).flatMap fun ni=>(antiCF k ni.2).map fun x=>consCF (α:=fun _=>Nat) ni.1 x).Nodup
   apply flatPair _ _ (antiPair c n)
   · intro a ha
     exact mapPair _ _ (ih a.2) (fun x y h e=>h (tailInjective k a.1 x y e))
   · intro a b hab x hx y hy
     obtain ⟨x',hx',ex⟩:=mapMemOrigin _ _ x hx
     obtain ⟨y',hy',ey⟩:=mapMemOrigin _ _ y hy
     exact ex ▸ ey ▸ headNe k a.1 b.1 hab x' y'

theorem lexHead (k a b:Nat) (h:a<b) (x y:Fin k→Nat): Pi.Lex (·<·) (fun {_} => (·<·)) (consCF (α:=fun _=>Nat) a x) (consCF (α:=fun _=>Nat) b y) := by
 refine ⟨zeroAt k,?_,h⟩
 intro j hj
 exact False.elim (Nat.not_lt_zero j.val hj)

theorem lexTail (c:Cert) (k a:Nat) (x y:Fin k→Nat) (h:Pi.Lex (·<·) (fun {_} => (·<·)) x y): Pi.Lex (·<·) (fun {_} => (·<·)) (consCF (α:=fun _=>Nat) a x) (consCF (α:=fun _=>Nat) a y) := by
 obtain ⟨i,hbefore,hlt⟩:=h
 refine ⟨i.succ,?_,hlt⟩
 intro j hj
 rcases j with ⟨v,hv⟩
 cases v with
 | zero=>rfl
 | succ v=>
   let t:Fin k:=⟨v,(ltUnshift c v k ((nLtIff _ _).mpr hv) |> (nLtIff _ _).mp)⟩
   have ht:v<i.val:=(nLtIff _ _).mp (ltUnshift c v i.val ((nLtIff _ _).mpr hj))
   exact hbefore t ht

theorem antiLex (c:Cert) (k n:Nat): (antiCF k n).Pairwise (Pi.Lex (·<·) (fun {_} => (·<·))) := by
 induction k generalizing n with
 | zero=>
   cases n with
   | zero=>exact List.Pairwise.cons (fun x hx=>by cases hx) List.Pairwise.nil
   | succ n=>exact List.Pairwise.nil
 | succ k ih=>
   change ((List.Nat.antidiagonal n).flatMap fun ni=>(antiCF k ni.2).map fun x=>consCF (α:=fun _=>Nat) ni.1 x).Pairwise _
   apply flatPair _ _ (antiPair c n)
   · intro a ha
     exact mapPair _ _ (ih a.2) (fun x y h=>lexTail c k a.1 x y h)
   · intro a b hab x hx y hy
     obtain ⟨x',hx',ex⟩:=mapMemOrigin _ _ x hx
     obtain ⟨y',hy',ey⟩:=mapMemOrigin _ _ y hy
     exact ex ▸ ey ▸ lexHead k a.1 b.1 hab x' y'
end Peanlib.FinTupleAntiExact
#print axioms Peanlib.FinTupleAntiExact.rangeStep
#print axioms Peanlib.FinTupleAntiExact.ltUnshift
#print axioms Peanlib.FinTupleAntiExact.antiCF
#print axioms Peanlib.FinTupleAntiExact.rangeLoopPair
#print axioms Peanlib.FinTupleAntiExact.rangePair
#print axioms Peanlib.FinTupleAntiExact.mapMemOrigin
#print axioms Peanlib.FinTupleAntiExact.mapPair
#print axioms Peanlib.FinTupleAntiExact.antiPair
#print axioms Peanlib.FinTupleAntiExact.appendMemOrigin
#print axioms Peanlib.FinTupleAntiExact.appendPair
#print axioms Peanlib.FinTupleAntiExact.flatMemOrigin
#print axioms Peanlib.FinTupleAntiExact.flatPair
#print axioms Peanlib.FinTupleAntiExact.tailInjective
#print axioms Peanlib.FinTupleAntiExact.headNe
#print axioms Peanlib.FinTupleAntiExact.antiNodup
#print axioms Peanlib.FinTupleAntiExact.lexHead
#print axioms Peanlib.FinTupleAntiExact.lexTail
#print axioms Peanlib.FinTupleAntiExact.antiLex
open Lean Elab Command in
run_cmd liftTermElabM do
 let env ← getEnv
 let .ok true := Kernel.isDefEq env {} (mkConst `List.Nat.antidiagonalTuple) (mkConst `Peanlib.FinTupleAntiExact.antiCF) | throwError "kernel rejected tuple antidiagonal clone"
 IO.println "kernel tuple antidiagonal definitional identity"