import ListCountErase
namespace Peanlib.ListCountMap
open Peanlib.FinTableBase
open Peanlib.FinCountClean
open Peanlib.FinSumClean hiding Cert
open Peanlib.ListBoolCount hiding Cert
open Peanlib.ListCountErase
theorem equalCode (F G:Nat→Nat) (n:Nat) (h:∀ i<n,F i=G i) {a b e f:Nat} (t:Table a b n F) (u:Table e f n G) :
    Relation a b e f n n 0 := by
  intro i x y hi hx hy no
  have e := (cellUnique hx (t i hi)).trans ((h i ((nLtIff _ _).mp hi)).trans (cellUnique hy (u i hi)).symm)
  exact no (fun _=>e.trans (Nat.add_zero y).symm) (fun _=>e)
theorem sameTally (c:Peanlib.FinSumClean.Cert) (F G:Nat→Nat) (n:Nat) (h:∀ i<n,F i=G i) :
    tally F n=tally G n := by
  apply Decidable.byContradiction
  intro no
  apply tableExists (sumAppend c) F n
  intro a ha; apply ha; intro b t
  apply tableExists (sumAppend c) (tally F) (n+1)
  intro x hx; apply hx; intro y u
  apply tableExists (sumAppend c) G n
  intro e he; apply he; intro f v
  apply tableExists (sumAppend c) (tally G) (n+1)
  intro g hg; apply hg; intro h' w
  exact deltaLaw c a b x y e f g h' n n 0 (stepsCode F t u) (stepsCode G v w)
    (u 0 ((nLtIff _ _).mpr (Nat.succ_pos n))) (w 0 ((nLtIff _ _).mpr (Nat.succ_pos n))) (equalCode F G n h t v)
    n (tally G n) (tally F n) ((nLeIff _ _).mpr (Nat.le_refl _))
    (w n ((nLtIff _ _).mpr (Nat.lt_succ_self n))) (u n ((nLtIff _ _).mpr (Nat.lt_succ_self n)))
    (fun same _=>no (same ((nLeIff _ _).mpr (Nat.le_refl _))))
theorem mapLen {α:Type u} {β:Type v} (f:α→β) (l:List α) : (l.map f).length=l.length := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg Nat.succ ih
theorem beqInjective {α:Type u} {β:Type v} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f:α→β) (hf:Function.Injective f) (a b:α) : (f b==f a)=(b==a) := by
  cases e:b==a with
  | false =>
    cases ee:f b==f a with
    | false=>rfl
    | true=>exact False.elim (Bool.noConfusion (e.symm.trans (congrArg (fun z=>z==a) (hf (eq_of_beq ee)) |>.trans (beq_self_eq_true a))))
  | true => exact (congrArg (fun z=>f z==f a) (eq_of_beq e)).trans (beq_self_eq_true _)
theorem mapRead {α:Type u} {β:Type v} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (l:List α) (f:α→β) (hf:Function.Injective f) (a:α) (i:Nat) (hi:i<l.length) :
    readBool (fun b=>b==f a) (l.map f) i=readBool (fun b=>b==a) l i := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons b l ih =>
    cases i with
    | zero =>
      change (if f b==f a then 1 else 0)=(if b==a then 1 else 0)
      exact congrArg (fun x:Bool=>if x then 1 else 0) (beqInjective f hf a b)
    | succ i=>exact ih i (Nat.lt_of_succ_lt_succ hi)
theorem countMap (c:Peanlib.ListCountErase.Cert) {α:Type u} {β:Type v} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (l:List α) (f:α→β) (hf:Function.Injective f) (a:α) : (l.map f).count (f a)=l.count a := by
  change (l.map f).countP (fun b=>b==f a)=l.countP (fun b=>b==a)
  exact (countTally (fun b=>b==f a) (l.map f)).trans ((congrArg (tally (readBool (fun b=>b==f a) (l.map f))) (mapLen f l)).trans
    ((sameTally (sumCert c) (readBool (fun b=>b==f a) (l.map f)) (readBool (fun b=>b==a) l) l.length (mapRead l f hf a)).trans (countTally (fun b=>b==a) l).symm))
end Peanlib.ListCountMap
#print axioms Peanlib.ListCountMap.equalCode
#print axioms Peanlib.ListCountMap.sameTally
#print axioms Peanlib.ListCountMap.mapLen
#print axioms Peanlib.ListCountMap.beqInjective
#print axioms Peanlib.ListCountMap.mapRead
#print axioms Peanlib.ListCountMap.countMap
