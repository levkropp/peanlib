import ArgMaxExact
import ReplicateExact
namespace Peanlib.ListMaxExact
open Peanlib.NatRangeExact Peanlib.ArgMaxExact Peanlib.ReplicateExact Peanlib.InitsTailsExact

abbrev maxDirect {α:Type u} [o:LinearOrder α] (l:List α) : WithBot α := @List.maximum α directPre (@LinearOrder.toDecidableLT α o) l
abbrev minDirect {α:Type u} [o:LinearOrder α] (l:List α) : WithTop α := @List.minimum α directPre (@LinearOrder.toDecidableLT α o) l
abbrev baseLE {α:Type u} [o:LinearOrder α] (a b:α) : Prop := @LE.le α directPre.toLE a b
abbrev botLE {α:Type u} [o:LinearOrder α] (a b:WithBot α) : Prop := @LE.le (WithBot α) (@WithBot.instLE α directPre.toLE) a b
abbrev topLE {α:Type u} [o:LinearOrder α] (a b:WithTop α) : Prop := @LE.le (WithTop α) (@WithTop.instLE α directPre.toLE) a b

theorem maxRawMem (c:RangeCert) {α:Type u} [Preorder α] [DecidableLT α] (l:List α) (m:α) (h:l.maximum=some m) : m∈l := maxMem c id l m h

theorem minRawMem (c:RangeCert) {α:Type u} [Preorder α] [DecidableLT α] (l:List α) (m:α) (h:l.minimum=some m) : m∈l := minMem c id l m h

theorem maxRawNone (c:RangeCert) {α:Type u} [Preorder α] [DecidableLT α] (l:List α) : l.maximum=none↔l=[] := maxNone c id l

theorem minRawNone (c:RangeCert) {α:Type u} [Preorder α] [DecidableLT α] (l:List α) : l.minimum=none↔l=[] := minNone c id l

theorem maxRawNotLt (c:RangeCert) {α:Type u} [Preorder α] [DecidableLT α] (l:List α) (a m:α) (ha:a∈l) (hm:l.maximum=some m) : ¬m<a := maxNoBetter c id l a m ha hm

theorem minRawNotLt (c:RangeCert) {α:Type u} [Preorder α] [DecidableLT α] (l:List α) (a m:α) (ha:a∈l) (hm:l.minimum=some m) : ¬a<m := minNoBetter c id l a m ha hm

theorem maxRawNotLtQ (c:RangeCert) {α:Type u} [p:Preorder α] [DecidableLT α] (l:List α) (a:α) (ha:a∈l) : ¬@LT.lt (WithBot α) (@WithBot.instLT α p.toLT) l.maximum (some a) := by
  intro h
  cases e:l.maximum with
  | bot=>have z:l=[]:=(maxRawNone c l).mp e;have hz:a∈([]:List α):=z ▸ ha;exact False.elim (nomatch hz)
  | coe m=>
    change WithBot.LT l.maximum (some a) at h
    rw [e] at h
    cases h with | coe_lt_coe h=>exact maxRawNotLt c l a m ha e h

theorem minRawNotLtQ (c:RangeCert) {α:Type u} [p:Preorder α] [DecidableLT α] (l:List α) (a:α) (ha:a∈l) : ¬@LT.lt (WithTop α) (@WithTop.instLT α p.toLT) (some a) l.minimum := by
  intro h
  cases e:l.minimum with
  | top=>have z:l=[]:=(minRawNone c l).mp e;have hz:a∈([]:List α):=z ▸ ha;exact False.elim (nomatch hz)
  | coe m=>
    rw [e] at h
    cases h with | coe_lt_coe h=>exact minRawNotLt c l a m ha e h

theorem maxLeOfMem (c:RangeCert) {α:Type u} [o:LinearOrder α] (l:List α) (a m:α) (ha:a∈l) (hm:maxDirect l=some m) : baseLE a m := maxLe c id l a m ha hm

theorem minLeOfMem (c:RangeCert) {α:Type u} [o:LinearOrder α] (l:List α) (a m:α) (ha:a∈l) (hm:minDirect l=some m) : baseLE m a := minLe c id l a m ha hm

theorem maxMemQ (c:RangeCert) {α:Type u} [o:LinearOrder α] (l:List α) (a:α) (ha:a∈l) : botLE (some a) (maxDirect l) := by
  cases e:maxDirect l with
  | bot=>have z:l=[]:=(@maxRawNone c α directPre (@LinearOrder.toDecidableLT α o) l).mp e;have hz:a∈([]:List α):=z ▸ ha;exact False.elim (nomatch hz)
  | coe m=>exact WithBot.LE.coe_le_coe (maxLeOfMem c l a m ha e)

theorem minMemQ (c:RangeCert) {α:Type u} [o:LinearOrder α] (l:List α) (a:α) (ha:a∈l) : topLE (minDirect l) (some a) := by
  cases e:minDirect l with
  | top=>have z:l=[]:=(@minRawNone c α directPre (@LinearOrder.toDecidableLT α o) l).mp e;have hz:a∈([]:List α):=z ▸ ha;exact False.elim (nomatch hz)
  | coe m=>exact WithBot.LE.coe_le_coe (minLeOfMem c l a m ha e)

theorem maxEq (c:RangeCert) {α:Type u} [o:LinearOrder α] (l:List α) (m:α) : maxDirect l=some m↔m∈l∧∀ a∈l,baseLE a m := by
  constructor
  · intro hm;exact ⟨@maxRawMem c α directPre (@LinearOrder.toDecidableLT α o) l m hm,fun a ha=>maxLeOfMem c l a m ha hm⟩
  · intro h
    cases e:maxDirect l with
    | bot=>have z:l=[]:=(@maxRawNone c α directPre (@LinearOrder.toDecidableLT α o) l).mp e;have hz:m∈([]:List α):=z ▸ h.1;exact False.elim (nomatch hz)
    | coe n=>
      have hn:=@maxRawMem c α directPre (@LinearOrder.toDecidableLT α o) l n e
      exact congrArg some (@le_antisymm α o.toPartialOrder n m (h.2 n hn) (maxLeOfMem c l m n h.1 e))

theorem minEq (c:RangeCert) {α:Type u} [o:LinearOrder α] (l:List α) (m:α) : minDirect l=some m↔m∈l∧∀ a∈l,baseLE m a := by
  constructor
  · intro hm;exact ⟨@minRawMem c α directPre (@LinearOrder.toDecidableLT α o) l m hm,fun a ha=>minLeOfMem c l a m ha hm⟩
  · intro h
    cases e:minDirect l with
    | top=>have z:l=[]:=(@minRawNone c α directPre (@LinearOrder.toDecidableLT α o) l).mp e;have hz:m∈([]:List α):=z ▸ h.1;exact False.elim (nomatch hz)
    | coe n=>
      have hn:=@minRawMem c α directPre (@LinearOrder.toDecidableLT α o) l n e
      exact congrArg some (@le_antisymm α o.toPartialOrder n m (minLeOfMem c l m n h.1 e) (h.2 n hn))

theorem maxNonempty (c:RangeCert) {α:Type u} [o:LinearOrder α] (l:List α) (h:l≠[]) : maxDirect l≠none := fun e=>h ((@maxRawNone c α directPre (@LinearOrder.toDecidableLT α o) l).mp e)

theorem minNonempty (c:RangeCert) {α:Type u} [o:LinearOrder α] (l:List α) (h:l≠[]) : minDirect l≠none := fun e=>h ((@minRawNone c α directPre (@LinearOrder.toDecidableLT α o) l).mp e)

theorem maxPositive (c:RangeCert) {α:Type u} [o:LinearOrder α] (l:List α) (h:0<l.length) : maxDirect l≠none := maxNonempty c l (fun e=>Nat.not_lt_zero _ (e ▸ h))

theorem minPositive (c:RangeCert) {α:Type u} [o:LinearOrder α] (l:List α) (h:0<l.length) : minDirect l≠none := minNonempty c l (fun e=>Nat.not_lt_zero _ (e ▸ h))

def maxVal (c:RangeCert) {α:Type u} [o:LinearOrder α] (l:List α) (h:0<l.length) : α := WithBot.unbot (maxDirect l) (maxPositive c l h)

def minVal (c:RangeCert) {α:Type u} [o:LinearOrder α] (l:List α) (h:0<l.length) : α := WithTop.untop (minDirect l) (minPositive c l h)

theorem unbotSome {α:Type u} (o:WithBot α) (h:o≠none) : some (WithBot.unbot o h)=o := by cases o with | bot=>exact False.elim (h rfl) | coe a=>rfl

theorem untopSome {α:Type u} (o:WithTop α) (h:o≠none) : some (WithTop.untop o h)=o := by cases o with | top=>exact False.elim (h rfl) | coe a=>rfl

theorem maxValCoe (c:RangeCert) {α:Type u} [LinearOrder α] (l:List α) (h:0<l.length) : (some (maxVal c l h):WithBot α)=maxDirect l := unbotSome _ _

theorem minValCoe (c:RangeCert) {α:Type u} [LinearOrder α] (l:List α) (h:0<l.length) : (some (minVal c l h):WithTop α)=minDirect l := untopSome _ _

theorem maxValMem (c:RangeCert) {α:Type u} [o:LinearOrder α] (l:List α) (h:0<l.length) : maxVal c l h∈l := @maxRawMem c α directPre (@LinearOrder.toDecidableLT α o) l _ (maxValCoe c l h).symm

theorem minValMem (c:RangeCert) {α:Type u} [o:LinearOrder α] (l:List α) (h:0<l.length) : minVal c l h∈l := @minRawMem c α directPre (@LinearOrder.toDecidableLT α o) l _ (minValCoe c l h).symm

theorem maxValBound (c:RangeCert) {α:Type u} [LinearOrder α] (l:List α) (a:α) (ha:a∈l) (h:0<l.length) : baseLE a (maxVal c l h) := maxLeOfMem c l a _ ha (maxValCoe c l h).symm

theorem minValBound (c:RangeCert) {α:Type u} [LinearOrder α] (l:List α) (a:α) (ha:a∈l) (h:0<l.length) : baseLE (minVal c l h) a := minLeOfMem c l a _ ha (minValCoe c l h).symm

theorem getMax (c:RangeCert) {α:Type u} [LinearOrder α] (l:List α) (i:Nat) (hi:i<l.length) (h:0<l.length) : baseLE (l.get ⟨i,hi⟩) (maxVal c l h) := maxValBound c l _ (getMem l ⟨i,hi⟩) h

theorem getMin (c:RangeCert) {α:Type u} [LinearOrder α] (l:List α) (i:Nat) (hi:i<l.length) (h:0<l.length) : baseLE (minVal c l h) (l.get ⟨i,hi⟩) := minValBound c l _ (getMem l ⟨i,hi⟩) h

#print axioms maxRawMem
#print axioms minRawMem
#print axioms maxRawNone
#print axioms minRawNone
#print axioms maxRawNotLt
#print axioms minRawNotLt
#print axioms maxRawNotLtQ
#print axioms minRawNotLtQ
#print axioms maxLeOfMem
#print axioms minLeOfMem
#print axioms maxMemQ
#print axioms minMemQ
#print axioms maxEq
#print axioms minEq
#print axioms maxNonempty
#print axioms minNonempty
#print axioms maxPositive
#print axioms minPositive
#print axioms maxVal
#print axioms minVal
#print axioms unbotSome
#print axioms untopSome
#print axioms maxValCoe
#print axioms minValCoe
#print axioms maxValMem
#print axioms minValMem
#print axioms maxValBound
#print axioms minValBound
#print axioms getMax
#print axioms getMin
end Peanlib.ListMaxExact
