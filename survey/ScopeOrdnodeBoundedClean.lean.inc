namespace Peanlib.OrdnodeBounded
open Ordnode
universe u v

def cleanNotBit2 {α:Type u} (o:Option α):Prop := Peanlib.ScopeListSum.cleanLand 1 (Nat.shiftRight 2 o.ctorIdx)≠1

def optSomeSparseCF {α:Type u} {motive:Option α→Sort v} (o:Option α) (someF:(a:α)→motive (some a)) (noneF:cleanNotBit2 o→motive o) : motive o :=
  Option.rec (motive:=fun q=>(cleanNotBit2 q→motive q)→motive q) (fun e=>e (by change Peanlib.ScopeListSum.cleanLand 1 2≠1;decide)) (fun a _=>someF a) o noneF

def boundedStepCF {α:Type u} [Preorder α] (t:Ordnode α)
    (rec:Ordnode.below (motive:=fun _ : Ordnode α=>Option α→Option α→Prop) t) (lo hi:Option α) : Prop :=
  Ordnode.casesOn (motive:=fun t=>Ordnode.below (motive:=fun _ : Ordnode α=>Option α→Option α→Prop) t→Prop) t
    (optSomeSparseCF (motive:=fun _=>Ordnode.below (motive:=fun _ : Ordnode α=>Option α→Option α→Prop) Ordnode.nil→Prop) lo
      (fun a=>optSomeSparseCF (motive:=fun _=>Ordnode.below (motive:=fun _ : Ordnode α=>Option α→Option α→Prop) Ordnode.nil→Prop) hi (fun b _=>a<b) (fun _ _=>True)) (fun _ _=>True))
    (fun _ _ x _ r=>r.1.1 lo (some x) ∧ r.2.1 (some x) hi) rec

def boundedCF {α:Type u} [Preorder α] (t:Ordnode α) (lo hi:Option α) : Prop :=
  Ordnode.brecOn (motive:=fun _ : Ordnode α=>Option α→Option α→Prop) t boundedStepCF lo hi

def boundPairCF {α:Type u} [Preorder α] (lo hi:Option α) : Prop :=
  optSomeSparseCF (motive:=fun _=>Prop) lo (fun a=>optSomeSparseCF (motive:=fun _=>Prop) hi (fun b=>a<b) (fun _=>True)) (fun _=>True)

def chainBoundsCF {α:Type u} [Preorder α] (lo:Option α) : List α→Option α→Prop
  | [], hi=>boundPairCF lo hi
  | a::l,hi=>boundPairCF lo (some a) ∧ chainBoundsCF (some a) l hi
end Peanlib.OrdnodeBounded
