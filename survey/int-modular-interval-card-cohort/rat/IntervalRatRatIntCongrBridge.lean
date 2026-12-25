import IntervalRatRatIntSemantic
import IntervalRatGraphSupport
import Mathlib.Data.Int.ModEq

namespace Peanlib.IntervalRatSignedCongr
open Peanlib.IntervalRatSignedEncoding
open Peanlib.IntervalRatCompare

def rawCongr (m a b : Code) : Prop :=
  ∃ u v : Nat, Eqv a (rawAdd b (rawMul m ⟨u,v⟩))

theorem rawCongrDecode (m a b : Code) : rawCongr m a b ↔ ∃ t : Int, decode a = decode b+decode m*t := by
  constructor
  · intro H
    obtain ⟨u,v,e⟩ := H
    exact ⟨decode ⟨u,v⟩,((eqv_iff _ _).mp e).trans (add_correct _ _ rfl (rawMul_correct _ _))⟩
  · intro H
    obtain ⟨t,e⟩ := H
    exact ⟨(encode t).pos,(encode t).neg,(eqv_iff _ _).mpr (e.trans (add_correct _ _ rfl (mul_correct _ _ rfl (decode_encode t))).symm)⟩

theorem zeroAddCF (a:Int) : 0+a=a := by
  cases a with
  | ofNat a => exact congrArg Int.ofNat (Nat.zero_add a)
  | negSucc a => exact Peanis.Analysis.IntervalRatDifference.neg a

theorem rawDvd (m a : Code) : rawCongr m a (natCode 0) ↔ decode m ∣ decode a := by
  refine (rawCongrDecode _ _ _).trans ?_
  constructor
  · intro H; obtain ⟨t,e⟩ := H
    exact ⟨t,e.trans (zeroAddCF _)⟩
  · intro H; obtain ⟨t,e⟩ := H
    exact ⟨t,e.trans (zeroAddCF _).symm⟩

def natCongr (m : Nat) (a b : Code) : Prop :=
  ∃ u v : Nat, a.pos+b.neg+m*v = a.neg+b.pos+m*u

theorem rawNatural (m : Nat) (a b : Code) : rawCongr (natCode m) a b ↔ natCongr m a b := by
  constructor
  · intro H; obtain ⟨u,v,e⟩ := H
    change a.pos+(b.neg+(0*u+m*v))=a.neg+(b.pos+(m*u+0*v)) at e
    rw [Nat.zero_mul,Nat.zero_add,Nat.zero_mul,Nat.add_zero,←Nat.add_assoc,←Nat.add_assoc] at e
    exact ⟨u,v,e⟩
  · intro H; obtain ⟨u,v,e⟩ := H
    refine ⟨u,v,?_⟩
    change a.pos+(b.neg+(0*u+m*v))=a.neg+(b.pos+(m*u+0*v))
    rw [Nat.zero_mul,Nat.zero_add,Nat.zero_mul,Nat.add_zero,←Nat.add_assoc,←Nat.add_assoc]
    exact e

theorem rawNegNatural (m : Nat) (a b : Code) : rawCongr (rawNeg (natCode m)) a b ↔ natCongr m a b := by
  constructor
  · intro H; obtain ⟨u,v,e⟩ := H
    change a.pos+(b.neg+(m*u+0*v))=a.neg+(b.pos+(0*u+m*v)) at e
    rw [Nat.zero_mul,Nat.add_zero,Nat.zero_mul,Nat.zero_add,←Nat.add_assoc,←Nat.add_assoc] at e
    exact ⟨v,u,e⟩
  · intro H; obtain ⟨u,v,e⟩ := H
    refine ⟨v,u,?_⟩
    change a.pos+(b.neg+(m*v+0*u))=a.neg+(b.pos+(0*v+m*u))
    rw [Nat.zero_mul,Nat.add_zero,Nat.zero_mul,Nat.zero_add,←Nat.add_assoc,←Nat.add_assoc]
    exact e

theorem natCongrEq (m:Nat) (a b:Code) (h:Eqv a b) : natCongr m a b := by
  refine ⟨0,0,?_⟩
  rw [Nat.mul_zero,Nat.add_zero,Nat.add_zero]
  exact h

theorem natCongrSymm (m:Nat) (a b:Code) : natCongr m a b → natCongr m b a := by
  rintro ⟨u,v,e⟩
  exact ⟨v,u,by rw [Nat.add_comm b.pos a.neg,Nat.add_comm b.neg a.pos]; exact e.symm⟩

private theorem interleave (a b c d v t : Nat) :
    ((a+c)+(v+t))+(b+d) = (a+d+v)+(b+c+t) := by
  calc
    _ = ((a+c)+(b+d))+(v+t) := Nat.add_right_comm _ _ _
    _ = ((a+c)+(d+b))+(v+t) := congrArg (fun x => (a+c)+x+(v+t)) (Nat.add_comm b d)
    _ = ((a+d)+(c+b))+(v+t) := congrArg (fun x => x+(v+t)) (Nat.add_add_add_comm a c d b)
    _ = ((a+d)+(b+c))+(v+t) := congrArg (fun x => (a+d)+x+(v+t)) (Nat.add_comm c b)
    _ = _ := Nat.add_add_add_comm (a+d) (b+c) v t

private theorem cancelRightCF {a b:Nat} (c:Nat) : a+c=b+c → a=b := by
  induction c with
  | zero => exact id
  | succ c ih => intro e; exact ih (Nat.succ.inj e)

theorem natCongrTrans (m:Nat) (a b c:Code) :
  natCongr m a b → natCongr m b c → natCongr m a c := by
  rintro ⟨u,v,e⟩ ⟨s,t,f⟩
  refine ⟨u+s,v+t,?_⟩
  apply cancelRightCF (b.pos+b.neg)
  rw [Nat.mul_add,Nat.mul_add]
  calc
    _ = (a.pos+b.neg+m*v)+(b.pos+c.neg+m*t) := interleave a.pos b.pos c.neg b.neg (m*v) (m*t)
    _ = (a.neg+b.pos+m*u)+(b.neg+c.pos+m*s) := (congrArg (fun x => x+(b.pos+c.neg+m*t)) e).trans (congrArg (fun x => (a.neg+b.pos+m*u)+x) f)
    _ = _ := ((congrArg (fun x => ((a.neg+c.pos)+(m*u+m*s))+x) (Nat.add_comm b.pos b.neg)).trans (interleave a.neg b.neg c.pos b.pos (m*u) (m*s))).symm

theorem natCongrDecode (m:Nat) (a b:Code) :
  natCongr m a b ↔ ∃ t:Int, decode a=decode b+(m:Int)*t :=
  (rawNatural m _ _).symm.trans ((rawCongrDecode _ _ _).trans (by rw [natCode_correct]))

theorem naturalize (m a b:Code) :
  rawCongr m a b ↔ natCongr (decode m).natAbs a b := by
  have H:=rawCongrDecode m a b
  cases e : decode m with
  | ofNat k =>
    rw [e] at H
    exact H.trans (natCongrDecode k a b).symm
  | negSucc k =>
    have h : decode (rawNeg (natCode (k+1))) = Int.negSucc k :=
      Peanis.Analysis.IntervalRatDifference.neg k
    rw [e] at H
    have K:=rawCongrDecode (rawNeg (natCode (k+1))) a b
    rw [h] at K
    exact H.trans (K.symm.trans (rawNegNatural _ _ _))

theorem repPositive (a m:Nat) (hm:0<m) : natCongr m (encode (Int.ofNat a)) (natCode (a%m)) := by
  refine ⟨a/m,0,?_⟩
  change (a+0)+m*0 = (0+a%m)+m*(a/m)
  rw [Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.add_comm (a%m)]
  exact (splitNat hm a).symm

theorem repNegative (a m:Nat) (hm:0<m) :
    natCongr m (encode (Int.negSucc a)) (natCode (m-(a%m+1))) := by
  let r:=m-(a%m+1)
  have hs : a%m+1 ≤ m := Nat.mod_lt a hm
  have hr : (a%m+1)+r=m := addSub hs
  have hq := splitNat hm a
  refine ⟨0,a/m+1,?_⟩
  change (0+0)+m*(a/m+1) = ((a+1)+r)+m*0
  rw [Nat.zero_add,Nat.mul_zero,Nat.add_zero,Nat.mul_add,Nat.mul_one]
  calc
    _ = (m*(a/m)+a%m)+(1+r) := by
      exact (congrArg (fun z => m*(a/m)+z) (hr.symm.trans (Nat.add_assoc _ _ _))).trans (Nat.add_assoc _ _ _).symm
    _ = a+(1+r) := congrArg (fun x => x+(1+r)) hq
    _ = _ := (Nat.add_assoc a 1 r).symm

theorem remRep (x n:Int) (hm:0<n.natAbs) :
    ∃ r:Nat, x%n=(r:Int) ∧ r<n.natAbs ∧ natCongr n.natAbs (encode x) (natCode r) := by
  cases x with
  | ofNat a =>
    exact ⟨a%n.natAbs,rfl,Nat.mod_lt a hm,repPositive a n.natAbs hm⟩
  | negSucc a =>
    let m:=n.natAbs
    let r:=m-(a%m+1)
    have hl:a%m+1≤m:=Nat.mod_lt a hm
    have hzero : (a%m+1)-m=0 := subZero hl
    refine ⟨r,?_,?_,repNegative a m hm⟩
    · change Int.subNatNat m (a%m+1)=Int.ofNat r
      exact Int.subNatNat_of_sub_eq_zero hzero
    · exact Nat.sub_lt hm (Nat.succ_pos _)

theorem remZero (x n:Int) (h:n.natAbs=0) : x%n=x := by
  cases x with
  | ofNat a =>
    change Int.ofNat (a%n.natAbs)=Int.ofNat a
    rw [h,modZero]
  | negSucc a =>
    change Int.subNatNat n.natAbs (a%n.natAbs+1)=Int.negSucc a
    rw [h,modZero]
    exact Peanis.Analysis.IntervalRatDifference.neg a

theorem natCongrTransport (m : Nat) (a b c d : Code)
    (h : decode a=decode c) (k : decode b=decode d) : natCongr m a b ↔ natCongr m c d := by
  calc
    _ ↔ ∃ t:Int, decode a=decode b+(m:Int)*t := natCongrDecode _ _ _
    _ ↔ ∃ t:Int, decode c=decode d+(m:Int)*t := by rw [h,k]
    _ ↔ _ := (natCongrDecode _ _ _).symm

theorem modEqOrdinary (n a b:Int) :
    natCongr n.natAbs (encode a) (encode b) ↔ Int.ModEq n a b := by
  by_cases h:n.natAbs=0
  · rw [h]
    unfold Int.ModEq
    rw [remZero a n h,remZero b n h]
    constructor
    · rintro ⟨u,v,e⟩
      rw [Nat.zero_mul,Nat.zero_mul,Nat.add_zero,Nat.add_zero] at e
      exact (decode_encode a).symm.trans (((eqv_iff _ _).mp e).trans (decode_encode b))
    · intro e
      exact natCongrEq _ _ _ ((eqv_iff _ _).mpr ((decode_encode a).trans (e.trans (decode_encode b).symm)))
  · have hm := Nat.pos_of_ne_zero h
    obtain ⟨r,er,hr,ar⟩ := remRep a n hm
    obtain ⟨s,es,hs,bs⟩ := remRep b n hm
    unfold Int.ModEq
    rw [er,es]
    constructor
    · intro g
      have H:=natCongrTrans _ _ _ _ (natCongrSymm _ _ _ ar) (natCongrTrans _ _ _ _ g bs)
      obtain ⟨u,v,e⟩ := H
      change (r+0)+n.natAbs*v=(0+s)+n.natAbs*u at e
      rw [Nat.add_zero,Nat.zero_add,Nat.add_comm r,Nat.add_comm s] at e
      exact congrArg Int.ofNat (splitUnique hr hs e).2
    · intro e
      have z : r=s := Int.ofNat.inj e
      subst s
      exact natCongrTrans _ _ _ _ ar (natCongrSymm _ _ _ bs)

theorem rawModEq (n a b:Code) :
    rawCongr n a b ↔ Int.ModEq (decode n) (decode a) (decode b) :=
  (naturalize _ _ _).trans ((natCongrTransport _ _ _ _ _ (decode_encode _).symm (decode_encode _).symm).trans (modEqOrdinary _ _ _))

end Peanlib.IntervalRatSignedCongr

#print axioms Peanlib.IntervalRatSignedCongr.rawCongrDecode
#print axioms Peanlib.IntervalRatSignedCongr.zeroAddCF
#print axioms Peanlib.IntervalRatSignedCongr.rawDvd
#print axioms Peanlib.IntervalRatSignedCongr.rawNatural
#print axioms Peanlib.IntervalRatSignedCongr.rawNegNatural
#print axioms Peanlib.IntervalRatSignedCongr.natCongrEq
#print axioms Peanlib.IntervalRatSignedCongr.natCongrSymm
#print axioms Peanlib.IntervalRatSignedCongr.natCongrTrans
#print axioms Peanlib.IntervalRatSignedCongr.natCongrDecode
#print axioms Peanlib.IntervalRatSignedCongr.naturalize
#print axioms Peanlib.IntervalRatSignedCongr.repPositive
#print axioms Peanlib.IntervalRatSignedCongr.repNegative
#print axioms Peanlib.IntervalRatSignedCongr.remRep
#print axioms Peanlib.IntervalRatSignedCongr.remZero
#print axioms Peanlib.IntervalRatSignedCongr.natCongrTransport
#print axioms Peanlib.IntervalRatSignedCongr.modEqOrdinary
#print axioms Peanlib.IntervalRatSignedCongr.rawModEq

namespace Peanlib.IntervalRatSignedCongr
open Peanlib.IntervalRatSignedEncoding

def negCongr (m a b : Code) : Prop :=
  (∀ u : Nat, ((∀ v : Nat, Eqv a (rawAdd b (rawMul m ⟨u,v⟩)) → False) → False) → False) → False

theorem negCongrIff (m a b:Code) : negCongr m a b ↔ rawCongr m a b := by
  constructor
  · intro h
    apply (rawModEq _ _ _).mpr
    change decode a % decode m = decode b % decode m
    apply Decidable.byContradiction
    intro no
    apply h
    intro u z
    apply z
    intro v e
    exact no ((rawModEq _ _ _).mp ⟨u,v,e⟩)
  · rintro ⟨u,v,e⟩ h
    exact h u (fun k => k v e)

theorem modEqBridge (m a b : Code) {n x y : Int}
  (hm:decode m=n) (ha:decode a=x) (hb:decode b=y) : negCongr m a b ↔ Int.ModEq n x y := by
  apply (negCongrIff _ _ _).trans
  apply (rawModEq _ _ _).trans
  rw [hm,ha,hb]

theorem dvdBridge (m a : Code) {n x : Int}
  (hm:decode m=n) (ha:decode a=x) : negCongr m a (natCode 0) ↔ n ∣ x := by
  apply (negCongrIff _ _ _).trans
  apply (rawDvd _ _).trans
  rw [hm,ha]

theorem stableModEq (n x y:Int) : (¬¬Int.ModEq n x y) → Int.ModEq n x y :=
  fun h => Decidable.byContradiction h

theorem stableDvd (n x:Int) : (¬¬(n ∣ x)) → n ∣ x := by
  intro h
  let m := encode n
  let a := encode x
  have H := dvdBridge m a (decode_encode _) (decode_encode _)
  apply H.mp
  intro no
  exact h (fun yes => H.mpr yes no)

theorem congrImp {P Q A B : Prop} (p:P↔A) (q:Q↔B) : (P→Q) ↔ (A→B) :=
  ⟨fun f ha => q.mp (f (p.mpr ha)), fun f hp => q.mpr (f (p.mp hp))⟩

theorem stableIffBridge {P Q A B : Prop}
  (p:P↔A) (q:Q↔B) (sa:(¬¬A)→A) (sb:(¬¬B)→B) :
    (¬((P→Q)→(Q→P)→False)) ↔ (A↔B) := by
  constructor
  · intro h
    constructor
    · intro a
      apply sb
      intro nb
      exact h (fun pq _ => nb (q.mp (pq (p.mpr a))))
    · intro b
      apply sa
      intro na
      exact h (fun _ qp => na (p.mp (qp (q.mpr b))))
  · intro H no
    exact no ((congrImp p q).mpr H.mp) ((congrImp q p).mpr H.mpr)

end Peanlib.IntervalRatSignedCongr

#print axioms Peanlib.IntervalRatSignedCongr.negCongrIff
#print axioms Peanlib.IntervalRatSignedCongr.modEqBridge
#print axioms Peanlib.IntervalRatSignedCongr.dvdBridge
#print axioms Peanlib.IntervalRatSignedCongr.stableModEq
#print axioms Peanlib.IntervalRatSignedCongr.stableDvd
#print axioms Peanlib.IntervalRatSignedCongr.congrImp
#print axioms Peanlib.IntervalRatSignedCongr.stableIffBridge
