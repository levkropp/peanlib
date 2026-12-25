import Mathlib.Data.Int.Range
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.Int.Lemmas
import NatIntervalCountSupport
import IntIntervalReplay_scope_list_sum_const
namespace Peanlib.IntRange
open Peanlib.SignedCongr Peanlib.NatIntervalCount Peanlib.IntInterval Peanlib.IntIntervalCount Peanlib.IntInitPrime Peanlib.SignedBits Peanlib.SignedDiv Peanlib.IntParityFour Peanlib.Compare

theorem getElemRangePrimeCF (s n i:Nat) (h:i<(List.range' s n).length) : (List.range' s n)[i]'h=s+i := by
  induction n generalizing s i with
  | zero=>exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    cases i with
    | zero=>exact (Nat.add_zero s).symm
    | succ i=>
      have hh:i<(List.range' (s+1) n).length:=Nat.lt_of_succ_lt_succ h
      change (List.range' (s+1) n)[i]'hh=s+i.succ
      exact (ih (s+1) i hh).trans (Nat.add_right_comm s 1 i)

theorem rangeMemByBoundCF (C:CountCert) {n i:Nat} (h:i<n) : i∈List.range n := by
  have bound:i<(List.range n).length:=(rangeLenPA C n).symm ▸ h
  have e:=rangeEqPrimeCF n
  have hh:i<(List.range' 0 n).length:=e ▸ bound
  have idx: (List.range' 0 n)[i]'hh=i:=(getElemRangePrimeCF 0 n i hh).trans (Nat.zero_add i)
  have hm:(List.range' 0 n)[i]'hh∈List.range' 0 n:=List.getElem_mem hh
  exact e.symm ▸ (idx ▸ hm)

theorem memMapCF {α β:Type} (f:α→β) {x:α} {l:List α} (h:x∈l) : f x∈l.map f := by
  induction h with
  | head=>exact .head _
  | tail a h ih=>exact .tail _ ih

theorem memRangeSignedCF (C:CountCert) {m n r:Int} :
    r∈intervalList m (n-m).toNat ↔ m≤r∧r<n := by
  constructor
  · exact intervalMemCF m n
  · intro h
    let k:=(r-m).toNat
    have Ek:Int.ofNat k=r-m:=toNatCastCF (distNonnegCF h.1)
    have E:m+Int.ofNat k=r:=(congrArg (Int.add m) Ek).trans ((intAddCommCF _ _).trans (intSubAddCF r m))
    have lt: r-m<n-m:=(ltAddBothCF r n (-m)).mpr h.2
    have H:Int.ofNat k<n-m:=Ek ▸ lt
    have Hk:k<(n-m).toNat:=by
      cases en:n-m with
      | ofNat z=>rw [en] at H;exact intNatLt.mp H
      | negSucc z=>rw [en] at H;cases H
    exact E ▸ memMapCF (fun j:Nat=>m+Int.ofNat j) (rangeMemByBoundCF C Hk)

theorem leOfLtCF {a b:Int} (h:a<b) : a≤b := by
  open Peanlib.SignedEncoding in
  have hx:(encode a).pos+(encode b).neg<(encode a).neg+(encode b).pos := (rawLtIff _ _).mpr (by rw [decode_encode,decode_encode];exact h)
  open Peanlib.SignedEncoding in
  exact (decode_encode a) ▸ (decode_encode b) ▸ ((le_iff _ _).mp (Nat.le_of_lt hx))

theorem castCovByCF (C:CountCert) {a b:Nat} :
    (Int.ofNat a<Int.ofNat b∧∀ c:Int,Int.ofNat a<c→¬c<Int.ofNat b) ↔ (a<b∧∀ c:Nat,a<c→¬c<b) := by
  constructor
  · rintro ⟨h,H⟩
    exact ⟨intNatLt.mp h,fun c hc hcb=>H (Int.ofNat c) (intNatLt.mpr hc) (intNatLt.mpr hcb)⟩
  · rintro ⟨h,H⟩
    refine ⟨intNatLt.mpr h,fun c hc hcb=>?_⟩
    have mem: c∈intervalList (Int.ofNat a) (Int.ofNat b-Int.ofNat a).toNat:=(memRangeSignedCF C).mpr ⟨leOfLtCF hc,hcb⟩
    obtain ⟨j,hj,e⟩:=mapMemExistsCF _ _ mem
    have E:Int.ofNat (a+j)=c:=e
    have L:Int.ofNat a<Int.ofNat (a+j):=by rw [E];exact hc
    have U:Int.ofNat (a+j)<Int.ofNat b:=by rw [E];exact hcb
    exact H (a+j) (intNatLt.mp L) (intNatLt.mp U)

theorem nonnegCastRangeCF (C:CountCert) {a:Int} (ha:0≤a) : ∃ k:Nat,Int.ofNat k=a := by
  have L:a<a+1:=by
    have h:=addLtNatCF a (Nat.zero_lt_succ 0)
    rw [show a+Int.ofNat 0=a from addZeroCF a] at h
    exact h
  have M:a∈intervalList 0 (a+1-0).toNat:=(memRangeSignedCF C).mpr ⟨ha,L⟩
  obtain ⟨k,hk,e⟩:=mapMemExistsCF _ _ M
  exact ⟨k,(zeroAddCF _).symm.trans e⟩

theorem absStrictMonoCF (C:CountCert) {a b:Int} (ha:0≤a) (hb:0≤b) (hab:a<b) : a.natAbs<b.natAbs := by
  obtain ⟨i,hi⟩:=nonnegCastRangeCF C ha
  obtain ⟨j,hj⟩:=nonnegCastRangeCF C hb
  rw [←hi,←hj] at hab
  rw [←hi,←hj]
  exact intNatLt.mp hab

theorem negLtReverseCF {a b:Int} (h:a<b) : -b< -a := by
  have H:=(ltAddBothCF a b ((-a)+(-b))).mpr h
  have E1:a+((-a)+(-b))= -b:=(intAddAssocCF _ _ _).symm.trans ((congrArg (fun z:Int=>z+(-b)) (intSubSelfCF a)).trans (zeroAddCF _))
  have E2:b+((-a)+(-b))= -a:=(congrArg (Int.add b) (intAddCommCF _ _)).trans ((intAddAssocCF _ _ _).symm.trans ((congrArg (fun z:Int=>z+(-a)) (intSubSelfCF b)).trans (zeroAddCF _)))
  rw [E1,E2] at H
  exact H

theorem nonposNegNonnegCF {a:Int} (h:a≤0) : 0≤-a := by
  cases a with
  | negSucc a=>exact Int.ofNat_nonneg _
  | ofNat a=>
    cases a with
    | zero=>exact Int.ofNat_nonneg _
    | succ a=>cases h

theorem absStrictAntiCF (C:CountCert) {a b:Int} (ha:a≤0) (hb:b≤0) (hab:a<b) : b.natAbs<a.natAbs := by
  have H:=absStrictMonoCF C (nonposNegNonnegCF hb) (nonposNegNonnegCF ha) (negLtReverseCF hab)
  rw [Peanlib.IntUnit.intNatAbsNegCF,Peanlib.IntUnit.intNatAbsNegCF] at H
  exact H

theorem ltOfLeNeCF {a b:Int} (h:a≤b) (hn:a≠b) : a<b := by
  open Peanlib.SignedEncoding in
  have p:Le (encode a) (encode b):=(le_iff _ _).mpr (by rw [decode_encode,decode_encode];exact h)
  open Peanlib.SignedEncoding in
  have ne:(encode a).pos+(encode b).neg≠(encode a).neg+(encode b).pos:=fun e=>hn ((decode_encode a).symm.trans (((eqv_iff _ _).mp e).trans (decode_encode b)))
  open Peanlib.SignedEncoding in
  have H:decode (encode a)<decode (encode b):=(rawLtIff _ _).mp (Nat.lt_of_le_of_ne p ne)
  rw [Peanlib.SignedEncoding.decode_encode,Peanlib.SignedEncoding.decode_encode] at H
  exact H

theorem absInjNonnegCF (C:CountCert) {a b:Int} (ha:0≤a) (hb:0≤b) (h:a.natAbs=b.natAbs) : a=b := by
  by_cases e:a=b
  · exact e
  · exact (intLeTotalCF a b).elim (fun le=>False.elim (Nat.ne_of_lt (absStrictMonoCF C ha hb (ltOfLeNeCF le e)) h)) (fun le=>False.elim (Nat.ne_of_lt (absStrictMonoCF C hb ha (ltOfLeNeCF le (fun q=>e q.symm))) h.symm))

theorem absInjNonposCF (C:CountCert) {a b:Int} (ha:a≤0) (hb:b≤0) (h:a.natAbs=b.natAbs) : a=b := by
  by_cases e:a=b
  · exact e
  · exact (intLeTotalCF a b).elim (fun le=>False.elim (Nat.ne_of_lt (absStrictAntiCF C ha hb (ltOfLeNeCF le e)) h.symm)) (fun le=>False.elim (Nat.ne_of_lt (absStrictAntiCF C hb ha (ltOfLeNeCF le (fun q=>e q.symm))) h))
end Peanlib.IntRange
#print axioms Peanlib.IntRange.memRangeSignedCF

#print axioms Peanlib.IntRange.castCovByCF
#print axioms Peanlib.IntRange.absStrictMonoCF
#print axioms Peanlib.IntRange.absStrictAntiCF
#print axioms Peanlib.IntRange.absInjNonnegCF
#print axioms Peanlib.IntRange.absInjNonposCF
