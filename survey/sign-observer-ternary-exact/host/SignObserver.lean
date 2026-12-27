-- DRAFT full actual sign observer types. The arbitrary original carrier/order
-- and original supplied decidability are retained. PA only classifies the
-- actual resulting finite ternary sign tag.
import GroupedPort
import Mathlib.Data.Sign.Defs
open Peanlib.CloudSignOrder
namespace Peanlib.SignObserver
universe u v
variable {A:Type u}
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def leCF (P:Preorder A)(a b:A):Prop:=@LE.le A P.toLE a b
def ltCF (P:Preorder A)(a b:A):Prop:=@LT.lt A P.toLT a b

def signValCF [Zero A](P:Preorder A)(D:@DecidableLT A P.toLT)(a:A):SignType :=
  @ite SignType (ltCF P 0 a) (D 0 a) .pos
    (@ite SignType (ltCF P a 0) (D a 0) .neg .zero)

theorem ltViewCF (P:Preorder A)(a b:A):ltCF P a b↔leCF P a b∧¬leCF P b a :=
  @Preorder.lt_iff_le_not_ge A P a b

theorem ltAsymmCF (P:Preorder A){a b:A}(h:ltCF P a b):¬ltCF P b a :=
  fun r=>((ltViewCF P a b).mp h).2 ((ltViewCF P b a).mp r).1

theorem posReadCF [Zero A](P:Preorder A)(D:@DecidableLT A P.toLT)(a:A)
    (e:signValCF P D a=SignType.pos):ltCF P 0 a := by
  cases D 0 a with
  | isTrue h=>exact h
  | isFalse h=>
    have bad: (@ite SignType (ltCF P a 0) (D a 0) .neg .zero)=SignType.pos:=by
      unfold signValCF at e
      exact (if_neg h).symm.trans e
    cases D a 0 with
    | isTrue hn=>have n:SignType.neg=SignType.pos:=(if_pos hn).symm.trans bad;exact nomatch n
    | isFalse hn=>have n:SignType.zero=SignType.pos:=(if_neg hn).symm.trans bad;exact nomatch n

theorem negReadCF [Zero A](P:Preorder A)(D:@DecidableLT A P.toLT)(a:A)
    (e:signValCF P D a=SignType.neg):ltCF P a 0 := by
  cases D 0 a with
  | isTrue hp=>
    have n:SignType.pos=SignType.neg:=(if_pos hp).symm.trans e
    exact nomatch n
  | isFalse hp=>
    have ee:(@ite SignType (ltCF P a 0) (D a 0) .neg .zero)=SignType.neg:=(if_neg hp).symm.trans e
    cases D a 0 with
    | isTrue hn=>exact hn
    | isFalse hn=>have n:SignType.zero=SignType.neg:=(if_neg hn).symm.trans ee;exact nomatch n

theorem zeroReadCF [Zero A](P:Preorder A)(D:@DecidableLT A P.toLT)(a:A)
    (e:signValCF P D a=SignType.zero):¬ltCF P 0 a∧¬ltCF P a 0 := by
  constructor
  · intro h
    have n:SignType.pos=SignType.zero:=(if_pos h).symm.trans e
    exact nomatch n
  · intro h
    have q:¬ltCF P 0 a:=ltAsymmCF P h
    have n:SignType.neg=SignType.zero:=((if_neg q).trans (if_pos h)).symm.trans e
    exact nomatch n

-- Actual certified PA ternary trichotomy, with source observer payload
-- reconstructed from the exact native decision tree, not an assumption
-- that an arbitrary supplied type is coded by naturals.
theorem observePA [Zero A](P:Preorder A)(D:@DecidableLT A P.toLT)(a:A):
    (signValCF P D a=.neg∧ltCF P a 0)∨
    (signValCF P D a=.zero∧¬ltCF P 0 a∧¬ltCF P a 0)∨
    (signValCF P D a=.pos∧ltCF P 0 a) := by
  obtain e|e|e:=Peanlib.CloudSignOrder.trichotomy (signValCF P D a)
  · exact Or.inl ⟨e,negReadCF P D a e⟩
  · exact Or.inr (Or.inl ⟨e,zeroReadCF P D a e⟩)
  · exact Or.inr (Or.inr ⟨e,posReadCF P D a e⟩)

section Pre
variable [Zero A][P:Preorder A][D:@DecidableLT A P.toLT]{a:A}

theorem exact_sign_pos (ha:ltCF P 0 a):signValCF P D a=SignType.pos := by
  obtain ⟨e,hn⟩|⟨e,no,_⟩|⟨e,_⟩:=observePA P D a
  · exact False.elim (ltAsymmCF P ha hn)
  · exact False.elim (no ha)
  · exact e

theorem exact_sign_neg (ha:ltCF P a 0):signValCF P D a=SignType.neg := by
  obtain ⟨e,_⟩|⟨e,_,no⟩|⟨e,hp⟩:=observePA P D a
  · exact e
  · exact False.elim (no ha)
  · exact False.elim (ltAsymmCF P ha hp)

theorem exact_sign_eq_one_iff : signValCF P D a=SignType.pos↔ltCF P 0 a :=
  ⟨posReadCF P D a,exact_sign_pos⟩

theorem exact_sign_eq_neg_one_iff : signValCF P D a=SignType.neg↔ltCF P a 0 :=
  ⟨negReadCF P D a,exact_sign_neg⟩
end Pre

section Lin
variable [Zero A][L:LinearOrder A]{a b:A}
abbrev LP:=L.toPartialOrder.toPreorder
abbrev LD:=L.toDecidableLT

theorem strictOfLeNeCF {x y:A}(h:leCF LP x y)(ne:x≠y):ltCF LP x y :=
  (ltViewCF LP x y).mpr ⟨h,fun hr=>ne (@PartialOrder.le_antisymm A L.toPartialOrder x y h hr)⟩

theorem zeroObsEqCF (h₁:¬ltCF LP 0 a)(h₂:¬ltCF LP a 0):a=0 := by
  cases L.toDecidableEq a 0 with
  | isTrue e=>exact e
  | isFalse ne=>
    exact False.elim ((L.le_total a 0).elim
      (fun h=>h₂ (strictOfLeNeCF h ne)) (fun h=>h₁ (strictOfLeNeCF h (fun e=>ne e.symm))))

theorem exact_sign_eq_zero_iff : signValCF LP LD a=SignType.zero↔a=0 := by
  constructor
  · intro e;have z:=zeroReadCF LP LD a e;exact zeroObsEqCF z.1 z.2
  · intro e
    subst a
    have no:¬ltCF LP (0:A) 0:=fun h=>((ltViewCF LP 0 0).mp h).2 (@Preorder.le_refl A LP 0)
    obtain ⟨e,h⟩|⟨e,_,_⟩|⟨e,h⟩:=observePA LP LD (0:A)
    · exact False.elim (no h)
    · exact e
    · exact False.elim (no h)

theorem exact_sign_ne_zero : signValCF LP LD a≠SignType.zero↔a≠0 :=
  ⟨fun h e=>h (exact_sign_eq_zero_iff.mpr e),fun h e=>h (exact_sign_eq_zero_iff.mp e)⟩

theorem exact_sign_nonneg_iff : SignType.LE SignType.zero (signValCF LP LD a)↔leCF LP 0 a := by
  constructor
  · intro h
    obtain e|e:=Peanlib.CloudSignOrder.nonneg_iff.mp h
    · exact (exact_sign_eq_zero_iff.mp e).symm ▸ @Preorder.le_refl A LP 0
    · exact ((ltViewCF LP 0 a).mp (posReadCF LP LD a e)).1
  · intro h
    apply Peanlib.CloudSignOrder.nonneg_iff.mpr
    obtain ⟨e,hn⟩|⟨e,_,_⟩|⟨e,_⟩:=observePA LP LD a
    · exact False.elim (((ltViewCF LP a 0).mp hn).2 h)
    · exact Or.inl e
    · exact Or.inr e

theorem exact_sign_nonpos_iff : SignType.LE (signValCF LP LD a) SignType.zero↔leCF LP a 0 := by
  constructor
  · intro h
    obtain e|e:=Peanlib.CloudSignOrder.nonpos_iff.mp h
    · exact ((ltViewCF LP a 0).mp (negReadCF LP LD a e)).1
    · exact (exact_sign_eq_zero_iff.mp e).symm ▸ @Preorder.le_refl A LP 0
  · intro h
    apply Peanlib.CloudSignOrder.nonpos_iff.mpr
    obtain ⟨e,_⟩|⟨e,_,_⟩|⟨e,hp⟩:=observePA LP LD a
    · exact Or.inl e
    · exact Or.inr e
    · exact False.elim (((ltViewCF LP 0 a).mp hp).2 h)

theorem nonzeroTagPA {a:A}(h:a≠0):signValCF LP LD a=SignType.neg∨signValCF LP LD a=SignType.pos := by
  obtain ⟨e,_⟩|⟨e,_,_⟩|⟨e,_⟩:=observePA LP LD a
  · exact Or.inl e
  · exact False.elim (h (exact_sign_eq_zero_iff.mp e))
  · exact Or.inr e

theorem exact_sign_eq_sign_or_eq_neg (ha:a≠0)(hb:b≠0):
    signValCF LP LD a=signValCF LP LD b∨signValCF LP LD a=negCF (signValCF LP LD b) := by
  obtain hna|hpa:=nonzeroTagPA ha <;> obtain hnb|hpb:=nonzeroTagPA hb
  · exact Or.inl (hna.trans hnb.symm)
  · exact Or.inr (hna.trans (congrArg negCF hpb).symm)
  · exact Or.inr (hpa.trans (congrArg negCF hnb).symm)
  · exact Or.inl (hpa.trans hpb.symm)
end Lin

-- Complete finite ternary cast composition under original supplied laws.
section Cast
variable [Zero A][One A][Neg A]
def castCF : SignType→A
 | .zero=>0
 | .pos=>1
 | .neg=>-1

theorem exact_SignType_map_cast' {B:Type v}[One B][Neg B][Zero B]
    (f:A→B)(h₁:f 1=1)(h₂:f 0=0)(h₃:f (-1)=-1)(s:SignType):
    f (castCF s)=castCF s := by
  obtain h|h|h:=Peanlib.CloudSignOrder.trichotomy s
  · exact h.symm ▸ h₃
  · exact h.symm ▸ h₂
  · exact h.symm ▸ h₁

end Cast
end Peanlib.SignObserver
