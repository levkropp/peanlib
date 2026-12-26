import PositiveHost
import SignedHost
namespace Peanlib.CalkinWilf
open Peanlib.Compare
open Peanlib.CalkinWilfSigned
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384

theorem pairIff {A B:Prop}:nPair A B↔A∧B:=by
 classical
 exact ⟨fun h=>⟨Classical.byContradiction (fun no=>h (fun a _=>no a)),Classical.byContradiction (fun no=>h (fun _ b=>no b))⟩,fun h no=>no h.1 h.2⟩
theorem exIff (P:Nat→Prop):nEx P↔∃ a,P a:=by
 classical
 exact ⟨fun h=>Classical.byContradiction (fun no=>h (fun a p=>no ⟨a,p⟩)),fun ⟨a,p⟩ no=>no a p⟩
abbrev Reduced := {p:Nat×Nat // 0<p.1 ∧ 0<p.2 ∧ Nat.Coprime p.1 p.2}
abbrev PosIndex := {n:Nat // 0<n}
theorem decodeExist (n:PosIndex): ∃ a:Reduced,CW n a.val.1 a.val.2 := by
  obtain ⟨a,ha⟩:= (exIff _).mp (decodeLaw n ((nltIff 0 n).mpr n.property))
  obtain ⟨b,hb⟩:= (exIff _).mp ha
  have hv:=(pairIff.mp (valid n a b hb)).2
  have h2:=(pairIff.mp hv)
  have h3:=(pairIff.mp h2.2)
  exact ⟨⟨(a,b),(nltIff 0 a).mp h2.1,(nltIff 0 b).mp h3.1,(nCoprimeIff a b).mp h3.2⟩,hb⟩
theorem rankExist (a:Reduced): ∃ n:PosIndex,CW n a.val.1 a.val.2 := by
  obtain ⟨n,hn⟩ := (exIff _).mp (rankLaw a.val.1 a.val.2 ((nltIff 0 _).mpr a.property.1) ((nltIff 0 _).mpr a.property.2.1) ((nCoprimeIff _ _).mpr a.property.2.2))
  exact ⟨⟨n,(nltIff 0 n).mp (pairIff.mp (valid n a.val.1 a.val.2 hn)).1⟩,hn⟩
noncomputable def decode (n:PosIndex):Reduced := Classical.choose (decodeExist n)
noncomputable def rank (a:Reduced):PosIndex := Classical.choose (rankExist a)
theorem decode_spec (n:PosIndex): CW n (decode n).val.1 (decode n).val.2 := Classical.choose_spec (decodeExist n)
theorem rank_spec (a:Reduced): CW (rank a) a.val.1 a.val.2 := Classical.choose_spec (rankExist a)
theorem decode_rank (a:Reduced): decode (rank a)=a := by
 apply Subtype.ext
 apply Prod.ext
 · exact (pairIff.mp ((pairIff.mp (uniqueLaw _ _ _ _ _ _ (decode_spec (rank a)) (rank_spec a))).1 rfl)).1
 · exact (pairIff.mp ((pairIff.mp (uniqueLaw _ _ _ _ _ _ (decode_spec (rank a)) (rank_spec a))).1 rfl)).2
theorem rank_decode (n:PosIndex): rank (decode n)=n := by
 apply Subtype.ext
 exact (pairIff.mp (uniqueLaw _ _ _ _ _ _ (rank_spec (decode n)) (decode_spec n))).2 rfl rfl
noncomputable def positiveEquiv:Reduced≃PosIndex := ⟨rank,decode,decode_rank,rank_decode⟩

inductive SignData where
| zero
| positive (a:Reduced)
| negative (a:Reduced)
inductive SignIndex where
| zero
| positive (h:Nat)
| negative (h:Nat)
noncomputable def indexOf : SignData→SignIndex
| .zero=>.zero
| .positive a=>.positive ((rank a).val-1)
| .negative a=>.negative ((rank a).val-1)
noncomputable def dataOf : SignIndex→SignData
| .zero=>.zero
| .positive h=>.positive (decode ⟨h+1,Nat.zero_lt_succ _⟩)
| .negative h=>.negative (decode ⟨h+1,Nat.zero_lt_succ _⟩)
theorem predecessorRank (a:Reduced): (⟨(rank a).val-1+1,Nat.zero_lt_succ _⟩:PosIndex)=rank a:=by
 apply Subtype.ext
 exact Nat.sub_add_cancel (rank a).property
noncomputable def signDataEquiv : SignData≃SignIndex where
 toFun:=indexOf
 invFun:=dataOf
 left_inv := by
  intro a;cases a with
  | zero=>rfl
  | positive a=>change SignData.positive (decode ⟨(rank a).val-1+1,Nat.zero_lt_succ _⟩)=SignData.positive a;rw [predecessorRank,decode_rank]
  | negative a=>change SignData.negative (decode ⟨(rank a).val-1+1,Nat.zero_lt_succ _⟩)=SignData.negative a;rw [predecessorRank,decode_rank]
 right_inv := by
  intro a;cases a with
  | zero=>rfl
  | positive a=>change SignIndex.positive ((rank (decode ⟨a+1,Nat.zero_lt_succ _⟩)).val-1)=SignIndex.positive a;rw [rank_decode];rfl
  | negative a=>change SignIndex.negative ((rank (decode ⟨a+1,Nat.zero_lt_succ _⟩)).val-1)=SignIndex.negative a;rw [rank_decode];rfl

abbrev tagRank : SignIndex→Nat×Nat
| .zero=>(0,0)
| .positive h=>(1,h)
| .negative h=>(2,h)
def encode : SignIndex→Nat
| .zero=>0
| .positive h=>2*h+1
| .negative h=>2*h+2
theorem codeOfEncode (a:SignIndex): Code (encode a) (tagRank a).1 (tagRank a).2 := by
 cases a with
 | zero=>exact zeroLaw
 | positive h=>exact posLaw h
 | negative h=>exact negLaw h
theorem decodeSignedExist (z:Nat): ∃ a:SignIndex,Code z (tagRank a).1 (tagRank a).2 := by
 classical
 obtain ⟨g,hg⟩:=(exIff _).mp (totalLaw z)
 obtain ⟨j,h⟩:=(exIff _).mp hg
 by_cases hz:Zr z g j
 · obtain ⟨e1,e2⟩:=(pairIff.mp (pairIff.mp hz).2)
   subst g;subst j;exact ⟨.zero,h⟩
 · by_cases hp:Ps z g j
   · have e:=(pairIff.mp hp).1
     subst g;exact ⟨.positive j,h⟩
   · have hn:=h hz hp
     have e:=(pairIff.mp hn).1
     subst g;exact ⟨.negative j,h⟩
noncomputable def decodeSigned (z:Nat):SignIndex := Classical.choose (decodeSignedExist z)
theorem decodeSigned_spec (z:Nat): Code z (tagRank (decodeSigned z)).1 (tagRank (decodeSigned z)).2 := Classical.choose_spec (decodeSignedExist z)
theorem tagRankInj {a b:SignIndex}(h:tagRank a=tagRank b):a=b := by cases a <;> cases b <;> simp_all [tagRank]
noncomputable def signIndexEquiv : SignIndex≃Nat where
  toFun:=encode
  invFun:=decodeSigned
  left_inv := fun a=>tagRankInj (Prod.ext (pairIff.mp (decodeUnique _ _ _ _ _ (decodeSigned_spec _) (codeOfEncode a))).1 (pairIff.mp (decodeUnique _ _ _ _ _ (decodeSigned_spec _) (codeOfEncode a))).2)
  right_inv := fun z=>encodeUnique _ _ _ _ (codeOfEncode (decodeSigned z)) (decodeSigned_spec z)

-- Canonical rational structure: the actual numerator sign and reduced denominator, not the library enumeration.
def ratData (q:Rat):SignData := by
 cases e:q.num with
 | ofNat n=>
   cases n with
   | zero=>exact .zero
   | succ n=>exact .positive ⟨(n+1,q.den),Nat.zero_lt_succ _,q.den_pos,by have hc:=q.reduced; rw [e] at hc; exact hc⟩
 | negSucc n=>exact .negative ⟨(n+1,q.den),Nat.zero_lt_succ _,q.den_pos,by have hc:=q.reduced; rw [e] at hc; exact hc⟩
def dataRat (a:SignData):Rat := by
 cases a with
 | zero=>exact 0
 | positive a=>exact ⟨Int.ofNat a.val.1,a.val.2,Nat.ne_of_gt a.property.2.1,by simpa using a.property.2.2⟩
 | negative a=>exact ⟨-Int.ofNat a.val.1,a.val.2,Nat.ne_of_gt a.property.2.1,by simpa using a.property.2.2⟩
theorem dataRat_ratData (q:Rat):dataRat (ratData q)=q := by
  cases q using Rat.rec with
  | mk' num den hn hc=>
    cases num with
    | ofNat n=>cases n with
      | zero=>
        have hd:den=1:=(Nat.coprime_zero_left den).mp hc
        subst den
        rfl
      | succ n=>rfl
    | negSucc n=>rfl
theorem ratData_dataRat (a:SignData):ratData (dataRat a)=a := by
  cases a with
  | zero=>rfl
  | positive a=>
    obtain ⟨⟨n,d⟩,hp⟩:=a
    cases n with
    | zero=>exact False.elim (Nat.not_lt_zero _ hp.1)
    | succ n=>rfl
  | negative a=>
    obtain ⟨⟨n,d⟩,hp⟩:=a
    cases n with
    | zero=>exact False.elim (Nat.not_lt_zero _ hp.1)
    | succ n=>rfl
noncomputable def ratDataEquiv:Rat≃SignData := ⟨ratData,dataRat,dataRat_ratData,ratData_dataRat⟩
noncomputable def rationalEnumeration : Rat≃Nat := (ratDataEquiv.trans signDataEquiv).trans signIndexEquiv
theorem rational_countable : Cardinal.mk Rat=Cardinal.aleph0 := (Cardinal.mk_congr rationalEnumeration).trans Cardinal.mk_nat
#print axioms decodeExist
#print axioms rankExist
#print axioms decode_rank
#print axioms rank_decode
#print axioms signDataEquiv
#print axioms signIndexEquiv
#print axioms ratDataEquiv
#print axioms rationalEnumeration
#print axioms rational_countable
end Peanlib.CalkinWilf