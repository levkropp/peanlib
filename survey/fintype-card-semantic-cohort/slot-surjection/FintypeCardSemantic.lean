import FinsetCardSemantic
import Mathlib.Data.Fintype.EquivFin
namespace Peanlib.FintypeCardSemantic
open Peanlib.FinTableBase Peanlib.FinTable Peanlib.FinsetCardSemantic
universe u v
set_option linter.unusedVariables false
set_option warn.classDefReducibility false
abbrev RawInj := ∀ {α:Type u} {β:Type v} [Fintype α] [Fintype β] (f:α→β),Function.Injective f→Fintype.card α≤Fintype.card β
abbrev RawEmbed := ∀ {α:Type u} {β:Type v} [Fintype α] [Fintype β] (f:α↪β),Fintype.card α≤Fintype.card β
abbrev RawSurj := ∀ {α:Type u} {β:Type v} [Fintype α] [Fintype β] (f:α→β),Function.Surjective f→Fintype.card β≤Fintype.card α
abbrev RawCongr := ∀ {α:Type u} {β:Type v} [Fintype α] [Fintype β] (f:α≃β),Fintype.card α=Fintype.card β
abbrev CodedInj := InjectionLaw
abbrev CodedSurj := SurjectionLaw
abbrev CodedBij := ∀ m n a b:Nat, MapsInto a b n m→Inj a b n→Surj a b n m→n=m
def liftEmb (n:Nat) : Fin n↪ULift.{u} (Fin n) := ⟨ULift.up,fun i j e=>congrArg ULift.down e⟩
def liftFintype (n:Nat) : Fintype (ULift.{u} (Fin n)) :=
  ⟨Finset.univ.map (liftEmb n),fun x=>Finset.mem_map.mpr ⟨x.down,Finset.mem_univ _,rfl⟩⟩
theorem liftCard (n:Nat) : @Fintype.card (ULift.{u} (Fin n)) (liftFintype n)=n := by
  change (Finset.univ.map (liftEmb n)).card=n
  rw [Finset.card_map,Finset.card_univ,Fintype.card_fin]
def liftDecode {m n a b:Nat} (hm:MapsInto a b m n) : ULift.{u} (Fin m)→ULift.{v} (Fin n) := fun i=>ULift.up (decode hm i.down)
theorem liftDecodeInj {m n a b:Nat} (hm:MapsInto a b m n) (hi:Inj a b m) : Function.Injective (liftDecode.{u,v} hm) := by
  intro i j e
  exact congrArg ULift.up (decodeInj hm hi (congrArg ULift.down e))
theorem rawInjToCoded (h:RawInj.{u,v}) : CodedInj := by
  intro n m a b hm hi
  have h' := @h (ULift.{u} (Fin m)) (ULift.{v} (Fin n)) (liftFintype m) (liftFintype n) (liftDecode hm) (liftDecodeInj hm hi)
  rw [liftCard, liftCard] at h'
  exact (nLeIff _ _).mpr h'
theorem codedInjToRaw (append:AppendLaw) (h:CodedInj) : RawInj.{u,v} := by
  intro α β inst1 inst2 f hf
  let ea:=Fintype.equivFin α
  let eb:=Fintype.equivFin β
  let g:Fin (Fintype.card α)→Fin (Fintype.card β):=fun i=>eb (f (ea.symm i))
  have hg : Function.Injective g := fun i j e=>ea.symm.injective (hf (eb.injective e))
  apply Decidable.byContradiction
  intro no
  apply tableExists append (extend g) (Fintype.card α)
  intro a ha;apply ha;intro b tab
  exact no ((nLeIff _ _).mp (h (Fintype.card β) (Fintype.card α) a b (mapCode g tab) (injCode g tab hg)))
theorem rawEmbedToCoded (h:RawEmbed.{u,v}) : CodedInj :=
  rawInjToCoded (fun f hf=>h ⟨f,hf⟩)
theorem codedEmbedToRaw (append:AppendLaw) (h:CodedInj) : RawEmbed.{u,v} :=
  fun f=>codedInjToRaw append h f f.injective
theorem cellWitness {a b m n:Nat} (hs:Surj a b m n) (x:Fin n) : ∃ i:Fin m,readCell a b i.val=x.val := by
  classical
  by_contra no
  apply hs x.val ((nLtIff _ _).mpr x.isLt)
  intro i hi;apply hi;intro hb hc
  exact no ⟨⟨i,(nLtIff _ _).mp hb⟩,cellUnique (readCellCode a b i) hc⟩
def clampDecode (a b m n:Nat) (hn:0<n) (i:Fin m) : Fin n :=
  if h:readCell a b i.val<n then ⟨_,h⟩ else ⟨0,hn⟩
theorem clampSurj {a b m n:Nat} (hn:0<n) (hs:Surj a b m n) : Function.Surjective (clampDecode a b m n hn) := by
  intro x
  obtain ⟨i,hi⟩:=cellWitness hs x
  have h : readCell a b i.val<n := hi.symm ▸ x.isLt
  refine ⟨i,?_⟩
  unfold clampDecode;rw [dif_pos h]
  exact Fin.eq_of_val_eq hi
theorem rawSurjToCoded (h:RawSurj.{u,v}) : CodedSurj := by
  intro a b m n hs
  by_cases he:n=0
  · subst n; exact (nLeIff _ _).mpr (Nat.zero_le _)
  · have hn:=Nat.pos_of_ne_zero he
    let f : ULift.{u} (Fin m)→ULift.{v} (Fin n) := fun i=>ULift.up (clampDecode a b m n hn i.down)
    have hf:Function.Surjective f := by
      intro x
      obtain ⟨i,hi⟩:=clampSurj hn hs x.down
      exact ⟨ULift.up i,congrArg ULift.up hi⟩
    have h' := @h (ULift.{u} (Fin m)) (ULift.{v} (Fin n)) (liftFintype m) (liftFintype n) f hf
    rw [liftCard,liftCard] at h'
    exact (nLeIff _ _).mpr h'
theorem codedSurjToRaw (append:AppendLaw) (h:CodedSurj) : RawSurj.{u,v} := by
  intro α β inst1 inst2 f hf
  let ea:=Fintype.equivFin α
  let eb:=Fintype.equivFin β
  let g:Fin (Fintype.card α)→Fin (Fintype.card β):=fun i=>eb (f (ea.symm i))
  have hg : Function.Surjective g := by
    intro j
    obtain ⟨i,hi⟩:=hf (eb.symm j)
    exact ⟨ea i,(congrArg eb ((congrArg f (ea.symm_apply_apply i)).trans hi)).trans (eb.apply_symm_apply j)⟩
  apply Decidable.byContradiction
  intro no
  apply tableExists append (extend g) (Fintype.card α)
  intro a ha;apply ha;intro b tab
  exact no ((nLeIff _ _).mp (h a b (Fintype.card α) (Fintype.card β) (surjCode g tab hg)))
theorem decodeSurj {a b m n:Nat} (hm:MapsInto a b m n) (hs:Surj a b m n) : Function.Surjective (decode hm) := by
  intro x
  obtain ⟨i,hi⟩:=cellWitness hs x
  exact ⟨i,Fin.eq_of_val_eq hi⟩
theorem rawCongrToCoded (h:RawCongr.{u,v}) : CodedBij := by
  intro n m a b hm hi hs
  let f:=liftDecode.{u,v} hm
  have hf:Function.Surjective f := by
    intro x
    obtain ⟨i,he⟩:=decodeSurj hm hs x.down
    exact ⟨ULift.up i,congrArg ULift.up he⟩
  let g:=Equiv.ofBijective f ⟨liftDecodeInj hm hi,hf⟩
  have h' := @h (ULift.{u} (Fin m)) (ULift.{v} (Fin n)) (liftFintype m) (liftFintype n) g
  rw [liftCard,liftCard] at h'
  exact h'
theorem codedCongrToRaw (append:AppendLaw) (h:CodedBij) : RawCongr.{u,v} := by
  intro α β inst1 inst2 f
  let ea:=Fintype.equivFin α
  let eb:=Fintype.equivFin β
  let g:Fin (Fintype.card α)→Fin (Fintype.card β):=fun i=>eb (f (ea.symm i))
  have hi : Function.Injective g := fun i j e=>ea.symm.injective (f.injective (eb.injective e))
  have hs : Function.Surjective g := by
    intro j
    obtain ⟨i,he⟩:=f.surjective (eb.symm j)
    exact ⟨ea i,(congrArg eb ((congrArg f (ea.symm_apply_apply i)).trans he)).trans (eb.apply_symm_apply j)⟩
  apply Decidable.byContradiction
  intro no
  apply tableExists append (extend g) (Fintype.card α)
  intro a ha;apply ha;intro b tab
  exact no (h (Fintype.card β) (Fintype.card α) a b (mapCode g tab) (injCode g tab hi) (surjCode g tab hs))
theorem injEquiv (append:AppendLaw) : RawInj.{u,v}↔CodedInj := ⟨rawInjToCoded,codedInjToRaw append⟩
theorem embedEquiv (append:AppendLaw) : RawEmbed.{u,v}↔CodedInj := ⟨rawEmbedToCoded,codedEmbedToRaw append⟩
theorem surjEquiv (append:AppendLaw) : RawSurj.{u,v}↔CodedSurj := ⟨rawSurjToCoded,codedSurjToRaw append⟩
theorem congrEquiv (append:AppendLaw) : RawCongr.{u,v}↔CodedBij := ⟨rawCongrToCoded,codedCongrToRaw append⟩
end Peanlib.FintypeCardSemantic
#print axioms Peanlib.FintypeCardSemantic.rawInjToCoded
#print axioms Peanlib.FintypeCardSemantic.codedInjToRaw
#print axioms Peanlib.FintypeCardSemantic.rawEmbedToCoded
#print axioms Peanlib.FintypeCardSemantic.codedEmbedToRaw
#print axioms Peanlib.FintypeCardSemantic.rawSurjToCoded
#print axioms Peanlib.FintypeCardSemantic.codedSurjToRaw
#print axioms Peanlib.FintypeCardSemantic.rawCongrToCoded
#print axioms Peanlib.FintypeCardSemantic.codedCongrToRaw
#print axioms Peanlib.FintypeCardSemantic.injEquiv
#print axioms Peanlib.FintypeCardSemantic.embedEquiv
#print axioms Peanlib.FintypeCardSemantic.surjEquiv
#print axioms Peanlib.FintypeCardSemantic.congrEquiv

