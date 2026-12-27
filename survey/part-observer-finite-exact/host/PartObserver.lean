-- Full original finite observer types. No claim arbitrary Part.Dom is decidable:
-- every observer that needs a tag keeps the actual supplied Decidable argument.
import OptionBasicExact
import Replay
import Mathlib.Data.Part
open Peanlib.OptionBasicExact
namespace Peanlib.PartObserver
universe u v
variable {A:Type u}{B:Type v}
set_option maxHeartbeats 0
abbrev C:Cert:=Replay.exportedNegative

-- Clean native observables retain the exact original definitions. The checked
-- PA binary tag proof classifies the actual Option; the domain proof is linked
-- directly to the observed constructor through the supplied decision.
def observeCF (p:Part A)[Decidable p.Dom]:Option A:=if h:p.Dom then some (p.get h) else none
def memCF (a:A)(p:Part A):Prop:=∃ h:p.Dom,p.get h=a
def fromOptionCF : Option A→Part A
 | none=>⟨False,False.rec⟩
 | some a=>⟨True,fun _=>a⟩
def fromOptionDecCF : (o:Option A)→Decidable (fromOptionCF o).Dom
 | none=>isFalse id
 | some _=>isTrue True.intro

theorem obsNoneCF (p:Part A)[Decidable p.Dom](e:observeCF p=none):¬p.Dom := by
  intro h
  have he:Option.some (p.get h)=none:=(dif_pos h).symm.trans e
  exact nomatch he

theorem obsSomeCF (p:Part A)[Decidable p.Dom]{a:A}(e:observeCF p=some a):memCF a p := by
  by_cases h:p.Dom
  · exact ⟨h,Option.some.inj ((dif_pos h).symm.trans e)⟩
  · have he:(none:Option A)=some a:=(dif_neg h).symm.trans e
    exact nomatch he

-- Substantive finite tag classifier: both branches use the checked PA
-- tag-bound, zero/nonzero separation and canonical tag witness.
theorem classifyPA (p:Part A)[Decidable p.Dom]:
    (observeCF p=none∧¬p.Dom)∨∃ a,observeCF p=some a∧memCF a p := by
  obtain h|⟨a,h⟩:=caseTag C (observeCF p)
  · exact Or.inl ⟨h,obsNoneCF p h⟩
  · exact Or.inr ⟨a,h,obsSomeCF p h⟩

theorem exact_toOption_isSome (p:Part A)[Decidable p.Dom]:(observeCF p).isSome↔p.Dom := by
  obtain ⟨e,no⟩|⟨a,e,hd,he⟩:=classifyPA p
  · rw [e];exact ⟨fun h=>False.elim (Bool.noConfusion h),fun h=>False.elim (no h)⟩
  · rw [e];exact ⟨fun _=>hd,fun _=>rfl⟩

theorem exact_toOption_eq_none (p:Part A)[Decidable p.Dom]:observeCF p=none↔¬p.Dom := by
  obtain ⟨e,no⟩|⟨a,e,hd,he⟩:=classifyPA p
  · exact ⟨fun _=>no,fun _=>e⟩
  · exact ⟨fun h=>False.elim (by have z:=e.symm.trans h;exact nomatch z),fun h=>False.elim (h hd)⟩

theorem exact_mem_toOption {p:Part A}[Decidable p.Dom]{a:A}:a∈observeCF p↔memCF a p := by
  obtain ⟨e,no⟩|⟨b,e,hd,he⟩:=classifyPA p
  · exact ⟨fun h=>False.elim (by have z:=e.symm.trans h;exact nomatch z),fun h=>False.elim (no h.1)⟩
  · exact ⟨fun h=>⟨hd,he.trans (Option.some.inj (e.symm.trans h))⟩,
      fun ⟨ha,hae⟩=>e.trans (congrArg Option.some (he.symm.trans hae))⟩

theorem exact_toOption_eq_some_iff {p:Part A}[Decidable p.Dom]{a:A}:observeCF p=some a↔memCF a p :=
  exact_mem_toOption

theorem exact_Dom_toOption {p:Part A}[Decidable p.Dom](h:p.Dom):observeCF p=some (p.get h) := by
  obtain ⟨_,no⟩|⟨a,e,hd,he⟩:=classifyPA p
  · exact False.elim (no h)
  · exact e.trans (congrArg Option.some he.symm)

theorem exact_toOption_eq_none_iff {p:Part A}[Decidable p.Dom]:observeCF p=none↔¬p.Dom :=
  exact_toOption_eq_none p

theorem exact_elim_toOption (p:Part A)[Decidable p.Dom](b:B)(f:A→B):
    (observeCF p).elim b f=(if h:p.Dom then f (p.get h) else b) := by
  obtain ⟨e,no⟩|⟨a,e,hd,he⟩:=classifyPA p
  · rw [e,dif_neg no];rfl
  · rw [e,dif_pos hd];exact congrArg f he.symm

theorem exact_mem_ofOption {a:A}:∀ {o:Option A},memCF a (fromOptionCF o)↔a∈o := by
  intro o
  obtain h|⟨b,h⟩:=caseTag C o
  · subst o;exact ⟨fun e=>False.elim e.1,fun e=>False.elim (by exact nomatch e)⟩
  · subst o;exact ⟨fun e=>congrArg Option.some e.2,fun e=>⟨True.intro,Option.some.inj e⟩⟩

theorem exact_ofOption_dom (o:Option A):(fromOptionCF o).Dom↔o.isSome := by
  obtain h|⟨a,h⟩:=caseTag C o
  · subst o;exact ⟨False.elim,fun h=>Bool.noConfusion h⟩
  · subst o;exact ⟨fun _=>rfl,fun _=>True.intro⟩

theorem exact_mem_coe {a:A}{o:Option A}:memCF a (fromOptionCF o)↔a∈o :=exact_mem_ofOption

theorem exact_to_ofOption (o:Option A):@observeCF _ (fromOptionCF o) (fromOptionDecCF o)=o := by
  obtain h|⟨a,h⟩:=caseTag C o <;> subst o <;> rfl

def bindCF (p:Part A)(f:A→Part B):Part B :=
  ⟨∃ h:p.Dom,(f (p.get h)).Dom,fun hp=>(f (p.get hp.1)).get hp.2⟩

-- Actual observable bind graph: source tag false means no continuation read;
-- source tag true identifies an exact continuation; its checked second tag
-- gives none or the precise payload. No equality of arbitrary Part records.
theorem exact_bind_toOption (f:A→Part B)(p:Part A)[Decidable p.Dom][∀ a,Decidable (f a).Dom]
    [Decidable (bindCF p f).Dom]:
    observeCF (bindCF p f)=(observeCF p).elim none (fun a=>observeCF (f a)) := by
  obtain ⟨e,no⟩|⟨a,e,hd,he⟩:=classifyPA p
  · have hn:¬(bindCF p f).Dom:=fun h=>no h.1
    exact ((exact_toOption_eq_none _).mpr hn).trans (congrArg (fun o:Option A=>o.elim none (fun a=>observeCF (f a))) e).symm
  · have eq:observeCF (bindCF p f)=observeCF (f a):=by
      obtain ⟨en,hn⟩|⟨b,eb,hb,hg⟩:=classifyPA (f a)
      · have hnone:¬(bindCF p f).Dom:=fun h=>hn (Eq.mp (congrArg (fun x=>(f x).Dom) he) h.2)
        exact ((exact_toOption_eq_none _).mpr hnone).trans en.symm
      · have hc:(f (p.get hd)).Dom:=Eq.mp (congrArg (fun x=>(f x).Dom) he.symm) hb
        have hbind:(bindCF p f).Dom:=⟨hd,hc⟩
        have hp:(bindCF p f).get hbind=b:=by
          change (f (p.get hd)).get hc=b
          cases he
          exact hg
        exact (exact_toOption_eq_some_iff.mpr ⟨hbind,hp⟩).trans eb.symm
    exact eq.trans (congrArg (fun o:Option A=>o.elim none (fun a=>observeCF (f a))) e).symm

def getOrElseCF (p:Part A)[Decidable p.Dom](d:A):A :=if h:p.Dom then p.get h else d

theorem exact_getOrElse_of_dom (p:Part A)(h:p.Dom)[Decidable p.Dom](d:A):getOrElseCF p d=p.get h := by
  obtain ⟨e,no⟩|⟨a,e,hd,he⟩:=classifyPA p
  · exact False.elim (no h)
  · exact dif_pos hd

theorem exact_getOrElse_of_not_dom (p:Part A)(h:¬p.Dom)[Decidable p.Dom](d:A):getOrElseCF p d=d := by
  obtain ⟨e,no⟩|⟨a,e,hd,he⟩:=classifyPA p
  · exact dif_neg no
  · exact False.elim (h hd)

end Peanlib.PartObserver
