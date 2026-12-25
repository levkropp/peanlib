import DBatch00
import DBatch01
import DBatch02
import DBatch03
import DBatch04
import DBatch05
import DBatch06
import DBatch07
import DBatch08
import DBatch09
import DBatch10
import DBatch11
import DBatch12
import DBatch13
import DBatch14
import DBatch15
import DBatch16
import DBatch17
import DBatch18
import DBatch19
import DBatch20
import DBatch21
import DBatch22
import DBatch23
import DBatch24
import DBatch25
import DBatch26
import DBatch27
import DBatch28
import DBatch29
import DBatch30
import DBatch31
import DBatch32
import DBatch33
import DBatch34
import DBatch35
import DBatch36
import DBatch37
import DBatch38
import DBatch39
import DBatch40
import DBatch41
import DBatch42
import DBatch43
import DBatch44
import DBatch45
open Lean4Lean CompactDependent ActualDerives
namespace LocalCases
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
theorem exact00 (c:DerivesRaw.Case) (hc:c∈DerivesBatch00.cases) :
  ∃ rows p, decode DerivesBatch00.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch00.complete
  unfold DerivesBatch00.checked at h
  cases hd:decode DerivesBatch00.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact00
theorem exact01 (c:DerivesRaw.Case) (hc:c∈DerivesBatch01.cases) :
  ∃ rows p, decode DerivesBatch01.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch01.complete
  unfold DerivesBatch01.checked at h
  cases hd:decode DerivesBatch01.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact01
theorem exact02 (c:DerivesRaw.Case) (hc:c∈DerivesBatch02.cases) :
  ∃ rows p, decode DerivesBatch02.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch02.complete
  unfold DerivesBatch02.checked at h
  cases hd:decode DerivesBatch02.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact02
theorem exact03 (c:DerivesRaw.Case) (hc:c∈DerivesBatch03.cases) :
  ∃ rows p, decode DerivesBatch03.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch03.complete
  unfold DerivesBatch03.checked at h
  cases hd:decode DerivesBatch03.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact03
theorem exact04 (c:DerivesRaw.Case) (hc:c∈DerivesBatch04.cases) :
  ∃ rows p, decode DerivesBatch04.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch04.complete
  unfold DerivesBatch04.checked at h
  cases hd:decode DerivesBatch04.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact04
theorem exact05 (c:DerivesRaw.Case) (hc:c∈DerivesBatch05.cases) :
  ∃ rows p, decode DerivesBatch05.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch05.complete
  unfold DerivesBatch05.checked at h
  cases hd:decode DerivesBatch05.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact05
theorem exact06 (c:DerivesRaw.Case) (hc:c∈DerivesBatch06.cases) :
  ∃ rows p, decode DerivesBatch06.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch06.complete
  unfold DerivesBatch06.checked at h
  cases hd:decode DerivesBatch06.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact06
theorem exact07 (c:DerivesRaw.Case) (hc:c∈DerivesBatch07.cases) :
  ∃ rows p, decode DerivesBatch07.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch07.complete
  unfold DerivesBatch07.checked at h
  cases hd:decode DerivesBatch07.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact07
theorem exact08 (c:DerivesRaw.Case) (hc:c∈DerivesBatch08.cases) :
  ∃ rows p, decode DerivesBatch08.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch08.complete
  unfold DerivesBatch08.checked at h
  cases hd:decode DerivesBatch08.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact08
theorem exact09 (c:DerivesRaw.Case) (hc:c∈DerivesBatch09.cases) :
  ∃ rows p, decode DerivesBatch09.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch09.complete
  unfold DerivesBatch09.checked at h
  cases hd:decode DerivesBatch09.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact09
theorem exact10 (c:DerivesRaw.Case) (hc:c∈DerivesBatch10.cases) :
  ∃ rows p, decode DerivesBatch10.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch10.complete
  unfold DerivesBatch10.checked at h
  cases hd:decode DerivesBatch10.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact10
theorem exact11 (c:DerivesRaw.Case) (hc:c∈DerivesBatch11.cases) :
  ∃ rows p, decode DerivesBatch11.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch11.complete
  unfold DerivesBatch11.checked at h
  cases hd:decode DerivesBatch11.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact11
theorem exact12 (c:DerivesRaw.Case) (hc:c∈DerivesBatch12.cases) :
  ∃ rows p, decode DerivesBatch12.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch12.complete
  unfold DerivesBatch12.checked at h
  cases hd:decode DerivesBatch12.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact12
theorem exact13 (c:DerivesRaw.Case) (hc:c∈DerivesBatch13.cases) :
  ∃ rows p, decode DerivesBatch13.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch13.complete
  unfold DerivesBatch13.checked at h
  cases hd:decode DerivesBatch13.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact13
theorem exact14 (c:DerivesRaw.Case) (hc:c∈DerivesBatch14.cases) :
  ∃ rows p, decode DerivesBatch14.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch14.complete
  unfold DerivesBatch14.checked at h
  cases hd:decode DerivesBatch14.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact14
theorem exact15 (c:DerivesRaw.Case) (hc:c∈DerivesBatch15.cases) :
  ∃ rows p, decode DerivesBatch15.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch15.complete
  unfold DerivesBatch15.checked at h
  cases hd:decode DerivesBatch15.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact15
theorem exact16 (c:DerivesRaw.Case) (hc:c∈DerivesBatch16.cases) :
  ∃ rows p, decode DerivesBatch16.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch16.complete
  unfold DerivesBatch16.checked at h
  cases hd:decode DerivesBatch16.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact16
theorem exact17 (c:DerivesRaw.Case) (hc:c∈DerivesBatch17.cases) :
  ∃ rows p, decode DerivesBatch17.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch17.complete
  unfold DerivesBatch17.checked at h
  cases hd:decode DerivesBatch17.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact17
theorem exact18 (c:DerivesRaw.Case) (hc:c∈DerivesBatch18.cases) :
  ∃ rows p, decode DerivesBatch18.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch18.complete
  unfold DerivesBatch18.checked at h
  cases hd:decode DerivesBatch18.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact18
theorem exact19 (c:DerivesRaw.Case) (hc:c∈DerivesBatch19.cases) :
  ∃ rows p, decode DerivesBatch19.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch19.complete
  unfold DerivesBatch19.checked at h
  cases hd:decode DerivesBatch19.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact19
theorem exact20 (c:DerivesRaw.Case) (hc:c∈DerivesBatch20.cases) :
  ∃ rows p, decode DerivesBatch20.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch20.complete
  unfold DerivesBatch20.checked at h
  cases hd:decode DerivesBatch20.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact20
theorem exact21 (c:DerivesRaw.Case) (hc:c∈DerivesBatch21.cases) :
  ∃ rows p, decode DerivesBatch21.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch21.complete
  unfold DerivesBatch21.checked at h
  cases hd:decode DerivesBatch21.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact21
theorem exact22 (c:DerivesRaw.Case) (hc:c∈DerivesBatch22.cases) :
  ∃ rows p, decode DerivesBatch22.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch22.complete
  unfold DerivesBatch22.checked at h
  cases hd:decode DerivesBatch22.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact22
theorem exact23 (c:DerivesRaw.Case) (hc:c∈DerivesBatch23.cases) :
  ∃ rows p, decode DerivesBatch23.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch23.complete
  unfold DerivesBatch23.checked at h
  cases hd:decode DerivesBatch23.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact23
theorem exact24 (c:DerivesRaw.Case) (hc:c∈DerivesBatch24.cases) :
  ∃ rows p, decode DerivesBatch24.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch24.complete
  unfold DerivesBatch24.checked at h
  cases hd:decode DerivesBatch24.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact24
theorem exact25 (c:DerivesRaw.Case) (hc:c∈DerivesBatch25.cases) :
  ∃ rows p, decode DerivesBatch25.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch25.complete
  unfold DerivesBatch25.checked at h
  cases hd:decode DerivesBatch25.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact25
theorem exact26 (c:DerivesRaw.Case) (hc:c∈DerivesBatch26.cases) :
  ∃ rows p, decode DerivesBatch26.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch26.complete
  unfold DerivesBatch26.checked at h
  cases hd:decode DerivesBatch26.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact26
theorem exact27 (c:DerivesRaw.Case) (hc:c∈DerivesBatch27.cases) :
  ∃ rows p, decode DerivesBatch27.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch27.complete
  unfold DerivesBatch27.checked at h
  cases hd:decode DerivesBatch27.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact27
theorem exact28 (c:DerivesRaw.Case) (hc:c∈DerivesBatch28.cases) :
  ∃ rows p, decode DerivesBatch28.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch28.complete
  unfold DerivesBatch28.checked at h
  cases hd:decode DerivesBatch28.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact28
theorem exact29 (c:DerivesRaw.Case) (hc:c∈DerivesBatch29.cases) :
  ∃ rows p, decode DerivesBatch29.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch29.complete
  unfold DerivesBatch29.checked at h
  cases hd:decode DerivesBatch29.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact29
theorem exact30 (c:DerivesRaw.Case) (hc:c∈DerivesBatch30.cases) :
  ∃ rows p, decode DerivesBatch30.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch30.complete
  unfold DerivesBatch30.checked at h
  cases hd:decode DerivesBatch30.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact30
theorem exact31 (c:DerivesRaw.Case) (hc:c∈DerivesBatch31.cases) :
  ∃ rows p, decode DerivesBatch31.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch31.complete
  unfold DerivesBatch31.checked at h
  cases hd:decode DerivesBatch31.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact31
theorem exact32 (c:DerivesRaw.Case) (hc:c∈DerivesBatch32.cases) :
  ∃ rows p, decode DerivesBatch32.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch32.complete
  unfold DerivesBatch32.checked at h
  cases hd:decode DerivesBatch32.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact32
theorem exact33 (c:DerivesRaw.Case) (hc:c∈DerivesBatch33.cases) :
  ∃ rows p, decode DerivesBatch33.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch33.complete
  unfold DerivesBatch33.checked at h
  cases hd:decode DerivesBatch33.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact33
theorem exact34 (c:DerivesRaw.Case) (hc:c∈DerivesBatch34.cases) :
  ∃ rows p, decode DerivesBatch34.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch34.complete
  unfold DerivesBatch34.checked at h
  cases hd:decode DerivesBatch34.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact34
theorem exact35 (c:DerivesRaw.Case) (hc:c∈DerivesBatch35.cases) :
  ∃ rows p, decode DerivesBatch35.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch35.complete
  unfold DerivesBatch35.checked at h
  cases hd:decode DerivesBatch35.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact35
theorem exact36 (c:DerivesRaw.Case) (hc:c∈DerivesBatch36.cases) :
  ∃ rows p, decode DerivesBatch36.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch36.complete
  unfold DerivesBatch36.checked at h
  cases hd:decode DerivesBatch36.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact36
theorem exact37 (c:DerivesRaw.Case) (hc:c∈DerivesBatch37.cases) :
  ∃ rows p, decode DerivesBatch37.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch37.complete
  unfold DerivesBatch37.checked at h
  cases hd:decode DerivesBatch37.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact37
theorem exact38 (c:DerivesRaw.Case) (hc:c∈DerivesBatch38.cases) :
  ∃ rows p, decode DerivesBatch38.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch38.complete
  unfold DerivesBatch38.checked at h
  cases hd:decode DerivesBatch38.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact38
theorem exact39 (c:DerivesRaw.Case) (hc:c∈DerivesBatch39.cases) :
  ∃ rows p, decode DerivesBatch39.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch39.complete
  unfold DerivesBatch39.checked at h
  cases hd:decode DerivesBatch39.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact39
theorem exact40 (c:DerivesRaw.Case) (hc:c∈DerivesBatch40.cases) :
  ∃ rows p, decode DerivesBatch40.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch40.complete
  unfold DerivesBatch40.checked at h
  cases hd:decode DerivesBatch40.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact40
theorem exact41 (c:DerivesRaw.Case) (hc:c∈DerivesBatch41.cases) :
  ∃ rows p, decode DerivesBatch41.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch41.complete
  unfold DerivesBatch41.checked at h
  cases hd:decode DerivesBatch41.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact41
theorem exact42 (c:DerivesRaw.Case) (hc:c∈DerivesBatch42.cases) :
  ∃ rows p, decode DerivesBatch42.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch42.complete
  unfold DerivesBatch42.checked at h
  cases hd:decode DerivesBatch42.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact42
theorem exact43 (c:DerivesRaw.Case) (hc:c∈DerivesBatch43.cases) :
  ∃ rows p, decode DerivesBatch43.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch43.complete
  unfold DerivesBatch43.checked at h
  cases hd:decode DerivesBatch43.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact43
theorem exact44 (c:DerivesRaw.Case) (hc:c∈DerivesBatch44.cases) :
  ∃ rows p, decode DerivesBatch44.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch44.complete
  unfold DerivesBatch44.checked at h
  cases hd:decode DerivesBatch44.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact44
theorem exact45 (c:DerivesRaw.Case) (hc:c∈DerivesBatch45.cases) :
  ∃ rows p, decode DerivesBatch45.nodes #[]=some rows ∧ checkCase rows c=some p ∧
    p.sourceLeft=c.arg ∧ p.sourceRight=c.expected ∧
    rows[c.expr]?=some (p.sourceLeft,p.left) ∧ rows[c.ty]?=some (p.sourceRight,p.right) ∧
    DerivesCompose.ext.env.IsDefEq 0 [] (erase p.left) (erase p.right) (.sort .zero) := by
  have h:=DerivesBatch45.complete
  unfold DerivesBatch45.checked at h
  cases hd:decode DerivesBatch45.nodes #[] with
  | none=>simp [hd] at h
  | some rows =>
    simp only [hd] at h
    have h2:=List.all_eq_true.mp h c hc
    cases hp:checkCase rows c with
    | none=>simp [hp] at h2
    | some p=>exact ⟨rows,p,rfl,hp,checkCase_exact rows c p hp⟩
#print axioms exact45
abbrev Batch := List DerivesRaw.ValueRow × List DerivesRaw.Case
def batches : List Batch := [
  (DerivesBatch00.nodes,DerivesBatch00.cases),
  (DerivesBatch01.nodes,DerivesBatch01.cases),
  (DerivesBatch02.nodes,DerivesBatch02.cases),
  (DerivesBatch03.nodes,DerivesBatch03.cases),
  (DerivesBatch04.nodes,DerivesBatch04.cases),
  (DerivesBatch05.nodes,DerivesBatch05.cases),
  (DerivesBatch06.nodes,DerivesBatch06.cases),
  (DerivesBatch07.nodes,DerivesBatch07.cases),
  (DerivesBatch08.nodes,DerivesBatch08.cases),
  (DerivesBatch09.nodes,DerivesBatch09.cases),
  (DerivesBatch10.nodes,DerivesBatch10.cases),
  (DerivesBatch11.nodes,DerivesBatch11.cases),
  (DerivesBatch12.nodes,DerivesBatch12.cases),
  (DerivesBatch13.nodes,DerivesBatch13.cases),
  (DerivesBatch14.nodes,DerivesBatch14.cases),
  (DerivesBatch15.nodes,DerivesBatch15.cases),
  (DerivesBatch16.nodes,DerivesBatch16.cases),
  (DerivesBatch17.nodes,DerivesBatch17.cases),
  (DerivesBatch18.nodes,DerivesBatch18.cases),
  (DerivesBatch19.nodes,DerivesBatch19.cases),
  (DerivesBatch20.nodes,DerivesBatch20.cases),
  (DerivesBatch21.nodes,DerivesBatch21.cases),
  (DerivesBatch22.nodes,DerivesBatch22.cases),
  (DerivesBatch23.nodes,DerivesBatch23.cases),
  (DerivesBatch24.nodes,DerivesBatch24.cases),
  (DerivesBatch25.nodes,DerivesBatch25.cases),
  (DerivesBatch26.nodes,DerivesBatch26.cases),
  (DerivesBatch27.nodes,DerivesBatch27.cases),
  (DerivesBatch28.nodes,DerivesBatch28.cases),
  (DerivesBatch29.nodes,DerivesBatch29.cases),
  (DerivesBatch30.nodes,DerivesBatch30.cases),
  (DerivesBatch31.nodes,DerivesBatch31.cases),
  (DerivesBatch32.nodes,DerivesBatch32.cases),
  (DerivesBatch33.nodes,DerivesBatch33.cases),
  (DerivesBatch34.nodes,DerivesBatch34.cases),
  (DerivesBatch35.nodes,DerivesBatch35.cases),
  (DerivesBatch36.nodes,DerivesBatch36.cases),
  (DerivesBatch37.nodes,DerivesBatch37.cases),
  (DerivesBatch38.nodes,DerivesBatch38.cases),
  (DerivesBatch39.nodes,DerivesBatch39.cases),
  (DerivesBatch40.nodes,DerivesBatch40.cases),
  (DerivesBatch41.nodes,DerivesBatch41.cases),
  (DerivesBatch42.nodes,DerivesBatch42.cases),
  (DerivesBatch43.nodes,DerivesBatch43.cases),
  (DerivesBatch44.nodes,DerivesBatch44.cases),
  (DerivesBatch45.nodes,DerivesBatch45.cases)
]
def count : Nat := (batches.map fun b=>b.2.length).sum
theorem count_exact : count=732 := by decide
def globalPairs : Option (List (Nat × Nat × Nat × RExpr × RExpr)) := do
  let rows ← decode DerivesRaw.nodes #[]
  DerivesRaw.cases.mapM fun c => do
    let p ← checkCase rows c
    return (c.event,p.sourceLeft,p.sourceRight,p.left,p.right)
def localPairs : Option (List (Nat × Nat × Nat × RExpr × RExpr)) := do
  let all ← batches.mapM fun b => do
    let rows ← decode b.1 #[]
    b.2.mapM fun c => do
      let p ← checkCase rows c
      return (c.event,p.sourceLeft,p.sourceRight,p.left,p.right)
  return all.flatten
def crossCount : Option (Nat × Nat × Nat) := do
  let g ← globalPairs
  let l ← localPairs
  let same := (g.zip l).filter fun (a,b)=>decide (a=b)
  return (g.length,l.length,same.length)
#eval crossCount
#print axioms count_exact
end LocalCases
