-- An equivalence can replace a subformula in first-order arithmetic.
-- Both directions below are ordinary, finite Peanis proof objects.
-- In particular, no equality of propositions or equality of functions
-- occurs in the conversion rules.
namespace Peanlib.Rewriting
open Peanis
set_option genInjectivity false

private theorem separate {a b : Bool} (h : (a && b) = true) : a ∧ b := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | contradiction

private theorem combine {a b : Bool} (x : a) (y : b) : (a && b) = true :=
  x.symm ▸ y.symm ▸ (show (true && true) = true from rfl)

private theorem extendMem {p : Form} {Γ : List Form} (h : p ∈ Γ) (Δ : List Form) :
    p ∈ Γ ++ Δ := by
  change List.Mem p Γ at h
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

private theorem mapExtra (Γ Δ : List Form) :
    (Γ ++ Δ).map Form.upN = Γ.map Form.upN ++ Δ.map Form.upN := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih => exact congrArg (List.cons a.upN) ih

-- The code of a proof is unchanged when more assumptions are appended.
-- Appending keeps the order at every introduction, including under ∀.
theorem appendContext {Γ : List Form} {p : Form} {d : Proof}
    (h : check .pa Γ p d) (Δ : List Form) : check .pa (Γ ++ Δ) p d := by
  induction d generalizing Γ p Δ with
  | hole => exact nomatch h
  | hyp =>
    exact @decide_eq_true _ (decHyp p (Γ ++ Δ))
      (extendMem (@of_decide_eq_true _ (decHyp p Γ) h) Δ)
  | law _ | ind _ | comp _ => exact h
  | intro d ih =>
    cases p <;> try (change false = true at h; contradiction)
    obtain ⟨ga, hb⟩ := separate h
    exact combine ga (ih hb Δ)
  | app a f x ih ik =>
    obtain ⟨both, hx⟩ := separate h
    obtain ⟨ok, hf⟩ := separate both
    exact combine (combine ok (ih hf Δ)) (ik hx Δ)
  | dne d ih => exact ih h Δ
  | genN d ih =>
    cases p <;> try (change false = true at h; contradiction)
    rename_i body
    change check .pa ((Γ ++ Δ).map Form.upN) body d
    rw [mapExtra]
    exact ih h _
  | genS d _ =>
    cases p <;> exact nomatch h
  | specN a t d ih =>
    obtain ⟨guard, hd⟩ := separate h
    exact combine guard (ih hd Δ)
  | specS _ _ _ _ => exact nomatch h
  | subst a t u e d ih ik =>
    obtain ⟨both, hd⟩ := separate h
    obtain ⟨guard, he⟩ := separate both
    exact combine (combine guard (ih he Δ)) (ik hd Δ)

private theorem twoArgs {α β γ : Type} (f : α → β → γ) {x y : α} {u v : β}
    (h : x = y) (e : u = v) : f x u = f y v := by
  cases h
  cases e
  rfl

-- Instantiating the lifted hypothesis under a fresh number binder
-- returns the original body. The proof compares substitutions pointwise.
private def Reverses (σ τ : Sub) : Prop :=
  (∀ i, ∃ j, σ.num i = .var j ∧ τ.num j = .var i) ∧ (∀ i, τ.set (σ.set i) = i)

private theorem termBack {σ τ : Sub} (h : Reverses σ τ) (t : Term) :
    (t.sub σ.num).sub τ.num = t := by
  induction t with
  | var i =>
    obtain ⟨j,e,f⟩ := h.1 i
    exact (congrArg (Term.sub τ.num) e).trans f
  | zero => rfl
  | succ _ ih => exact congrArg Term.succ ih
  | add _ _ ih ik => exact twoArgs Term.add ih ik
  | mul _ _ ih ik => exact twoArgs Term.mul ih ik

private theorem reverseN {σ τ : Sub} (h : Reverses σ τ) : Reverses σ.liftN τ.liftN := by
  refine ⟨?_,h.2⟩
  intro i
  cases i with
  | zero => exact ⟨0,rfl,rfl⟩
  | succ i =>
    obtain ⟨j,e,f⟩ := h.1 i
    exact ⟨j+1,congrArg Term.up e,congrArg Term.up f⟩

private theorem reverseS {σ τ : Sub} (h : Reverses σ τ) : Reverses σ.liftS τ.liftS := by
  refine ⟨h.1,?_⟩
  intro i
  cases i with
  | zero => rfl
  | succ i => exact congrArg Nat.succ (h.2 i)

private theorem formBack {σ τ : Sub} (h : Reverses σ τ) (p : Form) :
    (p.sub σ).sub τ = p := by
  induction p generalizing σ τ with
  | bot => rfl
  | eq a b => exact twoArgs Form.eq (termBack h a) (termBack h b)
  | mem a i => exact twoArgs Form.mem (termBack h a) (h.2 i)
  | imp _ _ ih ik => exact twoArgs Form.imp (ih h) (ik h)
  | allN _ ih => exact congrArg Form.allN (ih (reverseN h))
  | allS _ ih => exact congrArg Form.allS (ih (reverseS h))

def under (p : Form) := p.sub (Sub.liftN { num := fun i => .var (i+1) })

theorem under_at (p : Form) : (under p).atN (.var 0) = p := by
  let σ : Sub := { num := fun i => .var (i+1) }
  let τ : Sub := { num := push (.var 0) Term.var }
  refine formBack (σ := σ.liftN) (τ := τ) ⟨?_,fun _ => rfl⟩ p
  intro i
  cases i with
  | zero => exact ⟨0,rfl,rfl⟩
  | succ i => exact ⟨i+2,rfl,rfl⟩

private theorem paSub (p : Form) (σ : Sub) : (p.sub σ).firstOrder = p.firstOrder := by
  induction p generalizing σ with
  | imp _ _ ih ik => exact twoArgs Bool.and (ih σ) (ik σ)
  | allN _ ih => exact ih σ.liftN
  | _ => rfl

variable {a b c d p q : Form} {Γ : List Form} {f x : Proof}

private theorem hyp (h : p ∈ Γ) : check .pa Γ p .hyp :=
  @decide_eq_true _ (decHyp p Γ) h

private theorem introOk (ha : a.firstOrder) (h : check .pa (a :: Γ) b x) :
    check .pa Γ (.imp a b) (.intro x) := combine ha h

private theorem appOk (ha : a.firstOrder)
    (h : check .pa Γ (.imp a b) f) (g : check .pa Γ a x) :
    check .pa Γ b (.app a f x) := combine (combine ha h) g

/-- The proofs of both implications may be used under arbitrary hypotheses. -/
structure Conversion (p q : Form) where
  forward : Proof
  backward : Proof
  was : p.firstOrder
  now : q.firstOrder
  toRight : ∀ Γ, check .pa Γ (.imp p q) forward
  toLeft : ∀ Γ, check .pa Γ (.imp q p) backward

namespace Conversion

def refl (hp : p.firstOrder) : Conversion p p :=
  let ok := fun (Γ : List Form) => introOk (Γ := Γ) hp (hyp (p := p) (.head _))
  ⟨.intro .hyp, .intro .hyp, hp, hp, ok, ok⟩

def symm (r : Conversion p q) : Conversion q p :=
  ⟨r.backward, r.forward, r.now, r.was, r.toLeft, r.toRight⟩

def trans (r : Conversion a b) (s : Conversion b c) : Conversion a c :=
  ⟨.intro (.app b s.forward (.app a r.forward .hyp)),
   .intro (.app b r.backward (.app c s.backward .hyp)),
   r.was, s.now,
   fun _ => introOk r.was (appOk r.now (s.toRight _)
     (appOk r.was (r.toRight _) (hyp (.head _)))),
   fun _ => introOk s.now (appOk r.now (r.toLeft _)
     (appOk s.now (s.toLeft _) (hyp (.head _))))⟩

-- Object-level conjunction is encoded as ¬(A → ¬B). Project it with
-- the PA rule for double negation. These are ordinary proof constructors.
private def project (a b t : Form) (e : Proof) : Proof :=
  .dne (.intro (.app (.imp a b.neg) e (.intro (.intro (.app t .hyp .hyp)))))

private theorem projectOk {t : Form} {e : Proof} (ha : a.firstOrder) (hb : b.firstOrder)
    (ht : t.firstOrder) (pick : t = a ∨ t = b)
    (he : check .pa [] (a.conj b) e) (Γ : List Form) :
    check .pa Γ t (project a b t e) := by
  have sel : t ∈ b :: a :: t.neg :: Γ := by
    cases pick with
    | inl h => cases h; exact .tail _ (.head _)
    | inr h => cases h; exact .head _
  have cont : check .pa (t.neg :: Γ) (.imp a b.neg) (.intro (.intro (.app t .hyp .hyp))) :=
    introOk ha (introOk hb (appOk ht (hyp (.tail _ (.tail _ (.head _)))) (hyp sel)))
  have useE : check .pa (t.neg :: Γ) (.imp (.imp a b.neg) .bot) e :=
    appendContext he _
  exact introOk (a := t.neg) (b := .bot) (combine ht rfl)
    (appOk (combine ha (combine hb rfl)) useE cont)

/-- An open equivalence can mention the surrounding number parameters.
    Neither implication may depend on a local assumption. -/
def ofIff (hp : p.firstOrder) (hq : q.firstOrder) (e : Proof)
    (h : check .pa [] (p.iff q) e) : Conversion p q :=
  let l := p.imp q
  let r := q.imp p
  have hl : l.firstOrder := combine hp hq
  have hr : r.firstOrder := combine hq hp
  ⟨project l r l e, project l r r e, hp, hq,
   projectOk hl hr hl (.inl rfl) h, projectOk hl hr hr (.inr rfl) h⟩

private def arrow (a b c : Form) (back ahead : Proof) : Proof :=
  .intro (.intro (.app c ahead (.app a .hyp (.app b back .hyp))))

private theorem arrowOk (r : Conversion a b) (s : Conversion c d) (Γ : List Form) :
    check .pa Γ (.imp (.imp a c) (.imp b d)) (arrow a b c r.backward s.forward) :=
  introOk (combine r.was s.was) (introOk r.now
    (appOk s.was (s.toRight _)
      (appOk r.was (hyp (.tail _ (.head _))) (appOk r.now (r.toLeft _) (hyp (.head _))))))

/-- An implication reverses the direction in its hypothesis. -/
def imp (r : Conversion a b) (s : Conversion c d) : Conversion (.imp a c) (.imp b d) :=
  ⟨arrow a b c r.backward s.forward, arrow b a d r.forward s.backward,
   combine r.was s.was, combine r.now s.now, arrowOk r s, arrowOk r.symm s.symm⟩

def neg (r : Conversion p q) : Conversion p.neg q.neg :=
  r.imp (refl (p := .bot) rfl)

def conj (r : Conversion a b) (s : Conversion c d) : Conversion (a.conj c) (b.conj d) :=
  (r.imp s.neg).neg

def iff (r : Conversion a b) (s : Conversion c d) : Conversion (a.iff c) (b.iff d) :=
  (r.imp s).conj (s.imp r)

private def universal (p : Form) (f : Proof) : Proof :=
  .intro (.genN (.app p f (.specN (under p) (.var 0) .hyp)))

private theorem universalOk (r : Conversion p q) (Γ : List Form) :
    check .pa Γ (.imp (.allN p) (.allN q)) (universal p r.forward) := by
  have permitted : (under p).firstOrder := (paSub _ _).trans r.was
  have pick : check .pa ((p.allN :: Γ).map Form.upN) p (.specN (under p) (.var 0) .hyp) :=
    combine (combine permitted (decide_eq_true (under_at p).symm))
      (hyp (p := (under p).allN) (.head _))
  have body := appOk r.was (r.toRight _) pick
  exact introOk (a := p.allN) (b := q.allN) (x := .genN (.app p r.forward
    (.specN (under p) (.var 0) .hyp))) r.was body

def allN (r : Conversion p q) : Conversion p.allN q.allN :=
  ⟨universal p r.forward, universal q r.backward, r.was, r.now,
   universalOk r, universalOk r.symm⟩

def exN (r : Conversion p q) : Conversion p.exN q.exN :=
  r.neg.allN.neg

def convert (r : Conversion p q) (d : Proof) : Proof := .app p r.forward d

theorem check_convert (r : Conversion p q) (h : check .pa Γ p x) :
    check .pa Γ q (r.convert x) := appOk r.was (r.toRight Γ) h

/-- The actual translated certificate passes the unmodified PA checker. -/
theorem accept_convert (r : Conversion p q) (hq : q.scoped 0 0)
    (h : accept .pa p x) : accept .pa q (r.convert x) :=
  combine (combine hq r.now) (r.check_convert (separate h).2)

theorem accepted_iff (r : Conversion p q) (hp : p.scoped 0 0) (hq : q.scoped 0 0) :
    (∃ d, accept .pa p d) ↔ (∃ e, accept .pa q e) :=
  ⟨fun ⟨_,h⟩ => ⟨_,r.accept_convert hq h⟩,
   fun ⟨_,h⟩ => ⟨_,r.symm.accept_convert hp h⟩⟩

def certificate (r : Conversion p q) : Proof :=
  .intro (.app (.imp q p) (.app (.imp p q) .hyp r.forward) r.backward)

theorem check_iff (r : Conversion p q) (Γ : List Form) :
    check .pa Γ (p.iff q) r.certificate := by
  let l := p.imp q
  let k := q.imp p
  have hl : l.firstOrder := combine r.was r.now
  have hk : k.firstOrder := combine r.now r.was
  exact introOk (a := l.imp k.neg) (b := .bot) (combine hl (combine hk rfl))
    (appOk hk (appOk hl (hyp (.head _)) (r.toRight _)) (r.toLeft _))

theorem accept_iff_proof (r : Conversion p q) (hp : p.scoped 0 0) (hq : q.scoped 0 0) :
    accept .pa (p.iff q) r.certificate :=
  have hl := combine hp hq
  have hr := combine hq hp
  have a := combine r.was r.now
  have b := combine r.now r.was
  combine (combine (combine (combine hl (combine hr rfl)) rfl)
    (combine (combine a (combine b rfl)) rfl)) (r.check_iff [])

end Conversion

-- One occurrence of a formula, under any finite combination of binders
-- and connectives. Parameters in a replacement are already in scope at
-- the hole. Store the first-order check of every sibling with its frame.
inductive Context where
  | hole
  | neg (inner : Context)
  | allN (inner : Context)
  | exN (inner : Context)
  | impL (inner : Context) (other : Form) (ok : other.firstOrder)
  | impR (inner : Context) (other : Form) (ok : other.firstOrder)
  | conjL (inner : Context) (other : Form) (ok : other.firstOrder)
  | conjR (inner : Context) (other : Form) (ok : other.firstOrder)
  | iffL (inner : Context) (other : Form) (ok : other.firstOrder)
  | iffR (inner : Context) (other : Form) (ok : other.firstOrder)

namespace Context
def fill (p : Form) : Context → Form
  | .hole => p
  | .neg k => (fill p k).neg
  | .allN k => (fill p k).allN
  | .exN k => (fill p k).exN
  | .impL k a _ => (fill p k).imp a
  | .impR k a _ => a.imp (fill p k)
  | .conjL k a _ => (fill p k).conj a
  | .conjR k a _ => a.conj (fill p k)
  | .iffL k a _ => (fill p k).iff a
  | .iffR k a _ => a.iff (fill p k)

def lift (r : Conversion p q) : (k : Context) → Conversion (fill p k) (fill q k)
  | .hole => r
  | .neg k => (lift r k).neg
  | .allN k => (lift r k).allN
  | .exN k => (lift r k).exN
  | .impL k _ h => (lift r k).imp (Conversion.refl h)
  | .impR k _ h => (Conversion.refl h).imp (lift r k)
  | .conjL k _ h => (lift r k).conj (Conversion.refl h)
  | .conjR k _ h => (Conversion.refl h).conj (lift r k)
  | .iffL k _ h => (lift r k).iff (Conversion.refl h)
  | .iffR k _ h => (Conversion.refl h).iff (lift r k)

/-- Discharge the original task with a proof of the rewritten goal. -/
def back (k : Context) (r : Conversion p q) (d : Proof) : Proof :=
  (lift r k).symm.convert d

theorem accept_back (k : Context) (r : Conversion p q) (hp : (fill p k).scoped 0 0)
    (h : accept .pa (fill q k) x) : accept .pa (fill p k) (k.back r x) :=
  (lift r k).symm.accept_convert hp h

theorem accepted_iff (k : Context) (r : Conversion p q)
    (hp : (fill p k).scoped 0 0) (hq : (fill q k).scoped 0 0) :
    (∃ d, accept .pa (fill p k) d) ↔ (∃ e, accept .pa (fill q k) e) :=
  (lift r k).accepted_iff hp hq
end Context

end Peanlib.Rewriting

open Lean in
run_cmd do
  let mut checked := 0
  for (n, d) in (← getEnv).constants.map₂.toList do
    if (Name.isPrefixOf `Peanlib.Rewriting n) && (d.isTheorem || d.isDefinition) then
      for dep in (← collectAxioms n) do throwError "unexpected axiom in {n} = {dep}"
      checked := checked + 1
  unless checked ≥ 25 do throwError "missing PA conversion results"
