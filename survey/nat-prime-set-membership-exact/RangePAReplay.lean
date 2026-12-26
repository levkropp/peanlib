-- Self-contained RangePA certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace RangePA
-- The default constructor .injEq helpers use propositional extensionality.
set_option genInjectivity false

inductive Term where
  | var (i : Nat)
  | zero
  | succ (a : Term)
  | add (a b : Term)
  | mul (a b : Term)
  deriving DecidableEq, Repr

inductive Form where
  | bot
  | eq (a b : Term)
  | mem (a : Term) (i : Nat)
  | imp (a b : Form)
  | allN (body : Form)
  | allS (body : Form)
  deriving DecidableEq, Repr

def push {α : Type} (x : α) (xs : Nat → α) : Nat → α
  | 0 => x
  | n+1 => xs n

def Term.sub (σ : Nat → Term) : Term → Term
  | .var i => σ i
  | .zero => .zero
  | .succ t => .succ (t.sub σ)
  | .add t u => .add (t.sub σ) (u.sub σ)
  | .mul t u => .mul (t.sub σ) (u.sub σ)

def Term.up (t : Term) := t.sub (fun i => .var (i+1))

structure Sub where
  num : Nat → Term := Term.var
  set : Nat → Nat := id

def Sub.liftN (σ : Sub) : Sub :=
  { σ with num := push (.var 0) (fun i => (σ.num i).up) }

def Sub.liftS (σ : Sub) : Sub :=
  { σ with set := push 0 (fun i => σ.set i + 1) }

def Form.sub (σ : Sub) : Form → Form
  | .bot => .bot
  | .eq a b => .eq (a.sub σ.num) (b.sub σ.num)
  | .mem a i => .mem (a.sub σ.num) (σ.set i)
  | .imp a b => .imp (a.sub σ) (b.sub σ)
  | .allN p => .allN (p.sub σ.liftN)
  | .allS p => .allS (p.sub σ.liftS)

namespace Form
def upN (p : Form) := p.sub { num := fun i => .var (i+1) }
def upS (p : Form) := p.sub { set := Nat.succ }
def atN (p : Form) (t : Term) := p.sub { num := push t Term.var }
def atS (p : Form) (i : Nat) := p.sub { set := push i id }
def step (p : Form) := p.sub { num := push (.succ (.var 0)) (fun i => .var (i+1)) }

def neg (a : Form) := imp a bot
def conj (a b : Form) := (imp a b.neg).neg
def iff (a b : Form) := conj (imp a b) (imp b a)
def exN (p : Form) := (allN p.neg).neg
def exS (p : Form) := (allS p.neg).neg

/-- Set parameters are legal. Bound set variables are not. -/
def arith : Form → Bool
  | .imp a b => a.arith && b.arith
  | .allN p => p.arith
  | .allS _ => false
  | .eq .. | .bot | .mem .. => true

/-- The smaller signature of first-order PA also excludes membership. -/
def firstOrder : Form → Bool
  | .imp a b => a.firstOrder && b.firstOrder
  | .allN p => p.firstOrder
  | .allS _ | .mem .. => false
  | .eq .. | .bot => true

def inductionAx (p : Form) :=
  imp (p.atN .zero) (imp (allN (imp p p.step)) (allN p))

/-- The new set cannot occur in its defining formula. -/
def comprehension (p : Form) :=
  exS (allN (iff (mem (.var 0) 0) p.upS))
end Form

def Term.scoped (n : Nat) : Term → Bool
  | .var i => decide (i < n)
  | .zero => true
  | .succ a => a.scoped n
  | .add a b | .mul a b => a.scoped n && b.scoped n

def Form.scoped (n s : Nat) : Form → Bool
  | .bot => true
  | .eq a b => a.scoped n && b.scoped n
  | .mem a i => a.scoped n && decide (i < s)
  | .imp a b => a.scoped n s && b.scoped n s
  | .allN p => p.scoped (n+1) s
  | .allS p => p.scoped n (s+1)

end RangePA



namespace RangePA
set_option genInjectivity false

inductive Theory where
  | pa
  | aca0
  deriving DecidableEq, Repr

def Theory.permits (m : Theory) (p : Form) : Bool :=
  match m with
  | .pa => p.firstOrder
  | .aca0 => true

inductive Law where
  | refl (t : Term)
  | injective (a b : Term)
  | nonzero (a : Term)
  | addZero (a : Term)
  | addSucc (a b : Term)
  | mulZero (a : Term)
  | mulSucc (a b : Term)
  deriving Repr

def Law.claim : Law → Form
  | .refl a => .eq a a
  | .injective a b => .imp (.eq a.succ b.succ) (.eq a b)
  | .nonzero a => .neg (.eq a.succ .zero)
  | .addZero a => .eq (.add a .zero) a
  | .addSucc a b => .eq (.add a b.succ) (.succ (.add a b))
  | .mulZero a => .eq (.mul a .zero) .zero
  | .mulSucc a b => .eq (.mul a b.succ) (.add (.mul a b) a)

/-- Declarative calculus. A fresh variable is introduced by shifting all
    hypotheses. The extra slot in a rewrite motive is a number variable. -/
inductive Derives (m : Theory) : List Form → Form → Prop where
  | hyp : p ∈ Γ → Derives m Γ p
  | law (l : Law) : Derives m Γ l.claim
  | intro : m.permits a → Derives m (a :: Γ) b → Derives m Γ (.imp a b)
  | app : m.permits a → Derives m Γ (.imp a b) → Derives m Γ a → Derives m Γ b
  | dne : Derives m Γ p.neg.neg → Derives m Γ p
  | genN : Derives m (Γ.map Form.upN) p → Derives m Γ (.allN p)
  | genS : m = .aca0 → Derives m (Γ.map Form.upS) p → Derives m Γ (.allS p)
  | specN (t : Term) : m.permits p → Derives m Γ (.allN p) → Derives m Γ (p.atN t)
  | specS (i : Nat) : m = .aca0 → Derives m Γ (.allS p) → Derives m Γ (p.atS i)
  | subst (p : Form) : m.permits p → Derives m Γ (.eq a b) →
      Derives m Γ (p.atN a) → Derives m Γ (p.atN b)
  | ind (p : Form) : m.permits p → p.arith → Derives m Γ p.inductionAx
  | comp (p : Form) : m = .aca0 → p.arith → Derives m Γ p.comprehension

/-- Finite certificates with no embedded Lean proofs, functions or oracles. -/
inductive Proof where
  | hole
  | hyp
  | law (l : Law)
  | intro (body : Proof)
  | app (a : Form) (f x : Proof)
  | dne (d : Proof)
  | genN (d : Proof)
  | genS (d : Proof)
  | specN (p : Form) (t : Term) (d : Proof)
  | specS (p : Form) (i : Nat) (d : Proof)
  | subst (p : Form) (a b : Term) (e d : Proof)
  | ind (p : Form)
  | comp (p : Form)
  deriving Repr

/-- Keep membership computational without the axioms of the generic instance. -/
def decHyp (p : Form) : (l : List Form) → Decidable (p ∈ l)
  | [] => isFalse (fun h => nomatch h)
  | q :: qs =>
    if e : p = q then isTrue (e.symm ▸ List.Mem.head _)
    else match decHyp p qs with
      | isTrue h => isTrue (.tail _ h)
      | isFalse h => isFalse (fun mem => by
          cases mem with
          | head => exact e rfl
          | tail _ ht => exact h ht)

def check (m : Theory) (Γ : List Form) (goal : Form) : Proof → Bool
  | .hole => false
  | .hyp => @decide _ (decHyp goal Γ)
  | .law l => decide (goal = l.claim)
  | .intro d => match goal with
    | .imp a b => m.permits a && check m (a :: Γ) b d
    | .bot | .eq .. | .mem .. | .allN .. | .allS .. => false
  | .app a f x => m.permits a && check m Γ (.imp a goal) f && check m Γ a x
  | .dne d => check m Γ goal.neg.neg d
  | .genN d => match goal with
    | .allN p => check m (Γ.map Form.upN) p d
    | .bot | .eq .. | .mem .. | .imp .. | .allS .. => false
  | .genS d => match goal with
    | .allS p => decide (m = .aca0) && check m (Γ.map Form.upS) p d
    | .bot | .eq .. | .mem .. | .imp .. | .allN .. => false
  | .specN p t d => m.permits p && decide (goal = p.atN t) && check m Γ (.allN p) d
  | .specS p i d => decide (m = .aca0) && decide (goal = p.atS i) && check m Γ (.allS p) d
  | .subst p a b e d => m.permits p && decide (goal = p.atN b) &&
      check m Γ (.eq a b) e && check m Γ (p.atN a) d
  | .ind p => m.permits p && p.arith && decide (goal = p.inductionAx)
  | .comp p => decide (m = .aca0) && p.arith && decide (goal = p.comprehension)

/-- Only closed sentences with no outstanding hypotheses are theorems. -/
def accept (m : Theory) (goal : Form) (d : Proof) : Bool :=
  goal.scoped 0 0 && m.permits goal && check m [] goal d

end RangePA



namespace RangePA
set_option genInjectivity false

structure Env where
  num : Nat → Nat
  set : Nat → Nat → Prop

def Env.withN (ρ : Env) (n : Nat) : Env := { ρ with num := push n ρ.num }
def Env.withS (ρ : Env) (X : Nat → Prop) : Env := { ρ with set := push X ρ.set }

def Term.eval (ρ : Env) : Term → Nat
  | .var i => ρ.num i
  | .zero => 0
  | .succ a => (a.eval ρ).succ
  | .add a b => a.eval ρ + b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ

/-- Negative interpretation of classical logic. Equality on naturals is
    decidable. Membership in an arbitrary Lean predicate need not be. -/
def Holds (ρ : Env) : Form → Prop
  | .bot => False
  | .eq a b => a.eval ρ = b.eval ρ
  | .mem a i => ¬¬ρ.set i (a.eval ρ)
  | .imp a b => Holds ρ a → Holds ρ b
  | .allN p => ∀ n, Holds (ρ.withN n) p
  | .allS p => ∀ X, Holds (ρ.withS X) p

theorem stable (ρ : Env) (p : Form) : (¬¬Holds ρ p) → Holds ρ p := by
  induction p generalizing ρ with
  | bot => exact fun h => h id
  | eq a b => unfold Holds; exact fun h => Decidable.byContradiction h
  | mem a i => exact fun h k => h (fun m => m k)
  | imp a b _ ih => exact fun h x => ih ρ (fun k => h (fun f => k (f x)))
  | allN a ih => exact fun h n => ih _ (fun k => h (fun f => k (f n)))
  | allS a ih => exact fun h X => ih _ (fun k => h (fun f => k (f X)))

theorem Term.eval_sub (t : Term) (σ : Nat → Term) (ρ δ : Env)
    (h : ∀ i, (σ i).eval ρ = δ.num i) : (t.sub σ).eval ρ = t.eval δ := by
  induction t with
  | var i => exact h i
  | zero => rfl
  | succ a ih => exact congrArg Nat.succ ih
  | add a b ih ik => exact (congr (congrArg Nat.add ih) ik : Nat.add _ _ = Nat.add _ _)
  | mul a b ih ik => exact (congr (congrArg Nat.mul ih) ik : Nat.mul _ _ = Nat.mul _ _)

theorem Term.eval_withS (t : Term) (ρ : Env) (X : Nat → Prop) :
    t.eval (ρ.withS X) = t.eval ρ := by
  induction t with
  | var | zero => rfl
  | succ a ih => exact congrArg Nat.succ ih
  | add a b ih ik => exact (congr (congrArg Nat.add ih) ik : Nat.add _ _ = Nat.add _ _)
  | mul a b ih ik => exact (congr (congrArg Nat.mul ih) ik : Nat.mul _ _ = Nat.mul _ _)

/-- Pointwise agreement avoids any need to identify environments as functions. -/
theorem holds_sub (p : Form) (σ : Sub) (ρ δ : Env)
    (hn : ∀ i, (σ.num i).eval ρ = δ.num i)
    (hs : ∀ i, ρ.set (σ.set i) = δ.set i) :
    Holds ρ (p.sub σ) ↔ Holds δ p := by
  induction p generalizing σ ρ δ with
  | bot => exact Iff.rfl
  | eq a b =>
    change ((a.sub _).eval _ = (b.sub _).eval _) ↔ (a.eval _ = b.eval _)
    rw [a.eval_sub σ.num ρ δ hn, b.eval_sub σ.num ρ δ hn]
  | mem a i =>
    change (¬¬ρ.set _ ((a.sub _).eval _)) ↔ (¬¬δ.set _ (a.eval _))
    rw [a.eval_sub σ.num ρ δ hn, hs i]
  | imp a b ia ib =>
    exact imp_congr (ia σ ρ δ hn hs) (ib σ ρ δ hn hs)
  | allN p ih =>
    apply forall_congr'
    intro n
    apply ih σ.liftN (ρ.withN n) (δ.withN n) _ hs
    intro i
    cases i with
    | zero => rfl
    | succ j =>
      exact ((σ.num j).eval_sub (fun k => .var (k+1)) (ρ.withN n) ρ
        (fun _ => rfl)).trans (hn j)
  | allS p ih =>
    apply forall_congr'
    intro X
    apply ih σ.liftS (ρ.withS X) (δ.withS X)
    · exact fun i => ((σ.num i).eval_withS ρ X).trans (hn i)
    · intro i
      cases i with
      | zero => rfl
      | succ j => exact hs j

theorem holds_upN (ρ : Env) (n : Nat) (p : Form) :
    Holds (ρ.withN n) p.upN ↔ Holds ρ p :=
  holds_sub p { num := fun i => .var (i+1) } _ _ (fun _ => rfl) (fun _ => rfl)

theorem holds_upS (ρ : Env) (X : Nat → Prop) (p : Form) :
    Holds (ρ.withS X) p.upS ↔ Holds ρ p :=
  holds_sub p { set := Nat.succ } _ _ (fun _ => rfl) (fun _ => rfl)

theorem holds_atN (ρ : Env) (t : Term) (p : Form) :
    Holds ρ (p.atN t) ↔ Holds (ρ.withN (t.eval ρ)) p := by
  apply holds_sub p { num := push t Term.var } ρ (ρ.withN (t.eval ρ)) _ (fun _ => rfl)
  intro i
  cases i <;> rfl

theorem holds_atS (ρ : Env) (j : Nat) (p : Form) :
    Holds ρ (p.atS j) ↔ Holds (ρ.withS (ρ.set j)) p := by
  apply holds_sub p { set := push j id } ρ (ρ.withS (ρ.set j)) (fun _ => rfl)
  intro i
  cases i <;> rfl

theorem holds_step (ρ : Env) (n : Nat) (p : Form) :
    Holds (ρ.withN n) p.step ↔ Holds (ρ.withN (n+1)) p := by
  apply holds_sub p { num := push (.succ (.var 0)) (fun i => .var (i+1)) }
    (ρ.withN n) (ρ.withN (n+1)) _ (fun _ => rfl)
  intro i
  cases i <;> rfl

theorem induction_valid (ρ : Env) (p : Form) : Holds ρ p.inductionAx := by
  intro base step n
  induction n with
  | zero => exact (holds_atN ρ .zero p).mp base
  | succ n ih => exact (holds_step ρ n p).mp (step n ih)

theorem comprehension_valid (ρ : Env) (p : Form) : Holds ρ p.comprehension := by
  let X := fun n => Holds (ρ.withN n) p
  intro reject
  apply reject X
  intro n k
  have h := holds_upS (ρ.withN n) X p
  exact k (fun m => h.mpr (stable _ _ m)) (fun b c => c (h.mp b))

end RangePA



namespace RangePA

variable {m : Theory} {Γ : List Form} {p : Form} {d : Proof}

private theorem splitAnd {a b : Bool} (h : (a && b) = true) : a ∧ b := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | contradiction

private theorem joinAnd {a b : Bool} (ha : a) (hb : b) : (a && b) = true :=
  ha.symm ▸ hb.symm ▸ (show (true && true) = true from rfl)

theorem check_correct (h : check m Γ p d) : Derives m Γ p := by
  induction d generalizing Γ p with
  | hole => exact nomatch h
  | hyp => exact .hyp (@of_decide_eq_true _ (decHyp p Γ) h)
  | law l =>
    have e : p = l.claim := of_decide_eq_true h
    exact e.symm ▸ Derives.law l
  | intro d ih =>
    cases p <;> try (change false = true at h; contradiction)
    obtain ⟨ha, hb⟩ := splitAnd h
    exact .intro ha (ih hb)
  | app a f x ih ik =>
    obtain ⟨hfx, hx⟩ := splitAnd h
    obtain ⟨ha, hf⟩ := splitAnd hfx
    exact .app ha (ih hf) (ik hx)
  | dne d ih => exact .dne (ih h)
  | genN d ih =>
    cases p <;> try (change false = true at h; contradiction)
    exact .genN (ih h)
  | genS d ih =>
    cases p <;> try (change false = true at h; contradiction)
    obtain ⟨ok, hd⟩ := splitAnd h
    exact .genS (of_decide_eq_true ok) (ih hd)
  | specN a t d ih =>
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨ok, eq⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .specN t ok (ih hd)
  | specS a i d ih =>
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨ok, eq⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .specS i (of_decide_eq_true ok) (ih hd)
  | subst a t u e d ih ik =>
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨okEq, he⟩ := splitAnd guard
    obtain ⟨ok, eq⟩ := splitAnd okEq
    rw [of_decide_eq_true eq]
    exact .subst a ok (ih he) (ik hd)
  | ind a =>
    obtain ⟨guard, eq⟩ := splitAnd h
    obtain ⟨ok, ar⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .ind a ok ar
  | comp a =>
    obtain ⟨guard, eq⟩ := splitAnd h
    obtain ⟨ok, ar⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .comp a (of_decide_eq_true ok) ar

theorem check_complete (h : Derives m Γ p) : ∃ d, check m Γ p d := by
  induction h with
  | hyp h => exact ⟨.hyp, @decide_eq_true _ (decHyp _ _) h⟩
  | law l => exact ⟨.law l, decide_eq_true rfl⟩
  | intro ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.intro d, joinAnd ok h⟩
  | @app a b Γ ok _ _ ih ik =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨x, hx⟩ := ik
    exact ⟨.app a f x, joinAnd (joinAnd ok hf) hx⟩
  | dne _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.dne d, h⟩
  | genN _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.genN d, h⟩
  | genS ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.genS d, joinAnd (decide_eq_true ok) h⟩
  | @specN a Γ t ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.specN a t d, joinAnd (joinAnd ok (decide_eq_true rfl)) h⟩
  | @specS Γ a i ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.specS a i d, joinAnd (joinAnd (decide_eq_true ok) (decide_eq_true rfl)) h⟩
  | @subst Γ t u a ok _ _ ih ik =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨d, hd⟩ := ik
    exact ⟨.subst a t u e d, joinAnd (joinAnd (joinAnd ok (decide_eq_true rfl)) he) hd⟩
  | ind a ok ar => exact ⟨.ind a, joinAnd (joinAnd ok ar) (decide_eq_true rfl)⟩
  | comp a ok ar => exact ⟨.comp a, joinAnd (joinAnd (decide_eq_true ok) ar) (decide_eq_true rfl)⟩

theorem accept_iff :
    (∃ d, accept m p d) ↔ p.scoped 0 0 ∧ m.permits p ∧ Derives m [] p := by
  constructor
  · rintro ⟨d, h⟩
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨sc, ok⟩ := splitAnd guard
    exact ⟨sc, ok, check_correct hd⟩
  · rintro ⟨sc, ok, der⟩
    obtain ⟨d, h⟩ := check_complete der
    exact ⟨d, joinAnd (joinAnd sc ok) h⟩

theorem Law.valid (ρ : Env) (l : Law) : Holds ρ l.claim := by
  cases l with
  | injective a b => exact fun e => Nat.succ.inj e
  | nonzero a => exact fun e => nomatch e
  | _ => rfl

private theorem mapOrigin {a : Form} {f : Form → Form} (h : a ∈ Γ.map f) :
    ∃ b ∈ Γ, f b = a := by
  induction Γ with
  | nil => exact nomatch h
  | cons x xs ih =>
    change a ∈ f x :: xs.map f at h
    cases h with
    | head => exact ⟨x, .head _, rfl⟩
    | tail _ ht =>
      obtain ⟨b, hb, eq⟩ := ih ht
      exact ⟨b, .tail _ hb, eq⟩

theorem sound (h : Derives m Γ p) (ρ : Env)
    (ctx : ∀ a ∈ Γ, Holds ρ a) : Holds ρ p := by
  induction h generalizing ρ with
  | hyp h => exact ctx _ h
  | law l => exact l.valid ρ
  | intro _ _ ih =>
    intro ha
    apply ih
    intro c hc
    cases hc with
    | head => exact ha
    | tail _ mem => exact ctx _ mem
  | app _ _ _ ih ik => exact ih ρ ctx (ik ρ ctx)
  | dne _ ih => exact stable _ _ (ih ρ ctx)
  | genN _ ih =>
    intro n
    apply ih
    intro c hc
    obtain ⟨a, ha, rfl⟩ := mapOrigin hc
    exact (holds_upN ρ n a).mpr (ctx _ ha)
  | genS _ _ ih =>
    intro X
    apply ih
    intro c hc
    obtain ⟨a, ha, rfl⟩ := mapOrigin hc
    exact (holds_upS ρ X a).mpr (ctx _ ha)
  | specN t _ _ ih => exact (holds_atN ρ t _).mpr (ih ρ ctx (t.eval ρ))
  | specS i _ _ ih => exact (holds_atS ρ i _).mpr (ih ρ ctx (ρ.set i))
  | @subst Γ a b q _ _ _ ih ik =>
    have eq : a.eval ρ = b.eval ρ := ih ρ ctx
    apply (holds_atN ρ b q).mpr
    rw [← eq]
    exact (holds_atN ρ a q).mp (ik ρ ctx)
  | ind a _ _ => exact induction_valid ρ a
  | comp a _ _ => exact comprehension_valid ρ a

theorem accept_sound (h : accept m p d) (ρ : Env) : Holds ρ p :=
  sound (accept_iff.mp ⟨d, h⟩).2.2 ρ (fun _ mem => nomatch mem)

def emptyEnv : Env := ⟨fun _ => 0, fun _ _ => False⟩

theorem consistent (m : Theory) : ¬ Derives m [] .bot :=
  fun h => sound h emptyEnv (fun _ mem => nomatch mem)

theorem rejectsFalse (m : Theory) (d : Proof) : ¬ accept m .bot d :=
  fun h => accept_sound h emptyEnv

end RangePA



namespace RangePA
set_option genInjectivity false

-- Avoid axiom dependencies introduced by optimized sparse matchers.
set_option backward.match.sparseCases false

/-- Readable connectives for Lean. The core stores conjunction and existence
    via negation, so a proof of the recovered statement uses classical logic. -/
inductive Surface where
  | bot
  | eq (a b : Term)
  | mem (a : Term) (i : Nat)
  | imp (a b : Surface)
  | allN (p : Surface)
  | allS (p : Surface)
  | conj (a b : Surface)
  | exN (p : Surface)
  | exS (p : Surface)

def Surface.lower : Surface → Form
  | .bot => .bot
  | .eq a b => .eq a b
  | .mem t i => .mem t i
  | .imp a b => .imp a.lower b.lower
  | .allN p => .allN p.lower
  | .allS p => .allS p.lower
  | .conj a b => .conj a.lower b.lower
  | .exN p => .exN p.lower
  | .exS p => .exS p.lower

/-- Recover connectives only when they encode exactly the same core syntax. -/
def Surface.arrow : Surface → Surface → Surface
  | .allN (.imp a .bot), .bot => .exN a
  | .allS (.imp a .bot), .bot => .exS a
  | .imp a (.imp b .bot), .bot => .conj a b
  | a, b => .imp a b

def translate : Form → Surface
  | .bot => .bot
  | .eq a b => .eq a b
  | .mem t i => .mem t i
  | .imp a b => .arrow (translate a) (translate b)
  | .allN p => .allN (translate p)
  | .allS p => .allS (translate p)

theorem roundtrip (p : Form) : (translate p).lower = p := by
  induction p with
  | bot | eq | mem => rfl
  | imp a b ha hb =>
    have arrow (x y : Surface) : (x.arrow y).lower = .imp x.lower y.lower := by
      unfold Surface.arrow
      split <;> rfl
    exact (arrow (translate a) (translate b)).trans
      (congr (congrArg Form.imp ha) hb)
  | allN p h => exact congrArg Form.allN h
  | allS p h => exact congrArg Form.allS h

def Surface.denote (ρ : Env) : Surface → Prop
  | .bot => False
  | .eq a b => a.eval ρ = b.eval ρ
  | .mem t i => ρ.set i (t.eval ρ)
  | .imp a b => a.denote ρ → b.denote ρ
  | .allN p => ∀ n, p.denote (ρ.withN n)
  | .allS p => ∀ X, p.denote (ρ.withS X)
  | .conj a b => a.denote ρ ∧ b.denote ρ
  | .exN p => ∃ n, p.denote (ρ.withN n)
  | .exS p => ∃ X, p.denote (ρ.withS X)

/-- The unconditional export preserves the negative interpretation of
    membership. This translation is also used by the standalone printer. -/
def negative : Form → Surface
  | .bot => .bot
  | .eq a b => .eq a b
  | .mem t i => .imp (.imp (.mem t i) .bot) .bot
  | .imp a b => .imp (negative a) (negative b)
  | .allN p => .allN (negative p)
  | .allS p => .allS (negative p)

theorem negative_iff (p : Form) (ρ : Env) :
    Holds ρ p ↔ (negative p).denote ρ := by
  induction p generalizing ρ with
  | bot | eq | mem => exact Iff.rfl
  | imp a b ha hb => exact imp_congr (ha ρ) (hb ρ)
  | allN p h => exact forall_congr' (fun n => h (ρ.withN n))
  | allS p h => exact forall_congr' (fun X => h (ρ.withS X))

theorem export_negative {m : Theory} {p : Form} {d : Proof}
    (accepted : accept m p d) (ρ : Env) : (negative p).denote ρ :=
  (negative_iff p ρ).mp (accept_sound accepted ρ)

private theorem recover {P : Prop} (em : ∀ Q : Prop, Q ∨ ¬Q) (h : ¬¬P) : P :=
  (em P).elim id (fun no => False.elim (h no))

theorem Surface.equivalent (em : ∀ Q : Prop, Q ∨ ¬Q) (p : Surface) (ρ : Env) :
    Holds ρ p.lower ↔ p.denote ρ := by
  induction p generalizing ρ with
  | bot | eq => exact Iff.rfl
  | mem t i => exact ⟨recover em, fun h k => k h⟩
  | imp a b ha hb => exact imp_congr (ha ρ) (hb ρ)
  | allN p h => exact forall_congr' (fun n => h (ρ.withN n))
  | allS p h => exact forall_congr' (fun X => h (ρ.withS X))
  | conj a b ha hb =>
    constructor
    · intro hyp
      exact recover em (fun k => hyp (fun x y => k ⟨(ha ρ).mp x, (hb ρ).mp y⟩))
    · intro h k
      exact k ((ha ρ).mpr h.1) ((hb ρ).mpr h.2)
  | exN p h =>
    constructor
    · intro hyp
      exact recover em (fun k => hyp (fun n hn => k ⟨n, (h _).mp hn⟩))
    · rintro ⟨n, hn⟩ k
      exact k n ((h _).mpr hn)
  | exS p h =>
    constructor
    · intro hyp
      exact recover em (fun k => hyp (fun X hx => k ⟨X, (h _).mp hx⟩))
    · rintro ⟨X, hx⟩ k
      exact k X ((h _).mpr hx)

theorem translation_iff (em : ∀ Q : Prop, Q ∨ ¬Q) (p : Form) (ρ : Env) :
    Holds ρ p ↔ (translate p).denote ρ := by
  have h := (translate p).equivalent em ρ
  rw [roundtrip] at h
  exact h

theorem export_correct {m : Theory} {p : Form} {d : Proof}
    (accepted : accept m p d) (ρ : Env) (em : ∀ Q : Prop, Q ∨ ¬Q) :
    (translate p).denote ρ :=
  (translation_iff em p ρ).mp (accept_sound accepted ρ)

end RangePA



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace RangePA.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``RangePA.Term.var
  | "z" => some ``RangePA.Term.zero
  | "s" => some ``RangePA.Term.succ
  | "+" => some ``RangePA.Term.add
  | "*" => some ``RangePA.Term.mul
  | "bot" => some ``RangePA.Form.bot
  | "=" => some ``RangePA.Form.eq
  | "in" => some ``RangePA.Form.mem
  | "imp" => some ``RangePA.Form.imp
  | "all" => some ``RangePA.Form.allN
  | "allS" => some ``RangePA.Form.allS
  | "refl" => some ``RangePA.Law.refl
  | "inj" => some ``RangePA.Law.injective
  | "nz" => some ``RangePA.Law.nonzero
  | "add0" => some ``RangePA.Law.addZero
  | "addS" => some ``RangePA.Law.addSucc
  | "mul0" => some ``RangePA.Law.mulZero
  | "mulS" => some ``RangePA.Law.mulSucc
  | "?" => some ``RangePA.Proof.hole
  | "hyp" => some ``RangePA.Proof.hyp
  | "law" => some ``RangePA.Proof.law
  | "intro" => some ``RangePA.Proof.intro
  | "mp" => some ``RangePA.Proof.app
  | "dne" => some ``RangePA.Proof.dne
  | "gen" => some ``RangePA.Proof.genN
  | "genS" => some ``RangePA.Proof.genS
  | "spec" => some ``RangePA.Proof.specN
  | "specS" => some ``RangePA.Proof.specS
  | "subst" => some ``RangePA.Proof.subst
  | "ind" => some ``RangePA.Proof.ind
  | "comp" => some ``RangePA.Proof.comp
  | _ => none

def readTable (resolve : String → Option Name) (table : String) : Elab.Term.TermElabM Expr := do
  let mut nodes : Array Expr := #[]
  for line in table.splitOn "\n" do
    let op :: args := line.splitOn " " | throwError "missing constructor"
    let some name := resolve op | throwError "unknown constructor {op}"
    let mut e := mkConst name
    for arg in args do
      if arg.startsWith "n" then
        let some n := (arg.drop 1).toString.toNat? | throwError "bad index literal"
        e := mkApp e (mkRawNatLit n)
      else
        let some i := arg.toNat? | throwError "bad reference"
        let some a := nodes[i]? | throwError "forward reference"
        e := mkApp e a
    nodes := nodes.push e
  let some result := nodes.back? | throwError "empty table"
  return result

elab "peanis_table% " table:str : term => readTable constructorName table.getString

end RangePA.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace RangePA.ReplayBlock
set_option genInjectivity false
set_option backward.match.sparseCases false

structure State where
  ctx : List Form
  cert : Proof

structure Block where
  rest : State
  passed : Bool

def start (d : Proof) : State := ⟨[],d⟩
def done (m : Theory) (p : Form) (s : State) : Bool := check m s.ctx p s.cert
def allowed (m : Theory) (p : Form) : Bool := p.scoped 0 0 && m.permits p

def take (m : Theory) (s : State) : Nat → Block
  | 0 => ⟨s,true⟩
  | k+1 => match s.cert with
    | .app q (.intro body) arg =>
      let next := take m ⟨q :: s.ctx,body⟩ k
      ⟨next.rest, m.permits q && check m s.ctx q arg && next.passed⟩
    | _ => ⟨s,true⟩

private theorem both {a b : Bool} (h : a) (g : b) : (a && b) = true :=
  h.symm ▸ g.symm ▸ (show (true && true) = true from rfl)

private theorem parts {a b : Bool} (e : (a && b) = true) : a ∧ b := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | contradiction

/-- Exact for every theory, context, proof, target and block length. -/
theorem exactness (m : Theory) (p : Form) (s : State) (k : Nat) :
    done m p s ↔ (take m s k).passed ∧ done m p (take m s k).rest := by
  induction k generalizing s with
  | zero => exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  | succ k ih =>
    obtain ⟨Γ,d⟩ := s
    cases d <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
    case app q f arg =>
      cases f <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
      case intro body =>
        let next : State := ⟨q :: Γ,body⟩
        constructor
        · intro h
          have h₁ := parts (parts h).1
          have h₂ := (ih next).mp (parts h₁.2).2
          exact ⟨both (both h₁.1 (parts h).2) h₂.1,h₂.2⟩
        · intro h
          have hs := parts h.1
          obtain ⟨permitted,argOk⟩ := parts hs.1
          have bodyOk := (ih next).mpr ⟨hs.2,h.2⟩
          exact both (both permitted (both permitted bodyOk)) argOk

theorem link (m : Theory) (p : Form) (s : State) (k : Nat)
    (h : (take m s k).passed) (tail : done m p (take m s k).rest) : done m p s :=
  (exactness m p s k).mpr ⟨h,tail⟩

theorem finish (m : Theory) (p : Form) (d : Proof)
    (goal : allowed m p) (last : done m p (start d)) : accept m p d :=
  both goal last

end RangePA.ReplayBlock


namespace RangePAReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : RangePA.Form :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n4
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
= 3 26
imp 82 10
all 83
imp 84 10
v n13
* 1 86
s 87
= 25 88
imp 89 10
all 90
imp 91 10
v n14
* 2 88
+ 94 14
= 93 95
imp 96 10
all 97
imp 98 10
imp 99 10
imp 92 100
imp 101 10
v n11
* 1 103
s 104
= 32 105
imp 106 10
all 107
imp 108 10
v n12
* 2 105
+ 111 6
= 110 112
imp 113 10
all 114
imp 115 10
imp 116 10
imp 109 117
imp 118 10
+ 6 14
s 120
+ 121 2
s 1
* 123 103
s 124
= 122 125
imp 126 10
all 127
imp 128 10
* 2 125
+ 130 120
= 110 131
imp 132 10
all 133
imp 134 10
imp 135 10
imp 129 136
imp 137 10
imp 119 138
imp 102 139
imp 85 140
all 141
all 142
all 143
v n9
* 1 145
s 146
= 25 147
imp 148 10
all 149
imp 150 10
v n10
* 2 147
+ 153 14
= 152 154
imp 155 10
all 156
imp 157 10
imp 158 10
imp 151 159
imp 160 10
* 1 33
s 162
= 32 163
imp 164 10
all 165
imp 166 10
* 2 163
+ 168 6
= 40 169
imp 170 10
all 171
imp 172 10
imp 173 10
imp 167 174
imp 175 10
* 123 33
s 177
= 122 178
imp 179 10
all 180
imp 181 10
* 2 178
+ 183 120
= 40 184
imp 185 10
all 186
imp 187 10
imp 188 10
imp 182 189
imp 190 10
imp 176 191
imp 161 192
imp 85 193
all 194
all 195
all 196
z
s 198
+ 199 2
* 199 40
s 201
= 200 202
imp 203 10
all 204
imp 205 10
* 2 202
+ 207 198
= 145 208
imp 209 10
all 210
imp 211 10
imp 212 10
imp 206 213
imp 214 10
* 199 4
s 216
= 200 217
imp 218 10
all 219
imp 220 10
v n5
* 2 217
+ 223 198
= 222 224
imp 225 10
all 226
imp 227 10
imp 228 10
imp 221 229
imp 230 10
= 32 147
imp 232 10
all 233
imp 234 10
+ 153 6
= 152 236
imp 237 10
all 238
imp 239 10
imp 240 10
imp 235 241
imp 242 10
= 14 4
+ 2 0
= 6 245
imp 244 246
imp 244 10
= 6 2
imp 248 249
imp 250 10
imp 247 251
imp 252 10
imp 243 253
imp 102 254
imp 85 255
all 256
all 257
all 258
+ 0 2
= 260 26
imp 261 10
all 262
imp 263 10
= 25 163
imp 265 10
all 266
imp 267 10
+ 168 14
= 40 269
imp 270 10
all 271
imp 272 10
imp 273 10
imp 268 274
imp 275 10
= 260 222
imp 277 10
all 278
imp 279 10
= 2 6
imp 280 281
s 222
+ 283 2
= 284 0
imp 285 10
all 286
imp 287 10
+ 6 0
= 2 289
imp 288 290
imp 291 10
imp 282 292
imp 293 10
imp 119 294
imp 276 295
imp 264 296
all 297
all 298
all 299
imp 259 300
imp 231 301
imp 215 302
imp 197 303
imp 144 304
all 305
all 306
all 307
all 308
all 309
all 310
all 311
all 312
all 313
all 314
all 315
= 3 4
imp 317 10
all 318
imp 319 10
* 1 222
s 321
= 32 322
imp 323 10
all 324
imp 325 10
* 2 322
+ 327 6
= 26 328
imp 329 10
all 330
imp 331 10
imp 332 10
imp 326 333
imp 334 10
* 123 222
s 336
= 122 337
imp 338 10
all 339
imp 340 10
* 2 337
+ 342 120
= 26 343
imp 344 10
all 345
imp 346 10
imp 347 10
imp 341 348
imp 349 10
imp 335 350
imp 276 351
imp 320 352
all 353
all 354
all 355
* 199 14
s 357
= 200 358
imp 359 10
all 360
imp 361 10
* 2 358
+ 363 198
= 0 364
imp 365 10
all 366
imp 367 10
imp 368 10
imp 362 369
imp 370 10
= 32 14
imp 372 10
all 373
imp 374 10
* 31 222
s 376
= 200 377
imp 378 10
all 379
imp 380 10
* 2 377
+ 382 198
= 26 383
imp 384 10
all 385
imp 386 10
imp 387 10
imp 381 388
imp 389 10
imp 375 390
all 391
+ 14 2
= 393 0
imp 394 10
all 395
imp 396 10
* 24 4
s 398
= 32 399
imp 400 10
all 401
imp 402 10
* 2 399
+ 404 6
= 222 405
imp 406 10
all 407
imp 408 10
imp 409 10
imp 403 410
imp 411 10
= 2 198
imp 412 413
imp 397 414
all 415
all 416
imp 392 417
imp 371 418
imp 356 419
all 420
all 421
all 422
all 423
all 424
imp 425 10
imp 316 426
imp 427 10
imp 428 10
imp 81 429
imp 430 10
= 393 31
imp 432 10
all 433
imp 434 10
s 2
= 6 436
imp 437 10
= 393 6
imp 439 10
all 440
imp 441 10
imp 438 442
imp 435 443
imp 443 435
imp 445 10
imp 444 446
imp 447 10
all 448
all 449
imp 450 10
imp 431 451
imp 452 10"
noncomputable def certificate : RangePA.Proof :=
  peanis_table% "z
v n0
+ 0 1
= 2 1
all 3
v n1
s 5
+ 6 1
+ 5 1
s 8
= 7 9
all 10
all 11
+ 1 5
= 8 13
all 14
all 15
v n2
+ 17 5
+ 18 1
+ 17 8
= 19 20
all 21
all 22
all 23
+ 17 1
+ 25 5
= 19 26
all 27
all 28
all 29
+ 5 25
= 20 31
all 32
all 33
all 34
= 25 8
= 17 5
imp 36 37
all 38
all 39
all 40
+ 1 17
= 42 13
imp 43 37
all 44
all 45
all 46
* 0 1
= 48 0
all 49
s 0
* 1 51
= 52 1
all 53
* 51 1
= 55 1
all 56
* 6 1
* 5 1
+ 59 1
= 58 60
all 61
all 62
* 1 5
= 59 64
all 65
all 66
* 17 8
* 17 5
* 17 1
+ 69 70
= 68 71
all 72
all 73
all 74
* 18 1
+ 70 59
= 76 77
all 78
all 79
all 80
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
= 25 6
imp 717 89
all 718
imp 719 89
imp 195 108
imp 720 721
imp 721 720
imp 723 89
imp 722 724
imp 725 89
all 726
all 727
= 665 512
imp 729 89
all 730
imp 731 89
v n13
* 283 733
s 734
= 169 735
imp 736 89
all 737
imp 738 89
v n14
* 1 735
+ 741 17
= 740 742
imp 743 89
all 744
imp 745 89
imp 746 89
imp 739 747
imp 748 89
v n11
* 283 750
s 751
= 7 752
imp 753 89
all 754
imp 755 89
v n12
* 1 752
+ 758 5
= 757 759
imp 760 89
all 761
imp 762 89
imp 763 89
imp 756 764
imp 765 89
+ 5 17
s 767
+ 768 1
s 283
* 770 750
s 771
= 769 772
imp 773 89
all 774
imp 775 89
* 1 772
+ 777 767
= 757 778
imp 779 89
all 780
imp 781 89
imp 782 89
imp 776 783
imp 784 89
imp 766 785
imp 749 786
imp 732 787
all 788
all 789
all 790
v n9
* 283 792
s 793
= 169 794
imp 795 89
all 796
imp 797 89
v n10
* 1 794
+ 800 17
= 799 801
imp 802 89
all 803
imp 804 89
imp 805 89
imp 798 806
imp 807 89
* 283 519
s 809
= 7 810
imp 811 89
all 812
imp 813 89
* 1 810
+ 815 5
= 690 816
imp 817 89
all 818
imp 819 89
imp 820 89
imp 814 821
imp 822 89
* 770 519
s 824
= 769 825
imp 826 89
all 827
imp 828 89
* 1 825
+ 830 767
= 690 831
imp 832 89
all 833
imp 834 89
imp 835 89
imp 829 836
imp 837 89
imp 823 838
imp 808 839
imp 732 840
all 841
all 842
all 843
* 51 690
s 845
= 216 846
imp 847 89
all 848
imp 849 89
* 1 846
+ 851 0
= 792 852
imp 853 89
all 854
imp 855 89
imp 856 89
imp 850 857
imp 858 89
* 51 127
s 860
= 216 861
imp 862 89
all 863
imp 864 89
* 1 861
+ 866 0
= 364 867
imp 868 89
all 869
imp 870 89
imp 871 89
imp 865 872
imp 873 89
= 7 794
imp 875 89
all 876
imp 877 89
+ 800 5
= 799 879
imp 880 89
all 881
imp 882 89
imp 883 89
imp 878 884
imp 885 89
= 17 127
+ 1 112
= 5 888
imp 887 889
imp 887 89
imp 891 104
imp 892 89
imp 890 893
imp 894 89
imp 886 895
imp 749 896
imp 732 897
all 898
all 899
all 900
= 113 512
imp 902 89
all 903
imp 904 89
= 169 810
imp 906 89
all 907
imp 908 89
+ 815 17
= 690 910
imp 911 89
all 912
imp 913 89
imp 914 89
imp 909 915
imp 916 89
= 113 364
imp 918 89
all 919
imp 920 89
= 1 5
imp 921 922
+ 563 1
= 924 112
imp 925 89
all 926
imp 927 89
+ 5 112
= 1 929
imp 928 930
imp 931 89
imp 923 932
imp 933 89
imp 766 934
imp 917 935
imp 905 936
all 937
all 938
all 939
imp 901 940
imp 874 941
imp 859 942
imp 844 943
imp 791 944
all 945
all 946
all 947
all 948
all 949
all 950
all 951
all 952
all 953
all 954
all 955
= 665 127
imp 957 89
all 958
imp 959 89
= 7 384
imp 961 89
all 962
imp 963 89
* 1 384
+ 965 5
= 512 966
imp 967 89
all 968
imp 969 89
imp 970 89
imp 964 971
imp 972 89
* 770 364
s 974
= 769 975
imp 976 89
all 977
imp 978 89
* 1 975
+ 980 767
= 512 981
imp 982 89
all 983
imp 984 89
imp 985 89
imp 979 986
imp 987 89
imp 973 988
imp 917 989
imp 960 990
all 991
all 992
all 993
* 51 17
s 995
= 216 996
imp 997 89
all 998
imp 999 89
* 1 996
+ 1001 0
= 112 1002
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
imp 1000 1007
imp 1008 89
* 6 364
s 1010
= 216 1011
imp 1012 89
all 1013
imp 1014 89
* 1 1011
+ 1016 0
= 512 1017
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
imp 1015 1022
imp 1023 89
imp 379 1024
all 1025
= 364 643
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 641 1031
imp 1032 89
imp 1033 191
imp 375 1034
all 1035
all 1036
imp 1026 1037
imp 1009 1038
imp 994 1039
all 1040
all 1041
all 1042
all 1043
all 1044
imp 1045 89
imp 956 1046
imp 1047 89
imp 1048 89
imp 716 1049
imp 1050 89
hyp
mp 716 1052 1052
= 169 825
imp 1054 89
all 1055
imp 1056 89
+ 830 17
= 690 1058
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 1057 1063
imp 1064 89
= 7 772
imp 1066 89
all 1067
imp 1068 89
+ 777 5
= 757 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1069 1075
imp 1076 89
= 665 364
imp 1078 89
all 1079
imp 1080 89
imp 1081 922
= 924 283
imp 1083 89
all 1084
imp 1085 89
imp 1086 930
imp 1087 89
imp 1082 1088
imp 1089 89
imp 1077 1090
imp 1065 1091
imp 732 1092
all 1093
all 1094
imp 939 1095
all 1096
= 2 364
imp 1098 89
all 1099
imp 1100 89
* 51 512
s 1102
= 169 1103
imp 1104 89
all 1105
imp 1106 89
* 1 1103
+ 1108 17
= 519 1109
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
imp 1107 1114
imp 1115 89
* 51 799
s 1117
= 7 1118
imp 1119 89
all 1120
imp 1121 89
* 1 1118
+ 1123 5
= 750 1124
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
imp 1122 1129
imp 1130 89
= 2 127
imp 1132 89
all 1133
imp 1134 89
imp 1135 922
= 562 0
imp 1137 89
all 1138
imp 1139 89
= 1 767
imp 1140 1141
imp 1142 89
imp 1136 1143
imp 1144 89
imp 1131 1145
imp 1116 1146
imp 1101 1147
all 1148
all 1149
ind 939
= 5 0
= 1 17
refl 5
law 1154
subst 1153 5 0 1052 1155
subst 104 0 5 1156 1052
intro 1157
mp 1136 1052 1158
= 562 127
imp 1160 89
all 1161
imp 1162 89
spec 181 112 1052
= 924 0
imp 1165 89
all 1166
imp 1167 89
= 924 5
imp 1169 89
all 1170
imp 1171 89
imp 97 1172
imp 1168 1173
s 512
+ 1175 1
= 1176 17
imp 1177 89
all 1178
imp 1179 89
= 1176 5
imp 1181 89
all 1182
imp 1183 89
imp 108 1184
imp 1180 1185
all 1186
spec 125 283 1052
spec 1187 0 1188
spec 1174 112 1189
mp 1140 1190 1052
spec 97 112 1052
mp 1135 1191 1192
mp 1163 1164 1193
intro 1194
dne 1195
intro 1196
mp 1142 1159 1197
intro 1198
intro 1199
= 216 1118
imp 1201 89
all 1202
imp 1203 89
+ 1123 0
= 750 1205
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
imp 1204 1210
imp 1211 89
* 51 750
s 1213
= 169 1214
imp 1215 89
all 1216
imp 1217 89
* 1 1214
+ 1219 17
= 757 1220
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
imp 1218 1225
imp 1226 89
= 7 1214
imp 1228 89
all 1229
imp 1230 89
+ 1219 5
= 757 1232
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
imp 1231 1237
imp 1238 89
imp 1239 104
imp 1227 1240
* 51 757
s 1242
= 169 1243
imp 1244 89
all 1245
imp 1246 89
* 1 1243
+ 1248 17
= 733 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
imp 1247 1254
imp 1255 89
= 7 1243
imp 1257 89
all 1258
imp 1259 89
+ 1248 5
= 733 1261
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1260 1266
imp 1267 89
imp 1268 104
imp 1256 1269
all 1270
= 7 735
imp 1272 89
all 1273
imp 1274 89
+ 741 5
= 740 1276
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
imp 1275 1281
imp 1282 89
imp 1283 104
imp 749 1284
all 1285
all 1286
v n15
= 1288 462
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
imp 460 1293
imp 1294 89
= 1288 617
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
imp 616 1300
imp 1301 89
imp 1302 104
imp 1295 1303
all 1304
all 1305
all 1306
spec 630 799 1052
spec 1307 792 1308
spec 1287 0 1309
spec 1271 1 1310
spec 1241 0 1311
mp 1131 1312 1052
mp 1212 1313 1052
mp 191 1200 1314
intro 1315
= 216 1103
imp 1317 89
all 1318
imp 1319 89
+ 1108 0
= 519 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
imp 1320 1326
imp 1327 89
* 51 519
s 1329
= 665 1330
imp 1331 89
all 1332
imp 1333 89
* 1 1330
+ 1335 112
= 690 1336
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
imp 1334 1341
imp 1342 89
= 7 1330
imp 1344 89
all 1345
imp 1346 89
+ 1335 5
= 690 1348
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
imp 1347 1353
imp 1354 89
= 17 1
imp 1355 1356
imp 1343 1357
= 169 846
imp 1359 89
all 1360
imp 1361 89
+ 851 17
= 792 1363
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
imp 1362 1368
imp 1369 89
= 7 846
imp 1371 89
all 1372
imp 1373 89
+ 851 5
= 792 1375
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
imp 1374 1380
imp 1381 89
imp 1382 104
imp 1370 1383
all 1384
imp 886 104
imp 808 1386
all 1387
all 1388
= 750 462
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
imp 460 1394
imp 1395 89
= 750 617
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
imp 616 1401
imp 1402 89
imp 1403 104
imp 1396 1404
all 1405
all 1406
all 1407
spec 630 512 1052
spec 1408 364 1409
spec 1389 0 1410
spec 1385 5 1411
spec 1358 0 1412
mp 1116 1413 1052
mp 1328 1414 1052
mp 1152 1316 1415
intro 1416
intro 1417
intro 1418
gen 1419
gen 1420
mp 1150 1151 1421
* 561 740
s 1423
= 7 1424
imp 1425 89
all 1426
imp 1427 89
* 1 1424
+ 1429 5
= 1288 1430
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
imp 1428 1435
imp 1436 89
imp 1437 89
all 1438
* 168 1288
s 1440
= 7 1441
imp 1442 89
all 1443
imp 1444 89
v n16
* 1 1441
+ 1447 5
= 1446 1448
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
imp 1445 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
v n17
= 1459 318
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 307 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
all 1469
spec 335 733 1052
spec 1470 757 1471
spec 1458 17 1472
= 562 512
imp 1474 89
all 1475
imp 1476 89
= 5 17
imp 1477 1478
= 1176 561
imp 1480 89
all 1481
imp 1482 89
+ 17 127
= 5 1484
imp 1483 1485
imp 1486 89
imp 1479 1487
imp 1488 89
* 563 750
s 1490
= 7 1491
imp 1492 89
all 1493
imp 1494 89
* 1 1491
+ 1496 5
= 757 1497
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
imp 1495 1502
imp 1503 89
imp 1504 89
all 1505
* 168 757
s 1507
= 7 1508
imp 1509 89
all 1510
imp 1511 89
* 1 1508
+ 1513 5
= 733 1514
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
imp 1512 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
= 740 318
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
imp 307 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
all 1534
spec 335 799 1052
spec 1535 792 1536
spec 1524 112 1537
= 924 519
imp 1539 89
all 1540
imp 1541 89
= 17 112
imp 1542 1543
s 519
+ 1545 1
= 1546 563
imp 1547 89
all 1548
imp 1549 89
+ 112 364
= 17 1551
imp 1550 1552
imp 1553 89
imp 1544 1554
imp 1555 89
* 1175 740
s 1557
= 7 1558
imp 1559 89
all 1560
imp 1561 89
* 1 1558
+ 1563 5
= 1288 1564
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
imp 1562 1569
imp 1570 89
imp 1571 89
all 1572
spec 1458 127 1472
= 1176 690
imp 1575 89
all 1576
imp 1577 89
= 112 127
imp 1578 1579
s 690
+ 1581 1
= 1582 1175
imp 1583 89
all 1584
imp 1585 89
+ 127 512
= 112 1587
imp 1586 1588
imp 1589 89
imp 1580 1590
imp 1591 89
* 1545 750
s 1593
= 7 1594
imp 1595 89
all 1596
imp 1597 89
* 1 1594
+ 1599 5
= 757 1600
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
imp 1598 1605
imp 1606 89
imp 1607 89
all 1608
spec 1524 364 1537
= 1546 792
imp 1611 89
all 1612
imp 1613 89
= 127 364
imp 1614 1615
s 792
+ 1617 1
= 1618 1545
imp 1619 89
all 1620
imp 1621 89
+ 364 519
= 127 1623
imp 1622 1624
imp 1625 89
imp 1616 1626
imp 1627 89
+ 519 1
= 1629 792
imp 1630 89
all 1631
imp 1632 89
imp 1633 104
= 1618 519
imp 1635 89
all 1636
imp 1637 89
+ 1 519
= 5 1639
imp 1638 1640
imp 1641 89
imp 1634 1642
imp 1643 89
= 512 690
+ 17 519
= 112 1646
imp 1645 1647
imp 1645 89
= 112 17
imp 1649 1650
imp 1651 89
imp 1648 1652
imp 1653 89
= 364 42
= 127 929
= 1 512
= 1 364
refl 127
law 1659
subst 1658 127 929 1052 1660
= 1484 1
refl 364
law 1663
subst 1657 364 42 1052 1664
+ 1 127
= 1666 929
subst 1153 5 1 1052 1155
= 8 929
= 1 127
refl 112
law 1671
subst 1670 112 17 1052 1672
refl 42
law 1674
subst 1669 17 112 1673 1675
subst 1667 1 5 1668 1676
subst 1662 42 364 1665 1677
subst 1657 929 127 1661 1678
intro 1679
= 1582 5
imp 1681 89
all 1682
imp 1683 89
= 519 1
imp 1685 89
imp 1684 1686
spec 189 512 1052
spec 1687 690 1688
mp 1614 1689 1052
mp 1649 1052 1690
mp 1650 1680 1691
intro 1692
= 1629 1545
imp 1694 89
all 1695
imp 1696 89
+ 690 1
= 1698 1581
imp 1699 89
all 1700
imp 1701 89
= 1698 5
imp 1703 89
all 1704
imp 1705 89
imp 1684 1706
imp 1702 1707
+ 792 1
= 1709 17
imp 1710 89
all 1711
imp 1712 89
= 1709 5
imp 1714 89
all 1715
imp 1716 89
imp 108 1717
imp 1713 1718
all 1719
spec 125 512 1052
spec 1720 1175 1721
spec 1708 690 1722
spec 102 512 1052
mp 1697 1723 1724
mp 1614 1725 1052
mp 1633 1052 1726
mp 104 1693 1727
intro 1728
mp 1616 1052 1729
+ 512 690
= 1 1731
+ 1 690
= 1484 1733
+ 929 690
= 1666 1735
subst 1153 5 1639 1052 1155
+ 5 690
+ 1738 1
= 1739 1735
+ 1738 112
= 1741 1
+ 1 1646
+ 42 519
= 1 1735
+ 929 1
+ 5 113
= 1746 1747
spec 23 1 1052
spec 22 17 1749
spec 1748 519 1750
refl 1744
law 1752
subst 1745 1744 1743 1751 1753
+ 519 17
+ 1 1755
+ 690 112
+ 5 1757
= 1758 8
= 1698 1733
spec 15 519 1052
spec 1760 17 1761
refl 1756
law 1763
subst 1759 1755 1646 1762 1764
+ 5 1698
= 1739 1766
spec 22 519 1749
spec 1767 17 1768
subst 1742 1756 1743 1765 1769
subst 1742 1743 1744 1754 1770
subst 1740 17 112 1673 1771
subst 1736 1639 5 1737 1772
subst 1734 42 364 1665 1773
subst 1732 929 127 1661 1774
intro 1775
mp 1649 1052 1052
mp 1650 1776 1777
intro 1778
= 690 512
imp 1780 89
= 1709 519
imp 1782 89
all 1783
imp 1784 89
+ 799 1
= 1786 5
imp 1787 89
all 1788
imp 1789 89
= 792 1
imp 1791 89
s 799
+ 1793 1
= 1794 5
imp 1795 89
all 1796
imp 1797 89
imp 1792 1798
imp 1790 1799
spec 210 690 1052
spec 1800 512 1801
= 1794 6
imp 1803 89
all 1804
imp 1805 89
imp 1806 1790
spec 252 690 1052
spec 1807 512 1808
mp 1622 1809 1052
mp 1785 1802 1810
= 1 792
refl 690
law 1813
subst 1812 690 512 1052 1814
mp 1645 1052 1815
intro 1816
mp 1781 1811 1817
mp 1638 1052 1818
mp 1640 1779 1819
mp 1624 1052 1820
intro 1821
= 8 1735
subst 1670 112 1646 1052 1672
subst 1823 1646 112 1824 1754
subst 1736 1 5 1668 1825
subst 1734 42 364 1665 1826
subst 1732 929 127 1661 1827
intro 1828
mp 1645 1052 1052
mp 1647 1829 1830
intro 1831
imp 1685 1706
spec 110 512 1052
spec 1833 690 1834
mp 1645 1835 1052
mp 1633 1052 1836
mp 104 1832 1837
mp 1624 1052 1838
intro 1839
mp 1649 1822 1840
intro 1841
dne 1842
intro 1843
mp 1625 1730 1844
intro 1845
intro 1846
s 1484
+ 1848 1
s 1545
* 1850 1288
s 1851
= 1849 1852
imp 1853 89
all 1854
imp 1855 89
* 1 1852
+ 1857 1484
= 1446 1858
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
imp 1856 1863
imp 1864 89
= 924 1852
imp 1866 89
all 1867
imp 1868 89
+ 1857 364
= 1446 1870
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
imp 1869 1875
imp 1876 89
s 1581
* 1878 1446
s 1879
= 1176 1880
imp 1881 89
all 1882
imp 1883 89
* 1 1880
+ 1885 512
= 1459 1886
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
imp 1884 1891
imp 1892 89
= 7 1880
imp 1894 89
all 1895
imp 1896 89
+ 1885 5
= 1459 1898
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
imp 1897 1903
imp 1904 89
= 364 1
imp 1905 1906
imp 1893 1907
s 1617
* 1909 1459
s 1910
= 169 1911
imp 1912 89
all 1913
imp 1914 89
v n18
* 1 1911
+ 1917 17
= 1916 1918
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
imp 1915 1923
imp 1924 89
= 7 1911
imp 1926 89
all 1927
imp 1928 89
+ 1917 5
= 1916 1930
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
imp 1929 1935
imp 1936 89
imp 1937 104
imp 1925 1938
all 1939
* 283 1916
s 1941
= 169 1942
imp 1943 89
all 1944
imp 1945 89
v n19
* 1 1942
+ 1948 17
= 1947 1949
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
imp 1946 1954
imp 1955 89
= 7 1942
imp 1957 89
all 1958
imp 1959 89
+ 1948 5
= 1947 1961
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
imp 1960 1966
imp 1967 89
imp 1968 104
imp 1956 1969
all 1970
all 1971
v n20
= 1973 462
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
imp 460 1978
imp 1979 89
= 1973 617
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
imp 616 1985
imp 1986 89
imp 1987 104
imp 1980 1988
all 1989
all 1990
all 1991
spec 630 1288 1052
spec 1992 740 1993
spec 1972 1175 1994
spec 1940 127 1995
spec 1908 929 1996
mp 1877 1997 1052
* 1545 1288
s 1999
= 169 2000
imp 2001 89
all 2002
imp 2003 89
* 1 2000
+ 2005 17
= 1446 2006
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 2004 2011
imp 2012 89
* 1545 1459
s 2014
= 562 2015
imp 2016 89
all 2017
imp 2018 89
* 1 2015
+ 2020 127
= 1916 2021
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
imp 2019 2026
imp 2027 89
= 1546 799
imp 2029 89
all 2030
imp 2031 89
= 1582 750
imp 2033 89
all 2034
imp 2035 89
* 1581 1916
s 2037
= 924 2038
imp 2039 89
all 2040
imp 2041 89
* 1 2038
+ 2043 364
= 1947 2044
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 2042 2049
imp 2050 89
* 1581 1446
s 2052
= 7 2053
imp 2054 89
all 2055
imp 2056 89
* 1 2053
+ 2058 5
= 1459 2059
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
imp 2057 2064
imp 2065 89
+ 5 364
s 2067
+ 2068 1
= 2069 1880
imp 2070 89
all 2071
imp 2072 89
+ 1885 2067
= 1459 2074
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 2073 2079
imp 2080 89
imp 2066 2081
imp 2051 2082
imp 2036 2083
= 1618 757
imp 2085 89
all 2086
imp 2087 89
* 1617 1947
s 2089
= 169 2090
imp 2091 89
all 2092
imp 2093 89
* 1 2090
+ 2095 17
= 1973 2096
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 2094 2101
imp 2102 89
* 1617 1459
s 2104
= 7 2105
imp 2106 89
all 2107
imp 2108 89
* 1 2105
+ 2110 5
= 1916 2111
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
imp 2109 2116
imp 2117 89
= 769 1911
imp 2119 89
all 2120
imp 2121 89
+ 1917 767
= 1916 2123
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
imp 2122 2128
imp 2129 89
imp 2118 2130
imp 2103 2131
imp 2088 2132
all 2133
= 665 733
imp 2135 89
all 2136
imp 2137 89
* 283 1973
s 2139
= 169 2140
imp 2141 89
all 2142
imp 2143 89
v n21
* 1 2140
+ 2146 17
= 2145 2147
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
imp 2144 2152
imp 2153 89
* 770 1916
s 2155
= 769 2156
imp 2157 89
all 2158
imp 2159 89
* 1 2156
+ 2161 767
= 1947 2162
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
imp 2160 2167
imp 2168 89
imp 1968 2169
imp 2154 2170
imp 2138 2171
all 2172
all 2173
spec 2174 512 1052
spec 2134 112 2175
spec 2084 5 2176
mp 2032 2177 1052
mp 2028 2178 1052
mp 2013 2179 1052
mp 1865 1998 2180
mp 1656 1847 2181
intro 2182
s 929
+ 2184 1
* 1850 750
s 2186
= 2185 2187
imp 2188 89
all 2189
imp 2190 89
* 1 2187
+ 2192 929
= 757 2193
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
imp 2191 2198
imp 2199 89
= 1176 2187
imp 2201 89
all 2202
imp 2203 89
+ 2192 512
= 757 2205
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 2204 2210
imp 2211 89
* 1878 757
s 2213
= 1546 2214
imp 2215 89
all 2216
imp 2217 89
* 1 2214
+ 2219 519
= 733 2220
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
imp 2218 2225
imp 2226 89
= 7 2214
imp 2228 89
all 2229
imp 2230 89
+ 2219 5
= 733 2232
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
imp 2231 2237
imp 2238 89
= 512 1
imp 2239 2240
imp 2227 2241
* 1909 733
s 2243
= 169 2244
imp 2245 89
all 2246
imp 2247 89
* 1 2244
+ 2249 17
= 740 2250
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
imp 2248 2255
imp 2256 89
= 7 2244
imp 2258 89
all 2259
imp 2260 89
+ 2249 5
= 740 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 2261 2267
imp 2268 89
imp 2269 104
imp 2257 2270
all 2271
* 283 740
s 2273
= 169 2274
imp 2275 89
all 2276
imp 2277 89
* 1 2274
+ 2279 17
= 1288 2280
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
imp 2278 2285
imp 2286 89
= 7 2274
imp 2288 89
all 2289
imp 2290 89
+ 2279 5
= 1288 2292
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
imp 2291 2297
imp 2298 89
imp 2299 104
imp 2287 2300
all 2301
all 2302
= 1446 462
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
imp 460 2308
imp 2309 89
= 1446 617
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
imp 616 2315
imp 2316 89
imp 2317 104
imp 2310 2318
all 2319
all 2320
all 2321
spec 630 750 1052
spec 2322 799 2323
spec 2303 1175 2324
spec 2272 364 2325
spec 2242 42 2326
mp 2212 2327 1052
* 1545 733
s 2329
= 665 2330
imp 2331 89
all 2332
imp 2333 89
* 1 2330
+ 2335 112
= 740 2336
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
imp 2334 2341
imp 2342 89
* 1581 740
s 2344
= 562 2345
imp 2346 89
all 2347
imp 2348 89
* 1 2345
+ 2350 127
= 1288 2351
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
imp 2349 2356
imp 2357 89
* 1581 757
s 2359
= 7 2360
imp 2361 89
all 2362
imp 2363 89
* 1 2360
+ 2365 5
= 733 2366
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
imp 2364 2371
imp 2372 89
+ 5 127
s 2374
+ 2375 1
= 2376 2214
imp 2377 89
all 2378
imp 2379 89
+ 2219 2374
= 733 2381
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
imp 2380 2386
imp 2387 89
imp 2373 2388
imp 2358 2389
imp 2036 2390
* 1617 1288
s 2392
= 169 2393
imp 2394 89
all 2395
imp 2396 89
* 1 2393
+ 2398 17
= 1446 2399
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
imp 2397 2404
imp 2405 89
* 1617 733
s 2407
= 7 2408
imp 2409 89
all 2410
imp 2411 89
* 1 2408
+ 2413 5
= 740 2414
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
imp 2412 2419
imp 2420 89
= 769 2244
imp 2422 89
all 2423
imp 2424 89
+ 2249 767
= 740 2426
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
imp 2425 2431
imp 2432 89
imp 2421 2433
imp 2406 2434
imp 2088 2435
all 2436
* 283 1446
s 2438
= 169 2439
imp 2440 89
all 2441
imp 2442 89
* 1 2439
+ 2444 17
= 1459 2445
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
imp 2443 2450
imp 2451 89
* 770 740
s 2453
= 769 2454
imp 2455 89
all 2456
imp 2457 89
* 1 2454
+ 2459 767
= 1288 2460
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
imp 2458 2465
imp 2466 89
imp 2299 2467
imp 2452 2468
imp 2138 2469
all 2470
all 2471
spec 2472 512 1052
spec 2437 17 2473
spec 2391 1 2474
mp 2032 2475 1052
mp 2343 2476 1052
mp 1607 2477 1052
mp 2200 2328 2478
mp 1655 2183 2479
intro 2480
mp 1651 1052 1052
intro 2482
intro 2483
mp 1653 1052 2484
intro 2485
dne 2486
mp 1651 2481 2487
intro 2488
mp 1648 1052 1052
intro 2490
intro 2491
mp 1653 1052 2492
intro 2493
dne 2494
mp 1648 2489 2495
intro 2496
= 7 2345
imp 2498 89
all 2499
imp 2500 89
+ 2350 5
= 1288 2502
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
imp 2501 2507
imp 2508 89
= 519 792
= 127 1733
imp 2510 2511
imp 2510 89
= 127 1
imp 2513 2514
imp 2515 89
imp 2512 2516
imp 2517 89
imp 2509 2518
imp 2051 2519
imp 2036 2520
= 7 2393
imp 2522 89
all 2523
imp 2524 89
+ 2398 5
= 1446 2526
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
imp 2525 2531
imp 2532 89
= 690 799
+ 1 792
= 5 2535
imp 2534 2536
imp 2534 89
imp 2538 104
imp 2539 89
imp 2537 2540
imp 2541 89
imp 2533 2542
imp 2103 2543
imp 2088 2544
all 2545
= 7 2439
imp 2547 89
all 2548
imp 2549 89
+ 2444 5
= 1459 2551
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 2550 2556
imp 2557 89
= 17 750
+ 1 799
= 5 2560
imp 2559 2561
imp 2559 89
imp 2563 104
imp 2564 89
imp 2562 2565
imp 2566 89
imp 2558 2567
imp 2154 2568
imp 2138 2569
all 2570
all 2571
spec 2572 512 1052
spec 2546 112 2573
spec 2521 17 2574
mp 2032 2575 1052
mp 2028 2576 1052
mp 2343 2577 1052
mp 1654 2497 2578
intro 2579
mp 1641 1052 1052
intro 2581
intro 2582
mp 1643 1052 2583
intro 2584
dne 2585
mp 1641 2580 2586
intro 2587
mp 1634 1052 1052
intro 2589
intro 2590
mp 1643 1052 2591
intro 2592
dne 2593
mp 1634 2588 2594
intro 2595
= 1629 799
imp 2597 89
all 2598
imp 2599 89
= 1698 750
imp 2601 89
all 2602
imp 2603 89
= 169 2360
imp 2605 89
all 2606
imp 2607 89
+ 2365 17
= 733 2609
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
imp 2608 2614
imp 2615 89
= 1698 799
imp 2617 89
all 2618
imp 2619 89
imp 2620 922
= 1794 690
imp 2622 89
all 2623
imp 2624 89
= 1 1738
imp 2625 2626
imp 2627 89
imp 2621 2628
imp 2629 89
imp 2066 2630
imp 2616 2631
imp 2604 2632
= 1709 757
imp 2634 89
all 2635
imp 2636 89
= 169 2408
imp 2638 89
all 2639
imp 2640 89
+ 2413 17
= 740 2642
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 2641 2647
imp 2648 89
= 1709 750
imp 2650 89
all 2651
imp 2652 89
imp 2653 922
s 750
+ 2655 1
= 2656 792
imp 2657 89
all 2658
imp 2659 89
+ 5 792
= 1 2661
imp 2660 2662
imp 2663 89
imp 2654 2664
imp 2665 89
imp 2118 2666
imp 2649 2667
imp 2637 2668
all 2669
spec 2670 1 1052
spec 2633 5 2671
spec 1708 792 1722
mp 1697 2673 1724
mp 2032 2674 1052
mp 2600 2672 2675
mp 1607 2676 1052
mp 2013 2677 1052
mp 1644 2596 2678
mp 1628 1052 2679
intro 2680
gen 2681
mp 1609 1610 2682
intro 2683
dne 2684
mp 1592 1052 2685
intro 2686
gen 2687
mp 1573 1574 2688
intro 2689
dne 2690
mp 1556 1052 2691
intro 2692
gen 2693
mp 1506 1538 2694
intro 2695
dne 2696
mp 1489 1052 2697
intro 2698
gen 2699
mp 1439 1473 2700
intro 2701
dne 2702
intro 2703
intro 2704
intro 2705
gen 2706
gen 2707
intro 2708
gen 2709
mp 1097 1422 2710
intro 2711
intro 2712
intro 2713
intro 2714
intro 2715
gen 2716
gen 2717
gen 2718
gen 2719
gen 2720
gen 2721
gen 2722
gen 2723
gen 2724
gen 2725
gen 2726
mp 956 1052 2727
= 169 112
imp 2729 89
all 2730
imp 2731 89
s 168
* 2733 127
s 2734
= 7 2735
imp 2736 89
all 2737
imp 2738 89
* 1 2735
+ 2740 5
= 364 2741
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
imp 2739 2746
imp 2747 89
imp 2748 191
imp 2732 2749
all 2750
imp 1036 2751
all 2752
= 2 17
imp 2754 89
all 2755
imp 2756 89
* 51 112
s 2758
= 7 2759
imp 2760 89
all 2761
imp 2762 89
* 1 2759
+ 2764 5
= 127 2765
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
imp 2763 2770
imp 2771 89
imp 2772 191
imp 2757 2773
all 2774
ind 1036
= 216 2759
imp 2777 89
all 2778
imp 2779 89
+ 2764 0
= 127 2781
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
imp 2780 2786
imp 2787 89
= 169 861
imp 2789 89
all 2790
imp 2791 89
+ 866 17
= 364 2793
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
imp 2792 2798
imp 2799 89
= 7 861
imp 2801 89
all 2802
imp 2803 89
+ 866 5
= 364 2805
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 2804 2810
imp 2811 89
imp 2812 104
imp 2800 2813
* 51 364
s 2815
= 169 2816
imp 2817 89
all 2818
imp 2819 89
* 1 2816
+ 2821 17
= 512 2822
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
imp 2820 2827
imp 2828 89
= 7 2816
imp 2830 89
all 2831
imp 2832 89
+ 2821 5
= 512 2834
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
imp 2833 2839
imp 2840 89
imp 2841 104
imp 2829 2842
all 2843
* 283 512
s 2845
= 169 2846
imp 2847 89
all 2848
imp 2849 89
* 1 2846
+ 2851 17
= 519 2852
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
imp 2850 2857
imp 2858 89
= 7 2846
imp 2860 89
all 2861
imp 2862 89
+ 2851 5
= 519 2864
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
imp 2863 2869
imp 2870 89
imp 2871 104
imp 2859 2872
all 2873
all 2874
= 690 462
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
imp 460 2880
imp 2881 89
= 690 617
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 616 2887
imp 2888 89
imp 2889 104
imp 2882 2890
all 2891
all 2892
all 2893
spec 630 112 1052
spec 2894 17 2895
spec 2875 0 2896
spec 2844 1 2897
spec 2814 0 2898
mp 2772 2899 1052
mp 2788 2900 1052
intro 2901
intro 2902
gen 2903
mp 2775 2776 2904
imp 973 89
all 2906
imp 528 89
all 2908
imp 2909 89
= 690 318
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
imp 307 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
all 2920
spec 335 127 1052
spec 2921 112 2922
spec 2910 5 2923
+ 1 0
= 5 2925
subst 1153 5 2925 1052 1155
= 2925 0
refl 1
law 2929
subst 922 1 0 1052 2930
add0 0
law 2932
subst 2928 0 1 2931 2933
subst 191 2925 5 2927 2934
intro 2935
+ 5 0
s 2937
+ 2938 1
= 2939 975
imp 2940 89
all 2941
imp 2942 89
+ 980 2937
= 512 2944
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
imp 2943 2949
imp 2950 89
= 169 975
imp 2952 89
all 2953
imp 2954 89
+ 980 17
= 512 2956
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
imp 2955 2961
imp 2962 89
s 561
* 2964 512
s 2965
= 665 2966
imp 2967 89
all 2968
imp 2969 89
* 1 2966
+ 2971 112
= 519 2972
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
imp 2970 2977
imp 2978 89
= 7 2966
imp 2980 89
all 2981
imp 2982 89
+ 2971 5
= 519 2984
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
imp 2983 2989
imp 2990 89
imp 2991 1356
imp 2979 2992
s 563
* 2994 519
s 2995
= 169 2996
imp 2997 89
all 2998
imp 2999 89
* 1 2996
+ 3001 17
= 690 3002
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
imp 3000 3007
imp 3008 89
= 7 2996
imp 3010 89
all 3011
imp 3012 89
+ 3001 5
= 690 3014
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
imp 3013 3019
imp 3020 89
imp 3021 104
imp 3009 3022
all 3023
* 283 690
s 3025
= 169 3026
imp 3027 89
all 3028
imp 3029 89
* 1 3026
+ 3031 17
= 792 3032
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
imp 3030 3037
imp 3038 89
= 7 3026
imp 3040 89
all 3041
imp 3042 89
+ 3031 5
= 792 3044
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
imp 3043 3049
imp 3050 89
imp 3051 104
imp 3039 3052
all 3053
all 3054
= 799 462
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 460 3060
imp 3061 89
= 799 617
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 616 3067
imp 3068 89
imp 3069 104
imp 3062 3070
all 3071
all 3072
all 3073
spec 630 364 1052
spec 3074 127 3075
spec 3055 168 3076
spec 3024 5 3077
spec 2993 2925 3078
mp 2963 3079 1052
= 216 810
imp 3081 89
all 3082
imp 3083 89
+ 815 0
= 690 3085
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
imp 3084 3090
imp 3091 89
= 562 364
imp 3093 89
all 3094
imp 3095 89
* 561 690
s 3097
= 216 3098
imp 3099 89
all 3100
imp 3101 89
* 1 3098
+ 3103 0
= 792 3104
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
imp 3102 3109
imp 3110 89
* 561 512
s 3112
= 7 3113
imp 3114 89
all 3115
imp 3116 89
* 1 3113
+ 3118 5
= 519 3119
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
imp 3117 3124
imp 3125 89
= 2939 2966
imp 3127 89
all 3128
imp 3129 89
+ 2971 2937
= 519 3131
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
imp 3130 3136
imp 3137 89
imp 3126 3138
imp 3111 3139
imp 3096 3140
= 924 512
imp 3142 89
all 3143
imp 3144 89
* 563 792
s 3146
= 169 3147
imp 3148 89
all 3149
imp 3150 89
* 1 3147
+ 3152 17
= 799 3153
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
imp 3151 3158
imp 3159 89
* 563 519
s 3161
= 7 3162
imp 3163 89
all 3164
imp 3165 89
* 1 3162
+ 3167 5
= 690 3168
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
imp 3166 3173
imp 3174 89
= 769 2996
imp 3176 89
all 3177
imp 3178 89
+ 3001 767
= 690 3180
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
imp 3179 3185
imp 3186 89
imp 3175 3187
imp 3160 3188
imp 3145 3189
all 3190
= 665 519
imp 3192 89
all 3193
imp 3194 89
* 283 799
s 3196
= 169 3197
imp 3198 89
all 3199
imp 3200 89
* 1 3197
+ 3202 17
= 750 3203
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
imp 3201 3208
imp 3209 89
* 770 690
s 3211
= 769 3212
imp 3213 89
all 3214
imp 3215 89
* 1 3212
+ 3217 767
= 792 3218
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
imp 3216 3223
imp 3224 89
imp 3051 3225
imp 3210 3226
imp 3195 3227
all 3228
all 3229
spec 3230 17 1052
spec 3191 0 3231
spec 3141 1 3232
mp 960 3233 1052
= 7 364
imp 3235 89
all 3236
imp 3237 89
* 6 690
s 3239
= 216 3240
imp 3241 89
all 3242
imp 3243 89
* 1 3240
+ 3245 0
= 792 3246
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
imp 3244 3251
imp 3252 89
imp 3238 3253
spec 3254 17 1052
mp 960 3255 1052
mp 3092 3234 3256
mp 973 3257 1052
mp 2951 3080 3258
mp 2926 2936 3259
intro 3260
= 113 127
imp 3262 89
all 3263
imp 3264 89
= 128 364
imp 3266 89
all 3267
imp 3268 89
imp 3126 191
imp 3269 3270
spec 3271 1 1052
= 113 283
imp 3273 89
all 3274
imp 3275 89
= 128 561
imp 3277 89
all 3278
imp 3279 89
= 562 5
imp 3281 89
all 3282
imp 3283 89
imp 3284 635
imp 3280 3285
+ 364 1
= 3287 17
imp 3288 89
all 3289
imp 3290 89
= 3287 5
imp 3292 89
all 3293
imp 3294 89
imp 108 3295
imp 3291 3296
all 3297
spec 125 17 1052
spec 3298 168 3299
spec 3286 112 3300
spec 102 17 1052
mp 3276 3301 3302
mp 960 3303 1052
mp 3265 3272 3304
mp 973 3305 1052
mp 191 3261 3306
mp 1152 1052 3307
intro 3308
gen 3309
mp 2907 2924 3310
intro 3311
dne 3312
intro 3313
intro 3314
gen 3315
intro 3316
gen 3317
mp 2753 2905 3318
intro 3319
intro 3320
intro 3321
gen 3322
gen 3323
gen 3324
gen 3325
gen 3326
mp 1045 2728 3327
intro 3328
mp 1048 1053 3329
intro 3330
mp 1051 1052 3331
mp 728 3332 1052
intro 3333
intro 3334
= 665 6
imp 3336 89
all 3337
imp 3338 89
imp 3339 121
spec 252 5 1052
spec 3340 1 3341
imp 1356 89
= 665 5
imp 3344 89
all 3345
imp 3346 89
imp 3343 3347
imp 121 3348
spec 210 5 1052
spec 3349 193 3350
mp 720 3351 1052
mp 195 3352 1052
mp 173 3342 3353
intro 3354
intro 3355
mp 722 1052 3356
= 128 17
imp 3358 89
all 3359
imp 3360 89
imp 108 635
imp 3361 3362
all 3363
spec 125 5 1052
spec 3364 1 3365
spec 123 193 3366
mp 195 1052 1052
mp 108 3367 3368
spec 102 1 1052
mp 102 3369 3370
mp 720 1052 3371
intro 3372
imp 1356 121
spec 110 5 1052
spec 3374 193 3375
mp 194 3376 1052
mp 720 1052 3377
intro 3378
mp 195 3373 3379
intro 3380
dne 3381
intro 3382
mp 723 3357 3383
intro 3384
gen 3385
gen 3386
mp 728 3335 3387
intro 3388
imp 363 268
imp 229 3390
all 3391
+ 364 17
+ 3393 1
= 3394 5
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
imp 3392 3399
imp 3400 89
imp 3401 89
imp 229 3402
imp 3403 89
imp 3404 89
all 3405
+ 512 112
+ 3407 1
= 3408 5
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 271 3413
imp 3414 89
imp 3415 89
imp 229 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
spec 281 113 1052
spec 3421 5 3422
* 563 5
s 3424
= 562 3425
imp 3426 89
all 3427
imp 3428 89
* 1 3425
+ 3430 127
= 17 3431
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
imp 3429 3436
imp 3437 89
= 169 519
imp 3439 89
all 3440
imp 3441 89
* 168 690
s 3443
= 7 3444
imp 3445 89
all 3446
imp 3447 89
* 1 3444
+ 3449 5
= 792 3450
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
imp 3448 3455
imp 3456 89
imp 3457 325
imp 3442 3458
all 3459
all 3460
imp 3461 89
imp 3438 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 699 650
imp 683 3471
all 3472
all 3473
imp 3474 89
all 3475
= 8 364
imp 3477 89
all 3478
imp 3479 89
imp 3480 268
imp 229 3481
all 3482
+ 512 1
= 3484 5
imp 3485 89
all 3486
imp 3487 89
imp 3457 650
imp 3442 3489
all 3490
all 3491
imp 3492 89
all 3493
imp 3494 89
imp 3488 3495
imp 3483 3496
imp 229 3497
= 1629 5
imp 3499 89
all 3500
imp 3501 89
* 168 792
s 3503
= 7 3504
imp 3505 89
all 3506
imp 3507 89
* 1 3504
+ 3509 5
= 799 3510
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
imp 3508 3515
imp 3516 89
imp 3517 650
imp 511 3518
all 3519
all 3520
imp 3521 89
all 3522
imp 3523 89
imp 3502 3524
imp 271 3525
imp 229 3526
all 3527
= 750 521
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
imp 518 3533
imp 3534 89
imp 3535 650
imp 511 3536
all 3537
all 3538
imp 3539 89
all 3540
imp 3541 89
imp 1706 3542
imp 271 3543
imp 229 3544
all 3545
all 3546
spec 663 127 1052
spec 3547 112 3548
spec 3528 17 3549
spec 3498 1 3550
mp 229 3551 1052
mp 3392 3552 1052
= 3287 3393
imp 3554 89
all 3555
imp 3556 89
= 3484 3407
imp 3558 89
all 3559
imp 3560 89
imp 3412 3488
imp 3561 3562
= 1629 17
imp 3564 89
all 3565
imp 3566 89
imp 108 3502
imp 3567 3568
all 3569
+ 127 5
spec 125 127 1052
spec 3570 3571 3572
spec 3563 1 3573
= 3571 3571
spec 3555 5 1052
refl 3571
law 3577
mp 3575 3576 3578
intro 3579
mp 3557 3574 3580
mp 3398 3581 1052
mp 3295 3553 3582
* 1175 5
s 3584
= 924 3585
imp 3586 89
all 3587
imp 3588 89
* 1 3585
+ 3590 364
= 17 3591
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
imp 3589 3596
imp 3597 89
= 169 690
imp 3599 89
all 3600
imp 3601 89
imp 3517 325
imp 3602 3603
all 3604
all 3605
imp 3606 89
imp 3598 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
* 563 112
s 3616
= 562 3617
imp 3618 89
all 3619
imp 3620 89
* 1 3617
+ 3622 127
= 5 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
imp 3621 3628
imp 3629 89
= 7 381
imp 3631 89
all 3632
imp 3633 89
* 1 381
+ 3635 5
= 127 3636
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 3634 3641
imp 3642 89
= 112 3636
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
imp 3634 3648
imp 3649 89
imp 3643 3650
imp 3442 3651
all 3652
all 3653
imp 3654 89
imp 3630 3655
imp 3656 89
imp 3657 89
all 3658
imp 3480 416
imp 229 3660
all 3661
= 8 512
imp 3663 89
all 3664
imp 3665 89
imp 3666 497
imp 229 3667
all 3668
* 1175 127
s 3670
= 169 3671
imp 3672 89
all 3673
imp 3674 89
* 1 3671
+ 3676 17
= 5 3677
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
imp 3675 3682
imp 3683 89
= 364 521
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
imp 518 3689
imp 3690 89
imp 3691 535
imp 3602 3692
all 3693
all 3694
imp 3695 89
imp 3684 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 264 3701
imp 3669 3702
imp 493 3703
imp 264 368
imp 229 3705
all 3706
= 169 384
imp 3708 89
all 3709
imp 3710 89
+ 965 17
= 5 3712
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
imp 3711 3717
imp 3718 89
= 512 692
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 689 3724
imp 3725 89
= 112 692
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
imp 689 3731
imp 3732 89
imp 3726 3733
imp 511 3734
all 3735
all 3736
imp 3737 89
imp 3719 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 363 3743
imp 3707 3744
imp 359 3745
all 3746
spec 551 1 1052
spec 550 5 3748
spec 3747 112 3749
spec 3704 17 3750
mp 225 3751 1052
mp 3662 3752 1052
= 3408 17
imp 3754 89
all 3755
imp 3756 89
= 113 3407
imp 3758 89
all 3759
imp 3760 89
+ 519 127
= 128 3762
imp 3763 89
all 3764
imp 3765 89
+ 3762 1
= 3767 5
imp 3768 89
all 3769
imp 3770 89
imp 3771 635
imp 3766 3772
spec 3298 3393 3299
spec 3773 5 3774
+ 17 364
= 3776 3393
spec 3759 364 1052
= 113 888
spec 15 17 1052
spec 3779 364 3780
mp 3777 3778 3781
intro 3782
mp 3761 3775 3783
mp 3757 3784 1052
mp 117 3753 3785
* 1545 5
s 3787
= 1176 3788
imp 3789 89
all 3790
imp 3791 89
* 1 3788
+ 3793 512
= 17 3794
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
imp 3792 3799
imp 3800 89
= 169 792
imp 3802 89
all 3803
imp 3804 89
* 168 799
s 3806
= 7 3807
imp 3808 89
all 3809
imp 3810 89
* 1 3807
+ 3812 5
= 750 3813
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
imp 3811 3818
imp 3819 89
imp 3820 325
imp 3805 3821
all 3822
all 3823
imp 3824 89
imp 3801 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
spec 3831 1 1052
imp 3457 3650
imp 3442 3835
all 3836
all 3837
imp 3838 89
imp 3630 3839
imp 3840 89
spec 3610 17 1052
mp 3630 1052 1052
= 665 690
imp 3844 89
all 3845
imp 3846 89
= 364 2864
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
imp 2863 3852
imp 3853 89
= 127 2864
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
imp 2863 3859
imp 3860 89
imp 3854 3861
imp 3847 3862
= 364 692
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
imp 689 3868
imp 3869 89
imp 3726 3870
imp 3805 3871
all 3872
spec 3873 5 1052
spec 3863 1 3874
mp 3442 3875 1052
imp 886 3854
imp 3847 3877
imp 3820 3726
imp 3805 3879
all 3880
spec 3881 5 1052
spec 3878 1 3882
mp 3442 3883 1052
mp 3457 3884 1052
mp 3643 3876 3885
intro 3886
intro 3887
gen 3888
gen 3889
mp 3838 3843 3890
intro 3891
mp 3841 3842 3892
intro 3893
mp 3612 3834 3894
intro 3895
intro 3896
mp 3654 1052 1052
intro 3898
intro 3899
mp 3656 1052 3900
intro 3901
dne 3902
mp 3654 3897 3903
intro 3904
intro 3843
intro 3906
mp 3656 1052 3907
intro 3908
dne 3909
mp 3630 3905 3910
intro 3911
mp 3657 3912 1052
mp 3833 1052 3913
intro 3914
gen 3915
mp 3659 3786 3916
intro 3917
dne 3918
mp 3615 1052 3919
intro 3920
gen 3921
mp 3476 3583 3922
intro 3923
dne 3924
intro 3925
mp 3398 1052 1052
intro 3927
intro 3928
mp 3400 1052 3929
intro 3930
dne 3931
mp 3398 3926 3932
intro 3933
mp 3392 1052 1052
intro 3935
intro 3936
mp 3400 1052 3937
intro 3938
dne 3939
mp 3392 3934 3940
intro 3941
mp 3401 1052 1052
intro 3943
intro 3944
mp 3403 1052 3945
intro 3946
dne 3947
mp 3401 3942 3948
intro 3949
mp 229 1052 1052
intro 3951
intro 3952
mp 3403 1052 3953
intro 3954
dne 3955
mp 229 3950 3956
intro 3957
mp 3404 3958 1052
mp 3470 1052 3959
intro 3960
gen 3961
mp 3406 3423 3962
intro 3963
dne 3964
gen 3965
gen 3966
gen 3967
gen 3968
mp 716 3389 3969
intro 3970
= 169 127
imp 3972 89
all 3973
imp 3974 89
imp 699 3650
imp 3975 3976
all 3977
all 3978
imp 3979 89
all 3980
imp 3981 89
imp 264 3982
all 3983
= 25 17
imp 3985 89
all 3986
imp 3987 89
spec 3983 5 1052
spec 92 5 1052
mp 3988 3989 3990
intro 3991
= 169 561
imp 3993 89
all 3994
imp 3995 89
imp 3996 3976
all 3997
all 3998
imp 3999 89
all 4000
imp 4001 89
imp 423 4002
imp 3983 4003
all 4004
= 169 0
imp 4006 89
all 4007
imp 4008 89
imp 4009 651
all 4010
all 4011
imp 4012 89
all 4013
imp 4014 89
imp 2757 4015
ind 3983
= 512 3636
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
imp 3634 4022
imp 4023 89
= 0 318
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
imp 307 4029
imp 4030 89
imp 4024 4031
imp 4009 4032
all 4033
all 4034
spec 4013 0 1052
= 169 17
imp 4037 89
all 4038
imp 4039 89
spec 181 5 1052
= 665 0
imp 4042 89
all 4043
imp 4044 89
imp 97 3347
imp 4045 4046
= 562 17
imp 4048 89
all 4049
imp 4050 89
imp 108 3284
imp 4051 4052
all 4053
spec 125 6 1052
spec 4054 0 4055
spec 4047 5 4056
mp 4009 4057 1052
spec 97 5 1052
mp 2757 4058 4059
mp 4040 4041 4060
intro 4061
dne 4062
intro 4063
intro 4064
gen 4065
gen 4066
mp 4035 4036 4067
intro 4068
intro 4069
mp 4016 4017 4070
mp 264 1052 1052
= 169 563
imp 4073 89
all 4074
imp 4075 89
imp 3457 535
imp 4076 4077
all 4078
all 4079
imp 4080 89
all 4081
imp 4082 89
imp 2871 89
all 4084
imp 699 89
all 4086
imp 4087 89
= 792 318
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
imp 307 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
all 4098
spec 335 364 1052
spec 4099 127 4100
spec 4088 5 4101
= 169 1175
imp 4103 89
all 4104
imp 4105 89
imp 3517 3733
imp 4106 4107
all 4108
all 4109
imp 4110 89
all 4111
imp 4112 89
* 561 364
s 4114
= 169 4115
imp 4116 89
all 4117
imp 4118 89
* 1 4115
+ 4120 17
= 5 4121
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
imp 4119 4126
imp 4127 89
imp 3870 3733
imp 683 4129
all 4130
all 4131
imp 4132 89
imp 4128 4133
imp 4134 89
imp 4135 89
all 4136
= 216 364
imp 4138 89
all 4139
imp 4140 89
= 59 512
imp 4142 89
all 4143
imp 4144 89
imp 3480 4145
imp 229 4146
all 4147
* 563 512
s 4149
= 169 4150
imp 4151 89
all 4152
imp 4153 89
* 1 4150
+ 4155 17
= 5 4156
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
imp 4154 4161
imp 4162 89
= 512 3450
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
imp 3448 4168
imp 4169 89
= 112 3450
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
imp 3448 4175
imp 4176 89
imp 4170 4177
imp 3442 4178
all 4179
all 4180
imp 4181 89
imp 4163 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 3480 4187
imp 4148 4188
imp 4141 4189
= 216 512
imp 4191 89
all 4192
imp 4193 89
= 59 519
imp 4195 89
all 4196
imp 4197 89
imp 264 4198
imp 229 4199
all 4200
= 5 910
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
imp 909 4206
imp 4207 89
= 519 3510
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
imp 3508 4213
imp 4214 89
= 112 3510
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
imp 3508 4220
imp 4221 89
imp 4215 4222
imp 511 4223
all 4224
all 4225
imp 4226 89
imp 4208 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 3666 4232
imp 4201 4233
imp 4194 4234
all 4235
= 690 521
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
imp 518 4241
imp 4242 89
imp 4243 535
imp 511 4244
all 4245
all 4246
imp 4247 89
imp 507 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 264 4253
imp 500 4254
imp 493 4255
all 4256
all 4257
spec 551 5 1052
spec 4258 112 4259
spec 4236 17 4260
spec 4190 1 4261
mp 359 4262 1052
= 8 519
imp 4264 89
all 4265
imp 4266 89
imp 4267 4145
imp 229 4268
spec 4269 1 1052
mp 229 4270 1052
= 128 512
imp 4272 89
all 4273
imp 4274 89
= 25 364
imp 4276 89
all 4277
imp 4278 89
imp 3295 108
imp 4279 4280
spec 125 1 1052
spec 124 112 4282
spec 4281 364 4283
mp 363 4284 1052
mp 4275 4285 1052
mp 3666 4271 4286
intro 4287
intro 4288
gen 4289
mp 371 4263 4290
= 1629 127
imp 4292 89
all 4293
imp 4294 89
= 25 690
imp 4296 89
all 4297
imp 4298 89
imp 1706 108
imp 4299 4300
spec 124 512 4282
spec 4301 112 4302
* 561 519
s 4304
= 7 4305
imp 4306 89
all 4307
imp 4308 89
* 1 4305
+ 4310 5
= 690 4311
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
imp 4309 4316
imp 4317 89
= 8 690
imp 4319 89
all 4320
imp 4321 89
imp 4318 4322
= 8 792
imp 4324 89
all 4325
imp 4326 89
imp 3457 4327
all 4328
= 799 318
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
imp 307 4334
imp 4335 89
= 8 799
imp 4337 89
all 4338
imp 4339 89
imp 4336 4340
all 4341
all 4342
spec 556 512 1052
spec 4343 364 4344
spec 4329 17 4345
spec 4323 1 4346
mp 2871 4347 1052
mp 4267 4303 4348
mp 4295 4349 1052
mp 363 4291 4350
= 169 1545
imp 4352 89
all 4353
imp 4354 89
imp 3820 4177
imp 4355 4356
all 4357
all 4358
imp 4359 89
all 4360
imp 4361 89
spec 4360 1 1052
= 5 364
imp 4364 89
= 512 3044
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
imp 3043 4370
imp 4371 89
= 127 3044
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
imp 3043 4377
imp 4378 89
imp 4372 4379
imp 3195 4380
= 364 3510
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
imp 3508 4386
imp 4387 89
imp 4215 4388
imp 3602 4389
all 4390
spec 4391 5 1052
spec 4381 1 4392
mp 683 4393 1052
= 7 3197
imp 4395 89
all 4396
imp 4397 89
+ 3202 5
= 750 4399
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
imp 4398 4404
imp 4405 89
imp 4406 4372
imp 3195 4407
* 168 750
s 4409
= 7 4410
imp 4411 89
all 4412
imp 4413 89
* 1 4410
+ 4415 5
= 757 4416
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
imp 4414 4421
imp 4422 89
imp 4423 4215
imp 3602 4424
all 4425
spec 4426 5 1052
spec 4408 1 4427
mp 683 4428 1052
mp 3517 4429 1052
mp 3870 4394 4430
intro 4431
= 25 512
imp 4433 89
all 4434
imp 4435 89
spec 3349 364 3350
spec 3340 364 3341
mp 4106 4438 1052
mp 4436 4437 4439
mp 4365 4440 1052
mp 683 4432 4441
mp 3733 1052 4442
intro 4443
= 169 3240
imp 4445 89
all 4446
imp 4447 89
+ 3245 17
= 127 4449
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
imp 4448 4454
imp 4455 89
subst 1153 5 364 1052 1155
* 1175 792
s 4458
= 7 4459
imp 4460 89
all 4461
imp 4462 89
* 1 4459
+ 4464 5
= 799 4465
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
imp 4463 4470
imp 4471 89
* 1545 690
s 4473
= 7 4474
imp 4475 89
all 4476
imp 4477 89
* 1 4474
+ 4479 5
= 127 4480
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
imp 4478 4485
imp 4486 89
= 562 4459
imp 4488 89
all 4489
imp 4490 89
+ 4464 127
= 799 4492
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
imp 4491 4497
imp 4498 89
* 1545 799
s 4500
= 924 4501
imp 4502 89
all 4503
imp 4504 89
* 1 4501
+ 4506 364
= 750 4507
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
imp 4505 4512
imp 4513 89
= 7 4501
imp 4515 89
all 4516
imp 4517 89
+ 4506 5
= 750 4519
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
imp 4518 4524
imp 4525 89
imp 4526 2514
imp 4514 4527
* 1581 750
s 4529
= 169 4530
imp 4531 89
all 4532
imp 4533 89
* 1 4530
+ 4535 17
= 757 4536
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
imp 4534 4541
imp 4542 89
= 7 4530
imp 4544 89
all 4545
imp 4546 89
+ 4535 5
= 757 4548
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
imp 4547 4553
imp 4554 89
imp 4555 104
imp 4543 4556
all 4557
* 283 757
s 4559
= 169 4560
imp 4561 89
all 4562
imp 4563 89
* 1 4560
+ 4565 17
= 733 4566
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
imp 4564 4571
imp 4572 89
= 7 4560
imp 4574 89
all 4575
imp 4576 89
+ 4565 5
= 733 4578
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
imp 4577 4583
imp 4584 89
imp 4585 104
imp 4573 4586
all 4587
all 4588
= 740 462
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
imp 460 4594
imp 4595 89
= 740 617
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
imp 616 4601
imp 4602 89
imp 4603 104
imp 4596 4604
all 4605
all 4606
all 4607
spec 630 792 1052
spec 4608 690 4609
spec 4589 364 4610
spec 4558 112 4611
spec 4528 1 4612
mp 4499 4613 1052
mp 4472 4614 1052
subst 4487 112 1 4615 1052
intro 4616
* 6 799
s 4618
= 169 4619
imp 4620 89
all 4621
imp 4622 89
* 1 4619
+ 4624 17
= 750 4625
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
imp 4623 4630
imp 4631 89
subst 1657 364 5 4457 1664
subst 4632 5 364 4633 1052
mp 4472 4617 4634
subst 4456 364 5 4457 4635
mp 3733 1052 4636
intro 4637
mp 4365 4444 4638
intro 4639
dne 4640
intro 4641
intro 4642
gen 4643
gen 4644
mp 4110 4363 4645
intro 4646
intro 4647
mp 4132 1052 1052
intro 4649
intro 4650
mp 4134 1052 4651
intro 4652
dne 4653
mp 4132 4648 4654
intro 4655
mp 4128 1052 1052
intro 4657
intro 4658
mp 4134 1052 4659
intro 4660
dne 4661
mp 4128 4656 4662
intro 4663
mp 4135 4664 1052
mp 4362 1052 4665
intro 4666
gen 4667
mp 4137 4351 4668
intro 4669
dne 4670
mp 4113 1052 4671
intro 4672
gen 4673
mp 4085 4102 4674
intro 4675
dne 4676
mp 4083 1052 4677
intro 4678
gen 4679
mp 3981 4072 4680
intro 4681
dne 4682
intro 4683
= 25 168
imp 4685 89
all 4686
imp 4687 89
imp 186 108
imp 4688 4689
spec 124 193 4282
spec 4690 17 4691
mp 102 4692 3370
mp 423 4693 1052
mp 264 4684 4694
intro 4695
intro 4696
gen 4697
mp 4005 4071 4698
mp 3984 3992 4699
intro 4700
intro 4701
intro 4702
gen 4703
gen 4704
gen 4705
gen 4706
mp 664 3971 4707
intro 4708
+ 470 5
= 4710 364
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
imp 616 4715
imp 4716 89
+ 470 17
= 4718 364
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
imp 460 4723
imp 4724 89
= 665 4115
imp 4726 89
all 4727
imp 4728 89
* 4115 1
+ 4730 112
= 4731 512
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
imp 4729 4736
imp 4737 89
= 7 4115
imp 4739 89
all 4740
imp 4741 89
+ 4730 5
= 4743 512
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
imp 4742 4748
imp 4749 89
imp 4750 1356
imp 4738 4751
* 4150 1
+ 4753 17
= 4754 519
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
imp 4154 4759
imp 4760 89
= 7 4150
imp 4762 89
all 4763
imp 4764 89
+ 4753 5
= 4766 519
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
imp 4765 4771
imp 4772 89
imp 4773 104
imp 4761 4774
all 4775
= 587 690
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
imp 586 4781
imp 4782 89
= 289 690
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
imp 287 4788
imp 4789 89
imp 4790 104
imp 4783 4791
all 4792
all 4793
spec 606 127 1052
spec 4794 302 4795
spec 4776 5 4796
spec 4752 1 4797
+ 4120 5
= 512 4799
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
imp 4742 4804
imp 4805 89
imp 4806 4750
* 514 1
+ 4808 5
= 4809 519
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
imp 518 4814
imp 4815 89
imp 528 4816
all 4817
= 309 690
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
imp 307 4823
imp 4824 89
imp 2917 4825
all 4826
all 4827
spec 611 127 1052
spec 4828 112 4829
spec 4818 17 4830
spec 4807 5 4831
mp 469 4832 1052
mp 4725 4798 4833
spec 4807 1 4831
mp 624 4835 1052
mp 4717 4834 4836
intro 4837
intro 4838
gen 4839
gen 4840
gen 4841
gen 4842
gen 4843
mp 631 4709 4844
intro 4845
mp 307 1052 1052
intro 4847
intro 4848
mp 324 1052 4849
intro 4850
dne 4851
mp 307 1052 4852
mp 322 1052 1052
intro 4854
intro 4855
mp 324 1052 4856
intro 4857
dne 4858
spec 4720 1 1052
* 428 5
+ 4861 17
= 4862 1
subst 1658 127 318 1052 1660
= 4862 42
= 470 461
spec 66 303 1052
spec 4866 1 4867
refl 309
law 4869
subst 4865 308 317 4868 4870
subst 4863 318 127 4864 4871
mp 310 4860 4872
intro 4873
mp 4722 1052 4874
intro 4875
gen 4876
mp 321 4859 4877
intro 4878
dne 4879
mp 313 4853 4880
intro 4881
intro 4882
gen 4883
gen 4884
gen 4885
gen 4886
mp 612 4846 4887
intro 4888
imp 573 89
all 4890
+ 568 17
= 569 4892
= 1666 888
= 127 112
imp 4894 4895
+ 1 364
= 4897 13
= 364 5
imp 4898 4899
all 4900
spec 46 112 1052
spec 4901 17 4902
spec 4896 568 4903
* 563 17
+ 4905 127
= 4906 1
* 563 1
+ 4908 112
+ 4905 112
= 4909 4910
imp 264 1356
imp 121 4912
spec 214 5 1052
spec 4913 1 4914
= 665 563
imp 4916 89
all 4917
imp 4918 89
= 562 1175
imp 4920 89
all 4921
imp 4922 89
+ 3424 112
= 4924 512
+ 4908 127
= 4926 512
imp 4927 204
imp 4925 4928
imp 4923 4929
= 924 1545
imp 4931 89
all 4932
imp 4933 89
+ 3584 127
= 4935 519
* 1175 1
+ 4937 364
= 4938 519
imp 4939 204
imp 4936 4940
imp 4934 4941
all 4942
= 1176 1581
imp 4944 89
all 4945
imp 4946 89
+ 3787 364
= 4948 690
* 1545 1
+ 4950 17
= 4951 690
imp 4952 204
imp 4949 4953
imp 4947 4954
all 4955
all 4956
= 562 1617
imp 4958 89
all 4959
imp 4960 89
* 1581 5
+ 4962 112
= 4963 792
* 1581 1
+ 4965 17
= 4966 792
imp 4967 204
imp 4964 4968
imp 4961 4969
all 4970
all 4971
all 4972
= 569 799
= 572 799
imp 4975 204
imp 4974 4976
imp 567 4977
all 4978
all 4979
all 4980
all 4981
spec 581 364 1052
spec 4982 127 4983
spec 4973 17 4984
spec 4957 112 4985
spec 4943 1 4986
spec 4930 5 4987
mp 4919 4988 1052
mp 573 4989 1052
mp 570 4990 1052
mp 108 4915 4991
= 924 1175
imp 4993 89
all 4994
imp 4995 89
= 4906 512
= 4909 512
imp 4998 264
imp 4997 4999
imp 4996 5000
= 1176 1545
imp 5002 89
all 5003
imp 5004 89
+ 3584 364
= 5006 519
+ 4937 127
= 5008 519
imp 5009 204
imp 5007 5010
imp 5005 5011
all 5012
= 1546 1581
imp 5014 89
all 5015
imp 5016 89
+ 3787 512
= 5018 690
imp 5019 4953
imp 5017 5020
all 5021
all 5022
spec 4973 112 4984
spec 5023 17 5024
spec 5013 5 5025
spec 5001 1 5026
mp 567 5027 1052
mp 570 5028 1052
mp 573 5029 1052
mp 204 4992 5030
subst 1153 5 1 5031 1155
subst 922 1 5 5032 2930
refl 4892
law 5034
subst 4911 5 1 5033 5035
= 1 4924
refl 572
law 5038
subst 5037 572 364 1052 5039
subst 2240 572 4892 5036 5040
subst 4907 364 4892 5041 1052
mp 4893 4904 5042
mp 1650 1052 5043
intro 5044
gen 5045
mp 4891 1052 5046
intro 5047
dne 5048
mp 37 1052 5049
intro 5050
gen 5051
mp 590 1052 5052
intro 5053
dne 5054
intro 5055
mp 598 1052 1052
intro 5057
intro 5058
mp 600 1052 5059
intro 5060
dne 5061
mp 598 5056 5062
intro 5063
mp 287 1052 1052
intro 5065
intro 5066
mp 600 1052 5067
intro 5068
dne 5069
mp 287 5064 5070
intro 5071
mp 601 5072 1052
intro 5073
mp 591 1052 1052
intro 5075
intro 5076
mp 593 1052 5077
intro 5078
dne 5079
mp 591 5074 5080
intro 5081
mp 586 1052 1052
intro 5083
intro 5084
mp 593 1052 5085
intro 5086
dne 5087
mp 586 5082 5088
intro 5089
mp 594 5090 1052
intro 5091
intro 5092
gen 5093
gen 5094
gen 5095
gen 5096
mp 607 4889 5097
intro 5098
s 4906
+ 5100 1
= 5101 4906
imp 5102 89
all 5103
imp 5104 89
spec 181 569 1052
+ 4924 1
= 5107 4906
imp 5108 89
all 5109
imp 5110 89
= 5101 4924
imp 5112 89
all 5113
imp 5114 89
* 1175 112
+ 5116 364
s 5117
+ 5118 1
* 1175 17
+ 5120 127
= 5119 5121
imp 5122 89
all 5123
imp 5124 89
+ 5121 1
= 5126 5
imp 5127 89
all 5128
imp 5129 89
= 5119 5
imp 5131 89
all 5132
imp 5133 89
imp 5130 5134
imp 5125 5135
* 1545 127
+ 5137 512
s 5138
+ 5139 1
= 5140 17
imp 5141 89
all 5142
imp 5143 89
= 5140 5
imp 5145 89
all 5146
imp 5147 89
imp 108 5148
imp 5144 5149
all 5150
s 569
spec 125 5152 1052
spec 5151 572 5153
spec 5136 569 5154
+ 4905 563
+ 5156 1
= 5157 4924
imp 5158 89
all 5159
imp 5160 89
= 5101 5156
imp 5162 89
all 5163
imp 5164 89
+ 5116 1175
= 5119 5166
imp 5167 89
all 5168
imp 5169 89
+ 5166 1
= 5171 5
imp 5172 89
all 5173
imp 5174 89
imp 5175 5134
imp 5170 5176
+ 568 561
spec 5151 5178 5153
spec 5177 572 5179
+ 4905 561
+ 5181 1
= 5182 5156
imp 5183 89
all 5184
imp 5185 89
= 5101 5181
imp 5187 89
all 5188
imp 5189 89
+ 5116 563
= 5119 5191
imp 5192 89
all 5193
imp 5194 89
+ 5191 1
= 5196 5
imp 5197 89
all 5198
imp 5199 89
imp 5200 5134
imp 5195 5201
+ 568 283
spec 5151 5203 5153
spec 5202 5178 5204
= 5152 5203
= 5100 1
imp 5207 5134
spec 110 5152 1052
spec 5208 5203 5209
= 1 5181
addS 568 112
law 5212
refl 5203
law 5214
subst 5211 5203 5152 5213 5215
mp 5206 5210 5216
mp 5190 5205 5217
+ 4905 1
= 5219 4905
imp 5220 89
all 5221
imp 5222 89
+ 5116 1
= 5224 5116
imp 5225 89
all 5226
imp 5227 89
+ 5116 5
= 5196 5229
imp 5230 89
all 5231
imp 5232 89
imp 1172 5233
imp 5228 5234
+ 5137 1
= 5236 5137
imp 5237 89
all 5238
imp 5239 89
+ 5137 17
+ 5241 1
+ 5137 5
= 5242 5243
imp 5244 89
all 5245
imp 5246 89
imp 108 5247
imp 5240 5248
all 5249
* 1581 364
+ 5251 1
= 5252 112
imp 5253 89
all 5254
imp 5255 89
+ 5251 17
+ 5257 1
= 5258 135
imp 5259 89
all 5260
imp 5261 89
imp 108 5262
imp 5256 5263
all 5264
all 5265
spec 144 568 1052
spec 5266 568 5267
spec 5250 283 5268
spec 5235 561 5269
spec 92 568 1052
mp 5223 5270 5271
mp 567 5272 1052
mp 5186 5218 5273
mp 5165 5180 5274
+ 3424 1
= 5276 4924
imp 5277 89
all 5278
imp 5279 89
= 5157 3424
imp 5281 89
all 5282
imp 5283 89
= 5171 5120
imp 5285 89
all 5286
imp 5287 89
+ 5120 1
= 5289 5
imp 5290 89
all 5291
imp 5292 89
imp 5293 5175
imp 5288 5294
+ 5137 1545
+ 5296 1
= 5297 17
imp 5298 89
all 5299
imp 5300 89
= 5297 5
imp 5302 89
all 5303
imp 5304 89
imp 108 5305
imp 5301 5306
all 5307
spec 125 5178 1052
spec 5308 571 5309
spec 5295 572 5310
* 563 168
+ 5312 1
= 5313 3424
imp 5314 89
all 5315
imp 5316 89
= 5157 5312
imp 5318 89
all 5319
imp 5320 89
* 1175 283
= 5171 5322
imp 5323 89
all 5324
imp 5325 89
+ 5322 1
= 5327 5
imp 5328 89
all 5329
imp 5330 89
imp 5331 5175
imp 5326 5332
* 561 6
spec 5308 5334 5309
spec 5333 571 5335
= 5178 5334
= 5156 1
imp 5338 5175
spec 110 5178 1052
spec 5339 5334 5340
= 1 5312
mulS 561 5
law 5343
refl 5334
law 5345
subst 5342 5334 5178 5344 5346
mp 5337 5341 5347
mp 5321 5336 5348
= 924 563
imp 5350 89
all 5351
imp 5352 89
= 1176 1175
imp 5354 89
all 5355
imp 5356 89
= 5327 3584
imp 5358 89
all 5359
imp 5360 89
imp 3347 5361
imp 5357 5362
= 1546 1545
imp 5364 89
all 5365
imp 5366 89
* 1545 17
+ 5368 1
= 5369 3787
imp 5370 89
all 5371
imp 5372 89
imp 108 5373
imp 5367 5374
all 5375
= 1582 112
imp 5377 89
all 5378
imp 5379 89
* 1581 17
+ 5381 1
= 5382 148
imp 5383 89
all 5384
imp 5385 89
imp 108 5386
imp 5380 5387
all 5388
all 5389
spec 157 561 1052
spec 5390 561 5391
spec 5376 6 5392
spec 5363 1 5393
spec 92 561 1052
mp 5353 5394 5395
mp 186 5396 1052
mp 5317 5349 5397
mp 5284 5311 5398
= 572 572
spec 5278 17 1052
mp 5400 5401 5039
intro 5402
mp 5280 5399 5403
mp 5161 5275 5404
mp 5115 5155 5405
= 572 569
= 4924 1
imp 5408 5130
spec 110 572 1052
spec 5409 569 5410
= 1 4906
refl 569
law 5413
subst 5412 569 364 1052 5414
subst 5408 364 569 5415 1052
mp 5407 5411 5416
mp 5111 5406 5417
mp 5105 5106 5418
intro 5419
imp 204 89
spec 559 1 1052
spec 558 5 5422
mp 5421 5423 1052
mp 186 5420 5424
intro 5425
dne 5426
intro 5427
intro 5428
intro 5429
gen 5430
gen 5431
gen 5432
gen 5433
gen 5434
gen 5435
mp 582 5099 5436
intro 5437
imp 922 89
spec 210 1 1052
spec 209 5 5440
imp 272 264
spec 206 5 1052
spec 5442 1 5443
mp 200 5444 1052
mp 204 5441 5445
spec 3374 1 3375
subst 922 1 5 1052 2930
mp 104 5447 5448
mp 108 1052 5449
intro 5450
mp 5439 5446 5451
intro 5452
gen 5453
gen 5454
mp 560 5438 5455
intro 5456
+ 5 317
= 5458 127
spec 4277 317 1052
* 5 428
+ 17 5461
= 5462 1
= 25 42
spec 15 5 1052
spec 5464 317 5465
subst 5463 318 127 4864 5466
mp 5459 5460 5467
intro 5468
mp 4279 1052 5469
intro 5470
gen 5471
mp 321 4859 5472
intro 5473
dne 5474
intro 5475
gen 5476
gen 5477
gen 5478
gen 5479
mp 557 5457 5480
intro 5481
= 7 127
imp 5483 89
all 5484
imp 5485 89
* 1011 1
* 4115 17
s 5488
= 5487 5489
imp 5490 89
all 5491
imp 5492 89
imp 5486 5493
all 5494
imp 5495 89
all 5496
imp 204 368
imp 229 5498
all 5499
* 6 512
s 5501
* 5502 1
* 2846 17
s 5504
= 5503 5505
imp 5506 89
all 5507
imp 5508 89
imp 423 5509
all 5510
imp 5511 89
all 5512
imp 5513 89
imp 5500 5514
imp 359 5515
spec 442 17 1052
spec 5516 5 5517
mp 493 5518 1052
mp 500 5519 1052
+ 4120 112
= 5 5521
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
imp 4729 5526
imp 5527 89
imp 699 3733
imp 683 5529
all 5530
all 5531
imp 5532 89
imp 5528 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
s 4861
* 427 364
+ 5540 17
* 5539 5541
+ 364 5542
= 5543 462
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
imp 460 5548
imp 5549 89
* 4150 112
s 5551
* 4149 519
+ 5553 127
* 5552 5554
+ 519 5555
= 5556 521
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
imp 518 5561
imp 5562 89
imp 528 5563
imp 511 5564
all 5565
all 5566
imp 5567 89
imp 5550 5568
imp 5569 89
s 308
* 302 127
+ 5572 5
* 5571 5573
+ 127 5574
spec 5536 5575 1052
= 25 427
imp 5577 89
all 5578
imp 5579 89
imp 121 3339
spec 175 5 1052
spec 5581 302 5582
= 128 427
imp 5584 89
all 5585
imp 5586 89
= 25 127
imp 5588 89
all 5589
imp 5590 89
imp 3295 121
imp 921 5592
spec 3364 112 3365
spec 5593 302 5594
mp 5591 5595 1052
+ 860 1
= 5597 427
imp 5598 89
all 5599
imp 5600 89
= 128 860
imp 5602 89
all 5603
imp 5604 89
= 3287 2815
imp 5606 89
all 5607
imp 5608 89
+ 2815 1
= 5610 5
imp 5611 89
all 5612
imp 5613 89
imp 5614 3295
imp 5609 5615
= 3484 17
imp 5617 89
all 5618
imp 5619 89
imp 108 3488
imp 5620 5621
all 5622
spec 125 112 1052
spec 5623 2758 5624
spec 5616 302 5625
= 112 2758
imp 2514 3295
spec 110 112 1052
spec 5628 2758 5629
= 1 860
spec 56 112 1052
refl 2758
law 5633
subst 5631 2758 112 5632 5634
mp 5627 5630 5635
mp 5605 5626 5636
= 128 127
imp 5638 89
all 5639
imp 5640 89
= 216 283
imp 5642 89
all 5643
imp 5644 89
= 216 561
imp 5646 89
all 5647
imp 5648 89
= 5610 568
imp 5650 89
all 5651
imp 5652 89
imp 3295 5653
imp 5649 5654
= 216 563
imp 5656 89
all 5657
imp 5658 89
+ 995 1
= 5660 3424
imp 5661 89
all 5662
imp 5663 89
imp 108 5664
imp 5659 5665
all 5666
= 5660 148
imp 5668 89
all 5669
imp 5670 89
imp 108 5671
imp 493 5672
all 5673
all 5674
spec 157 51 1052
spec 5675 168 5676
spec 5667 112 5677
spec 5655 112 5678
spec 220 17 1052
mp 5645 5679 5680
spec 92 112 1052
mp 5641 5681 5682
mp 5601 5637 5683
mp 5587 5596 5684
mp 5580 5583 5685
mp 460 1052 5686
* 1 5573
+ 5688 127
* 5689 303
+ 5690 5
= 5575 5691
spec 5545 5689 1052
s 470
* 5694 5541
+ 364 5695
* 1 5541
+ 5697 364
* 5698 428
+ 5699 17
= 5696 5700
s 4730
* 4114 512
+ 5703 5
* 5702 5704
+ 512 5705
* 1 5704
+ 5707 512
* 5708 4115
+ 5709 5
= 5706 5710
all 5711
s 4753
* 4149 17
+ 5714 5
* 5713 5715
+ 17 5716
* 1 5715
+ 5718 17
* 5719 4150
+ 5720 5
= 5717 5721
all 5722
all 5723
spec 455 302 1052
spec 5724 127 5725
spec 5712 5 5726
spec 5701 1 5727
mp 5692 5693 5728
intro 5729
mp 5547 5687 5730
intro 5731
mp 5550 1052 5732
= 4808 5555
imp 5734 89
all 5735
imp 5736 89
* 810 1
= 5738 5
imp 5739 89
all 5740
imp 5741 89
+ 690 5
= 5743 910
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
imp 909 5748
imp 5749 89
imp 5742 5750
imp 917 5751
+ 5703 112
* 5489 5753
= 169 3098
imp 5755 89
all 5756
imp 5757 89
+ 3103 17
= 792 5759
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
imp 5758 5764
imp 5765 89
* 3098 1
= 5767 5
imp 5768 89
all 5769
imp 5770 89
+ 792 5
= 5772 5759
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
imp 5758 5777
imp 5778 89
imp 5771 5779
imp 5766 5780
all 5781
* 794 1
= 5783 5
imp 5784 89
all 5785
imp 5786 89
+ 799 5
= 5788 801
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
imp 798 5793
imp 5794 89
imp 5787 5795
imp 808 5796
all 5797
all 5798
+ 750 5
= 5800 462
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
imp 460 5805
imp 5806 89
imp 474 5807
imp 1396 5808
all 5809
all 5810
all 5811
spec 488 512 1052
spec 5812 364 5813
spec 5799 5 5814
spec 5782 1 5815
spec 5752 5754 5816
mp 528 5817 1052
= 4808 5552
imp 5819 89
all 5820
imp 5821 89
* 1175 519
s 5823
* 5824 127
s 5825
= 5738 5826
imp 5827 89
all 5828
imp 5829 89
* 5826 5
= 5738 5831
imp 5832 89
all 5833
imp 5834 89
imp 5830 5835
= 5767 17
imp 5837 89
all 5838
imp 5839 89
= 5767 69
imp 5841 89
all 5842
imp 5843 89
imp 5840 5844
all 5845
spec 249 1011 1052
spec 5846 5489 5847
spec 5836 5753 5848
= 7 512
imp 5850 89
all 5851
imp 5852 89
* 6 519
s 5854
* 5855 1
= 5856 5826
imp 5857 89
all 5858
imp 5859 89
imp 5853 5860
spec 5861 5 1052
mp 511 5862 1052
mp 5822 5849 5863
mp 5737 5818 5864
intro 5865
intro 5866
gen 5867
gen 5868
mp 5567 5733 5869
intro 5870
mp 5570 5576 5871
intro 5872
mp 5538 1052 5873
intro 5874
gen 5875
mp 5497 5520 5876
intro 5877
dne 5878
intro 5879
intro 5880
intro 5881
gen 5882
gen 5883
gen 5884
gen 5885
mp 552 5482 5886
intro 5887
mp 460 1052 1052
intro 5889
intro 5890
mp 468 1052 5891
intro 5892
dne 5893
mp 460 1052 5894
mp 466 1052 1052
intro 5896
intro 5897
mp 468 1052 5898
intro 5899
dne 5900
+ 512 17
= 5902 5521
imp 5903 89
all 5904
imp 5905 89
= 4730 17
imp 5907 89
all 5908
+ 519 112
+ 4155 127
= 5910 5911
imp 5912 89
all 5913
imp 5914 89
* 8 4115
+ 5916 112
= 5902 5917
spec 5913 8 1052
* 18 4150
+ 5920 127
= 888 5921
* 5 4115
+ 5923 112
= 1 519
refl 512
law 5926
subst 5925 512 5924 1052 5927
* 17 4150
+ 5929 127
+ 5930 1
= 5931 5921
= 1 112
* 4150 5
= 1 5934
refl 4730
law 5936
subst 5935 4730 17 1052 5937
refl 17
law 5939
subst 5933 17 4730 5938 5940
+ 5930 5934
= 5942 1
* 127 364
* 1 5944
* 1 364
* 5 5944
* 5 364
+ 5948 112
+ 5947 5949
+ 5 5950
+ 5946 5951
+ 5945 5952
+ 1 5953
= 1 5921
= 5921 1
+ 5947 5948
+ 5 5957
+ 5946 5958
+ 5945 5959
+ 1 5960
+ 5961 112
* 364 512
* 5 5963
* 5 512
* 17 5963
* 17 512
+ 5966 5967
+ 17 5968
+ 5965 5969
+ 5964 5970
+ 5 5971
+ 5972 127
= 5973 1
+ 5960 112
+ 1 5975
+ 5971 127
+ 5 5977
= 5978 8
= 5977 1
+ 5959 112
+ 5945 5981
+ 5970 127
+ 5964 5983
+ 5964 1
= 5984 5985
= 5983 1
+ 5958 112
+ 5946 5988
+ 5969 127
+ 5965 5990
+ 5965 1
= 5991 5992
= 5990 1
+ 5957 112
+ 5 5995
+ 5968 127
+ 17 5997
= 5998 25
+ 5968 1
+ 5967 1
+ 5966 6001
= 6000 6002
* 512 519
* 112 6004
+ 6005 5
+ 6006 1
+ 6005 8
= 6007 6008
all 6009
spec 23 5947 1052
spec 6010 5948 6011
spec 6003 112 6012
refl 5996
law 6014
subst 5999 5995 5950 6013 6015
+ 5969 1
+ 17 6000
= 6017 6018
+ 112 8
= 159 6020
all 6021
spec 23 5 1052
spec 6022 5957 6023
spec 6019 112 6024
subst 5994 5996 5951 6016 6025
refl 5989
law 6027
subst 5993 5988 5951 6026 6028
+ 5970 1
+ 5965 6017
= 6030 6031
* 17 519
+ 6033 5
+ 6034 1
+ 6033 8
= 6035 6036
all 6037
spec 23 5946 1052
spec 6038 5958 6039
spec 6032 112 6040
subst 5987 5989 5952 6029 6041
refl 5982
law 6043
subst 5986 5981 5952 6042 6044
+ 5971 1
+ 5964 6030
= 6046 6047
* 17 6004
+ 6049 5
+ 6050 1
+ 6049 8
= 6051 6052
all 6053
spec 23 5945 1052
spec 6054 5959 6055
spec 6048 112 6056
subst 5980 5982 5953 6045 6057
refl 5976
law 6059
subst 5979 5975 5953 6058 6060
+ 5972 1
+ 5 6046
= 6062 6063
spec 22 5960 1749
spec 6064 112 6065
subst 5974 5976 5954 6061 6066
= 5921 1666
= 5920 1
+ 5944 364
+ 51 6070
* 13 6071
+ 5963 512
+ 51 6073
* 767 6074
= 6075 1
+ 5945 5946
+ 1 6077
+ 6078 5958
+ 5964 5965
+ 5 6080
+ 6081 5969
= 6082 1
+ 6077 5958
+ 1 6084
+ 6080 5969
+ 5 6086
= 6087 8
+ 6080 1
+ 5964 5992
= 6089 6090
spec 6054 5946 6055
spec 6091 5958 6092
refl 6085
law 6094
subst 6088 6084 5960 6093 6095
+ 6081 1
+ 5 6089
= 6097 6098
spec 22 6077 1749
spec 6099 5958 6100
subst 6083 6085 5961 6096 6101
* 1 6071
* 5 6071
+ 6103 6104
* 5 6074
* 17 6074
+ 6106 6107
= 6108 1
+ 6078 6104
+ 6081 6107
= 6111 6097
= 6107 1
* 5 51
* 5 6070
+ 6114 6115
* 17 51
* 17 6073
+ 6117 6118
= 6119 1
+ 5 6115
+ 17 6118
= 6122 25
+ 5963 1
* 17 6124
+ 5966 70
= 6125 6126
* 112 8
+ 148 238
= 6128 6129
all 6130
spec 74 5 1052
spec 6131 5944 6132
spec 6127 364 6133
refl 6121
law 6135
subst 6123 6115 5957 6134 6136
+ 1 6118
= 6119 6138
spec 53 5 1052
refl 6116
law 6141
subst 6139 6114 5 6140 6142
subst 6120 6121 5958 6137 6143
* 17 216
+ 6117 70
= 6145 6146
spec 6131 51 6132
spec 6147 6070 6148
subst 6113 6116 5958 6144 6149
refl 6110
law 6151
subst 6112 6104 5958 6150 6152
+ 1 6107
= 6108 6154
= 6106 1
* 1 6070
+ 52 6157
* 5 6073
+ 6114 6159
= 6160 1
+ 1 6157
+ 5 6159
= 6163 8
* 5 6124
+ 5964 59
= 6165 6166
spec 74 1 1052
spec 73 5944 6168
spec 6167 364 6169
refl 6162
law 6171
subst 6164 6157 6077 6170 6172
+ 1 6159
= 6160 6174
spec 53 1 1052
refl 6158
law 6177
subst 6175 52 1 6176 6178
subst 6161 6162 6078 6173 6179
* 5 216
+ 6114 59
= 6181 6182
spec 73 51 6168
spec 6183 6070 6184
subst 6156 6158 6078 6180 6185
refl 6105
law 6187
subst 6155 6103 6078 6186 6188
subst 6109 6110 6079 6153 6189
* 767 1
+ 59 70
= 6191 6192
spec 80 1 1052
spec 79 5 6194
spec 6193 6071 6195
subst 6076 6105 6079 6190 6196
subst 6076 6079 5961 6102 6197
* 13 4115
* 767 4150
= 6200 6191
= 4150 1
+ 6070 51
+ 6073 51
= 6204 1
+ 51 364
+ 5944 6206
+ 5963 216
+ 51 6124
= 6208 6209
+ 6004 8
+ 6004 1
+ 5 6212
= 6211 6213
all 6214
spec 34 5944 1052
spec 6215 51 6216
spec 6210 364 6217
+ 364 51
+ 5944 6219
+ 512 51
+ 5963 6221
= 6222 6124
+ 1 512
= 3484 6224
spec 15 364 1052
spec 6225 51 6226
refl 6220
law 6228
subst 6223 6219 6206 6227 6229
+ 6073 1
+ 5963 3484
= 6231 6232
+ 6004 5
+ 6234 1
= 6235 6211
all 6236
spec 23 5944 1052
spec 6237 364 6238
spec 6233 51 6239
subst 6205 6220 6207 6230 6240
subst 6205 6207 6071 6218 6241
s 6070
= 1 6204
+ 6070 0
s 6245
+ 6073 0
s 6247
= 6248 193
add0 6070
law 6250
refl 6246
law 6252
subst 6249 6245 6070 6251 6253
addS 6070 0
law 6255
subst 6205 6246 6243 6254 6256
refl 6203
law 6258
subst 6244 6203 6243 6257 6259
= 4150 193
= 4149 1
+ 51 127
* 6263 364
* 6206 512
= 6265 1
+ 364 5944
spec 6225 5944 6226
+ 2815 5944
+ 1102 5963
+ 1 5963
= 6270 6271
spec 56 364 1052
refl 6269
law 6274
subst 6272 2815 364 6273 6275
* 6206 1
* 364 1
+ 55 6278
= 6277 6279
+ 51 5
* 6281 1
+ 55 59
= 6282 6283
all 6284
spec 80 51 1052
spec 6285 127 6286
spec 6280 364 6287
subst 6266 6269 6267 6276 6288
subst 6266 6267 6070 6268 6289
* 1 512
= 4149 6291
= 563 1
+ 127 51
= 3287 4897
spec 15 127 1052
spec 6295 51 6296
= 1 6219
= 6219 1
+ 127 0
s 6300
+ 364 0
s 6302
= 6303 193
add0 127
law 6305
refl 6301
law 6307
subst 6304 6300 127 6306 6308
addS 127 0
law 6310
subst 6299 6301 561 6309 6311
refl 6294
law 6313
subst 6298 6294 561 6312 6314
subst 6293 6294 6263 6297 6315
refl 4114
law 6317
subst 6292 561 6263 6316 6318
subst 6262 6264 6070 6290 6319
refl 4115
law 6321
subst 6261 4114 6070 6320 6322
subst 6202 6243 6203 6260 6323
subst 6202 6203 6071 6242 6324
refl 6199
law 6326
subst 6201 4115 6071 6325 6327
= 5920 4155
spec 5464 1 5465
refl 5916
law 6331
subst 6329 8 13 6330 6332
subst 6069 6199 6072 6328 6333
subst 6069 6072 5961 6198 6334
refl 5917
law 6336
subst 6068 5916 5961 6335 6337
subst 5956 5962 5954 6067 6338
subst 5955 5917 5954 6339 6337
+ 5951 6078
+ 5967 127
+ 5966 6342
+ 17 6343
+ 6344 6081
= 6345 1
+ 5946 5950
+ 5945 6347
+ 1 6348
+ 5 6349
+ 5965 6343
+ 5964 6351
+ 5 6352
+ 17 6353
= 6354 1
+ 5 6348
+ 1 6356
+ 17 6352
+ 5 6358
= 6359 8
= 6358 1
+ 5 6347
+ 5945 6362
+ 17 6351
+ 5964 6364
= 6365 5985
+ 17 5992
+ 5965 25
= 6367 6368
= 6020 1747
all 6370
spec 34 5 1052
spec 6371 5946 6372
spec 6369 5950 6373
refl 6363
law 6375
subst 6366 6362 5952 6374 6376
+ 17 5985
+ 5964 25
= 6378 6379
spec 6371 5945 6372
spec 6380 6347 6381
subst 6361 6363 5953 6377 6382
refl 6357
law 6384
subst 6360 6356 5953 6383 6385
spec 6371 1 6372
spec 32 6348 6387
subst 6355 6357 5954 6386 6388
+ 5950 6078
+ 5 6390
+ 6343 6081
+ 17 6392
= 6393 25
= 6392 1
+ 5946 5949
+ 5945 6396
+ 1 6397
+ 5947 6398
+ 5965 6342
+ 5964 6400
+ 5 6401
+ 5966 6402
= 6403 1
+ 5947 6397
+ 1 6405
+ 5966 6401
+ 5 6407
= 6408 8
= 6407 1
+ 5947 6396
+ 5945 6411
+ 5966 6400
+ 5964 6413
= 6414 5985
+ 5966 5992
+ 5966 1
+ 5965 6417
= 6416 6418
+ 6005 1
+ 5 6420
= 6008 6421
all 6422
spec 34 5947 1052
spec 6423 5946 6424
spec 6419 5949 6425
refl 6412
law 6427
subst 6415 6411 6347 6426 6428
+ 5966 5985
+ 5964 6417
= 6430 6431
spec 6423 5945 6424
spec 6432 6396 6433
subst 6410 6412 6348 6429 6434
refl 6406
law 6436
subst 6409 6405 6348 6435 6437
+ 5966 8
+ 5 6417
= 6439 6440
spec 6423 1 6424
spec 6441 6397 6442
subst 6404 6406 6349 6438 6443
+ 5949 6078
+ 5947 6445
+ 6342 6081
+ 5966 6447
= 6448 6417
= 6447 1
+ 5946 112
+ 5945 6451
+ 1 6452
+ 5948 6453
+ 5965 127
+ 5964 6455
+ 5 6456
+ 5967 6457
= 6458 1
+ 5948 6452
+ 1 6460
+ 5967 6456
+ 5 6462
= 6463 8
= 6462 1
+ 5948 6451
+ 5945 6466
+ 5967 6455
+ 5964 6468
= 6469 5985
+ 5967 5992
+ 5965 6001
= 6471 6472
* 112 519
+ 6474 8
+ 6474 1
+ 5 6476
= 6475 6477
all 6478
spec 34 5948 1052
spec 6479 5946 6480
spec 6473 112 6481
refl 6467
law 6483
subst 6470 6466 6396 6482 6484
+ 5967 5985
+ 5964 6001
= 6486 6487
spec 6479 5945 6480
spec 6488 6451 6489
subst 6465 6467 6397 6485 6490
refl 6461
law 6492
subst 6464 6460 6397 6491 6493
+ 5967 8
+ 5 6001
= 6495 6496
spec 6479 1 6480
spec 6497 6452 6498
subst 6459 6461 6398 6494 6499
+ 112 6078
+ 5948 6501
+ 127 6081
+ 5967 6503
= 6504 6001
= 6503 1
+ 112 6077
+ 1 6507
+ 127 6080
+ 5 6509
= 6510 8
= 6509 1
+ 112 5946
+ 5945 6513
+ 127 5965
+ 5964 6515
= 6516 5985
= 128 1666
spec 15 112 1052
spec 6518 5946 6519
refl 6514
law 6521
subst 6517 6513 6451 6520 6522
+ 127 5985
+ 5964 128
= 6524 6525
+ 364 8
+ 5 3287
= 6527 6528
all 6529
spec 34 112 1052
spec 6530 5945 6531
spec 6526 5946 6532
subst 6512 6514 6452 6523 6533
refl 6508
law 6535
subst 6511 6507 6452 6534 6536
+ 127 8
+ 5 128
= 6538 6539
spec 6530 1 6531
spec 6540 6077 6541
subst 6506 6508 6453 6537 6542
refl 6502
law 6544
subst 6505 6501 6453 6543 6545
+ 6342 1
+ 5967 128
= 6547 6548
+ 6474 5
+ 6550 1
= 6551 6475
all 6552
spec 23 5948 1052
spec 6553 112 6554
spec 6549 6078 6555
subst 6450 6502 6454 6546 6556
subst 6450 6454 6398 6500 6557
refl 6446
law 6559
subst 6449 6445 6398 6558 6560
+ 6343 1
+ 5966 6547
= 6562 6563
spec 6010 5949 6011
spec 6564 6078 6565
subst 6395 6446 6399 6561 6566
subst 6395 6399 6349 6444 6567
refl 6391
law 6569
subst 6394 6390 6349 6568 6570
+ 6344 1
+ 17 6562
= 6572 6573
spec 6022 5950 6023
spec 6574 6078 6575
subst 6346 6391 6350 6571 6576
subst 6346 6350 5954 6389 6577
+ 5951 4730
+ 6344 5934
= 6580 6572
= 5934 1
* 6071 1
* 6074 5
= 6584 1
* 6070 1
+ 55 6586
* 51 5
* 6073 5
+ 6588 6589
= 6590 1
+ 1 6586
+ 5 6589
= 6593 8
= 6589 1
* 5944 1
+ 6596 6278
* 5963 5
* 512 5
+ 6598 6599
= 6600 1
+ 5945 6278
+ 5964 6599
= 6603 5985
* 512 1
= 6605 6291
spec 66 364 1052
spec 6606 1 6607
refl 6602
law 6609
subst 6604 6278 5946 6608 6610
+ 1 6599
= 6600 6612
= 6598 1
* 127 5946
* 364 5965
= 6616 1
* 1 127
* 6618 364
* 5948 1
* 5 6278
= 6620 6621
spec 86 1 1052
spec 85 127 6623
spec 6622 364 6624
* 127 1
* 6626 364
* 364 5
* 6628 512
= 6629 6291
= 6278 5946
spec 66 127 1052
spec 6631 1 6632
refl 6627
law 6634
subst 6630 6626 6618 6633 6635
= 1 6629
* 6628 1
* 364 59
= 6638 6639
* 6599 1
* 512 59
= 6641 6642
all 6643
spec 86 127 1052
spec 6644 1 6645
spec 6640 364 6646
subst 6637 6627 6615 6647 6635
subst 6617 6627 6619 6636 6648
subst 6617 6619 5945 6625 6649
* 127 6278
* 364 6599
= 6652 6278
refl 6651
law 6654
subst 6653 6278 5946 6608 6655
* 5963 1
* 364 6605
= 6657 6658
spec 6644 364 6645
spec 6659 1 6660
subst 6614 6651 6615 6656 6661
subst 6614 6615 5945 6650 6662
refl 6597
law 6664
subst 6613 6596 5945 6663 6665
subst 6601 6602 6077 6611 6666
* 6073 1
+ 6657 6605
= 6668 6669
* 6234 1
* 6004 1
+ 6672 59
= 6671 6673
all 6674
spec 80 5944 1052
spec 6675 364 6676
spec 6670 1 6677
subst 6595 6597 6077 6667 6678
refl 6592
law 6680
subst 6594 6586 6077 6679 6681
+ 1 6589
= 6590 6683
spec 56 1 1052
refl 6587
law 6686
subst 6684 55 1 6685 6687
subst 6591 6592 6078 6682 6688
* 6074 1
+ 55 6668
= 6690 6691
spec 6285 6070 6286
spec 6692 1 6693
subst 6585 6587 6078 6689 6694
= 5934 64
subst 6696 4115 6071 6325 5937
subst 6582 6583 6078 6695 6697
refl 6579
law 6699
subst 6581 4730 6078 6698 6700
+ 1 5934
= 5942 6702
= 5930 1
= 5930 1666
= 5929 1
= 5929 70
refl 5923
law 6708
subst 6707 4115 6071 6325 6709
subst 6706 6104 5958 6150 6710
refl 5924
law 6712
subst 6705 5923 5958 6711 6713
subst 6704 5988 5951 6026 6714
+ 5924 4730
refl 6716
law 6717
subst 6703 5924 5951 6715 6718
subst 5943 6579 6341 6701 6719
subst 5943 6341 5954 6578 6720
subst 5943 5954 5917 6340 6721
subst 5932 4730 17 5941 6722
subst 5922 5924 512 5928 6723
mp 5918 5919 6724
intro 6725
mp 5915 1052 6726
intro 6727
gen 6728
mp 5909 1052 6729
intro 6730
dne 6731
mp 5906 1052 6732
intro 6733
gen 6734
mp 465 5901 6735
intro 6736
dne 6737
mp 479 5895 6738
intro 6739
intro 6740
intro 6741
gen 6742
gen 6743
gen 6744
gen 6745
gen 6746
mp 489 5888 6747
intro 6748
* 127 112
+ 6750 17
* 666 6751
+ 112 6752
= 6753 1
* 5 112
* 1 6755
* 17 112
* 1 6757
* 112 112
* 17 6759
* 1 6760
+ 17 6757
+ 5 6762
+ 6761 6763
+ 6758 6764
+ 6756 6765
+ 64 6766
* 5 6751
+ 6768 112
* 6769 561
+ 6770 17
= 1 6771
= 6771 1
+ 6761 6762
+ 6758 6774
+ 6756 6775
+ 64 6776
+ 6777 5
* 5 17
* 17 127
* 5 6780
* 112 127
* 5 6782
* 127 127
* 112 6784
* 5 6785
+ 112 6782
+ 6786 6787
+ 6783 6788
+ 6781 6789
+ 6779 6790
+ 6791 17
= 6792 1
+ 6776 5
+ 64 6794
+ 6790 17
+ 6779 6796
+ 6779 1
= 6797 6798
= 6796 1
+ 6775 5
+ 6756 6801
+ 6789 17
+ 6781 6803
+ 6781 1
= 6804 6805
= 6803 1
+ 6774 5
+ 6758 6808
+ 6788 17
+ 6783 6810
+ 6783 1
= 6811 6812
= 6810 1
+ 6762 5
+ 6761 6815
+ 6787 17
+ 6786 6817
+ 6786 1
= 6818 6819
= 6817 1
+ 5 6757
+ 17 6822
+ 112 25
+ 17 113
= 6824 6825
all 6540
spec 34 17 1052
spec 6827 5 6828
spec 6826 6757 6829
+ 6757 5
+ 17 6831
+ 6782 17
+ 112 6833
= 6834 113
+ 6782 1
+ 1 6782
= 6836 6837
spec 15 6757 1052
spec 6838 5 6839
refl 6832
law 6841
subst 6835 6831 6822 6840 6842
+ 6787 1
+ 112 6836
= 6844 6845
+ 3571 1
= 6847 6538
all 6848
spec 23 17 1052
spec 6849 6757 6850
spec 6846 5 6851
subst 6821 6832 6823 6843 6852
subst 6821 6823 6763 6830 6853
refl 6816
law 6855
subst 6820 6815 6763 6854 6856
+ 6788 1
+ 6786 6844
= 6858 6859
* 364 364
* 127 6861
* 17 6862
+ 6863 5
+ 6864 1
+ 6863 8
= 6865 6866
all 6867
spec 23 6761 1052
spec 6868 6762 6869
spec 6860 5 6870
subst 6814 6816 6764 6857 6871
refl 6809
law 6873
subst 6813 6808 6764 6872 6874
+ 6789 1
+ 6783 6858
= 6876 6877
* 17 5944
+ 6879 5
+ 6880 1
+ 6879 8
= 6881 6882
all 6883
spec 23 6758 1052
spec 6884 6774 6885
spec 6878 5 6886
subst 6807 6809 6765 6875 6887
refl 6802
law 6889
subst 6806 6801 6765 6888 6890
+ 6790 1
+ 6781 6876
= 6892 6893
* 112 364
* 17 6895
+ 6896 5
+ 6897 1
+ 6896 8
= 6898 6899
all 6900
spec 23 6756 1052
spec 6901 6775 6902
spec 6894 5 6903
subst 6800 6802 6766 6891 6904
refl 6795
law 6906
subst 6799 6794 6766 6905 6907
+ 6791 1
+ 6779 6892
= 6909 6910
+ 6831 1
+ 6757 8
= 6912 6913
all 6914
spec 23 64 1052
spec 6915 6776 6916
spec 6911 5 6917
subst 6793 6795 6767 6908 6918
= 6771 42
= 6770 1
+ 6758 17
+ 64 6922
+ 51 112
* 6923 6924
+ 6783 112
+ 6779 6926
* 6927 6263
= 6928 1
+ 64 6756
+ 6930 6775
+ 6779 6781
+ 6932 1
+ 6779 6805
= 6933 6934
spec 6915 6756 6916
spec 6935 6775 6936
* 64 6924
* 6922 6924
+ 6938 6939
* 6779 6263
* 6926 6263
+ 6941 6942
= 6943 1
+ 6930 6939
+ 6932 6942
= 6946 6933
= 6942 1
+ 6758 6761
+ 6949 6762
+ 6783 6786
+ 6951 1
+ 6783 6819
= 6952 6953
spec 6884 6761 6885
spec 6954 6762 6955
* 6758 6924
* 17 6924
+ 6957 6958
* 6783 6263
* 112 6263
+ 6960 6961
= 6962 1
+ 6949 6958
+ 6951 6961
= 6965 6952
= 6961 1
+ 6117 6757
* 112 51
+ 6969 6782
= 6970 6837
spec 53 17 1052
refl 6968
law 6973
subst 6971 6117 17 6972 6974
* 112 216
+ 6969 238
= 6976 6977
* 127 8
* 127 5
+ 6980 6626
= 6979 6981
all 6982
spec 74 17 1052
spec 6983 51 6984
spec 6978 112 6985
subst 6967 6968 6762 6975 6986
refl 6964
law 6988
subst 6966 6958 6762 6987 6989
+ 1 6961
= 6962 6991
= 6960 1
* 6758 51
* 6758 112
+ 6994 6995
* 6783 51
* 6783 127
+ 6997 6998
= 6999 1
+ 6758 6995
+ 6783 6998
= 7002 6812
= 6998 1
* 6757 112
* 1 7005
* 6782 127
* 5 7007
= 7008 59
* 6782 1
* 112 6626
= 7010 7011
* 6980 1
* 127 59
= 7013 7014
all 7015
spec 86 17 1052
spec 7016 112 7017
spec 7012 112 7018
refl 7006
law 7020
subst 7009 7005 6760 7019 7021
* 6783 1
* 5 7010
= 7023 7024
spec 85 6757 6623
spec 7025 112 7026
subst 7004 7006 6761 7022 7027
refl 7001
law 7029
subst 7003 6995 6761 7028 7030
+ 1 6998
= 6999 7032
spec 53 6758 1052
refl 6996
law 7035
subst 7033 6994 6758 7034 7036
subst 7000 7001 6949 7031 7037
* 6783 216
+ 6997 7023
= 7039 7040
* 6879 8
* 6879 5
* 6879 1
+ 7043 7044
= 7042 7045
all 7046
spec 74 6758 1052
spec 7047 51 7048
spec 7041 112 7049
subst 6993 6996 6949 7038 7050
refl 6959
law 7052
subst 6992 6957 6949 7051 7053
subst 6963 6964 6950 6990 7054
* 6926 1
+ 7023 238
= 7056 7057
* 6880 1
+ 7044 59
= 7059 7060
all 7061
spec 80 6758 1052
spec 7062 17 7063
spec 7058 6924 7064
subst 6948 6959 6950 7055 7065
subst 6948 6950 6775 6956 7066
refl 6945
law 7068
subst 6947 6939 6775 7067 7069
+ 1 6942
= 6943 7071
= 6941 1
* 64 51
* 64 112
+ 7074 7075
* 6779 51
* 6779 127
+ 7077 7078
= 7079 1
+ 64 7075
+ 6779 7078
= 7082 6798
* 6779 1
* 5 70
= 7084 7085
spec 85 5 6623
spec 7086 112 7087
refl 7081
law 7089
subst 7083 7075 6756 7088 7090
+ 1 7078
= 7079 7092
spec 53 64 1052
refl 7076
law 7095
subst 7093 7074 64 7094 7096
subst 7080 7081 6930 7091 7097
* 6779 216
+ 7077 7084
= 7099 7100
* 6757 8
* 6757 5
* 6757 1
+ 7103 7104
= 7102 7105
all 7106
spec 74 64 1052
spec 7107 51 7108
spec 7101 112 7109
subst 7073 7076 6930 7098 7110
refl 6940
law 7112
subst 7072 6938 6930 7111 7113
subst 6944 6945 6931 7070 7114
* 6927 1
+ 7084 7056
= 7116 7117
* 6831 1
+ 7104 59
= 7119 7120
all 7121
spec 80 64 1052
spec 7122 6922 7123
spec 7118 6924 7124
subst 6929 6940 6931 7115 7125
subst 6929 6931 6777 6937 7126
* 6923 283
* 6927 561
= 7129 7116
= 561 1
+ 112 51
spec 6518 51 6519
= 1 6294
= 6294 1
+ 112 0
s 7136
= 6301 193
add0 112
law 7139
refl 7137
law 7141
subst 7138 7136 112 7140 7142
addS 112 0
law 7144
subst 7135 7137 283 7143 7145
refl 7132
law 7147
subst 7134 7132 283 7146 7148
subst 7131 7132 6924 7133 7149
refl 7128
law 7151
subst 7130 283 6924 7150 7152
* 1 561
= 6770 7154
= 6769 1
+ 64 6758
+ 7157 17
+ 6779 6783
+ 7159 1
+ 6779 6812
= 7160 7161
spec 6915 6758 6916
spec 7162 17 7163
= 6769 888
= 6768 1
* 1 6822
* 5 25
+ 6779 59
= 7168 7169
spec 73 5 6168
spec 7170 6757 7171
= 6768 59
= 6751 1
= 6751 42
= 6626 6618
spec 66 112 1052
spec 7176 17 7177
refl 445
law 7179
subst 7175 348 6757 7178 7180
subst 7174 6831 6822 6840 7181
refl 448
law 7183
subst 7173 445 6822 7182 7184
subst 7166 7167 7157 7172 7185
refl 449
law 7187
subst 7165 448 7157 7186 7188
subst 7156 7158 6923 7164 7189
refl 450
law 7191
subst 7155 449 6923 7190 7192
subst 6921 7128 6925 7153 7193
subst 6921 6925 6777 7127 7194
refl 451
law 7196
subst 6920 450 6777 7195 7197
subst 6773 6778 6767 6919 7198
subst 6772 451 6767 7199 7197
+ 6761 6822
+ 6758 7201
+ 6756 7202
+ 64 7203
+ 17 7204
+ 17 6782
+ 6786 7206
+ 6783 7207
+ 6781 7208
+ 6779 7209
+ 112 7210
= 7211 1
+ 17 7203
+ 64 7213
+ 112 7209
+ 6779 7215
= 7216 6798
= 7215 1
+ 17 7202
+ 6756 7219
+ 112 7208
+ 6781 7221
= 7222 6805
= 7221 1
+ 17 7201
+ 6758 7225
+ 112 7207
+ 6783 7227
= 7228 6812
= 7227 1
+ 6761 6823
+ 112 7206
+ 6786 7232
= 7233 6819
refl 7231
law 7235
subst 7234 6823 6763 6830 7236
+ 112 6819
+ 6786 113
= 7238 7239
spec 6827 6761 6828
spec 7240 6822 7241
subst 7230 7231 6764 7237 7242
refl 7226
law 7244
subst 7229 7225 6764 7243 7245
+ 112 6812
+ 6783 113
= 7247 7248
spec 6827 6758 6828
spec 7249 7201 7250
subst 7224 7226 6765 7246 7251
refl 7220
law 7253
subst 7223 7219 6765 7252 7254
+ 112 6805
+ 6781 113
= 7256 7257
spec 6827 6756 6828
spec 7258 7202 7259
subst 7218 7220 6766 7255 7260
refl 7214
law 7262
subst 7217 7213 6766 7261 7263
+ 112 6798
+ 6779 113
= 7265 7266
spec 6827 64 6828
spec 7267 7203 7268
subst 7212 7214 6767 7264 7269
= 6753 113
= 6752 1
* 1 112
+ 1 7273
+ 51 7274
* 7275 6822
* 5 127
+ 5 7277
+ 51 7278
* 7279 7206
= 7280 1
+ 6756 6949
+ 64 7282
+ 6822 7283
+ 6781 6951
+ 6779 7285
+ 7206 7286
= 7287 1
+ 6761 6757
+ 6758 7289
+ 6756 7290
+ 64 7291
+ 5 7292
+ 6786 6782
+ 6783 7294
+ 6781 7295
+ 6779 7296
+ 17 7297
= 7298 1
+ 5 7291
+ 64 7300
+ 17 7296
+ 6779 7302
= 7303 6798
= 7302 1
+ 5 7290
+ 6756 7306
+ 17 7295
+ 6781 7308
= 7309 6805
= 7308 1
+ 5 7289
+ 6758 7312
+ 17 7294
+ 6783 7314
= 7315 6812
+ 17 6819
+ 6786 25
= 7317 7318
spec 6371 6761 6372
spec 7319 6757 7320
refl 7313
law 7322
subst 7316 7312 7201 7321 7323
+ 17 6812
+ 6783 25
= 7325 7326
spec 6371 6758 6372
spec 7327 7289 7328
subst 7311 7313 7202 7324 7329
refl 7307
law 7331
subst 7310 7306 7202 7330 7332
+ 17 6805
+ 6781 25
= 7334 7335
spec 6371 6756 6372
spec 7336 7290 7337
subst 7305 7307 7203 7333 7338
refl 7301
law 7340
subst 7304 7300 7203 7339 7341
+ 17 6798
+ 6779 25
= 7343 7344
spec 6371 64 6372
spec 7345 7291 7346
subst 7299 7301 7204 7342 7347
+ 6757 7283
+ 5 7349
+ 6782 7286
+ 17 7351
= 7352 25
= 7351 1
+ 6757 7282
+ 64 7355
+ 6782 7285
+ 6779 7357
= 7358 6798
= 7357 1
+ 6757 6949
+ 6756 7361
+ 6782 6951
+ 6781 7363
= 7364 6805
= 7363 1
+ 6757 6761
+ 6758 7367
+ 6782 6786
+ 6783 7369
= 7370 6812
spec 6838 6761 6839
refl 7368
law 7373
subst 7371 7367 7289 7372 7374
+ 6782 6812
+ 6783 6836
= 7376 7377
+ 5944 8
+ 5944 1
+ 5 7380
= 7379 7381
all 7382
spec 34 6757 1052
spec 7383 6758 7384
spec 7378 6761 7385
subst 7366 7368 7290 7375 7386
refl 7362
law 7388
subst 7365 7361 7290 7387 7389
+ 6782 6805
+ 6781 6836
= 7391 7392
spec 7383 6756 7384
spec 7393 6949 7394
subst 7360 7362 7291 7390 7395
refl 7356
law 7397
subst 7359 7355 7291 7396 7398
+ 6782 6798
+ 6779 6836
= 7400 7401
spec 7383 64 7384
spec 7402 7282 7403
subst 7354 7356 7292 7399 7404
refl 7350
law 7406
subst 7353 7349 7292 7405 7407
+ 7206 1
+ 17 6836
= 7409 7410
spec 6022 6757 6023
spec 7411 7283 7412
subst 7288 7350 7293 7408 7413
subst 7288 7293 7204 7348 7414
* 51 6822
* 7274 6822
+ 7416 7417
* 51 7206
* 7278 7206
+ 7419 7420
= 7421 1
+ 6822 7417
+ 7206 7420
= 7424 7409
= 7420 1
+ 6756 6761
+ 7157 7427
+ 6781 6786
+ 7159 7429
= 7430 1
+ 6758 7427
+ 64 7432
+ 6783 7429
+ 6779 7434
= 7435 6798
+ 6783 6805
+ 6781 6812
= 7437 7438
+ 6879 1
+ 5 7440
= 6882 7441
all 7442
spec 34 6758 1052
spec 7443 6756 7444
spec 7439 6761 7445
refl 7433
law 7447
subst 7436 7432 7282 7446 7448
spec 7162 7427 7163
subst 7431 7433 7283 7449 7450
* 7273 6822
+ 7167 7452
* 5 7206
* 7277 7206
+ 7454 7455
= 7456 1
+ 7157 7452
+ 7159 7455
= 7459 7160
= 7455 1
* 7273 5
* 7273 6757
+ 7462 7463
* 7277 17
* 7277 6782
+ 7465 7466
= 7467 1
+ 6756 7463
+ 6781 7466
= 7470 6805
= 7466 1
* 112 6757
* 1 7473
* 127 6782
* 5 7475
= 7476 59
= 7475 1
* 348 112
* 6750 127
= 7480 6618
refl 7479
law 7482
subst 7481 348 6757 7178 7483
= 1 7480
* 6750 1
* 127 238
= 7486 7487
all 6640
spec 86 112 1052
spec 7489 17 7490
spec 7488 112 7491
subst 7485 7479 7473 7492 7483
subst 7478 7479 7005 7484 7493
subst 7478 7005 6760 7019 7494
refl 7474
law 7496
subst 7477 7473 6760 7495 7497
* 7277 1
* 5 6626
= 7499 7500
spec 85 112 6623
spec 7501 6757 7502
subst 7472 7474 6761 7498 7503
refl 7469
law 7505
subst 7471 7463 6761 7504 7506
+ 1 7466
= 7467 7508
= 7465 1
* 1 148
* 5 146
= 7512 59
spec 7176 5 7177
refl 7511
law 7515
subst 7513 148 6755 7514 7516
spec 7501 5 7502
subst 7510 7511 6756 7517 7518
refl 7464
law 7520
subst 7509 7462 6756 7519 7521
subst 7468 7469 7427 7507 7522
* 7277 25
+ 7465 7499
= 7524 7525
* 17 364
* 7527 8
* 7527 5
* 7527 1
+ 7529 7530
= 7528 7531
all 7532
spec 74 7273 1052
spec 7533 5 7534
spec 7526 6757 7535
subst 7461 7464 7427 7523 7536
refl 7458
law 7538
subst 7460 7452 7427 7537 7539
+ 1 7455
= 7456 7541
refl 7453
law 7543
subst 7542 7167 7157 7172 7544
subst 7457 7458 7428 7540 7545
* 7278 1
+ 59 7499
= 7547 7548
spec 79 7273 6194
spec 7549 6822 7550
subst 7426 7453 7428 7546 7551
subst 7426 7428 7283 7451 7552
refl 7423
law 7554
subst 7425 7417 7283 7553 7555
+ 1 7420
= 7421 7557
= 7419 1
* 51 6757
+ 6588 7560
* 51 6782
+ 995 7562
= 7563 1
+ 5 7560
+ 17 7562
= 7566 25
spec 56 6757 1052
refl 7565
law 7569
subst 7567 7560 6757 7568 7570
+ 1 7562
= 7563 7572
spec 56 5 1052
refl 7561
law 7575
subst 7573 6588 5 7574 7576
subst 7564 7565 6822 7571 7577
* 51 25
+ 995 55
= 7579 7580
* 51 8
+ 6588 55
= 7582 7583
all 7584
spec 74 51 1052
spec 7585 5 7586
spec 7581 6757 7587
subst 7559 7561 6822 7578 7588
refl 7418
law 7590
subst 7558 7416 6822 7589 7591
subst 7422 7423 7284 7556 7592
* 7279 1
+ 55 7547
= 7594 7595
spec 6285 7274 6286
spec 7596 6822 7597
subst 7281 7418 7284 7593 7598
subst 7281 7284 7204 7415 7599
* 7275 445
* 7279 6751
= 7602 7594
refl 7601
law 7604
subst 7603 445 6822 7182 7605
* 1 6751
= 6752 7607
= 666 1
+ 7274 51
+ 7278 51
= 7611 1
+ 51 7273
+ 1 7613
+ 5 216
+ 51 8
= 7615 7616
spec 34 1 1052
spec 33 51 7618
spec 7617 7273 7619
+ 7273 51
+ 1 7621
+ 7277 51
+ 5 7623
= 7624 8
+ 7277 1
+ 1 7277
= 7626 7627
spec 15 7273 1052
spec 7628 51 7629
refl 7622
law 7631
subst 7625 7621 7613 7630 7632
+ 7278 1
+ 5 7626
= 7634 7635
spec 22 7273 1749
spec 7636 51 7637
subst 7612 7622 7614 7633 7638
subst 7612 7614 7275 7620 7639
s 7274
= 1 7611
+ 7274 0
s 7643
+ 7278 0
s 7645
= 7646 193
add0 7274
law 7648
refl 7644
law 7650
subst 7647 7643 7274 7649 7651
addS 7274 0
law 7653
subst 7612 7644 7641 7652 7654
refl 7610
law 7656
subst 7642 7610 7641 7655 7657
= 666 193
= 568 1
* 6924 1
* 6263 5
= 7662 1
+ 55 238
+ 6588 6980
= 7665 1
+ 1 238
+ 5 6980
= 7668 8
spec 7176 1 7177
refl 7667
law 7671
subst 7669 238 7273 7670 7672
+ 1 6980
= 7665 7674
refl 7664
law 7676
subst 7675 55 1 6685 7677
subst 7666 7667 7274 7673 7678
* 6263 1
+ 55 6626
= 7680 7681
spec 6285 112 6286
spec 7682 1 7683
subst 7663 7664 7274 7679 7684
= 568 64
refl 288
law 7687
subst 7686 283 6924 7150 7688
subst 7660 7661 7274 7685 7689
refl 444
law 7691
subst 7659 288 7274 7690 7692
subst 7609 7641 7610 7658 7693
subst 7609 7610 7275 7640 7694
refl 446
law 7696
subst 7608 444 7275 7695 7697
subst 7272 7601 7276 7606 7698
subst 7272 7276 7204 7600 7699
refl 447
law 7701
subst 7271 446 7204 7700 7702
subst 6754 7205 6767 7270 7703
subst 6754 6767 451 7200 7704
gen 7705
gen 7706
gen 7707
gen 7708
mp 456 6749 7709
intro 7710
imp 423 5493
all 7712
imp 7713 89
all 7714
imp 7715 89
imp 204 7716
all 7717
spec 7717 1 1052
spec 92 1 1052
mp 92 7719 7720
intro 7721
imp 287 5493
all 7723
imp 7724 89
all 7725
imp 7726 89
imp 379 7727
imp 7717 7728
all 7729
= 7 0
imp 7731 89
all 7732
imp 7733 89
imp 7734 434
all 7735
imp 7736 89
all 7737
imp 7738 89
imp 97 7739
ind 7717
* 6 112
s 7742
* 7743 1
* 303 0
s 7745
= 7744 7746
imp 7747 89
all 7748
imp 7749 89
imp 7734 7750
all 7751
spec 7737 0 1052
spec 181 1 1052
imp 97 186
imp 4009 7755
= 665 17
imp 7757 89
all 7758
imp 7759 89
imp 108 3347
imp 7760 7761
all 7762
spec 125 193 1052
spec 7763 0 7764
spec 7756 1 7765
mp 7734 7766 1052
spec 97 1 1052
mp 97 7767 7768
mp 180 7754 7769
intro 7770
dne 7771
intro 7772
gen 7773
mp 7752 7753 7774
intro 7775
intro 7776
mp 7740 7741 7777
spec 4690 5 4691
mp 102 7779 3370
mp 379 7780 1052
mp 204 1052 7781
= 7 561
imp 7783 89
all 7784
imp 7785 89
* 4150 17
s 7787
= 5503 7788
imp 7789 89
all 7790
imp 7791 89
imp 7786 7792
all 7793
imp 7794 89
all 7795
imp 7796 89
* 384 5
= 7798 5702
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
all 7803
= 113 112
imp 7805 89
all 7806
imp 7807 89
* 514 5
= 7809 5713
imp 7810 89
all 7811
imp 7812 89
imp 7813 89
all 7814
imp 7815 89
imp 5486 7816
imp 5641 7817
imp 4148 7818
imp 4141 7819
imp 3666 4198
imp 229 7821
all 7822
* 685 5
s 5738
= 7824 7825
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
all 7830
imp 7831 89
imp 379 7832
imp 4279 7833
imp 7823 7834
imp 4194 7835
all 7836
= 216 519
imp 7838 89
all 7839
imp 7840 89
= 59 690
imp 7842 89
all 7843
imp 7844 89
imp 363 7845
imp 229 7846
all 7847
* 3444 5
* 3026 1
s 7850
= 7849 7851
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
imp 379 7858
imp 375 7859
imp 7848 7860
imp 7841 7861
all 7862
all 7863
spec 400 112 1052
spec 7864 17 7865
spec 7837 17 7866
spec 7820 5 7867
mp 359 7868 1052
mp 371 7869 1052
spec 92 17 1052
mp 7808 7870 7871
mp 2732 7872 1052
= 7 563
imp 7874 89
all 7875
imp 7876 89
* 5824 17
s 7878
= 5856 7879
imp 7880 89
all 7881
imp 7882 89
imp 7877 7883
all 7884
imp 7885 89
all 7886
imp 7887 89
= 7 1175
imp 7889 89
all 7890
imp 7891 89
* 3240 1
* 4474 17
s 7894
= 7893 7895
imp 7896 89
all 7897
imp 7898 89
imp 7892 7899
all 7900
imp 7901 89
all 7902
imp 7903 89
* 127 7879
+ 7905 17
* 5824 7906
s 7907
= 5856 7908
imp 7909 89
all 7910
imp 7911 89
imp 7877 7912
all 7913
* 17 5702
+ 7915 1
spec 7902 7916 1052
* 3444 1
= 7918 5
imp 7919 89
all 7920
imp 7921 89
s 5934
* 5552 7923
* 112 7923
+ 7925 5
* 4150 7926
s 7927
= 1 7908
* 5824 1
s 7930
* 127 7931
+ 7932 1
* 5824 7933
s 7934
* 5826 7931
= 7935 7936
* 4474 1
s 7938
* 5 7939
+ 7940 1
* 4474 7941
s 7942
* 4474 5
s 7944
* 7945 7939
= 7943 7946
all 7947
spec 411 4150 1052
spec 7948 112 7949
spec 7937 5 7950
refl 7928
law 7952
subst 7929 7928 7924 7951 7953
imp 1670 89
* 5826 7879
= 5856 7956
imp 7957 89
all 7958
imp 7959 89
* 4474 364
s 7961
= 7918 7962
imp 7963 89
all 7964
imp 7965 89
* 7962 5
= 7918 7967
imp 7968 89
all 7969
imp 7970 89
imp 7966 7971
= 5783 17
imp 7973 89
all 7974
imp 7975 89
= 5783 69
imp 7977 89
all 7978
imp 7979 89
imp 7976 7980
all 7981
* 193 512
s 7983
spec 249 7984 1052
spec 7982 5552 7985
spec 7972 7923 7986
= 7893 7962
imp 7988 89
all 7989
imp 7990 89
imp 5853 7991
spec 7992 1 1052
spec 209 127 5440
spec 252 1 1052
spec 251 127 7995
mp 7877 7996 1052
mp 3480 7994 7997
mp 7955 7998 1052
mp 3238 7993 7999
mp 5860 7987 8000
mp 7960 1052 8001
intro 8002
* 4474 112
s 8004
* 7962 8005
= 7893 8006
imp 8007 89
all 8008
imp 8009 89
subst 922 1 127 1052 2930
* 1175 690
s 8012
* 8013 1
= 8014 5
imp 8015 89
all 8016
imp 8017 89
* 7923 5552
= 1 7956
* 5826 1
* 1 5826
= 8021 8022
spec 66 5552 1052
spec 8023 7923 8024
refl 7924
law 8026
subst 8020 7924 8019 8025 8027
* 3162 1
= 8029 7879
imp 8030 89
all 8031
imp 8032 89
= 8014 8005
imp 8034 89
all 8035
imp 8036 89
* 8005 5
= 8014 8038
imp 8039 89
all 8040
imp 8041 89
imp 8037 8042
* 1545 792
s 8044
* 8045 1
= 8046 17
imp 8047 89
all 8048
imp 8049 89
= 8046 69
imp 8051 89
all 8052
imp 8053 89
imp 8050 8054
all 8055
spec 249 3113 1052
spec 8056 7923 8057
spec 8043 5552 8058
* 3113 17
= 8060 7923
spec 8031 17 1052
mp 8061 8062 1052
intro 8063
mp 8033 8059 8064
subst 8018 8019 7924 8028 8065
subst 8010 127 1 8011 8066
mp 7960 1052 8067
intro 8068
mp 7955 8003 8069
intro 8070
dne 8071
subst 7922 7924 7928 7954 8072
intro 8073
gen 8074
mp 7914 7917 8075
intro 8076
mp 7904 1052 8077
intro 8078
gen 8079
mp 7801 1052 8080
intro 8081
dne 8082
mp 7888 1052 8083
intro 8084
gen 8085
mp 7804 7873 8086
intro 8087
dne 8088
mp 7797 1052 8089
intro 8090
gen 8091
mp 7715 7782 8092
intro 8093
dne 8094
intro 8095
intro 8096
gen 8097
mp 7730 7778 8098
mp 7718 7722 8099
intro 8100
intro 8101
gen 8102
gen 8103
mp 443 7711 8104
intro 8105
s 148
* 17 8107
+ 8108 5
* 112 8109
s 8110
= 8111 1
* 17 17
* 5 8113
* 1 8114
* 1 17
+ 8116 6779
+ 8115 8117
+ 51 8118
s 348
* 8120 8107
= 1 8121
= 8121 1
+ 51 6779
+ 51 8116
* 8124 8125
+ 51 6757
+ 51 6755
* 8127 8128
= 8129 1
+ 8115 6779
+ 8125 8131
* 5 6760
+ 8133 6757
+ 8128 8134
= 8135 1
+ 8116 8131
+ 51 8137
+ 6755 8134
+ 51 8139
= 8140 216
+ 8133 1
+ 6755 8142
+ 6755 1
+ 8133 8144
= 8143 8145
+ 6780 8
+ 6780 1
+ 5 8148
= 8147 8149
all 8150
spec 34 8116 1052
spec 8151 8115 8152
spec 8146 6779 8153
refl 8138
law 8155
subst 8141 8137 8118 8154 8156
+ 8128 1
+ 51 8144
= 8158 8159
+ 6281 1
= 8161 7616
all 8162
spec 23 51 1052
spec 8163 8116 8164
spec 8160 8131 8165
subst 8136 8138 8119 8157 8166
* 51 8125
* 6779 8125
+ 8168 8169
* 51 8128
* 6757 8128
+ 8171 8172
= 8173 1
+ 8125 8169
+ 8128 8172
= 8176 8158
= 8172 1
+ 6779 8115
+ 6757 1
+ 1 6757
= 8180 8181
spec 15 6779 1052
spec 8182 8115 8183
* 6779 8116
+ 7077 8185
* 6757 51
* 6757 6755
+ 8187 8188
= 8189 1
+ 6779 8185
+ 6757 8188
= 8192 8180
= 8188 1
* 1 8113
* 5 8195
* 5 6759
* 17 8197
= 8198 1
* 64 8113
spec 7086 8113 7087
* 59 8113
* 69 6759
* 1 6759
= 8203 8204
= 70 8116
spec 66 5 1052
spec 8206 1 8207
refl 8202
law 8209
subst 8205 59 64 8208 8210
= 1 8203
* 148 1
* 112 59
= 8213 8214
all 8215
spec 86 5 1052
spec 8216 1 8217
spec 84 8113 8218
subst 8212 8202 8196 8219 8210
subst 8199 8202 8200 8211 8220
subst 8199 8200 8115 8201 8221
* 17 8116
* 5 8223
* 112 6755
* 17 8225
= 8226 70
= 8225 1
* 8116 17
* 6755 1
* 5 238
= 8230 8231
spec 85 17 6623
spec 8232 17 8233
* 70 17
* 148 112
= 8236 7273
= 238 7273
spec 66 17 1052
spec 8238 1 8239
refl 8235
law 8241
subst 8237 70 8116 8240 8242
= 1 8236
spec 7016 1 7017
spec 8215 17 8245
subst 8244 8235 8223 8246 8242
subst 8228 8235 8229 8243 8247
subst 8228 8229 8195 8234 8248
refl 8224
law 8250
subst 8227 8223 8195 8249 8251
* 17 238
= 7104 8253
spec 8216 17 8217
spec 8254 8116 8255
subst 8194 8224 8196 8252 8256
subst 8194 8196 8115 8222 8257
refl 8191
law 8259
subst 8193 8185 8115 8258 8260
+ 1 8188
= 8189 8262
spec 53 6779 1052
refl 8186
law 8265
subst 8263 7077 6779 8264 8266
subst 8190 8191 8179 8261 8267
* 6757 216
+ 8187 7104
= 8269 8270
* 6782 8
* 6782 5
+ 8273 7010
= 8272 8274
all 8275
spec 74 6779 1052
spec 8276 51 8277
spec 8271 8116 8278
subst 8178 8186 8179 8268 8279
subst 8178 8179 8131 8184 8280
refl 8175
law 8282
subst 8177 8169 8131 8281 8283
+ 1 8172
= 8173 8285
= 8171 1
* 51 51
* 51 8116
+ 8288 8289
* 51 6755
+ 8288 8291
= 8292 1
+ 51 8289
+ 51 8291
= 8295 216
spec 56 8116 1052
refl 8294
law 8298
subst 8296 8289 8116 8297 8299
+ 1 8291
= 8292 8301
spec 56 51 1052
refl 8290
law 8304
subst 8302 8288 51 8303 8305
subst 8293 8294 8125 8300 8306
* 51 216
+ 8288 55
= 8308 8309
spec 7585 51 7586
spec 8310 8116 8311
subst 8287 8290 8125 8307 8312
refl 8170
law 8314
subst 8286 8168 8125 8313 8315
subst 8174 8175 8132 8284 8316
* 8127 1
+ 55 7104
= 8318 8319
spec 6285 6779 6286
spec 8320 8125 8321
subst 8130 8170 8132 8317 8322
subst 8130 8132 8119 8167 8323
* 8124 402
* 8127 8107
= 8326 8318
= 8107 1
+ 8116 51
+ 1 6755
= 8144 8330
spec 15 8116 1052
spec 8331 51 8332
s 8116
+ 6755 51
= 1 8335
= 8335 1
+ 8116 0
s 8338
+ 6755 0
s 8340
= 8341 193
add0 8116
law 8343
refl 8339
law 8345
subst 8342 8338 8116 8344 8346
addS 8116 0
law 8348
subst 8337 8339 8334 8347 8349
refl 8329
law 8351
subst 8336 8329 8334 8350 8352
= 8107 193
refl 402
law 8355
subst 8354 70 8116 8240 8356
subst 8328 8334 8329 8353 8357
subst 8328 8329 8125 8333 8358
refl 8325
law 8360
subst 8327 402 8125 8359 8361
* 1 8107
= 8121 8363
= 8120 1
+ 6779 51
spec 8182 51 8183
s 6779
+ 6757 51
= 1 8369
= 8369 1
+ 6779 0
s 8372
+ 6757 0
s 8374
= 8375 193
add0 6779
law 8377
refl 8373
law 8379
subst 8376 8372 6779 8378 8380
addS 6779 0
law 8382
subst 8371 8373 8368 8381 8383
refl 8366
law 8385
subst 8370 8366 8368 8384 8386
= 8120 193
spec 8238 5 8239
refl 407
law 8390
subst 8388 69 6779 8389 8391
subst 8365 8368 8366 8387 8392
subst 8365 8366 8124 8367 8393
refl 408
law 8395
subst 8364 407 8124 8394 8396
subst 8123 8325 8126 8362 8397
subst 8123 8126 8119 8324 8398
subst 8122 408 8119 8399 8396
+ 8118 51
+ 6755 6757
+ 8133 8402
+ 8403 51
= 8404 1
+ 51 8117
+ 8115 8406
+ 8133 216
+ 51 8142
= 8408 8409
* 17 6785
+ 8411 8
+ 8411 1
+ 5 8413
= 8412 8414
all 8415
spec 34 8115 1052
spec 8416 51 8417
spec 8410 8117 8418
+ 8117 51
+ 8115 8420
+ 8402 51
+ 8133 8422
= 8423 8142
= 8422 1
+ 8116 8124
+ 6755 216
= 8427 8159
spec 8151 51 8152
spec 8428 6779 8429
+ 8116 8366
+ 6755 8369
= 8432 8144
refl 8431
law 8434
subst 8433 8366 8124 8367 8435
+ 8402 1
+ 6755 8180
= 8437 8438
+ 6780 5
+ 8440 1
= 8441 8147
all 8442
spec 23 8116 1052
spec 8443 6779 8444
spec 8439 51 8445
subst 8425 8431 8426 8436 8446
subst 8425 8426 8406 8430 8447
refl 8421
law 8449
subst 8424 8420 8406 8448 8450
+ 8403 1
+ 8133 8437
= 8452 8453
+ 8411 5
+ 8455 1
= 8456 8412
all 8457
spec 23 8115 1052
spec 8458 8117 8459
spec 8454 51 8460
subst 8405 8421 8407 8451 8461
subst 8405 8407 8119 8419 8462
s 8118
= 1 8404
+ 8118 0
s 8466
+ 8403 0
s 8468
= 8469 193
add0 8118
law 8471
refl 8467
law 8473
subst 8470 8466 8118 8472 8474
addS 8118 0
law 8476
subst 8405 8467 8464 8475 8477
refl 8401
law 8479
subst 8465 8401 8464 8478 8480
= 8111 193
= 8110 1
* 1 6779
+ 8484 5
+ 1 8485
* 17 8486
* 5 6757
+ 8488 17
+ 5 8489
* 112 8490
= 8491 1
* 17 8485
+ 70 8493
* 112 8489
+ 148 8495
= 8496 1
+ 8116 8493
+ 6755 8495
= 8499 8144
= 8495 1
* 17 8484
+ 8502 69
* 112 8488
+ 8504 348
= 8505 1
+ 8115 69
+ 8133 348
= 8508 8142
refl 8507
law 8510
subst 8509 69 6779 8389 8511
+ 1 348
= 8505 8513
= 8504 1
* 17 6779
* 1 8516
* 5 7473
= 8518 59
= 7473 1
* 6779 17
spec 8254 17 8255
* 69 17
= 7479 7273
refl 8523
law 8525
subst 8524 69 6779 8389 8526
= 1 7479
* 348 1
* 112 70
= 8529 8530
spec 7016 5 7017
spec 8531 17 8532
subst 8528 8523 8516 8533 8526
subst 8520 8523 8521 8527 8534
subst 8520 8521 8114 8522 8535
refl 8517
law 8537
subst 8519 8516 8114 8536 8538
* 8116 6779
spec 8232 6779 8233
* 70 6779
* 148 6757
= 8543 6758
refl 8542
law 8545
subst 8544 70 8116 8240 8546
= 1 8543
spec 8215 6779 8245
subst 8548 8542 8502 8549 8546
subst 8515 8542 8540 8547 8550
subst 8515 8540 8517 8541 8551
subst 8515 8517 8115 8539 8552
refl 8503
law 8554
subst 8514 8502 8115 8553 8555
subst 8506 8507 8131 8512 8556
+ 8488 1
* 112 8558
+ 8504 238
= 8559 8560
spec 6983 8484 6984
spec 8561 5 8562
subst 8501 8503 8131 8557 8563
refl 8498
law 8565
subst 8500 8493 8131 8564 8566
+ 1 8495
= 8496 8568
refl 8494
law 8570
subst 8569 70 8116 8240 8571
subst 8497 8498 8137 8567 8572
spec 6983 1 6984
spec 6130 8485 8574
subst 8492 8494 8137 8573 8575
subst 8492 8137 8118 8154 8576
= 8110 238
= 8109 1
+ 8485 1
+ 8489 5
= 8581 1
+ 8484 13
+ 8488 8
+ 5 8558
= 8584 8585
* 17 6782
+ 8587 8
+ 8587 1
+ 5 8589
= 8588 8590
all 8591
spec 34 8484 1052
spec 8592 1 8593
spec 8586 5 8594
+ 8484 8
+ 8488 18
= 8597 8558
refl 8596
law 8599
subst 8598 8 13 6330 8600
+ 8489 1
+ 8488 25
= 8602 8603
+ 8587 5
+ 8605 1
= 8606 8588
all 8607
spec 23 8484 1052
spec 8608 5 8609
spec 8604 1 8610
subst 8582 8596 8583 8601 8611
subst 8582 8583 8486 8595 8612
= 8109 13
= 8108 1
* 5 8125
* 17 8128
= 8617 1
+ 5 8484
spec 5464 8484 5465
* 5 8116
+ 6114 8621
* 17 6755
+ 6117 8623
= 8624 1
+ 5 8621
+ 17 8623
= 8627 25
= 8623 1
* 64 17
spec 7086 17 7087
* 59 17
* 69 112
= 8633 7273
refl 8632
law 8635
subst 8634 59 64 8208 8636
= 1 8633
spec 84 17 8218
subst 8638 8632 8621 8639 8636
subst 8629 8632 8630 8637 8640
subst 8629 8630 8484 8631 8641
refl 8626
law 8643
subst 8628 8621 8484 8642 8644
+ 1 8623
= 8624 8646
refl 8622
law 8648
subst 8647 6114 5 6140 8649
subst 8625 8626 8619 8645 8650
spec 6147 8116 6148
subst 8618 8622 8619 8651 8652
subst 8618 8619 8485 8620 8653
= 8108 70
refl 403
law 8656
subst 8655 402 8125 8359 8657
subst 8615 8616 8485 8654 8658
refl 404
law 8660
subst 8614 403 8485 8659 8661
subst 8579 8580 8486 8613 8662
refl 405
law 8664
subst 8578 404 8486 8663 8665
subst 8483 8487 8118 8577 8666
refl 406
law 8668
subst 8482 405 8118 8667 8669
subst 8112 8464 8401 8481 8670
subst 8112 8401 8119 8463 8671
subst 8112 8119 408 8400 8672
gen 8673
gen 8674
gen 8675
mp 412 8106 8676
intro 8677
* 2846 5
* 3113 1
s 8680
= 8679 8681
imp 8682 89
all 8683
imp 8684 89
imp 8685 89
all 8686
imp 8687 89
= 58 364
imp 8689 89
all 8690
spec 4147 193 1052
spec 220 1 1052
mp 220 8692 8693
imp 635 186
imp 3975 8695
spec 7763 17 7764
spec 8696 112 8697
+ 193 5
= 8699 17
spec 421 5 1052
+ 6 17
= 8702 1
+ 51 13
+ 168 5
= 1 8705
= 8705 1
+ 51 17
+ 8708 5
= 8709 1
+ 51 18
= 8711 216
refl 7616
law 8713
subst 8712 8 13 6330 8714
+ 8708 1
+ 51 25
= 8716 8717
spec 8163 5 8164
spec 8718 1 8719
subst 8710 7616 8704 8715 8720
= 8705 13
= 168 1
+ 5 51
spec 5464 51 5465
+ 17 51
= 1 8726
= 8726 1
+ 17 0
s 8729
= 8730 193
add0 5
law 8732
refl 2938
law 8734
subst 8731 2937 5 8733 8735
addS 5 0
law 8737
subst 8728 2938 6 8736 8738
refl 8724
law 8740
subst 8727 8724 6 8739 8741
subst 8723 8724 6281 8725 8742
refl 7
law 8744
subst 8722 6 6281 8743 8745
subst 8707 8161 8704 8721 8746
subst 8706 7 8704 8747 8745
+ 216 5
spec 8163 1 8164
spec 8162 5 8750
= 8702 42
= 6 1
+ 1 51
spec 15 1 1052
spec 14 51 8755
= 1 8724
= 8724 1
s 2925
= 2938 193
add0 1
law 8761
refl 8759
law 8763
subst 8760 2925 1 8762 8764
addS 1 0
law 8766
subst 8758 8759 193 8765 8767
refl 8754
law 8769
subst 8757 8754 193 8768 8770
subst 8753 8754 216 8756 8771
refl 8699
law 8773
subst 8752 193 216 8772 8774
subst 8703 8749 8704 8751 8775
subst 8703 8704 7 8748 8776
subst 8703 7 17 1052 8777
mp 8700 8701 8778
intro 8779
mp 423 8698 8780
mp 3265 8781 1052
mp 5486 8694 8782
* 4305 5
s 8029
= 8784 8785
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
all 8790
imp 8791 89
* 2846 1
* 2845 2845
* 2845 8794
s 8795
= 8793 8796
imp 8797 89
all 8798
= 216 2845
imp 8800 89
all 8801
imp 8802 89
spec 346 380 1052
= 216 568
imp 8805 89
all 8806
imp 8807 89
imp 229 8808
imp 5649 8809
spec 236 168 1052
spec 8810 364 8811
mp 5645 8812 5680
mp 4194 8813 1052
mp 8803 8804 8814
* 563 690
s 8816
* 8817 5
s 8014
= 8818 8819
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
all 8824
imp 8825 89
* 561 17
* 561 4304
* 8827 8828
+ 8829 5
* 4305 8830
= 8831 8785
imp 8832 89
all 8833
imp 8834 89
* 283 5
* 283 2845
* 8836 8837
+ 8838 1
spec 8824 8839 1052
* 2846 8839
* 3113 8838
s 8842
= 8841 8843
spec 8833 8838 1052
= 8831 1
* 2846 8838
+ 8847 8793
* 4305 8829
+ 8849 8784
= 8850 1
+ 8847 8796
* 4304 4304
* 4304 8853
s 8854
+ 8849 8855
= 8856 1
* 513 8838
s 8858
+ 8847 8859
* 809 8829
s 8861
+ 8849 8862
= 8863 1
+ 2846 513
* 8865 8838
s 8866
+ 4305 809
* 8868 8829
s 8869
* 1 8829
s 8871
= 8870 8872
= 1 3162
= 3162 1
+ 283 168
* 8876 512
s 8877
+ 561 283
* 8879 519
s 8880
= 8881 1
+ 2845 513
s 8883
= 1 8868
+ 4305 1
+ 4304 1
s 8887
= 8886 8888
spec 11 2845 1052
spec 8889 513 8890
refl 8865
law 8892
subst 8885 8865 8884 8891 8893
= 8881 193
* 8879 1
+ 571 288
= 8896 8897
+ 563 5
* 8899 1
+ 4908 59
= 8900 8901
all 8902
spec 80 283 1052
spec 8903 168 8904
spec 8898 512 8905
refl 8878
law 8907
subst 8895 8877 8883 8906 8908
subst 8882 8884 8865 8894 8909
* 1 519
s 8911
= 3162 8912
+ 283 17
s 8914
= 1 8879
addS 283 17
law 8917
refl 8876
law 8919
subst 8916 8876 8915 8918 8920
= 563 193
+ 561 112
= 1 8923
refl 8914
law 8925
subst 8924 8914 127 1052 8926
refl 561
law 8928
subst 8922 127 8914 8927 8929
subst 6293 8915 8876 8921 8930
refl 3113
law 8932
subst 8913 561 8876 8931 8933
subst 8875 8878 8865 8910 8934
subst 8874 3113 8865 8935 8933
refl 8867
law 8937
subst 8873 8865 3113 8936 8938
+ 8847 8858
s 8940
+ 8849 8861
s 8942
= 8943 193
= 1 8869
* 8868 1
* 4305 1
* 809 1
+ 8947 8948
= 8946 8949
+ 8817 5
* 8951 1
* 8817 1
+ 8953 59
= 8952 8954
all 8955
spec 80 2846 1052
spec 8956 513 8957
spec 8950 8838 8958
refl 8866
law 8960
subst 8945 8866 8940 8959 8961
refl 8941
law 8963
subst 8944 8940 8866 8962 8964
addS 8847 8858
law 8966
subst 8864 8941 8867 8965 8967
subst 8864 8867 8843 8939 8968
+ 8849 193
= 8856 8970
= 1 8861
= 8861 1
* 168 8836
* 512 8837
* 8974 8975
* 519 8828
* 1 8977
= 8978 8854
* 283 8827
= 1 8980
= 8980 1
* 168 5
* 283 8983
* 283 17
* 561 8985
= 8986 571
refl 8984
law 8988
subst 8987 8983 512 1052 8989
+ 8488 6755
+ 6779 8991
+ 5 8992
= 1 8986
= 8986 1
+ 5 6779
* 6924 8996
* 6263 6762
= 8998 1
+ 8996 8991
+ 6762 1
+ 17 8180
= 9001 9002
spec 6022 6779 6023
spec 9003 8991 9004
* 51 8996
* 112 8996
+ 9006 9007
* 51 6762
* 127 6762
+ 9009 9010
= 9011 1
+ 8996 9007
+ 6762 9010
= 9014 9001
= 9010 1
+ 6755 8488
+ 1 6780
= 8148 9018
spec 15 6755 1052
spec 9019 8488 9020
* 112 6779
+ 148 9022
* 127 6757
+ 146 9024
= 9025 1
+ 6755 9022
+ 6780 9024
= 9028 8148
= 9024 1
* 5 348
* 17 6750
= 9032 70
refl 9031
law 9034
subst 9033 348 6757 7178 9035
* 6755 17
* 6780 1
* 17 6626
= 9038 9039
spec 8216 112 8217
spec 9040 17 9041
* 148 17
* 146 112
= 9044 7273
refl 9043
law 9046
subst 9045 148 6755 7514 9047
= 1 9044
* 146 1
* 127 70
= 9050 9051
spec 7489 5 7490
spec 9052 17 9053
subst 9049 9043 9022 9054 9047
subst 9030 9043 9037 9048 9055
subst 9030 9037 9031 9042 9056
subst 9030 9031 8488 9036 9057
refl 9027
law 9059
subst 9029 9022 8488 9058 9060
+ 1 9024
= 9025 9062
refl 9023
law 9064
subst 9063 148 6755 7514 9065
subst 9026 9027 9017 9061 9066
* 127 25
+ 146 6626
= 9068 9069
* 364 8
+ 6628 6278
= 9071 9072
all 9073
spec 74 112 1052
spec 9074 5 9075
spec 9070 6779 9076
subst 9016 9023 9017 9067 9077
subst 9016 9017 8991 9021 9078
refl 9013
law 9080
subst 9015 9007 8991 9079 9081
+ 1 9010
= 9011 9083
= 9009 1
* 51 6779
+ 6588 9086
+ 995 7560
= 9088 1
+ 5 9086
+ 17 7560
= 9091 25
spec 56 6779 1052
refl 9090
law 9094
subst 9092 9086 6779 9093 9095
+ 1 7560
= 9088 9097
refl 9087
law 9099
subst 9098 6588 5 7574 9100
subst 9089 9090 8996 9096 9101
spec 7581 6779 7587
subst 9085 9087 8996 9102 9103
refl 9008
law 9105
subst 9084 9006 8996 9104 9106
subst 9012 9013 9000 9082 9107
spec 7682 8996 7683
subst 8999 9008 9000 9108 9109
subst 8999 9000 8993 9005 9110
* 6924 8983
* 6263 8985
= 9113 7680
= 8985 1
* 8708 5
* 6924 17
= 9117 1
+ 6588 69
+ 995 348
= 9120 1
+ 5 69
+ 17 348
= 9123 25
refl 9122
law 9125
subst 9124 69 6779 8389 9126
= 9120 8513
refl 9119
law 9129
subst 9128 6588 5 7574 9130
subst 9121 9122 8996 9127 9131
= 7661 7664
spec 6285 17 6286
spec 9133 5 9134
subst 9118 9119 8996 9132 9135
= 8985 8116
= 283 1
spec 3779 51 3780
= 1 7132
= 7132 1
= 7137 193
add0 17
law 9143
refl 8730
law 9145
subst 9142 8729 17 9144 9146
addS 17 0
law 9148
subst 9141 8730 168 9147 9149
refl 8726
law 9151
subst 9140 8726 168 9150 9152
subst 9138 8726 8708 9139 9153
refl 8983
law 9155
subst 9137 168 8708 9154 9156
subst 9115 9116 8996 9136 9157
refl 9112
law 9159
subst 9114 8983 8996 9158 9160
* 1 8985
= 8986 9162
subst 9163 283 6924 7150 8989
subst 8995 9112 8997 9161 9164
subst 8995 8997 8993 9111 9165
subst 8994 8984 8993 9166 8989
+ 5 6755
* 8708 9168
+ 17 6780
* 6924 9170
= 9171 1
+ 6779 8488
+ 9168 9173
+ 6757 8587
+ 9170 9175
= 9176 1
+ 6755 9173
+ 5 9178
+ 6780 9175
+ 17 9180
= 9181 25
= 9180 1
+ 6779 9017
+ 6780 8587
+ 6757 9185
= 9186 8180
refl 9184
law 9188
subst 9187 9017 8991 9021 9189
+ 6780 8180
+ 6757 8148
= 9191 9192
+ 6895 8
+ 6895 1
+ 5 9195
= 9194 9196
all 9197
spec 34 6755 1052
spec 9198 6779 9199
spec 9193 8488 9200
subst 9183 9184 8992 9190 9201
refl 9179
law 9203
subst 9182 9178 8992 9202 9204
+ 9170 1
+ 17 8148
= 9206 9207
spec 6022 6755 6023
spec 9208 9173 9209
subst 9177 9179 8993 9205 9210
* 51 9168
* 17 9168
+ 9212 9213
* 51 9170
* 112 9170
+ 9215 9216
= 9217 1
+ 9168 9213
+ 9170 9216
= 9220 9206
= 9216 1
+ 69 8623
* 112 6780
+ 348 9224
= 9225 1
+ 6779 8623
+ 6757 9224
= 9228 8180
= 9224 1
* 6779 112
spec 8254 112 8255
* 348 127
= 9233 6618
refl 8633
law 9235
subst 9234 69 6779 8389 9236
= 1 9233
spec 8531 112 8532
subst 9238 8633 8623 9239 9236
subst 9230 8633 9231 9237 9240
subst 9230 9231 8488 9232 9241
refl 9227
law 9243
subst 9229 8623 8488 9242 9244
+ 1 9224
= 9225 9246
refl 9223
law 9248
subst 9247 69 6779 8389 9249
subst 9226 9227 9173 9245 9250
* 112 25
+ 348 238
= 9252 9253
spec 6983 5 6984
spec 9254 6755 9255
subst 9222 9223 9173 9251 9256
refl 9219
law 9258
subst 9221 9213 9173 9257 9259
+ 1 9216
= 9217 9261
= 9215 1
+ 6588 8291
* 51 6780
+ 995 9265
= 9266 1
+ 5 8291
+ 17 9265
= 9269 25
spec 56 6755 1052
refl 9268
law 9272
subst 9270 8291 6755 9271 9273
+ 1 9265
= 9266 9275
refl 9264
law 9277
subst 9276 6588 5 7574 9278
subst 9267 9268 9168 9274 9279
spec 7581 6755 7587
subst 9263 9264 9168 9280 9281
refl 9214
law 9283
subst 9262 9212 9168 9282 9284
subst 9218 9219 9174 9260 9285
spec 9133 9168 9134
subst 9172 9214 9174 9286 9287
subst 9172 9174 8993 9211 9288
* 8708 8836
* 6924 8827
= 9291 7661
= 8827 1
* 6924 5
* 6263 17
= 9295 1
+ 6588 148
+ 995 146
= 9298 1
+ 5 148
+ 17 146
= 9301 25
refl 9300
law 9303
subst 9302 148 6755 7514 9304
+ 1 146
= 9298 9306
refl 9297
law 9308
subst 9307 6588 5 7574 9309
subst 9299 9300 9168 9305 9310
spec 7682 5 7683
subst 9296 9297 9168 9311 9312
= 8827 8116
refl 8836
law 9315
subst 9314 283 6924 7150 9316
subst 9293 9294 9168 9313 9317
refl 9290
law 9319
subst 9292 8836 9168 9318 9320
* 1 8827
= 8980 9322
refl 8974
law 9324
subst 9323 168 8708 9154 9325
subst 8982 9290 9169 9321 9326
subst 8982 9169 8993 9289 9327
subst 8982 8993 8984 9167 9328
subst 8982 8984 2845 8990 9329
subst 8981 8974 2845 9330 9325
* 4304 1
= 9332 8854
= 1 8977
= 8977 1
* 512 283
* 9336 2845
* 519 561
* 9338 4304
* 1 4304
= 9339 9340
* 519 1
= 9342 8911
spec 66 512 1052
spec 9343 283 9344
refl 9337
law 9346
subst 9341 9336 2845 9345 9347
= 1 9339
* 9338 1
* 519 571
= 9350 9351
* 690 5
* 9353 1
* 690 59
= 9354 9355
all 9356
spec 86 512 1052
spec 9357 283 9358
spec 9352 2845 9359
subst 9349 9337 8975 9360 9347
subst 9335 9337 8794 9348 9361
refl 8975
law 9363
subst 9334 8975 8794 9362 9364
refl 8795
law 9366
subst 9333 8794 8975 9365 9367
subst 8979 2845 8974 9331 9368
* 8827 1
* 809 9370
* 8980 9342
= 9371 9372
* 3097 59
* 690 1
* 568 9375
= 9374 9376
all 9377
* 4905 59
* 3424 70
= 9379 9380
all 9381
all 9382
spec 354 168 1052
spec 9383 512 9384
spec 9378 8836 9385
spec 9373 8837 9386
subst 8973 8976 8795 9369 9387
refl 8858
law 9389
subst 8972 8858 8795 9388 9390
refl 8852
law 9392
subst 8971 8795 8858 9391 9393
subst 8857 8860 8843 8969 9394
+ 8849 1
= 8850 9396
refl 8848
law 9398
subst 9397 8793 8796 1052 9399
subst 8851 8852 8843 9395 9400
+ 8829 1
* 4305 9402
+ 8849 8947
= 9403 9404
* 8817 8
+ 8818 8953
= 9406 9407
all 9408
spec 74 2846 1052
spec 9409 8838 9410
spec 9405 1 9411
subst 8846 8848 8843 9401 9412
mp 8844 8845 9413
intro 9414
mp 8835 8840 9415
intro 9416
mp 8826 1052 9417
intro 9418
gen 9419
mp 8799 8815 9420
intro 9421
dne 9422
mp 8792 1052 9423
intro 9424
gen 9425
mp 8691 8783 9426
intro 9427
dne 9428
mp 8688 1052 9429
intro 9430
gen 9431
mp 378 1052 9432
intro 9433
dne 9434
intro 9435
intro 9436
intro 9437
intro 9438
gen 9439
gen 9440
gen 9441
gen 9442
mp 401 8678 9443
intro 9444
* 6750 69
= 9446 1
* 112 83
* 112 69
* 127 9449
= 9450 1
* 112 7085
* 146 148
= 1 9453
spec 9052 70 9053
refl 350
law 9456
subst 9454 350 9452 9455 9457
= 9450 6626
= 9449 1
* 17 148
= 1 9461
= 9461 1
= 9461 70
refl 7085
law 9465
subst 9464 70 8116 8240 9466
subst 9463 8621 8484 8642 9467
subst 9462 7085 8484 9468 9466
* 17 64
= 9022 1
* 1 69
= 9031 59
refl 9472
law 9474
subst 9473 69 6779 8389 9475
* 8116 5
spec 8232 5 8233
* 70 5
= 9043 8116
refl 9479
law 9481
subst 9480 70 8116 8240 9482
= 1 9043
spec 8215 5 8245
subst 9484 9479 9470 9485 9482
subst 9471 9479 9477 9483 9486
subst 9471 9477 9472 9478 9487
subst 9471 9472 8484 9476 9488
= 9449 238
refl 83
law 9491
subst 9490 59 64 8208 9492
subst 9460 9470 8484 9489 9493
subst 9460 8484 7085 9469 9494
refl 9448
law 9496
subst 9459 83 7085 9495 9497
subst 9451 9452 350 9458 9498
spec 7488 59 7491
subst 9447 9448 350 9499 9500
gen 9501
gen 9502
gen 9503
gen 9504
mp 355 9445 9505
intro 9506
spec 337 1 1052
mp 229 9508 1052
* 168 1
* 17 8113
s 9511
= 9510 9512
imp 9513 89
all 9514
imp 9515 89
s 59
* 6 9517
= 9518 341
spec 9514 9517 1052
s 64
* 193 9521
* 1 1
* 1 9523
s 9524
= 9522 9525
subst 1153 5 193 1052 1155
s 6
* 6 5
s 9529
* 9528 9530
= 9531 1
+ 9523 9524
+ 9523 9533
+ 9523 9534
+ 1 9535
+ 1 9536
+ 1 9537
+ 51 9538
+ 51 9539
* 193 193
* 193 9541
s 9542
* 6 6
* 6 9544
s 9545
= 1 9546
= 9546 1
+ 9539 51
+ 339 340
+ 339 9550
+ 339 9551
+ 5 9552
+ 5 9553
+ 5 9554
+ 51 9555
+ 9556 51
= 9557 1
+ 9538 51
+ 51 9559
+ 9555 51
+ 51 9561
= 9562 216
= 9561 1
+ 51 9537
+ 1 9565
spec 7617 9537 7619
+ 9537 51
+ 1 9568
+ 9554 51
+ 5 9570
= 9571 8
= 9570 1
+ 51 9536
+ 1 9574
spec 7617 9536 7619
+ 9536 51
+ 1 9577
+ 9553 51
+ 5 9579
= 9580 8
= 9579 1
+ 51 9535
+ 1 9583
spec 7617 9535 7619
+ 9535 51
+ 1 9586
+ 9552 51
+ 5 9588
= 9589 8
= 9588 1
+ 51 9534
+ 9523 9592
+ 339 216
+ 339 1
+ 51 9595
= 9594 9596
+ 8113 8
+ 8113 1
+ 5 9599
= 9598 9600
all 9601
spec 34 9523 1052
spec 9602 51 9603
spec 9597 9534 9604
+ 9534 51
+ 9523 9606
+ 9551 51
+ 339 9608
= 9609 9595
= 9608 1
+ 51 9533
+ 9523 9612
spec 9597 9533 9604
+ 9533 51
+ 9523 9615
+ 9550 51
+ 339 9617
= 9618 9595
= 9617 1
+ 51 9524
+ 9523 9621
spec 9597 9524 9604
+ 9524 51
+ 9523 9624
+ 340 51
+ 339 9626
= 9627 9595
+ 340 1
+ 1 340
= 9629 9630
spec 15 9524 1052
spec 9631 51 9632
refl 9625
law 9634
subst 9628 9624 9621 9633 9635
+ 9550 1
+ 339 9629
= 9637 9638
+ 8113 5
+ 9640 1
= 9641 9598
all 9642
spec 23 9523 1052
spec 9643 9524 9644
spec 9639 51 9645
subst 9620 9625 9622 9636 9646
subst 9620 9622 9612 9623 9647
refl 9616
law 9649
subst 9619 9615 9612 9648 9650
+ 9551 1
+ 339 9637
= 9652 9653
spec 9643 9533 9644
spec 9654 51 9655
subst 9611 9616 9613 9651 9656
subst 9611 9613 9592 9614 9657
refl 9607
law 9659
subst 9610 9606 9592 9658 9660
+ 9552 1
+ 339 9652
= 9662 9663
spec 9643 9534 9644
spec 9664 51 9665
subst 9591 9607 9593 9661 9666
subst 9591 9593 9583 9605 9667
refl 9587
law 9669
subst 9590 9586 9583 9668 9670
+ 9553 1
+ 5 9662
= 9672 9673
spec 22 9535 1749
spec 9674 51 9675
subst 9582 9587 9584 9671 9676
subst 9582 9584 9574 9585 9677
refl 9578
law 9679
subst 9581 9577 9574 9678 9680
+ 9554 1
+ 5 9672
= 9682 9683
spec 22 9536 1749
spec 9684 51 9685
subst 9573 9578 9575 9681 9686
subst 9573 9575 9565 9576 9687
refl 9569
law 9689
subst 9572 9568 9565 9688 9690
+ 9555 1
+ 5 9682
= 9692 9693
spec 22 9537 1749
spec 9694 51 9695
subst 9564 9569 9566 9691 9696
subst 9564 9566 9539 9567 9697
refl 9560
law 9699
subst 9563 9559 9539 9698 9700
+ 9556 1
+ 51 9692
= 9702 9703
spec 8163 9538 8164
spec 9704 51 9705
subst 9558 9560 9540 9701 9706
s 9539
= 1 9557
+ 9539 0
s 9710
+ 9556 0
s 9712
= 9713 193
add0 9539
law 9715
refl 9711
law 9717
subst 9714 9710 9539 9716 9718
addS 9539 0
law 9720
subst 9558 9711 9708 9719 9721
refl 9549
law 9723
subst 9709 9549 9708 9722 9724
= 9546 193
= 9545 1
+ 1 9523
+ 1 9728
+ 51 9729
* 216 9730
+ 5 339
+ 5 9732
+ 51 9733
* 6281 9734
= 9735 1
+ 1 9534
+ 9730 9737
+ 5 9551
+ 9734 9739
= 9740 1
+ 9729 9737
+ 51 9742
+ 9733 9739
+ 51 9744
= 9745 216
= 9744 1
+ 9728 9737
+ 1 9748
+ 9732 9739
+ 5 9750
= 9751 8
= 9750 1
+ 9523 9737
+ 1 9754
+ 339 9739
+ 5 9756
= 9757 8
+ 339 8
+ 5 9595
= 9759 9760
spec 9602 1 9603
spec 9761 9534 9762
refl 9755
law 9764
subst 9758 9754 9536 9763 9765
+ 9732 1
= 9767 9760
spec 22 9523 1749
spec 9768 9737 9769
subst 9753 9755 9537 9766 9770
refl 9749
law 9772
subst 9752 9748 9537 9771 9773
+ 9733 1
+ 5 9767
= 9775 9776
spec 22 9728 1749
spec 9777 9737 9778
subst 9747 9749 9538 9774 9779
refl 9743
law 9781
subst 9746 9742 9538 9780 9782
+ 9734 1
+ 51 9775
= 9784 9785
spec 8163 9729 8164
spec 9786 9737 9787
subst 9741 9743 9539 9783 9788
* 51 9730
* 1 9730
+ 9790 9791
* 51 9734
* 5 9734
+ 9793 9794
= 9795 1
+ 9730 9791
+ 9734 9794
= 9798 9784
= 9794 1
* 1 9729
+ 52 9801
* 5 9733
+ 6114 9803
= 9804 1
+ 1 9801
+ 5 9803
= 9807 8
= 9803 1
* 1 9728
+ 9523 9810
* 5 9732
+ 339 9812
= 9813 9595
* 5 8
+ 339 59
= 9815 9816
spec 73 1 6168
spec 9817 9523 9818
refl 9811
law 9820
subst 9814 9810 9533 9819 9821
spec 9817 9728 9818
subst 9809 9811 9534 9822 9823
refl 9806
law 9825
subst 9808 9801 9534 9824 9826
+ 1 9803
= 9804 9828
refl 9802
law 9830
subst 9829 52 1 6176 9831
subst 9805 9806 9737 9827 9832
spec 6183 9729 6184
subst 9800 9802 9737 9833 9834
refl 9797
law 9836
subst 9799 9791 9737 9835 9837
+ 1 9794
= 9795 9839
= 9793 1
* 51 9729
+ 8288 9842
* 51 9733
+ 8288 9844
= 9845 1
+ 51 9842
+ 51 9844
= 9848 216
= 9844 1
* 51 9728
+ 55 9851
* 51 9732
+ 6588 9853
= 9854 1
+ 1 9851
+ 5 9853
= 9857 8
= 9853 1
* 51 9523
+ 55 9860
* 51 339
+ 6588 9862
= 9863 1
+ 1 9860
+ 5 9862
= 9866 8
spec 56 9523 1052
refl 9865
law 9869
subst 9867 9860 9523 9868 9870
+ 1 9862
= 9863 9872
refl 9861
law 9874
subst 9873 55 1 6685 9875
subst 9864 9865 9728 9871 9876
spec 7585 1 7586
spec 7584 9523 9878
subst 9859 9861 9728 9877 9879
refl 9856
law 9881
subst 9858 9851 9728 9880 9882
+ 1 9853
= 9854 9884
refl 9852
law 9886
subst 9885 55 1 6685 9887
subst 9855 9856 9729 9883 9888
spec 7584 9728 9878
subst 9850 9852 9729 9889 9890
refl 9847
law 9892
subst 9849 9842 9729 9891 9893
+ 1 9844
= 9845 9895
refl 9843
law 9897
subst 9896 8288 51 8303 9898
subst 9846 9847 9730 9894 9899
spec 8310 9729 8311
subst 9841 9843 9730 9900 9901
refl 9792
law 9903
subst 9840 9790 9730 9902 9904
subst 9796 9797 9738 9838 9905
spec 6285 1 6286
spec 6284 9730 9907
subst 9736 9792 9738 9906 9908
subst 9736 9738 9539 9789 9909
* 216 9541
* 6281 9544
= 9912 6282
= 9544 1
* 216 216
* 6281 6281
= 9916 1
+ 216 9728
spec 8162 9728 8750
* 1 216
+ 8308 9920
* 51 6281
* 5 6281
+ 9922 9923
= 9924 1
+ 216 9920
+ 6281 9923
= 9927 8161
= 9923 1
+ 52 9523
+ 6114 339
+ 1 339
= 9931 9932
refl 9930
law 9934
subst 9933 52 1 6176 9935
spec 6183 1 6184
subst 9929 9930 9728 9936 9937
refl 9926
law 9939
subst 9928 9920 9728 9938 9940
+ 1 9923
= 9924 9942
= 9922 1
+ 8288 6588
= 9945 1
+ 51 55
+ 51 6588
= 9948 216
refl 9947
law 9950
subst 9949 55 1 6685 9951
+ 1 6588
= 9945 9953
refl 8309
law 9955
subst 9954 8288 51 8303 9956
subst 9946 9947 216 9952 9957
spec 8310 1 8311
subst 9944 8309 216 9958 9959
refl 9921
law 9961
subst 9943 8308 216 9960 9962
subst 9925 9926 9918 9941 9963
spec 6284 216 9907
subst 9917 9921 9918 9964 9965
subst 9917 9918 9730 9919 9966
* 216 193
* 6281 6
= 9969 6282
refl 9968
law 9971
subst 9970 193 216 8772 9972
* 1 6
= 9544 9974
refl 9541
law 9976
subst 9975 193 216 8772 9977
subst 9914 9968 9915 9973 9978
subst 9914 9915 9730 9967 9979
refl 9911
law 9981
subst 9913 9541 9730 9980 9982
* 1 9544
= 9545 9984
refl 9542
law 9986
subst 9985 193 216 8772 9987
subst 9727 9911 9731 9983 9988
subst 9727 9731 9539 9910 9989
refl 9543
law 9991
subst 9726 9542 9539 9990 9992
subst 9548 9708 9549 9725 9993
subst 9548 9549 9540 9707 9994
subst 9547 9543 9540 9995 9992
+ 51 216
+ 51 9728
* 9997 9998
+ 51 6281
+ 51 9732
* 10000 10001
= 10002 1
+ 1 9737
+ 51 10004
+ 9998 10005
+ 5 9739
+ 51 10007
+ 10001 10008
= 10009 1
+ 9728 10005
+ 51 10011
+ 9732 10008
+ 51 10013
= 10014 216
= 10013 1
+ 9523 10005
+ 1 10017
+ 339 10008
+ 5 10019
= 10020 8
= 10019 1
+ 9523 10004
+ 51 10023
+ 339 10007
+ 51 10025
= 10026 216
= 10025 1
spec 9761 9737 9762
subst 10028 9755 9537 9766 10029
refl 10024
law 10031
subst 10027 10023 9537 10030 10032
spec 9597 10004 9604
subst 10022 10024 9565 10033 10034
refl 10018
law 10036
subst 10021 10017 9565 10035 10037
spec 9768 10005 9769
subst 10016 10018 9566 10038 10039
subst 10016 9566 9539 9567 10040
refl 10012
law 10042
subst 10015 10011 9539 10041 10043
+ 10001 1
+ 51 9767
= 10045 10046
spec 8163 9728 8164
spec 10047 10005 10048
subst 10010 10012 9540 10044 10049
* 51 9998
* 216 9998
+ 10051 10052
* 51 10001
* 6281 10001
+ 10054 10055
= 10056 1
+ 9998 10052
+ 10001 10055
= 10059 10045
= 10055 1
+ 1 9533
+ 9998 10062
+ 5 9550
+ 10001 10064
= 10065 1
+ 9728 10062
+ 51 10067
+ 9732 10064
+ 51 10069
= 10070 216
= 10069 1
+ 9523 10062
+ 1 10073
+ 339 10064
+ 5 10075
= 10076 8
spec 9761 9533 9762
refl 10074
law 10079
subst 10077 10073 9737 10078 10080
spec 9768 10062 9769
subst 10072 10074 10004 10081 10082
refl 10068
law 10084
subst 10071 10067 10004 10083 10085
spec 10047 10062 10048
subst 10066 10068 10005 10086 10087
* 1 9998
+ 10051 10089
* 5 10001
+ 10054 10091
= 10092 1
+ 9998 10089
+ 10001 10091
= 10095 10045
= 10091 1
+ 52 9810
+ 6114 9812
= 10099 1
+ 1 9810
+ 5 9812
= 10102 8
refl 10101
law 10104
subst 10103 9810 9533 9819 10105
+ 1 9812
= 10099 10107
refl 10098
law 10109
subst 10108 52 1 6176 10110
subst 10100 10101 10062 10106 10111
spec 6183 9728 6184
subst 10097 10098 10062 10112 10113
refl 10094
law 10115
subst 10096 10089 10062 10114 10116
+ 1 10091
= 10092 10118
= 10054 1
+ 8288 9851
+ 8288 9853
= 10122 1
+ 51 9851
+ 51 9853
= 10125 216
refl 10124
law 10127
subst 10126 9851 9728 9880 10128
= 10122 9884
refl 10121
law 10131
subst 10130 8288 51 8303 10132
subst 10123 10124 9998 10129 10133
spec 8310 9728 8311
subst 10120 10121 9998 10134 10135
refl 10090
law 10137
subst 10119 10051 9998 10136 10138
subst 10093 10094 10063 10117 10139
spec 6284 9998 9907
subst 10061 10090 10063 10140 10141
subst 10061 10063 10005 10088 10142
refl 10058
law 10144
subst 10060 10052 10005 10143 10145
+ 1 10055
= 10056 10147
refl 10053
law 10149
subst 10148 10051 9998 10136 10150
subst 10057 10058 10006 10146 10151
* 10000 1
+ 55 6282
= 10153 10154
spec 6285 216 6286
spec 10155 9998 10156
subst 10003 10053 10006 10152 10157
subst 10003 10006 9540 10050 10158
* 193 1
s 10160
* 9997 10161
* 10000 9530
= 10163 10153
= 9530 1
+ 9728 51
+ 9732 51
= 10167 1
+ 51 9523
+ 1 10169
spec 7617 9523 7619
+ 9523 51
+ 1 10172
+ 339 51
+ 5 10174
= 10175 8
= 9595 9932
spec 15 9523 1052
spec 10177 51 10178
refl 10173
law 10180
subst 10176 10172 10169 10179 10181
spec 9768 51 9769
subst 10168 10173 10170 10182 10183
subst 10168 10170 9998 10171 10184
s 9728
= 1 10167
+ 9728 0
s 10188
+ 9732 0
s 10190
= 10191 193
add0 9728
law 10193
refl 10189
law 10195
subst 10192 10188 9728 10194 10196
addS 9728 0
law 10198
subst 10168 10189 10186 10197 10199
refl 10166
law 10201
subst 10187 10166 10186 10200 10202
= 9530 193
= 9529 1
* 216 1
* 6281 5
= 10207 1
+ 55 9523
+ 6588 339
= 10210 9932
refl 10209
law 10212
subst 10211 55 1 6685 10213
spec 6284 1 9907
subst 10208 10209 9728 10214 10215
= 9529 64
refl 10160
law 10218
subst 10217 193 216 8772 10219
subst 10205 10206 9728 10216 10220
refl 10161
law 10222
subst 10204 10160 9728 10221 10223
subst 10165 10186 10166 10203 10224
subst 10165 10166 9998 10185 10225
refl 10162
law 10227
subst 10164 10161 9998 10226 10228
* 1 9530
= 9531 10230
s 193
= 9528 1
+ 216 51
+ 6281 51
= 10235 1
+ 51 8754
+ 51 8724
= 10238 216
refl 10237
law 10240
subst 10239 8754 216 8756 10241
spec 8162 51 8750
subst 10236 10237 9997 10242 10243
s 216
= 1 10235
+ 216 0
s 10247
+ 6281 0
s 10249
= 10250 193
add0 216
law 10252
refl 10248
law 10254
subst 10251 10247 216 10253 10255
addS 216 0
law 10257
subst 10236 10248 10245 10256 10258
refl 10234
law 10260
subst 10246 10234 10245 10259 10261
= 9528 193
refl 10232
law 10264
subst 10263 193 216 8772 10265
subst 10233 10245 10234 10262 10266
subst 10233 10234 9997 10244 10267
* 10232 10161
refl 10269
law 10270
subst 10231 10232 9997 10268 10271
subst 9532 10162 9999 10229 10272
subst 9532 9999 9540 10159 10273
subst 9532 9540 9543 9996 10274
subst 9526 193 5 9527 10275
mp 9519 9520 10276
intro 10277
mp 9516 1052 10278
intro 10279
gen 10280
mp 196 9509 10281
intro 10282
dne 10283
intro 10284
gen 10285
mp 347 9507 10286
intro 10287
spec 198 1 1052
= 0 1
imp 10290 89
imp 229 10291
spec 189 0 1052
spec 10292 1 10293
mp 229 10294 1052
mp 10290 10295 2931
intro 10296
mp 192 10289 10297
intro 10298
gen 10299
mp 338 10288 10300
intro 10301
imp 316 89
all 10303
= 4710 17
imp 10305 89
all 10306
imp 10307 89
imp 10308 89
imp 616 10309
imp 10310 89
imp 10311 89
all 10312
imp 10313 89
* 193 5
spec 300 10315 1052
spec 10314 17 10316
imp 624 89
all 10318
imp 10319 89
spec 10318 1 1052
imp 4717 624
* 381 1
+ 10323 5
= 10324 512
imp 10325 89
all 10326
imp 10327 89
imp 10328 89
imp 3634 10329
imp 10330 89
imp 10331 4024
all 10332
= 309 519
imp 10334 89
all 10335
imp 10336 89
imp 10337 89
imp 307 10338
imp 10339 89
= 519 318
imp 10341 89
all 10342
imp 10343 89
imp 10344 89
imp 307 10345
imp 10346 89
imp 10340 10347
all 10348
all 10349
spec 329 112 1052
spec 10350 17 10351
spec 10333 5 10352
spec 10322 1 10353
mp 316 10354 1052
mp 325 10321 10355
intro 10356
mp 10320 1052 10357
intro 10358
gen 10359
mp 10304 10317 10360
intro 10361
dne 10362
gen 10363
gen 10364
gen 10365
mp 336 10302 10366
intro 10367
mp 315 1052 4849
intro 10369
dne 10370
mp 307 1052 10371
mp 313 1052 1052
intro 10373
intro 10374
mp 315 1052 10375
intro 10376
dne 10377
spec 464 1 1052
= 1 4862
subst 10380 309 127 1052 4870
subst 1906 309 318 4871 10381
mp 319 10379 10382
intro 10383
mp 466 1052 10384
intro 10385
gen 10386
mp 312 10378 10387
intro 10388
dne 10389
mp 322 10372 10390
intro 10391
intro 10392
gen 10393
gen 10394
gen 10395
gen 10396
mp 330 10368 10397
intro 10398
= 289 168
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
imp 287 10404
imp 10405 89
imp 10406 89
all 10407
imp 10408 89
imp 299 10409
all 10410
= 7 168
imp 10412 89
all 10413
imp 10414 89
+ 9510 5
= 10416 0
imp 10417 89
all 10418
imp 10419 89
imp 10420 89
imp 10415 10421
imp 10422 89
imp 10423 89
all 10424
imp 10425 89
ind 299
+ 58 0
= 10428 0
imp 10429 89
all 10430
imp 10431 89
imp 10432 89
imp 220 10433
imp 10434 89
spec 10424 0 1052
mp 220 1052 8693
* 193 0
+ 10438 0
= 10439 0
spec 10430 0 1052
* 6 0
+ 10442 0
= 10443 1
mul0 193
law 10445
add0 10438
law 10447
subst 10444 10438 0 10446 10448
mp 10440 10441 10449
intro 10450
mp 10432 10437 10451
intro 10452
mp 10435 10436 10453
intro 10454
mp 10426 10427 10455
+ 571 5
= 10457 283
imp 10458 89
all 10459
imp 10460 89
imp 10461 89
imp 7786 10462
imp 10463 89
imp 10464 89
all 10465
imp 10466 89
mp 293 1052 1052
intro 10468
intro 10469
mp 295 1052 10470
intro 10471
dne 10472
+ 4908 5
= 10474 561
imp 10475 89
all 10476
imp 10477 89
imp 10478 89
imp 7877 10479
imp 10480 89
imp 10481 89
all 10482
imp 10483 89
= 6 283
imp 10485 89
+ 2733 1
= 10487 561
imp 10488 89
all 10489
imp 10490 89
+ 571 168
= 10492 283
imp 10493 89
all 10494
imp 10495 89
imp 10496 89
imp 10491 10497
imp 10498 89
spec 10482 6 1052
imp 8723 89
+ 770 1
= 10502 5
imp 10503 89
all 10504
imp 10505 89
imp 10501 10506
imp 3347 10507
spec 210 6 1052
spec 10508 283 10509
mp 3996 10510 1052
mp 10486 10511 1052
mp 10491 1052 10512
+ 288 6
= 10514 168
spec 10494 1 1052
+ 568 168
= 10517 1
s 289
s 4892
= 10520 193
refl 10519
law 10522
subst 10521 289 17 1052 10523
addS 288 5
law 10525
subst 10518 10519 168 10524 10526
mp 10515 10516 10527
intro 10528
mp 10496 10513 10529
intro 10530
mp 10499 10500 10531
intro 10532
mp 10484 1052 10533
intro 10534
+ 571 0
= 10536 283
imp 10537 89
all 10538
imp 10539 89
imp 10540 89
imp 5649 10541
imp 10542 89
spec 10482 0 1052
spec 220 112 1052
mp 5649 1052 10545
* 283 193
+ 10547 0
= 10548 168
spec 10538 193 1052
+ 5334 0
= 10551 1
+ 288 283
= 5178 1
+ 64 1
+ 64 168
= 10555 10556
= 1 561
= 1 168
refl 6
law 10560
subst 10559 6 283 1052 10561
refl 283
law 10563
subst 10558 283 6 10562 10564
+ 58 6
refl 10566
law 10567
subst 10557 6 283 10565 10568
subst 10554 10514 168 10527 10569
mulS 283 1
law 10571
add0 10547
law 10573
subst 10552 10547 10553 10572 10574
subst 10552 10553 168 10570 10575
mp 10549 10550 10576
intro 10577
mp 10540 10546 10578
intro 10579
mp 10543 10544 10580
intro 10581
mp 10484 1052 10582
intro 10583
mp 10486 10535 10584
intro 10585
dne 10586
mp 10484 1052 10587
intro 10588
gen 10589
mp 292 10473 10590
intro 10591
dne 10592
intro 10593
mp 295 1052 5067
intro 10595
dne 10596
mp 287 10594 10597
mp 10467 1052 10598
intro 10599
gen 10600
mp 298 1052 10601
intro 10602
dne 10603
intro 10604
gen 10605
mp 10411 10456 10606
gen 10607
mp 301 10399 10608
intro 10609
= 8 283
imp 10611 89
all 10612
imp 10613 89
imp 10614 268
imp 229 10615
all 10616
imp 10617 272
imp 10618 89
imp 10619 89
imp 229 10620
imp 10621 89
imp 10622 89
all 10623
imp 10624 89
imp 280 10625
all 10626
= 8 0
imp 10628 89
all 10629
imp 10630 89
imp 10631 268
imp 229 10632
all 10633
imp 10634 200
imp 10635 89
imp 10636 89
imp 229 10637
imp 10638 89
imp 10639 89
all 10640
imp 10641 89
ind 280
= 59 168
imp 10644 89
all 10645
imp 10646 89
imp 10631 10647
imp 229 10648
all 10649
imp 102 89
imp 10650 10651
imp 10652 89
imp 10653 89
imp 220 10654
imp 10655 89
spec 10640 193 1052
= 216 0
imp 10658 89
all 10659
imp 10660 89
spec 181 0 1052
imp 108 229
imp 225 10663
all 10664
spec 125 51 1052
spec 10665 1 10666
spec 10664 0 10667
mp 229 10668 1052
mp 10631 10669 1052
mp 10661 10662 10670
intro 10671
dne 10672
intro 10673
intro 10674
gen 10675
mp 10650 1052 10676
mp 102 10677 3370
intro 10678
mp 10653 10437 10679
intro 10680
mp 10656 10657 10681
intro 10682
mp 10642 10643 10683
= 8 561
imp 10685 89
all 10686
imp 10687 89
imp 10688 268
imp 229 10689
all 10690
imp 635 89
imp 10691 10692
imp 10693 89
imp 10694 89
imp 229 10695
imp 10696 89
imp 10697 89
all 10698
imp 10699 89
* 5 168
= 216 10701
imp 10702 89
all 10703
imp 10704 89
* 17 283
= 59 10706
imp 10707 89
all 10708
imp 10709 89
imp 10614 10710
imp 229 10711
all 10712
= 113 10701
imp 10714 89
all 10715
imp 10716 89
imp 10717 89
imp 10713 10718
imp 10719 89
imp 10720 89
imp 10705 10721
imp 10722 89
spec 10698 9974 1052
= 216 168
imp 10725 89
all 10726
imp 10727 89
spec 236 1 1052
spec 235 6 10729
mp 229 10730 1052
spec 220 5 1052
mp 10728 10731 10732
mp 10705 1052 10733
imp 10559 89
= 70 112
imp 10736 89
all 10737
imp 10738 89
= 70 148
imp 10740 89
all 10741
imp 10742 89
imp 10739 10743
spec 249 1 1052
spec 248 5 10745
spec 10744 168 10746
imp 363 416
imp 229 10748
spec 10749 1 1052
mp 229 10750 1052
spec 251 17 7995
spec 209 168 5440
mp 10614 10753 1052
mp 10735 10754 1052
mp 287 10752 10755
mp 264 10751 10756
mp 268 10747 10757
mp 10710 1052 10758
intro 10759
= 64 10701
spec 10708 5 1052
= 8116 10706
subst 922 1 168 1052 2930
* 1 283
= 288 10765
spec 66 168 1052
spec 10766 5 10767
subst 10763 168 1 10764 10768
mp 10761 10762 10769
intro 10770
mp 10710 1052 10771
intro 10772
mp 10735 10760 10773
intro 10774
dne 10775
intro 10776
intro 10777
gen 10778
mp 10713 1052 10779
= 8 10701
imp 10781 89
all 10782
imp 10783 89
spec 3298 1 3299
spec 3363 9974 10785
mp 121 10786 1052
spec 259 1 1052
spec 258 6 10788
mp 10728 10789 10732
mp 10784 10787 10790
mp 10717 10780 10791
intro 10792
mp 10720 10734 10793
intro 10794
mp 10723 10724 10795
intro 10796
intro 10797
mp 121 1052 1052
intro 10799
intro 10800
mp 273 1052 10801
intro 10802
dne 10803
mp 121 10798 10804
intro 10805
mp 271 1052 1052
intro 10807
intro 10808
mp 273 1052 10809
intro 10810
dne 10811
mp 271 10806 10812
intro 10813
mp 274 1052 1052
intro 10815
intro 10816
mp 276 1052 10817
intro 10818
dne 10819
mp 274 10814 10820
intro 10821
mp 276 1052 3953
intro 10823
dne 10824
mp 229 10822 10825
intro 10826
mp 277 10827 1052
mp 10700 1052 10828
intro 10829
gen 10830
mp 279 1052 10831
intro 10832
dne 10833
intro 10834
gen 10835
mp 10627 10684 10836
gen 10837
mp 282 10610 10838
intro 10839
+ 6117 1
= 10841 69
imp 10842 89
all 10843
imp 10844 89
= 25 6117
imp 10846 89
all 10847
imp 10848 89
= 113 6969
imp 10850 89
all 10851
imp 10852 89
+ 6969 1
= 10854 5
imp 10855 89
all 10856
imp 10857 89
imp 10858 121
imp 10853 10859
spec 3364 6114 3365
spec 10860 59 10861
= 5 6114
spec 3374 6114 3375
= 1 6117
refl 6114
law 10866
subst 10865 6114 5 6140 10867
mp 10863 10864 10868
mp 10849 10862 10869
= 10854 148
imp 10871 89
all 10872
imp 10873 89
imp 229 10874
imp 7808 10875
= 147 6980
imp 10877 89
all 10878
imp 10879 89
imp 108 10880
imp 5641 10881
all 10882
= 3287 112
imp 10884 89
all 10885
imp 10886 89
* 364 17
+ 10888 1
= 10889 148
imp 10890 89
all 10891
imp 10892 89
imp 108 10893
imp 10887 10894
all 10895
all 10896
spec 157 5 1052
spec 10897 5 10898
spec 10883 51 10899
spec 10876 1 10900
mp 3988 10901 3990
mp 229 10902 1052
mp 10845 10870 10903
intro 10904
gen 10905
gen 10906
mp 260 10840 10907
intro 10908
+ 8726 1
= 10910 8724
imp 10911 89
all 10912
imp 10913 89
= 6847 18
imp 10915 89
all 10916
imp 10917 89
imp 10918 3361
all 10919
spec 166 5 1052
spec 10920 1 10921
spec 164 51 10922
= 169 8724
imp 10924 89
all 10925
imp 10926 89
= 10910 168
imp 10928 89
all 10929
imp 10930 89
+ 7132 1
= 10932 283
imp 10933 89
all 10934
imp 10935 89
= 10932 5
imp 10937 89
all 10938
imp 10939 89
imp 3347 10940
imp 10936 10941
+ 6294 1
= 10943 17
imp 10944 89
all 10945
imp 10946 89
= 10943 5
imp 10948 89
all 10949
imp 10950 89
imp 108 10951
imp 10947 10952
all 10953
spec 125 8724 1052
spec 10954 6 10955
spec 10942 8754 10956
= 8724 6
imp 8728 10940
spec 110 8724 1052
spec 10959 6 10960
subst 10559 6 6281 8743 10561
subst 8728 6281 6 10962 8725
mp 10958 10961 10963
mp 10931 10957 10964
= 7 8724
imp 10966 89
all 10967
imp 10968 89
= 665 168
imp 10970 89
all 10971
imp 10972 89
imp 186 3347
imp 10973 10974
spec 4054 193 4055
spec 10975 8754 10976
mp 173 10977 1052
= 193 8754
imp 8753 186
spec 110 193 1052
spec 10980 8754 10981
subst 8757 8754 216 8756 8770
subst 8753 216 8754 10983 8772
mp 10979 10982 10984
mp 10969 10978 10985
mp 10927 10965 10986
mp 10914 10923 10987
intro 10988
gen 10989
gen 10990
mp 253 10909 10991
intro 10992
= 6626 348
imp 10994 89
all 10995
imp 10996 89
* 112 64
= 10998 69
spec 10995 64 1052
* 127 6779
= 11001 1
* 238 5
* 6980 17
= 11004 8116
refl 11003
law 11006
subst 11005 238 17 1052 11007
= 1 11004
spec 7489 1 7490
spec 7015 5 11010
subst 11009 11003 10998 11011 11007
subst 11002 11003 69 11008 11012
mp 10999 11000 11013
intro 11014
mp 10997 1052 11015
intro 11016
gen 11017
mp 241 1052 11018
intro 11019
dne 11020
intro 11021
gen 11022
gen 11023
gen 11024
mp 250 10993 11025
intro 11026
+ 8288 1
= 11028 69
imp 11029 89
all 11030
imp 11031 89
= 216 8288
imp 11033 89
all 11034
imp 11035 89
= 11028 5
imp 11037 89
all 11038
imp 11039 89
imp 11040 229
imp 11036 11041
spec 10665 8288 10666
spec 11042 59 11043
= 51 8288
= 51 1
imp 11046 229
spec 110 51 1052
spec 11047 8288 11048
= 1 8288
refl 8288
law 11051
subst 11050 8288 51 8303 11052
mp 11045 11049 11053
mp 11036 11044 11054
= 11028 148
imp 11056 89
all 11057
imp 11058 89
imp 229 11059
imp 493 11060
= 5660 6980
imp 11062 89
all 11063
imp 11064 89
imp 108 11065
imp 359 11066
all 11067
spec 5675 5 5676
spec 11068 51 11069
spec 11061 1 11070
mp 225 11071 1052
mp 229 11072 1052
mp 11032 11055 11073
intro 11074
intro 11075
gen 11076
gen 11077
mp 237 11027 11078
intro 11079
imp 97 220
spec 175 0 1052
spec 11081 1 11082
mp 97 11083 7768
gen 11084
mp 221 11080 11085
intro 11086
spec 4054 1 4055
spec 7762 5 11088
spec 3349 1 3350
mp 108 11090 1052
mp 187 11091 1052
mp 186 11089 11092
mp 204 11093 1052
mp 4040 4041 11094
intro 11095
dne 11096
intro 11097
intro 11098
gen 11099
gen 11100
mp 215 11087 11101
intro 11102
mp 192 10289 1052
= 562 112
imp 11105 89
all 11106
imp 11107 89
spec 11106 1 1052
+ 561 5
= 11110 1
= 1 133
refl 135
law 11113
subst 11112 135 17 1052 11114
subst 5933 17 135 11115 5940
= 11110 128
+ 51 888
+ 112 193
+ 127 6
= 1 11120
= 11120 1
+ 112 216
+ 127 6281
= 11124 1
+ 51 113
+ 51 3571
= 11127 216
spec 6518 1 6519
refl 11126
law 11130
subst 11128 113 888 11129 11131
+ 127 216
+ 51 128
= 11133 11134
spec 6530 51 6531
spec 11135 1 11136
subst 11125 11126 11118 11132 11137
= 11120 128
refl 11119
law 11140
subst 11139 193 216 8772 11141
subst 11122 11123 11118 11138 11142
subst 11121 11119 11118 11143 11141
+ 6924 1
+ 6263 5
= 11146 1
+ 6263 1
= 11148 11134
spec 8163 112 8164
spec 11149 1 11150
subst 11147 11126 11118 11132 11151
= 11110 13
refl 665
law 11154
subst 11153 283 6924 7150 11155
subst 11111 11145 11118 11152 11156
subst 11111 11118 11119 11144 11157
subst 11117 193 5 9527 11158
subst 11111 135 17 11116 11159
mp 7757 11109 11160
intro 11161
mp 11108 1052 11162
intro 11163
gen 11164
mp 196 11104 11165
intro 11166
dne 11167
mp 7760 1052 11168
intro 11169
= 112 1
= 112 113
= 1 7136
refl 8729
law 11174
subst 11173 8729 17 9144 11175
subst 11172 0 1 2931 11176
subst 11171 25 5 1052 11177
mp 37 1052 11178
intro 11179
dne 11180
mp 7760 1052 11181
intro 11182
mp 192 11170 11183
intro 11184
dne 11185
mp 7760 1052 11186
intro 11187
gen 11188
mp 107 1052 11189
intro 11190
dne 11191
intro 11192
intro 11193
gen 11194
gen 11195
mp 211 11103 11196
intro 11197
imp 186 89
= 8 168
imp 11200 89
all 11201
imp 11202 89
imp 11199 11203
all 11204
imp 206 11205
all 11206
imp 97 89
imp 11208 10631
all 11209
ind 206
mp 97 1052 7768
intro 11212
dne 11213
intro 11214
gen 11215
mp 11210 11211 11216
= 25 283
imp 11218 89
all 11219
imp 11220 89
spec 175 1 1052
spec 174 17 11222
imp 10692 363
spec 11224 1 1052
= 562 6
imp 11226 89
all 11227
imp 11228 89
imp 635 11229
spec 175 17 1052
spec 11230 1 11231
mp 121 11232 1052
subst 3284 193 5 9527 11233
mp 7760 1052 11234
intro 11235
mp 272 11225 11236
mp 264 11223 11237
subst 10688 193 5 9527 11238
mp 11221 1052 11239
intro 11240
gen 11241
mp 196 11104 11242
intro 11243
dne 11244
mp 11203 1052 11245
intro 11246
spec 97 6 1052
subst 10614 0 1 2931 11248
mp 11203 1052 11249
intro 11250
mp 192 11247 11251
intro 11252
dne 11253
intro 11254
gen 11255
intro 11256
gen 11257
mp 11207 11217 11258
mp 207 11198 11259
intro 11260
= 193 0
imp 11262 89
= 6 193
imp 11264 89
all 11265
imp 11266 89
imp 11263 11267
imp 198 11268
all 11269
= 0 0
imp 11271 89
= 0 193
imp 11273 89
all 11274
imp 11275 89
imp 11272 11276
ind 198
refl 0
law 11279
mp 11271 1052 11280
intro 11281
dne 11282
intro 11283
mp 11277 11278 11284
= 193 193
spec 11265 1 1052
refl 193
law 11288
mp 11286 11287 11289
intro 11290
intro 11291
intro 11292
gen 11293
mp 11270 11285 11294
mp 199 11261 11295
intro 11296
mp 186 11089 1052
spec 110 1 1052
spec 109 5 11299
mp 922 11300 1668
mp 204 11298 11301
mp 4040 4041 11302
intro 11303
intro 11304
gen 11305
gen 11306
mp 190 11297 11307
intro 11308
nz 1
law 11310
+ 5 193
= 11312 2937
+ 1 6
= 11314 2925
= 6 0
imp 11315 11316
+ 1 168
= 11318 13
= 168 5
imp 11319 11320
all 11321
spec 46 193 1052
spec 11322 0 11323
spec 11317 5 11324
+ 17 6
= 11326 1
= 1 8729
refl 2937
law 11329
subst 11328 2937 5 8733 11330
subst 8707 5 2937 11331 1052
+ 17 6281
= 11333 1
+ 17 216
= 11335 8717
spec 6371 51 6372
spec 11336 1 11337
subst 11334 7616 8704 8715 11338
= 11326 25
refl 11312
law 11341
subst 11340 193 216 8772 11342
subst 11327 7615 8704 11339 11343
subst 11327 8704 7 8748 11344
subst 11327 7 2937 11332 11345
mp 11313 11325 11346
mp 11262 11311 11347
mp 89 1052 11348
intro 11349
gen 11350
mp 179 1052 11351
intro 11352
dne 11353
intro 11354
gen 11355
mp 182 11309 11356
intro 11357
spec 10971 1 1052
+ 283 5
= 11360 193
= 1 135
refl 25
law 11363
subst 11362 25 5 1052 11364
subst 1153 5 25 11365 1155
= 11360 1
+ 51 42
s 25
s 135
= 1 11370
= 11370 1
+ 42 51
+ 929 51
= 11374 1
+ 1 8708
spec 7617 17 7619
+ 1 8726
+ 5 7132
= 11379 8
refl 11378
law 11381
subst 11380 8726 8708 9139 11382
spec 1748 51 1750
subst 11375 11378 11376 11383 11384
subst 11375 11376 11368 11377 11385
s 42
= 1 11374
+ 42 0
s 11389
+ 929 0
s 11391
= 11392 193
add0 42
law 11394
refl 11390
law 11396
subst 11393 11389 42 11395 11397
addS 42 0
law 11399
subst 11375 11390 11387 11398 11400
refl 11373
law 11402
subst 11388 11373 11387 11401 11403
= 11370 193
spec 3779 1 3780
refl 11369
law 11407
subst 11405 25 42 11406 11408
subst 11372 11387 11373 11404 11409
subst 11372 11373 11368 11386 11410
subst 11371 11369 11368 11411 11408
+ 6924 5
= 11413 1
+ 51 135
= 11415 216
refl 8717
law 11417
subst 11416 25 42 11406 11418
= 11145 11126
spec 8163 17 8164
spec 11420 1 11421
subst 11414 8717 11368 11419 11422
= 11360 13
refl 169
law 11425
subst 11424 168 8708 9154 11426
subst 11367 8716 11368 11423 11427
subst 11367 11368 11369 11412 11428
subst 11361 25 5 11366 11429
mp 170 11359 11430
intro 11431
mp 10973 1052 11432
intro 11433
gen 11434
mp 107 1052 11435
intro 11436
dne 11437
intro 11438
gen 11439
gen 11440
mp 176 11358 11441
intro 11442
spec 130 1 1052
+ 113 5
= 11445 18
= 6847 113
= 3571 112
imp 11447 11448
= 3394 8
= 3393 5
imp 11450 11451
all 11452
spec 40 113 1052
spec 11453 17 11454
spec 11449 5 11455
+ 3571 17
= 11457 1
+ 1 929
+ 133 5
= 1 11460
= 11460 1
+ 1484 5
= 11463 1
+ 5 888
spec 32 112 6387
+ 17 3571
= 11467 25
refl 1747
law 11469
subst 11468 113 888 11129 11470
+ 1484 1
+ 17 128
= 11472 11473
spec 6022 112 6023
spec 11474 1 11475
subst 11464 1747 11465 11471 11476
subst 11464 11465 11459 11466 11477
= 11460 13
spec 6518 5 6519
refl 159
law 11481
subst 11479 135 929 11480 11482
subst 11462 1746 11459 11478 11483
subst 11461 159 11459 11484 11482
+ 888 5
+ 2374 17
= 11487 1
+ 1 135
+ 5 133
= 11490 8
refl 11489
law 11492
subst 11491 135 929 11480 11493
+ 2374 1
= 11495 6539
spec 22 112 1749
spec 11496 5 11497
subst 11488 11489 11459 11494 11498
= 11457 42
refl 11445
law 11501
subst 11500 113 888 11129 11502
subst 11458 11486 11459 11499 11503
subst 11458 11459 159 11485 11504
subst 11458 159 18 1052 11505
mp 11446 11456 11506
mp 114 11444 11507
intro 11508
mp 132 1052 11509
intro 11510
gen 11511
mp 162 1052 11512
intro 11513
dne 11514
intro 11515
gen 11516
gen 11517
gen 11518
mp 167 11443 11519
intro 11520
* 364 112
+ 11522 1
= 11523 146
imp 11524 89
all 11525
imp 11526 89
* 512 127
+ 11528 1
= 11529 11522
imp 11530 89
all 11531
imp 11532 89
+ 6755 6626
+ 11522 11534
= 11535 146
spec 11531 11534 1052
+ 6780 64
+ 11528 11538
= 11539 7273
= 1 5902
refl 475
law 11542
subst 11541 475 127 1052 11543
subst 1658 127 475 11544 1660
* 5902 5
+ 6780 11546
+ 11528 11547
* 5902 1
= 11548 11549
= 1 3571
refl 113
law 11552
subst 11551 113 17 1052 11553
subst 5933 17 113 11554 5940
= 11548 1
+ 6755 6895
+ 5946 11557
+ 64 11558
* 475 113
* 5902 3571
= 1 11561
= 11561 1
* 2067 888
+ 17 512
* 11565 2374
= 11566 1
+ 64 6755
+ 5946 6895
+ 11568 11569
+ 6779 6780
* 127 512
+ 5965 11572
+ 11571 11573
= 11574 1
+ 6755 11569
+ 64 11576
+ 6780 11573
+ 6779 11578
= 11579 6798
+ 6780 5992
+ 5965 8148
= 11581 11582
spec 9198 5946 9199
spec 11583 6895 11584
refl 11577
law 11586
subst 11580 11576 11558 11585 11587
+ 11571 1
+ 6779 8148
= 11589 11590
spec 6915 6755 6916
spec 11591 11569 11592
subst 11575 11577 11559 11588 11593
* 5 888
* 364 888
+ 11595 11596
* 17 2374
* 512 2374
+ 11598 11599
= 11600 1
+ 11568 11596
+ 11571 11599
= 11603 11589
= 11599 1
+ 6278 11522
+ 6599 11528
= 11607 1
+ 5946 11522
+ 5965 11528
= 11610 5992
spec 6606 112 6607
refl 11609
law 11613
subst 11611 11522 6895 11612 11614
+ 1 11528
= 11607 11616
refl 11606
law 11618
subst 11617 6278 5946 6608 11619
subst 11608 11609 11569 11615 11620
* 512 8
+ 6599 6605
= 11622 11623
* 519 8
* 519 5
+ 11626 9342
= 11625 11627
all 11628
spec 74 364 1052
spec 11629 1 11630
spec 11624 112 11631
subst 11605 11606 11569 11621 11632
refl 11602
law 11634
subst 11604 11596 11569 11633 11635
+ 1 11599
= 11600 11637
= 11598 1
+ 59 6755
+ 69 6780
= 11641 9018
refl 11640
law 11643
subst 11642 59 64 8208 11644
spec 6131 1 6132
spec 72 112 11646
subst 11639 11640 11568 11645 11647
refl 11597
law 11649
subst 11638 11595 11568 11648 11650
subst 11601 11602 11570 11636 11651
* 11565 1
+ 70 6605
= 11653 11654
* 135 1
+ 238 59
= 11656 11657
all 11658
spec 80 5 1052
spec 11659 364 11660
spec 11655 888 11661
subst 11567 11597 11570 11652 11662
subst 11567 11570 11559 11594 11663
* 2067 113
* 11565 3571
= 11666 11653
refl 11665
law 11668
subst 11667 113 888 11129 11669
* 1 3571
= 11561 11671
spec 6225 5 6226
refl 11560
law 11674
subst 11672 475 2067 11673 11675
subst 11563 11665 11564 11670 11676
subst 11563 11564 11559 11664 11677
subst 11562 11560 11559 11678 11675
+ 5946 6755
+ 64 11680
+ 6895 11681
+ 5965 6780
+ 6779 11683
+ 11572 11684
= 11685 1
+ 6895 11680
+ 64 11687
+ 11572 11683
+ 6779 11689
= 11690 6798
= 11689 1
+ 6895 6755
+ 5946 11693
+ 11572 6780
+ 5965 11695
= 11696 5992
+ 11572 1
+ 1 11572
= 11698 11699
spec 15 6895 1052
spec 11700 6755 11701
refl 11694
law 11703
subst 11697 11693 11557 11702 11704
+ 11572 5992
+ 5965 11698
= 11706 11707
* 364 519
+ 11709 8
+ 11709 1
+ 5 11711
= 11710 11712
all 11713
spec 34 6895 1052
spec 11714 5946 11715
spec 11708 6755 11716
subst 11692 11694 11558 11705 11717
refl 11688
law 11719
subst 11691 11687 11558 11718 11720
+ 11572 6798
+ 6779 11698
= 11722 11723
spec 11714 64 11715
spec 11724 11680 11725
subst 11686 11688 11559 11721 11726
* 475 1
+ 6755 11728
+ 6895 11729
+ 11572 11547
= 11731 11698
= 11547 1
+ 64 5946
+ 6755 11734
+ 6779 5965
+ 6780 11736
= 11737 1
+ 6755 5946
+ 64 11739
+ 6780 5965
+ 6779 11741
= 11742 6798
spec 9019 5946 9020
refl 11740
law 11745
subst 11743 11739 11680 11744 11746
+ 6780 6798
= 11748 11590
spec 9198 64 9199
spec 11749 5946 11750
subst 11738 11740 11681 11747 11751
= 11547 8148
= 11546 1
* 2067 1
* 11565 5
= 11756 1
+ 59 6278
+ 69 6599
= 11759 1
+ 64 6278
+ 6779 6599
= 11762 6798
refl 11761
law 11764
subst 11763 6278 5946 6608 11765
= 11759 6612
refl 11758
law 11768
subst 11767 59 64 8208 11769
subst 11760 11761 11734 11766 11770
spec 11655 1 11661
subst 11757 11758 11734 11771 11772
= 11546 64
refl 11728
law 11775
subst 11774 475 2067 11673 11776
subst 11754 11755 11734 11773 11777
refl 11729
law 11779
subst 11753 11728 11734 11778 11780
subst 11733 11735 11681 11752 11781
refl 11730
law 11783
subst 11732 11729 11681 11782 11784
+ 1 11547
= 11548 11786
+ 11522 11729
refl 11788
law 11789
subst 11787 11522 6895 11612 11790
subst 11556 11730 11682 11785 11791
subst 11556 11682 11559 11727 11792
subst 11556 11559 11560 11679 11793
subst 11550 113 17 11555 11794
subst 11540 475 127 11545 11795
mp 11536 11537 11796
intro 11797
mp 11533 1052 11798
intro 11799
gen 11800
mp 116 1052 11801
intro 11802
dne 11803
mp 11527 1052 11804
intro 11805
gen 11806
mp 131 1052 11807
intro 11808
dne 11809
intro 11810
intro 11811
gen 11812
gen 11813
gen 11814
gen 11815
mp 158 11521 11816
intro 11817
+ 364 112
+ 11819 1
= 11820 133
imp 11821 89
all 11822
imp 11823 89
+ 512 127
+ 11825 1
= 11826 11819
imp 11827 89
all 11828
imp 11829 89
+ 11819 8
= 11831 133
spec 11828 8 1052
+ 11825 18
= 11834 888
+ 5902 1
= 11834 11836
= 11834 1
+ 5 1551
+ 1 11839
+ 475 113
+ 5902 3571
= 1 11842
= 11842 1
+ 2067 888
+ 11565 2374
= 11846 1
+ 1 1551
+ 5 11848
spec 32 1551 6387
+ 364 888
+ 5 11851
+ 512 2374
+ 17 11853
= 11854 25
= 11853 1
+ 1 11819
+ 5 11825
= 11858 8
spec 6225 112 6226
refl 11857
law 11861
subst 11859 11819 1551 11860 11862
+ 512 8
+ 5 3484
= 11864 11865
+ 519 8
+ 5 1629
= 11867 11868
all 11869
spec 34 364 1052
spec 11870 1 11871
spec 11866 112 11872
subst 11856 11857 11848 11863 11873
refl 11852
law 11875
subst 11855 11851 11848 11874 11876
+ 11565 1
+ 17 3484
= 11878 11879
spec 6022 364 6023
spec 11880 888 11881
subst 11847 11852 11849 11877 11882
subst 11847 11849 11840 11850 11883
+ 2067 113
+ 11565 3571
= 11886 11878
refl 11885
law 11888
subst 11887 113 888 11129 11889
+ 1 3571
= 11842 11891
refl 11841
law 11893
subst 11892 475 2067 11673 11894
subst 11844 11885 11845 11890 11895
subst 11844 11845 11840 11884 11896
subst 11843 11841 11840 11897 11894
+ 1551 13
+ 1587 767
= 11900 1
+ 1 2067
+ 112 11902
+ 5 11565
+ 127 11904
= 11905 1
+ 112 2067
+ 1 11907
+ 127 11565
+ 5 11909
= 11910 8
+ 127 25
= 11912 11473
spec 6530 5 6531
spec 11913 364 11914
refl 11908
law 11916
subst 11911 11907 11839 11915 11917
spec 6540 2067 6541
subst 11906 11908 11840 11918 11919
+ 364 13
+ 112 11921
+ 512 767
+ 127 11923
= 11924 128
= 11923 1
+ 1 475
+ 5 5902
= 11928 8
refl 11927
law 11930
subst 11929 475 2067 11673 11931
spec 11866 5 11872
subst 11926 11927 11902 11932 11933
refl 11922
law 11935
subst 11925 11921 11902 11934 11936
+ 1587 1
+ 127 3484
= 11938 11939
+ 475 1
= 11941 6527
all 11942
spec 23 112 1052
spec 11943 364 11944
spec 11940 13 11945
subst 11901 11922 11903 11937 11946
subst 11901 11903 11840 11920 11947
+ 1551 8
+ 1587 18
= 11950 11938
refl 11949
law 11952
subst 11951 8 13 6330 11953
+ 1 18
= 11834 11955
refl 11831
law 11957
subst 11956 11819 1551 11860 11958
subst 11838 11949 11899 11954 11959
subst 11838 11899 11840 11948 11960
subst 11838 11840 11841 11898 11961
subst 11837 113 17 11555 11962
subst 11835 475 127 11545 11963
mp 11832 11833 11964
intro 11965
mp 11830 1052 11966
intro 11967
gen 11968
mp 116 1052 11969
intro 11970
dne 11971
mp 11824 1052 11972
intro 11973
gen 11974
mp 131 1052 11975
intro 11976
dne 11977
intro 11978
intro 11979
gen 11980
gen 11981
gen 11982
gen 11983
mp 145 11818 11984
intro 11985
= 6538 17
spec 10885 8 1052
+ 364 18
= 11989 1
= 11989 13
= 1 3393
subst 11992 3571 112 1052 3578
subst 1670 112 3571 11993 1672
+ 1 2374
+ 3393 5
= 1 11996
= 11996 1
+ 3776 5
= 11999 1
+ 5 1666
spec 32 127 6387
+ 17 475
= 12003 25
spec 6295 1 6296
refl 6539
law 12006
subst 12004 128 1666 12005 12007
+ 3776 1
+ 17 3287
= 12009 12010
spec 6022 127 6023
spec 12011 1 12012
subst 12000 6539 12001 12008 12013
subst 12000 12001 11995 12002 12014
= 11996 13
spec 6295 5 6296
refl 6847
law 12018
subst 12016 3571 2374 12017 12019
subst 11998 11495 11995 12015 12020
subst 11997 6847 11995 12021 12019
+ 127 13
+ 364 767
= 12024 1
+ 5 3393
= 12026 8
refl 11891
law 12028
subst 12027 3571 2374 12017 12029
all 11866
spec 34 127 1052
spec 12031 1 12032
spec 6529 5 12033
subst 12025 11891 11995 12030 12034
= 11989 3287
refl 6538
law 12037
subst 12036 8 13 6330 12038
subst 11990 12023 11995 12035 12039
subst 11990 11995 6847 12022 12040
subst 11991 3571 112 11994 12041
subst 11990 113 17 11555 12042
mp 11987 11988 12043
intro 12044
mp 10887 1052 12045
intro 12046
gen 12047
mp 116 1052 12048
intro 12049
dne 12050
mp 3361 1052 12051
intro 12052
gen 12053
mp 116 1052 12054
intro 12055
dne 12056
intro 12057
intro 12058
gen 12059
gen 12060
gen 12061
mp 126 11986 12062
intro 12063
= 2937 1
spec 106 0 1052
= 8729 1
subst 12067 5 1 1052 8733
mp 12065 12066 12068
intro 12069
intro 12070
gen 12071
gen 12072
mp 111 12064 12073
intro 12074
= 8754 193
spec 100 51 1052
= 1 6
subst 12078 193 216 8772 11289
subst 8758 216 193 12079 8756
mp 12076 12077 12080
intro 12081
gen 12082
mp 103 12075 12083
intro 12084
spec 95 1 1052
spec 3 1 1052
mp 3 12086 12087
intro 12088
gen 12089
mp 98 12085 12090
intro 12091
= 2925 1
spec 90 0 1052
mp 12093 12094 8762
intro 12095
gen 12096
mp 93 12092 12097
intro 12098
* 69 193
* 5 193
* 17 12101
= 12100 12102
imp 84 12103
all 12104
* 59 0
* 1 0
* 5 12107
= 12106 12108
ind 84
* 69 0
= 12111 1
* 5 0
* 17 0
= 12114 70
= 1 12113
mul0 1
law 12117
refl 12107
law 12119
subst 12116 12107 0 12118 12120
refl 12113
law 12122
subst 12115 0 12107 12121 12123
= 1 12114
mul0 5
law 12126
subst 12125 12113 0 12127 12123
subst 10290 12113 12108 12124 12128
mul0 59
law 12130
subst 12112 0 12108 12129 12131
mp 12109 12110 12132
* 348 6
= 12134 1
+ 82 69
* 348 5
+ 12137 348
= 12138 1
+ 83 69
+ 9449 348
= 12141 1
+ 59 5
* 17 12143
+ 69 17
* 112 12145
= 12146 238
* 17 6
= 1 12148
mulS 5 1
law 12150
refl 12101
law 12152
subst 12149 12101 12143 12151 12153
refl 12144
law 12155
subst 12147 12143 12101 12154 12156
= 1 12146
+ 69 1
* 112 12159
+ 9449 238
= 12160 12161
spec 6983 59 6984
spec 12162 5 12163
subst 12158 12144 12140 12164 12156
subst 12142 12144 12102 12157 12165
= 12138 8513
refl 12136
law 12168
subst 12167 82 83 1052 12169
subst 12139 12140 12102 12166 12170
mulS 69 1
law 12172
subst 12135 12136 12102 12171 12173
intro 12174
gen 12175
mp 12105 12133 12176
gen 12177
gen 12178
mp 87 12099 12179
intro 12180
+ 112 17
* 12182 5
= 12183 1
* 1 18
* 5 12182
= 12186 1
+ 8116 64
+ 6755 6779
= 12189 1
+ 70 64
+ 148 6779
+ 148 1
= 12192 12193
spec 66 1 1052
spec 65 5 12195
refl 12191
law 12197
subst 12194 64 59 12196 12198
+ 1 6779
= 12189 12200
spec 65 17 12195
refl 12188
law 12203
subst 12201 8116 70 12202 12204
subst 12190 12191 77 12199 12205
* 5 113
+ 6755 59
= 12207 12208
spec 73 17 6168
spec 12209 5 12210
subst 12187 12188 77 12206 12211
* 12182 1
* 1 12182
= 12213 12214
spec 66 18 1052
spec 12215 1 12216
subst 12184 12185 77 12212 12217
gen 12218
gen 12219
gen 12220
mp 81 12181 12221
intro 12222
* 17 11312
* 17 193
+ 69 12225
= 12224 12226
imp 72 12227
all 12228
* 5 2925
+ 59 12113
= 12230 12231
ind 72
* 17 2937
= 12234 1
= 69 1
+ 59 0
+ 69 0
= 12238 12159
refl 12237
law 12240
subst 12239 0 12113 12128 12241
= 1 12238
add0 59
law 12244
subst 12243 12237 59 12245 12241
subst 12236 12237 12231 12242 12246
= 12234 70
refl 12230
law 12249
subst 12248 2925 1 8762 12250
subst 12235 59 12231 12247 12251
mp 12232 12233 12252
* 112 11326
= 12254 1
* 17 9
s 18
* 112 12257
= 12258 1
+ 68 17
* 112 18
+ 12261 112
= 12262 1
+ 71 17
+ 348 148
+ 12265 112
= 12266 1
+ 70 17
+ 69 12268
+ 148 112
+ 348 12270
+ 348 1
= 12271 12272
* 112 6
= 1 12274
mulS 17 1
law 12276
refl 12225
law 12278
subst 12275 12225 12268 12277 12279
refl 12269
law 12281
subst 12273 12268 12225 12280 12282
+ 12265 1
+ 348 12193
= 12284 12285
+ 6750 5
+ 12287 1
+ 6750 8
= 12288 12289
all 12290
spec 23 69 1052
spec 12291 70 12292
spec 12286 17 12293
subst 12267 12269 12226 12283 12294
= 12262 888
refl 12260
law 12297
subst 12296 68 71 1052 12298
subst 12263 12264 12226 12295 12299
mulS 17 8
law 12301
subst 12259 12260 12226 12300 12302
= 12254 238
addS 5 1
law 12305
refl 12224
law 12307
subst 12304 11312 9 12306 12308
subst 12255 12256 12226 12303 12309
intro 12310
gen 12311
mp 12229 12253 12312
gen 12313
gen 12314
mp 75 12223 12315
intro 12316
= 12101 10315
imp 65 12318
all 12319
= 12107 48
ind 65
= 12113 1
* 0 5
= 1 12324
spec 49 1 1052
refl 48
law 12327
subst 12325 48 0 12326 12328
subst 12323 0 48 12329 12118
mp 12321 12322 12330
= 12148 1
= 12145 1
+ 64 5
* 6 17
= 1 12335
spec 62 1 1052
spec 61 5 12337
refl 10315
law 12339
subst 12336 10315 12334 12338 12340
= 12145 42
refl 12143
law 12343
subst 12342 59 64 1052 12344
subst 12333 12334 10315 12341 12345
subst 12332 12143 10315 12346 12151
intro 12347
gen 12348
mp 12320 12331 12349
gen 12350
mp 67 12317 12351
intro 12352
* 6 193
+ 12101 193
= 12354 12355
imp 61 12356
all 12357
+ 12107 0
= 10438 12359
ind 61
= 10442 1
+ 12113 0
= 1 12363
add0 12107
law 12365
refl 12359
law 12367
subst 12364 12359 12107 12366 12368
subst 10290 12107 12359 12369 12121
subst 12362 0 12359 12370 10446
mp 12360 12361 12371
* 168 6
= 12373 1
+ 8983 168
= 12375 1
+ 60 6
+ 69 5
+ 12378 168
= 12379 1
+ 60 5
s 12381
+ 12378 17
s 12383
= 12384 1
+ 12143 1
s 12386
+ 12145 5
s 12388
= 12389 1
+ 12143 193
+ 12145 6
= 12392 11314
refl 12391
law 12394
subst 12393 12143 12101 12154 12395
= 1 12392
addS 12143 1
law 12398
subst 12397 12391 12387 12399 12395
subst 12390 12391 12355 12396 12400
= 12384 193
+ 12378 1
+ 12159 5
= 12403 12404
+ 445 1
+ 12272 5
= 12406 12407
all 12408
spec 29 59 1052
spec 12409 1 12410
spec 12405 5 12411
refl 12382
law 12413
subst 12402 12381 12386 12412 12414
subst 12385 12387 12355 12401 12415
addS 60 5
law 12417
subst 12380 12382 12355 12416 12418
= 12375 11318
subst 12420 58 60 1052 10568
subst 12376 12377 12355 12419 12421
mulS 6 1
law 12423
subst 12374 10566 12355 12422 12424
intro 12425
gen 12426
mp 12358 12372 12427
gen 12428
mp 63 12353 12429
intro 12430
* 51 193
= 12432 193
imp 56 12433
all 12434
* 51 0
= 12436 0
ind 56
mul0 51
law 12439
mp 12437 12438 12440
* 51 6
= 12442 1
+ 55 51
+ 6588 51
= 12445 1
+ 55 0
s 12447
+ 6588 0
s 12449
= 12450 1
s 55
s 6588
= 12453 193
refl 12452
law 12455
subst 12454 55 1 1052 12456
= 12450 193
add0 55
law 12459
refl 12448
law 12461
subst 12458 12447 55 12460 12462
subst 12451 12452 193 12457 12463
addS 55 0
law 12465
subst 12446 12448 193 12464 12466
mulS 51 1
law 12468
subst 12443 12444 193 12467 12469
intro 12470
gen 12471
mp 12435 12441 12472
mp 57 12431 12473
intro 12474
= 6114 1
+ 12107 1
+ 12113 5
= 12478 1
= 12478 13
refl 12477
law 12481
subst 12480 12107 0 12118 12482
subst 12479 2 1 12087 12483
mulS 1 0
law 12485
subst 12476 12477 1 12484 12486
gen 12487
mp 54 12475 12488
intro 12489
* 0 193
= 12491 0
imp 49 12492
all 12493
* 0 0
= 12495 0
ind 49
mul0 0
law 12498
mp 12496 12497 12499
* 0 6
= 12501 1
+ 48 0
+ 12324 0
= 12504 1
add0 48
law 12506
subst 12505 48 0 1052 12507
mulS 0 1
law 12509
subst 12502 12503 0 12508 12510
intro 12511
gen 12512
mp 12494 12500 12513
mp 50 12490 12514
intro 12515
= 113 25
imp 12517 1650
= 128 8
= 127 5
imp 12519 12520
all 12521
spec 40 17 1052
spec 12522 5 12523
spec 12518 1 12524
= 135 1
= 929 1
spec 14 5 8755
subst 12527 13 8 12528 1052
subst 12526 42 8 12529 11406
mp 36 12525 12530
intro 12531
gen 12532
gen 12533
gen 12534
mp 47 12516 12535
intro 12536
+ 17 193
= 12538 11312
imp 12539 37
imp 38 12540
all 12541
= 2937 2925
imp 12543 104
ind 38
subst 12067 2925 1 8762 1052
subst 1356 2937 1 12546 11331
intro 12547
mp 12544 12545 12548
= 11369 9
inj 25 8
law 12551
+ 112 6
= 12553 1
subst 12554 11312 9 12306 1052
= 1 12553
addS 17 1
law 12557
refl 12538
law 12559
subst 12556 12538 11369 12558 12560
subst 11372 12538 9 12555 12561
mp 12550 12552 12562
mp 36 1052 12563
intro 12564
intro 12565
gen 12566
mp 12542 12549 12567
gen 12568
gen 12569
mp 41 12537 12570
intro 12571
+ 112 18
= 12573 1
+ 12182 5
= 12575 1
+ 767 1
+ 17 112
+ 12578 1
= 12579 6825
spec 6022 17 6023
spec 12580 1 12581
= 12575 13
spec 3779 5 3780
refl 19
law 12585
subst 12583 18 767 12584 12586
subst 12576 12577 31 12582 12587
= 1 12575
+ 12182 1
= 12590 6824
spec 6849 5 6850
spec 12591 1 12592
subst 12589 19 20 12593 12586
subst 12574 19 31 12588 12594
gen 12595
gen 12596
gen 12597
mp 35 12572 12598
intro 12599
+ 17 13
+ 135 17
= 1 12602
spec 6849 1 6850
spec 6021 5 12604
refl 26
law 12606
subst 12603 26 12601 12605 12607
= 12573 113
refl 20
law 12610
subst 12609 8 13 6330 12611
subst 12574 12601 26 12608 12612
subst 12576 20 26 12613 12593
gen 12614
gen 12615
gen 12616
mp 30 12600 12617
intro 12618
+ 18 193
+ 17 11312
= 12620 12621
imp 21 12622
all 12623
+ 8 0
+ 5 2925
= 12625 12626
ind 21
+ 18 0
= 12629 1
= 18 25
= 1 2937
refl 2925
law 12633
subst 12632 2925 1 8762 12634
refl 8
law 12636
subst 12631 1 2925 12635 12637
add0 8
law 12639
subst 12630 8 12626 12638 12640
mp 12627 12628 12641
+ 12182 6
= 12643 1
s 19
s 12575
= 12646 1
s 20
s 12573
= 12649 1
+ 17 9
+ 112 12257
= 12652 113
= 1 11326
subst 12654 11312 9 12306 11342
refl 12651
law 12656
subst 12653 9 11312 12655 12657
= 1 12652
addS 17 8
law 12660
subst 12659 12651 12648 12661 12657
subst 12650 12651 12621 12658 12662
= 12646 193
refl 12645
law 12665
subst 12664 19 20 1052 12666
subst 12647 12648 12621 12663 12667
addS 18 1
law 12669
subst 12644 12645 12621 12668 12670
intro 12671
gen 12672
mp 12624 12642 12673
gen 12674
gen 12675
mp 24 12619 12676
intro 12677
= 11312 8699
imp 14 12679
all 12680
= 2925 2
ind 14
+ 0 5
= 1 12684
refl 2
law 12686
subst 12685 2 1 12087 12687
subst 12065 1 2 12688 8762
mp 12682 12683 12689
= 12257 1
s 13
= 1 8702
spec 11 1 1052
spec 10 5 12694
subst 12693 8699 12692 12695 8774
= 12257 193
refl 9
law 12698
subst 12697 8 13 1052 12699
subst 12691 12692 8699 12696 12700
subst 11327 9 8699 12701 12306
intro 12702
gen 12703
mp 12681 12690 12704
gen 12705
mp 16 12678 12706
intro 12707
+ 6 193
s 11312
= 12709 12710
imp 10 12711
all 12712
+ 193 0
= 12714 8759
ind 10
+ 6 0
= 12717 1
subst 11264 1 2925 12635 11289
add0 193
law 12720
subst 12718 193 8759 12719 12721
mp 12715 12716 12722
+ 168 6
= 12724 1
s 7
s 8705
= 12727 1
s 9
s 12257
= 12730 193
refl 12729
law 12732
subst 12731 9 11312 12655 12733
= 12727 193
refl 12726
law 12736
subst 12735 7 9 1052 12737
subst 12728 12729 12710 12734 12738
addS 6 1
law 12740
subst 12725 12726 12710 12739 12741
intro 12742
gen 12743
mp 12713 12723 12744
gen 12745
mp 12 12708 12746
intro 12747
+ 0 193
= 12749 193
imp 3 12750
all 12751
+ 0 0
= 12753 0
ind 3
mp 12754 12755 2933
+ 0 6
= 12757 1
s 2
s 12684
= 12760 193
refl 12759
law 12762
subst 12761 2 1 1052 12763
addS 0 1
law 12765
subst 12758 12759 193 12764 12766
intro 12767
gen 12768
mp 12752 12756 12769
mp 4 12748 12770"
open RangePA.ReplayBlock
theorem goalOk : allowed RangePA.Theory.pa target := by decide +kernel
noncomputable def part0 := take RangePA.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take RangePA.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take RangePA.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take RangePA.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take RangePA.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take RangePA.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take RangePA.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take RangePA.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done RangePA.Theory.pa target part7.rest := by decide +kernel
theorem verified : RangePA.accept RangePA.Theory.pa target certificate := 
  finish RangePA.Theory.pa target certificate goalOk
    (link RangePA.Theory.pa target (start certificate) 23 result0
    (link RangePA.Theory.pa target part0.rest 14 result1
    (link RangePA.Theory.pa target part1.rest 5 result2
    (link RangePA.Theory.pa target part2.rest 2 result3
    (link RangePA.Theory.pa target part3.rest 2 result4
    (link RangePA.Theory.pa target part4.rest 1 result5
    (link RangePA.Theory.pa target part5.rest 5 result6
    (link RangePA.Theory.pa target part6.rest 6 result7 bodyOk))))))))
theorem exportedNegative :
    (((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) + (n13 + n12))) → False)) → False) → False)) → False))))))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n5))) → False)) → False) → (((∀ n14 : Nat, ((n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n7))) → False)) → False) → (((∀ n14 : Nat, ((n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n7))) → False)) → False) → (((∀ n14 : Nat, ((n6 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n7))) + (n13 + n12))) → False)) → False) → False)) → False))))))) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n5))) → False)) → False) → (((∀ n14 : Nat, ((n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n13)) → False)) → False) → False)) → False) → ((((n11 = n9) → (n12 = (n13 + n10))) → ((((n11 = n9) → False) → (n12 = n13)) → False)) → False))))))) → (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, (((n11 + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n7))) → False)) → False) → (((∀ n14 : Nat, ((n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((n11 + n14) = n9) → False)) → False) → (n13 = n12)) → ((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = n11) → False)) → False) → (n13 = (n12 + n10))) → False)) → False))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + 0)) → False)) → False) → False)) → False))) → (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)) → False)) → False) → False)) → False) → (n6 = 0))))))))))))) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((n0 + n2) = (Nat.succ n1)) → False)) → False) → (((n0 = (Nat.succ n1)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False))) → (((((n0 = (Nat.succ n1)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False)) → ((∀ n2 : Nat, (((n0 + n2) = (Nat.succ n1)) → False)) → False)) → False)) → False))) → False)) → False) :=
  RangePA.export_negative verified RangePA.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) + (n13 + n12))))))))))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n5)))) ∧ (∃ n14 : Nat, (n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n7)))) ∧ (∃ n14 : Nat, (n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n7)))) ∧ (∃ n14 : Nat, (n6 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n7))) + (n13 + n12))))))))))) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n5)))) ∧ (∃ n14 : Nat, (n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n13)))) → (((n11 = n9) → (n12 = (n13 + n10))) ∧ (((n11 = n9) → False) → (n12 = n13))))))))) → (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, ((n11 + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n7)))) ∧ (∃ n14 : Nat, (n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)))) → (((∃ n14 : Nat, ((n11 + n14) = n9)) → (n13 = n12)) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = n11)) → (n13 = (n12 + n10)))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))))))))))) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → ((∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + 0)))))) → (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, ((n5 + n7) = n4)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)))) → (n6 = 0))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, ((n0 + n2) = (Nat.succ n1))) → (((n0 = (Nat.succ n1)) → False) → (∃ n2 : Nat, ((n0 + n2) = n1)))) ∧ ((((n0 = (Nat.succ n1)) → False) → (∃ n2 : Nat, ((n0 + n2) = n1))) → (∃ n2 : Nat, ((n0 + n2) = (Nat.succ n1)))))))) :=
  RangePA.export_correct verified RangePA.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end RangePAReplay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace RangePAReplay
open RangePA

theorem paProof :
    target.scoped 0 0 ∧ target.firstOrder ∧ Derives .pa [] target :=
  (accept_iff (m := .pa) (p := target)).mp ⟨certificate, verified⟩

theorem paSound (ρ : Env) : Holds ρ target :=
  accept_sound verified ρ

theorem paConsistent : ¬ Derives .pa [] .bot :=
  consistent .pa

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent

open Lean in
run_cmd do
  for n in [``verified, ``paProof, ``paSound, ``paConsistent] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"

end RangePAReplay
