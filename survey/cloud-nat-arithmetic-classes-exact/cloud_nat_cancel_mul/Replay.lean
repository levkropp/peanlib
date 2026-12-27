-- Self-contained Peanis certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace Peanis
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

end Peanis



namespace Peanis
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

end Peanis



namespace Peanis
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

end Peanis



namespace Peanis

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

end Peanis



namespace Peanis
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

end Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``Peanis.Term.var
  | "z" => some ``Peanis.Term.zero
  | "s" => some ``Peanis.Term.succ
  | "+" => some ``Peanis.Term.add
  | "*" => some ``Peanis.Term.mul
  | "bot" => some ``Peanis.Form.bot
  | "=" => some ``Peanis.Form.eq
  | "in" => some ``Peanis.Form.mem
  | "imp" => some ``Peanis.Form.imp
  | "all" => some ``Peanis.Form.allN
  | "allS" => some ``Peanis.Form.allS
  | "refl" => some ``Peanis.Law.refl
  | "inj" => some ``Peanis.Law.injective
  | "nz" => some ``Peanis.Law.nonzero
  | "add0" => some ``Peanis.Law.addZero
  | "addS" => some ``Peanis.Law.addSucc
  | "mul0" => some ``Peanis.Law.mulZero
  | "mulS" => some ``Peanis.Law.mulSucc
  | "?" => some ``Peanis.Proof.hole
  | "hyp" => some ``Peanis.Proof.hyp
  | "law" => some ``Peanis.Proof.law
  | "intro" => some ``Peanis.Proof.intro
  | "mp" => some ``Peanis.Proof.app
  | "dne" => some ``Peanis.Proof.dne
  | "gen" => some ``Peanis.Proof.genN
  | "genS" => some ``Peanis.Proof.genS
  | "spec" => some ``Peanis.Proof.specN
  | "specS" => some ``Peanis.Proof.specS
  | "subst" => some ``Peanis.Proof.subst
  | "ind" => some ``Peanis.Proof.ind
  | "comp" => some ``Peanis.Proof.comp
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

end Peanis.Export


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n0
z
= 0 1
bot
imp 2 3
v n2
* 5 0
v n1
* 7 0
= 6 8
= 5 7
imp 9 10
imp 4 11
all 12
all 13
all 14"
noncomputable def certificate : Peanis.Proof :=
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
= 2 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 25 5
imp 94 89
all 95
imp 96 89
s 17
+ 98 1
= 99 6
imp 100 89
all 101
imp 102 89
imp 97 103
all 104
all 105
= 1 0
imp 107 89
s 1
= 5 109
imp 110 89
all 111
imp 112 89
imp 108 113
all 114
imp 97 89
= 8 17
imp 117 89
all 118
imp 119 89
imp 116 120
all 121
all 122
= 8 0
imp 124 107
all 125
all 126
v n3
+ 128 1
= 129 17
imp 130 89
all 131
imp 132 89
* 17 109
* 5 109
= 134 135
imp 136 37
imp 133 137
all 138
all 139
all 140
all 137
all 142
all 143
hyp
spec 114 1 145
mp 108 146 145
= 128 17
* 128 109
= 149 134
v n4
* 151 109
= 152 149
= 151 128
imp 153 154
v n5
* 156 109
= 157 135
= 156 5
imp 158 159
all 160
spec 143 128 145
spec 161 17 162
spec 155 1 163
* 151 1
* 128 1
= 165 166
subst 167 5 109 145 145
mp 150 164 168
mp 148 145 169
intro 170
gen 171
mp 112 147 172
intro 173
dne 174
intro 175
intro 176
gen 177
gen 178
gen 179
intro 180
imp 133 89
= 1 17
= 135 134
= 25 128
imp 185 89
all 186
imp 187 89
= 129 151
imp 189 89
all 190
imp 191 89
= 134 149
= 17 128
imp 193 194
imp 192 195
+ 151 1
= 197 17
imp 198 89
all 199
imp 200 89
= 149 135
= 128 5
imp 202 203
imp 201 204
all 205
spec 140 5 145
spec 206 17 207
spec 196 1 208
= 197 5
imp 210 89
all 211
imp 212 89
imp 213 89
= 8 151
imp 215 89
all 216
imp 217 89
imp 214 218
spec 122 17 145
spec 219 5 220
mp 182 221 145
mp 188 209 222
* 128 6
= 1 224
refl 134
law 226
subst 225 134 135 145 227
mp 184 223 228
refl 5
law 230
subst 183 5 17 229 231
mp 37 145 232
intro 233
= 197 128
imp 235 89
all 236
imp 237 89
imp 150 148
imp 238 239
+ 156 1
= 241 17
imp 242 89
all 243
imp 244 89
= 152 135
= 151 5
imp 246 247
imp 245 248
all 249
spec 140 17 145
spec 250 5 251
spec 240 1 252
mp 133 253 145
mp 136 254 145
mp 37 145 255
intro 256
mp 182 234 257
intro 258
dne 259
intro 260
gen 261
gen 262
gen 263
mp 144 181 264
intro 265
* 1 6
= 267 0
= 151 1
= 151 197
= 1 5
refl 1
law 272
subst 271 1 0 145 273
+ 151 0
= 1 275
+ 128 0
add0 128
law 278
refl 277
law 280
subst 276 277 128 279 281
subst 270 0 1 274 282
subst 269 129 17 145 283
intro 284
+ 64 1
= 286 0
* 5 17
+ 288 1
= 289 0
imp 290 107
spec 126 64 145
spec 291 1 292
+ 288 5
= 294 1
* 5 98
= 1 296
mulS 1 5
law 298
refl 267
law 300
subst 297 267 286 299 301
subst 295 267 0 145 302
mp 287 293 303
mp 107 285 304
intro 305
+ 224 267
+ 224 0
= 307 308
+ 1 296
+ 1 0
= 310 311
= 296 0
imp 312 313
s 128
* 17 315
+ 1 316
= 317 13
= 316 5
imp 318 319
all 320
spec 46 267 145
spec 321 0 322
spec 314 224 323
* 151 98
+ 325 296
= 326 1
* 129 6
+ 151 5
* 329 98
= 330 1
* 17 6
* 128 98
= 333 1
+ 325 0
= 1 335
add0 224
law 337
refl 308
law 339
subst 336 308 224 338 340
= 1 325
refl 224
law 343
subst 342 224 332 145 344
subst 334 224 308 341 345
* 1 98
= 330 347
refl 328
law 349
subst 348 129 17 145 350
subst 331 332 308 346 351
* 5 128
+ 353 128
+ 64 354
+ 1 355
= 1 330
+ 1 128
+ 51 5
* 358 359
+ 5 151
+ 51 17
* 361 362
= 363 1
+ 1 64
+ 365 354
+ 5 288
+ 367 1
+ 5 289
= 368 369
spec 23 1 145
spec 22 64 371
spec 370 354 372
* 1 359
* 128 359
+ 374 375
* 5 362
* 151 362
+ 377 378
= 379 1
+ 365 375
+ 367 378
= 382 368
= 378 1
+ 128 353
+ 1 151
= 197 386
spec 15 128 145
spec 387 353 388
* 128 51
* 128 5
+ 390 391
* 151 51
* 151 17
+ 393 394
= 395 1
+ 128 391
+ 151 394
= 398 197
* 1 151
= 165 400
spec 66 128 145
spec 401 5 402
refl 397
law 404
subst 399 391 353 403 405
+ 1 394
= 395 407
spec 53 128 145
refl 392
law 410
subst 408 390 128 409 411
subst 396 397 385 406 412
+ 51 1
* 151 414
+ 393 165
= 415 416
* 156 8
* 156 5
* 156 1
+ 419 420
= 418 421
all 422
spec 74 128 145
spec 423 51 424
spec 417 5 425
subst 384 392 385 413 426
subst 384 385 354 389 427
refl 381
law 429
subst 383 375 354 428 430
+ 1 378
= 379 432
= 377 1
+ 52 64
* 5 51
+ 436 288
+ 1 288
= 437 438
spec 53 1 145
refl 435
law 441
subst 439 52 1 440 442
* 5 414
+ 436 59
= 444 445
spec 74 1 145
spec 73 51 447
spec 446 5 448
subst 434 435 365 443 449
refl 376
law 451
subst 433 374 365 450 452
subst 380 381 366 431 453
* 361 1
+ 59 165
= 455 456
spec 80 1 145
spec 79 128 458
spec 457 359 459
subst 364 376 366 454 460
subst 364 366 356 373 461
* 358 6
* 361 98
= 464 455
= 98 1
+ 5 51
= 25 42
spec 15 5 145
spec 468 51 469
+ 17 51
= 1 471
= 471 1
+ 5 0
s 474
+ 17 0
s 476
= 477 109
add0 5
law 479
refl 475
law 481
subst 478 474 5 480 482
addS 5 0
law 484
subst 473 475 6 483 485
refl 467
law 487
subst 472 467 6 486 488
subst 466 467 359 470 489
refl 463
law 491
subst 465 6 359 490 492
spec 387 1 388
subst 348 129 358 494 350
subst 331 463 360 493 495
subst 331 360 356 462 496
subst 357 328 356 497 350
+ 354 365
* 17 151
+ 500 151
+ 501 367
= 502 1
+ 64 128
+ 1 504
+ 353 505
+ 288 151
+ 5 507
+ 500 508
= 509 1
+ 353 504
+ 1 511
+ 500 507
+ 5 513
= 514 8
+ 500 289
+ 500 1
+ 288 517
= 516 518
* 128 156
+ 520 8
+ 520 1
+ 5 522
= 521 523
all 524
spec 34 353 145
spec 525 64 526
spec 519 128 527
refl 512
law 529
subst 515 511 355 528 530
+ 500 8
+ 5 517
= 532 533
spec 525 1 526
spec 534 504 535
subst 510 512 356 531 536
+ 128 365
+ 353 538
+ 151 367
+ 500 540
= 541 517
= 540 1
+ 128 64
+ 1 544
+ 151 288
+ 5 546
= 547 8
spec 387 64 388
refl 545
law 550
subst 548 544 504 549 551
+ 151 8
+ 5 197
= 553 554
+ 156 8
+ 5 241
= 556 557
all 558
spec 34 128 145
spec 559 1 560
spec 555 64 561
subst 543 545 505 552 562
refl 539
law 564
subst 542 538 505 563 565
+ 501 1
+ 500 197
= 567 568
+ 520 5
+ 570 1
= 571 521
all 572
spec 23 353 145
spec 573 128 574
spec 569 365 575
subst 503 539 506 566 576
subst 503 506 356 537 577
+ 354 267
+ 501 296
= 580 567
= 296 1
= 296 59
subst 583 6 359 490 301
subst 582 374 365 450 584
refl 579
law 586
subst 581 267 365 585 587
= 326 310
= 325 1
= 325 165
subst 591 6 359 490 344
subst 590 375 354 428 592
refl 307
law 594
subst 589 224 354 593 595
subst 327 579 499 588 596
subst 327 499 356 578 597
subst 327 356 328 498 598
subst 327 328 308 352 599
mp 309 324 600
mp 268 306 601
mp 148 145 602
intro 603
gen 604
mp 132 145 605
intro 606
dne 607
intro 608
intro 609
gen 610
gen 611
gen 612
mp 141 266 613
intro 614
+ 5 109
= 616 0
= 109 0
imp 617 618
imp 125 619
all 620
= 311 0
= 0 0
imp 622 623
ind 125
refl 0
law 626
intro 627
mp 624 625 628
= 9 0
nz 8
law 631
s 18
= 633 1
+ 17 6
= 1 635
addS 5 1
law 637
refl 616
law 639
subst 636 616 9 638 640
subst 634 616 0 145 641
mp 630 632 642
intro 643
dne 644
intro 645
intro 646
gen 647
mp 621 629 648
gen 649
mp 127 615 650
intro 651
= 99 5
imp 653 89
all 654
imp 655 89
imp 656 89
= 8 98
imp 658 89
all 659
imp 660 89
imp 657 661
all 662
imp 122 663
all 664
imp 92 89
imp 124 89
all 667
imp 668 89
imp 666 669
all 670
ind 122
spec 92 1 145
mp 92 145 673
intro 674
dne 675
intro 676
gen 677
mp 671 672 678
= 25 315
imp 680 89
all 681
imp 682 89
s 151
= 8 684
imp 685 89
all 686
imp 687 89
subst 183 5 109 145 231
= 8 128
imp 690 89
all 691
imp 692 89
spec 105 1 145
spec 104 17 694
= 129 5
imp 696 89
all 697
imp 698 89
imp 699 89
spec 219 1 145
+ 315 1
= 702 17
imp 703 89
all 704
imp 705 89
+ 684 1
= 707 5
imp 708 89
all 709
imp 710 89
= 707 6
imp 712 89
all 713
imp 714 89
imp 213 715
spec 105 17 145
spec 716 1 717
mp 699 718 145
subst 711 109 5 689 719
mp 706 145 720
intro 721
mp 700 701 722
mp 693 695 723
subst 688 109 5 689 724
mp 683 145 725
intro 726
gen 727
mp 112 147 728
intro 729
dne 730
mp 661 145 731
intro 732
= 8 315
imp 734 89
all 735
imp 736 89
spec 92 6 145
subst 737 0 1 274 738
mp 661 145 739
intro 740
mp 108 733 741
intro 742
dne 743
intro 744
gen 745
intro 746
gen 747
mp 665 679 748
mp 123 652 749
intro 750
imp 618 89
= 6 109
imp 753 89
all 754
imp 755 89
imp 752 756
imp 114 757
all 758
imp 623 89
= 0 109
imp 761 89
all 762
imp 763 89
imp 760 764
ind 114
mp 623 145 627
intro 767
dne 768
intro 769
mp 765 766 770
= 109 109
spec 754 1 145
refl 109
law 774
mp 772 773 775
intro 776
intro 777
intro 778
gen 779
mp 759 771 780
mp 115 751 781
intro 782
= 702 98
imp 784 89
all 785
imp 786 89
spec 785 1 145
+ 315 5
= 789 109
+ 128 5
= 1 791
refl 25
law 793
subst 792 25 5 145 794
subst 183 5 25 795 231
= 789 1
+ 51 42
s 25
s 791
= 1 800
= 800 1
+ 42 51
+ 5 128
+ 804 51
= 805 1
+ 1 362
+ 5 414
+ 51 8
= 808 809
spec 34 1 145
spec 33 51 811
spec 810 17 812
+ 1 471
+ 128 51
+ 5 815
= 816 8
= 129 358
spec 15 17 145
spec 818 51 819
refl 814
law 821
subst 817 471 362 820 822
+ 804 1
+ 5 129
= 824 825
spec 22 17 371
spec 826 51 827
subst 806 814 807 823 828
subst 806 807 798 813 829
s 42
= 1 805
+ 42 0
s 833
+ 804 0
s 835
= 836 109
add0 42
law 838
refl 834
law 840
subst 837 833 42 839 841
addS 42 0
law 843
subst 806 834 831 842 844
refl 803
law 846
subst 832 803 831 845 847
= 800 109
spec 818 1 819
refl 799
law 851
subst 849 25 42 850 852
subst 802 831 803 848 853
subst 802 803 798 830 854
subst 801 799 798 855 852
+ 362 1
+ 51 128
+ 858 5
= 859 1
+ 51 25
+ 51 791
= 862 414
refl 861
law 864
subst 863 25 42 850 865
+ 858 1
+ 51 129
= 867 868
+ 359 1
= 870 809
all 871
spec 23 51 145
spec 872 17 873
spec 869 1 874
subst 860 861 798 866 875
= 789 13
= 315 1
= 1 815
= 815 1
s 277
= 881 109
add0 17
law 883
refl 477
law 885
subst 882 476 17 884 886
addS 17 0
law 888
subst 880 477 98 887 889
refl 471
law 891
subst 879 471 98 890 892
subst 878 471 362 820 893
refl 99
law 895
subst 877 98 362 894 896
subst 797 857 798 876 897
subst 797 798 799 856 898
subst 790 25 5 796 899
mp 100 788 900
intro 901
mp 787 145 902
intro 903
gen 904
mp 96 145 905
intro 906
dne 907
intro 908
gen 909
gen 910
mp 106 783 911
intro 912
spec 90 1 145
spec 3 1 145
mp 3 914 915
intro 916
gen 917
mp 93 913 918
intro 919
* 69 109
* 17 135
= 921 922
imp 84 923
all 924
* 59 0
* 1 0
* 5 927
= 926 928
ind 84
* 69 0
= 931 1
= 0 1
* 5 0
* 17 0
= 935 70
= 1 934
mul0 1
law 938
refl 927
law 940
subst 937 927 0 939 941
refl 934
law 943
subst 936 0 927 942 944
= 1 935
mul0 5
law 947
subst 946 934 0 948 944
subst 933 934 928 945 949
mul0 59
law 951
subst 932 0 928 950 952
mp 929 930 953
* 128 17
* 955 6
= 956 1
+ 82 69
* 955 5
+ 959 955
= 960 1
+ 83 69
* 128 69
+ 963 955
= 964 1
+ 59 5
* 17 966
+ 69 17
* 128 968
= 969 166
= 1 332
mulS 5 1
law 972
refl 135
law 974
subst 971 135 966 973 975
refl 967
law 977
subst 970 966 135 976 978
= 1 969
+ 69 1
* 128 981
+ 963 166
= 982 983
* 151 8
* 151 5
+ 986 165
= 985 987
all 988
spec 74 17 145
spec 989 59 990
spec 984 5 991
subst 980 967 962 992 978
subst 965 967 922 979 993
+ 1 955
= 960 995
refl 958
law 997
subst 996 82 83 145 998
subst 961 962 922 994 999
mulS 69 1
law 1001
subst 957 958 922 1000 1002
intro 1003
gen 1004
mp 925 954 1005
gen 1006
gen 1007
mp 87 920 1008
intro 1009
+ 128 17
* 1011 5
= 1012 1
* 1 18
* 5 1011
= 1015 1
* 1 17
+ 1017 64
+ 353 288
= 1019 1
+ 70 64
+ 391 288
+ 391 1
= 1022 1023
spec 66 1 145
spec 65 5 1025
refl 1021
law 1027
subst 1024 64 59 1026 1028
= 1019 438
spec 65 17 1025
refl 1018
law 1032
subst 1030 1017 70 1031 1033
subst 1020 1021 77 1029 1034
* 5 129
+ 353 59
= 1036 1037
spec 73 17 447
spec 1038 5 1039
subst 1016 1018 77 1035 1040
* 1011 1
* 1 1011
= 1042 1043
spec 66 18 145
spec 1044 1 1045
subst 1013 1014 77 1041 1046
gen 1047
gen 1048
gen 1049
mp 81 1010 1050
intro 1051
* 17 616
+ 69 134
= 1053 1054
imp 72 1055
all 1056
* 5 311
+ 59 934
= 1058 1059
ind 72
* 17 474
= 1062 1
= 69 1
+ 59 0
+ 69 0
= 1066 981
refl 1065
law 1068
subst 1067 0 934 949 1069
= 1 1066
add0 59
law 1072
subst 1071 1065 59 1073 1069
subst 1064 1065 1059 1070 1074
= 1062 70
add0 1
law 1077
refl 1058
law 1079
subst 1076 311 1 1078 1080
subst 1063 59 1059 1075 1081
mp 1060 1061 1082
* 128 635
= 1084 1
* 17 9
* 128 633
= 1087 1
+ 68 17
* 128 18
+ 1090 128
= 1091 1
+ 71 17
+ 955 391
+ 1094 128
= 1095 1
+ 70 17
+ 69 1097
+ 391 128
+ 955 1099
+ 955 1
= 1100 1101
mulS 17 1
law 1103
subst 225 134 1097 1104 227
refl 1098
law 1106
subst 1102 1097 134 1105 1107
+ 1094 1
+ 955 1023
= 1109 1110
* 151 128
+ 1112 5
+ 1113 1
+ 1112 8
= 1114 1115
all 1116
spec 23 69 145
spec 1117 70 1118
spec 1111 17 1119
subst 1096 1098 1054 1108 1120
= 1091 358
refl 1089
law 1123
subst 1122 68 71 145 1124
subst 1092 1093 1054 1121 1125
mulS 17 8
law 1127
subst 1088 1089 1054 1126 1128
= 1084 166
refl 1053
law 1131
subst 1130 616 9 638 1132
subst 1085 1086 1054 1129 1133
intro 1134
gen 1135
mp 1057 1083 1136
gen 1137
gen 1138
mp 75 1052 1139
intro 1140
* 109 5
= 135 1142
imp 65 1143
all 1144
= 927 48
ind 65
= 934 1
* 0 5
= 1 1149
spec 49 1 145
refl 48
law 1152
subst 1150 48 0 1151 1153
subst 1148 0 48 1154 939
mp 1146 1147 1155
= 332 1
= 968 1
+ 64 5
* 6 17
= 1 1160
spec 62 1 145
spec 61 5 1162
refl 1142
law 1164
subst 1161 1142 1159 1163 1165
= 968 42
refl 966
law 1168
subst 1167 59 64 145 1169
subst 1158 1159 1142 1166 1170
subst 1157 966 1142 1171 973
intro 1172
gen 1173
mp 1145 1156 1174
gen 1175
mp 67 1141 1176
intro 1177
* 6 109
+ 135 109
= 1179 1180
imp 61 1181
all 1182
* 109 0
+ 927 0
= 1184 1185
ind 61
* 6 0
= 1188 1
+ 934 0
= 1 1190
add0 927
law 1192
refl 1185
law 1194
subst 1191 1185 927 1193 1195
subst 933 927 1185 1196 942
mul0 109
law 1198
subst 1189 0 1185 1197 1199
mp 1186 1187 1200
* 98 6
= 1202 1
+ 58 6
* 98 5
+ 1205 98
= 1206 1
+ 60 6
+ 69 5
+ 1209 98
= 1210 1
+ 60 5
s 1212
+ 1209 17
s 1214
= 1215 1
+ 966 1
s 1217
+ 968 5
s 1219
= 1220 1
+ 966 109
+ 968 6
+ 1 6
= 1223 1224
refl 1222
law 1226
subst 1225 966 135 976 1227
= 1 1223
addS 966 1
law 1230
subst 1229 1222 1218 1231 1227
subst 1221 1222 1180 1228 1232
= 1215 109
+ 1209 1
+ 981 5
= 1235 1236
+ 955 5
+ 1238 1
+ 1101 5
= 1239 1240
all 1241
spec 29 59 145
spec 1242 1 1243
spec 1237 5 1244
refl 1213
law 1246
subst 1234 1212 1217 1245 1247
subst 1216 1218 1180 1233 1248
addS 60 5
law 1250
subst 1211 1213 1180 1249 1251
+ 1 98
= 1206 1253
refl 1204
law 1255
subst 1254 58 60 145 1256
subst 1207 1208 1180 1252 1257
mulS 6 1
law 1259
subst 1203 1204 1180 1258 1260
intro 1261
gen 1262
mp 1183 1201 1263
gen 1264
mp 63 1178 1265
intro 1266
* 51 109
= 1268 109
imp 56 1269
all 1270
* 51 0
= 1272 0
ind 56
mul0 51
law 1275
mp 1273 1274 1276
* 51 6
= 1278 1
+ 55 51
* 51 5
+ 1281 51
= 1282 1
+ 55 0
s 1284
+ 1281 0
s 1286
= 1287 1
s 55
s 1281
= 1290 109
refl 1289
law 1292
subst 1291 55 1 145 1293
= 1287 109
add0 55
law 1296
refl 1285
law 1298
subst 1295 1284 55 1297 1299
subst 1288 1289 109 1294 1300
addS 55 0
law 1302
subst 1283 1285 109 1301 1303
mulS 51 1
law 1305
subst 1279 1280 109 1304 1306
intro 1307
gen 1308
mp 1271 1277 1309
mp 57 1267 1310
intro 1311
= 436 1
+ 927 1
+ 934 5
= 1315 1
= 1315 13
refl 1314
law 1318
subst 1317 927 0 939 1319
subst 1316 2 1 915 1320
mulS 1 0
law 1322
subst 1313 1314 1 1321 1323
gen 1324
mp 54 1312 1325
intro 1326
* 0 109
= 1328 0
imp 49 1329
all 1330
* 0 0
= 1332 0
ind 49
mul0 0
law 1335
mp 1333 1334 1336
* 0 6
= 1338 1
+ 48 0
+ 1149 0
= 1341 1
add0 48
law 1343
subst 1342 48 0 145 1344
mulS 0 1
law 1346
subst 1339 1340 0 1345 1347
intro 1348
gen 1349
mp 1331 1337 1350
mp 50 1327 1351
intro 1352
= 129 25
imp 1354 148
= 197 8
imp 1356 247
all 1357
spec 40 17 145
spec 1358 5 1359
spec 1355 1 1360
= 791 1
= 804 1
spec 15 1 145
spec 14 5 1364
subst 1363 13 8 1365 145
subst 1362 42 8 1366 850
mp 36 1361 1367
intro 1368
gen 1369
gen 1370
gen 1371
mp 47 1353 1372
intro 1373
+ 17 109
= 1375 616
imp 1376 37
imp 38 1377
all 1378
= 474 311
= 5 1
imp 1380 1381
ind 38
= 17 1
= 476 1
subst 1385 311 1 1078 145
= 1 476
refl 474
law 1388
subst 1387 474 5 480 1389
subst 1384 474 1 1386 1390
intro 1391
mp 1382 1383 1392
= 799 9
inj 25 8
law 1395
+ 128 6
= 1397 1
subst 1398 616 9 638 145
= 1 1397
addS 17 1
law 1401
refl 1375
law 1403
subst 1400 1375 799 1402 1404
subst 802 1375 9 1399 1405
mp 1394 1396 1406
mp 36 145 1407
intro 1408
intro 1409
gen 1410
mp 1379 1393 1411
gen 1412
gen 1413
mp 41 1374 1414
intro 1415
+ 128 18
= 1417 1
+ 1011 5
= 1419 1
+ 5 17
+ 1421 1
+ 17 128
+ 1423 1
+ 17 129
= 1424 1425
+ 791 1
+ 128 8
= 1427 1428
all 1429
spec 23 5 145
spec 1430 17 1431
spec 1426 1 1432
= 1419 13
spec 818 5 819
refl 19
law 1436
subst 1434 18 1421 1435 1437
subst 1420 1422 31 1433 1438
= 1 1419
+ 1011 1
+ 128 25
= 1441 1442
+ 329 1
= 1444 553
all 1445
spec 23 17 145
spec 1446 5 1447
spec 1443 1 1448
subst 1440 19 20 1449 1437
subst 1418 19 31 1439 1450
gen 1451
gen 1452
gen 1453
mp 35 1416 1454
intro 1455
+ 17 13
+ 791 17
= 1 1458
spec 1446 1 1447
spec 1429 5 1460
refl 26
law 1462
subst 1459 26 1457 1461 1463
= 1417 129
spec 468 1 469
refl 20
law 1467
subst 1465 8 13 1466 1468
subst 1418 1457 26 1464 1469
subst 1420 20 26 1470 1449
gen 1471
gen 1472
gen 1473
mp 30 1456 1474
intro 1475
+ 18 109
+ 17 616
= 1477 1478
imp 21 1479
all 1480
+ 8 0
+ 5 311
= 1482 1483
ind 21
+ 18 0
= 1486 1
= 18 25
= 1 474
refl 311
law 1490
subst 1489 311 1 1078 1491
refl 8
law 1493
subst 1488 1 311 1492 1494
add0 8
law 1496
subst 1487 8 1483 1495 1497
mp 1484 1485 1498
+ 1011 6
= 1500 1
s 19
s 1419
= 1503 1
s 20
s 1417
= 1506 1
+ 17 9
+ 128 633
= 1509 129
refl 1508
law 1511
subst 1510 9 616 641 1512
= 1 1509
addS 17 8
law 1515
subst 1514 1508 1505 1516 1512
subst 1507 1508 1478 1513 1517
= 1503 109
refl 1502
law 1520
subst 1519 19 20 145 1521
subst 1504 1505 1478 1518 1522
addS 18 1
law 1524
subst 1501 1502 1478 1523 1525
intro 1526
gen 1527
mp 1481 1499 1528
gen 1529
gen 1530
mp 24 1476 1531
intro 1532
+ 109 5
= 616 1534
imp 14 1535
all 1536
= 311 2
ind 14
= 474 1
+ 0 5
= 1 1541
refl 2
law 1543
subst 1542 2 1 915 1544
subst 1540 1 2 1545 1078
mp 1538 1539 1546
= 635 1
s 13
+ 6 17
= 1 1550
spec 11 1 145
spec 10 5 1552
refl 1534
law 1554
subst 1551 1534 1549 1553 1555
= 633 109
refl 9
law 1558
subst 1557 8 13 145 1559
subst 634 1549 1534 1556 1560
subst 1548 9 1534 1561 638
intro 1562
gen 1563
mp 1537 1547 1564
gen 1565
mp 16 1533 1566
intro 1567
+ 6 109
s 616
= 1569 1570
imp 10 1571
all 1572
+ 109 0
s 311
= 1574 1575
ind 10
+ 6 0
= 1578 1
subst 753 1 311 1492 775
add0 109
law 1581
subst 1579 109 1575 1580 1582
mp 1576 1577 1583
+ 98 6
= 1585 1
s 7
+ 98 5
s 1588
= 1589 1
s 9
s 633
= 1592 109
refl 1591
law 1594
subst 1593 9 616 641 1595
= 1589 109
refl 1587
law 1598
subst 1597 7 9 145 1599
subst 1590 1591 1570 1596 1600
addS 6 1
law 1602
subst 1586 1587 1570 1601 1603
intro 1604
gen 1605
mp 1573 1584 1606
gen 1607
mp 12 1568 1608
intro 1609
+ 0 109
= 1611 109
imp 3 1612
all 1613
+ 0 0
= 1615 0
ind 3
add0 0
law 1618
mp 1616 1617 1619
+ 0 6
= 1621 1
s 2
s 1541
= 1624 109
refl 1623
law 1626
subst 1625 2 1 145 1627
addS 0 1
law 1629
subst 1622 1623 109 1628 1630
intro 1631
gen 1632
mp 1614 1620 1633
mp 4 1610 1634"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n2 = 0) → False) → (((n0 * n2) = (n1 * n2)) → (n0 = n1)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n2 = 0) → False) → (((n0 * n2) = (n1 * n2)) → (n0 = n1)))))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace Replay
open Peanis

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

end Replay
