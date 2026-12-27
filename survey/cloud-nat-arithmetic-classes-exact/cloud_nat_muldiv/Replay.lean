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
v n1
= 5 1
imp 2 6
s 1
+ 8 0
= 9 5
imp 10 3
all 11
imp 12 3
s 5
+ 14 0
v n2
= 15 16
imp 17 3
all 18
imp 19 3
* 5 16
+ 21 0
* 16 5
= 22 23
imp 24 3
imp 20 25
imp 26 3
imp 27 3
all 28
imp 29 3
imp 13 30
imp 31 3
imp 7 32
imp 33 3
imp 4 34
all 35
all 36"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
= 2 5
bot
imp 61 62
all 63
imp 64 62
all 65
= 5 1
= 25 5
imp 68 62
all 69
imp 70 62
imp 67 71
all 72
all 73
v n3
+ 75 1
= 76 17
imp 77 62
all 78
imp 79 62
= 76 5
imp 81 62
all 82
imp 83 62
imp 71 84
imp 80 85
all 86
all 87
all 88
s 17
+ 90 1
= 91 6
imp 92 62
all 93
imp 94 62
imp 71 95
all 96
all 97
= 7 5
imp 99 62
all 100
imp 101 62
imp 102 62
all 103
= 91 5
imp 105 62
all 106
imp 107 62
imp 67 62
imp 108 109
all 110
all 111
= 1 0
imp 113 62
s 1
= 5 115
imp 116 62
all 117
imp 118 62
imp 114 119
all 120
imp 109 108
imp 71 122
all 123
all 124
= 7 75
imp 126 62
all 127
imp 128 62
* 17 5
+ 130 1
= 131 75
imp 132 62
imp 129 133
imp 134 62
= 17 0
= 5 0
imp 136 137
s 0
+ 139 1
= 140 75
imp 141 62
all 142
imp 143 62
v n4
= 7 145
imp 146 62
all 147
imp 148 62
* 75 17
+ 150 1
= 151 145
imp 152 62
imp 149 153
imp 154 62
imp 155 62
all 156
imp 157 62
imp 144 158
imp 159 62
imp 138 160
imp 161 62
imp 135 162
all 163
all 164
all 165
all 166
= 140 5
imp 168 62
all 169
imp 170 62
+ 57 0
= 172 52
imp 173 62
imp 171 174
imp 175 62
= 7 17
imp 177 62
all 178
imp 179 62
* 5 17
+ 181 1
= 182 130
imp 183 62
imp 180 184
imp 185 62
imp 137 136
= 140 17
imp 188 62
all 189
imp 190 62
* 17 75
+ 192 1
= 193 150
imp 194 62
imp 129 195
imp 196 62
imp 197 62
all 198
imp 199 62
imp 191 200
imp 201 62
imp 187 202
imp 203 62
imp 186 204
= 131 150
imp 206 62
imp 129 207
imp 208 62
* 145 75
= 151 210
imp 211 62
imp 149 212
imp 213 62
imp 214 62
all 215
imp 216 62
imp 144 217
imp 218 62
imp 138 219
imp 220 62
imp 209 221
all 222
= 131 210
imp 224 62
imp 129 225
imp 226 62
v n5
* 228 145
= 151 229
imp 230 62
imp 149 231
imp 232 62
imp 233 62
all 234
imp 235 62
imp 144 236
imp 237 62
imp 138 238
imp 239 62
imp 227 240
all 241
all 242
hyp
spec 166 52 244
spec 243 1 245
spec 223 5 246
spec 205 0 247
= 0 1
imp 249 62
imp 250 171
imp 65 251
spec 124 0 244
spec 252 1 253
spec 65 1 244
mp 65 254 255
refl 0
law 257
subst 113 0 1 244 258
mp 113 244 259
intro 260
mp 250 256 261
mp 171 244 262
+ 181 0
= 264 1
= 1 130
* 17 1
* 1 17
= 267 268
spec 59 5 244
spec 269 1 270
refl 52
law 272
subst 266 52 57 271 273
add0 57
law 275
subst 265 57 52 274 276
mp 173 263 277
intro 278
mp 176 248 279
intro 280
gen 281
gen 282
intro 283
= 0 17
imp 171 250
spec 111 0 244
spec 286 17 287
= 140 6
imp 289 62
all 290
imp 291 62
= 140 90
imp 293 62
all 294
imp 295 62
imp 108 171
imp 296 297
imp 71 171
imp 191 299
all 300
spec 88 139 244
spec 301 115 302
spec 298 17 303
imp 65 292
spec 97 0 244
spec 305 1 306
mp 65 307 255
mp 292 304 308
mp 129 244 244
intro 310
intro 311
mp 134 244 312
intro 313
dne 314
mp 129 309 315
mp 144 288 316
= 1 75
refl 17
law 319
subst 318 17 0 244 320
mp 285 317 321
intro 322
dne 323
intro 324
mp 138 244 325
spec 156 1 244
mp 135 327 244
intro 328
intro 329
mp 159 326 330
intro 331
intro 332
gen 333
gen 334
gen 335
gen 336
mp 167 284 337
intro 338
s 75
+ 340 1
= 341 17
imp 342 62
all 343
imp 344 62
spec 120 1 244
mp 114 346 244
s 145
+ 348 1
= 349 75
imp 350 62
all 351
imp 352 62
spec 351 1 244
+ 348 5
= 355 1
+ 75 5
+ 145 17
= 1 358
refl 357
law 360
subst 359 357 17 244 361
subst 318 17 357 362 320
+ 145 1
= 355 364
= 1 17
refl 5
law 367
subst 366 5 115 244 368
+ 1 75
+ 139 370
+ 75 115
+ 145 6
= 1 373
= 373 1
+ 75 140
+ 139 5
+ 145 377
= 378 1
+ 139 76
+ 145 5
+ 139 381
= 382 140
+ 1 145
= 364 384
spec 15 75 244
spec 385 1 386
refl 380
law 388
subst 383 76 370 387 389
+ 145 140
+ 139 364
= 391 392
+ 228 8
+ 228 1
+ 5 395
= 394 396
all 397
spec 34 75 244
spec 398 139 399
spec 393 1 400
subst 379 380 371 390 401
= 373 364
= 6 1
+ 1 139
spec 15 1 244
spec 14 139 406
+ 5 139
= 1 408
= 408 1
+ 1 0
s 411
+ 5 0
s 413
= 414 115
add0 1
law 416
refl 412
law 418
subst 415 411 1 417 419
addS 1 0
law 421
subst 410 412 115 420 422
refl 405
law 424
subst 409 405 115 423 425
subst 404 405 140 407 426
refl 372
law 428
subst 403 115 140 427 429
subst 375 376 371 402 430
subst 374 372 371 431 429
+ 139 75
+ 433 1
+ 139 145
+ 435 5
= 436 1
+ 435 1
= 438 392
+ 377 1
+ 139 8
= 440 441
all 442
spec 23 139 244
spec 443 75 444
spec 439 1 445
subst 437 380 371 390 446
= 355 13
= 348 1
+ 75 139
spec 385 139 386
+ 145 139
= 1 452
= 452 1
+ 75 0
s 455
+ 145 0
s 457
= 458 115
add0 75
law 460
refl 456
law 462
subst 459 455 75 461 463
addS 75 0
law 465
subst 454 456 340 464 466
refl 450
law 468
subst 453 450 340 467 469
subst 449 450 433 451 470
refl 341
law 472
subst 448 340 433 471 473
subst 356 434 371 447 474
subst 356 371 372 432 475
subst 365 115 5 369 476
subst 356 357 17 363 477
mp 342 354 478
intro 479
mp 353 244 480
intro 481
gen 482
mp 118 347 483
intro 484
dne 485
mp 345 244 486
intro 487
= 75 1
= 75 76
= 1 5
refl 1
law 492
subst 491 1 0 244 493
= 1 455
+ 17 0
add0 17
law 497
refl 496
law 499
subst 495 496 17 498 500
subst 490 0 1 494 501
subst 489 25 5 244 502
mp 37 244 503
intro 504
dne 505
mp 345 244 506
intro 507
mp 114 488 508
intro 509
dne 510
mp 345 244 511
intro 512
gen 513
mp 70 244 514
intro 515
dne 516
intro 517
intro 518
gen 519
gen 520
mp 125 339 521
intro 522
= 115 0
imp 524 62
= 6 115
imp 526 62
all 527
imp 528 62
imp 525 529
imp 120 530
all 531
= 0 0
imp 533 62
= 0 115
imp 535 62
all 536
imp 537 62
imp 534 538
ind 120
mp 533 244 258
intro 541
dne 542
intro 543
mp 539 540 544
= 115 115
spec 527 1 244
refl 115
law 548
mp 546 547 549
intro 550
intro 551
intro 552
gen 553
mp 532 545 554
mp 121 523 555
intro 556
= 91 17
imp 558 62
all 559
imp 560 62
spec 103 5 244
= 8 17
imp 563 62
all 564
imp 565 62
= 341 5
imp 567 62
all 568
imp 569 62
imp 71 570
imp 345 571
= 349 17
imp 573 62
all 574
imp 575 62
= 349 5
imp 577 62
all 578
imp 579 62
imp 71 580
imp 576 581
all 582
spec 88 6 244
spec 583 1 584
spec 572 5 585
mp 108 586 244
spec 73 1 244
spec 72 5 588
subst 366 5 1 244 368
mp 491 589 590
mp 566 587 591
mp 561 562 592
intro 593
intro 594
gen 595
gen 596
mp 112 557 597
intro 598
nz 1
law 600
+ 5 115
= 602 413
+ 1 6
= 604 411
= 6 0
imp 605 606
+ 1 90
= 608 13
= 90 5
imp 609 610
all 611
spec 46 115 244
spec 612 0 613
spec 607 5 614
+ 17 6
= 616 1
+ 90 5
= 618 1
= 1 496
add0 5
law 621
refl 413
law 623
subst 620 413 5 622 624
subst 619 5 413 625 244
+ 139 13
= 1 618
+ 139 17
+ 629 5
= 630 1
+ 139 18
= 632 140
= 25 42
spec 15 5 244
spec 634 1 635
refl 441
law 637
subst 633 8 13 636 638
+ 629 1
+ 139 25
= 640 641
spec 443 5 444
spec 642 1 643
subst 631 441 627 639 644
= 618 13
= 90 1
spec 634 139 635
+ 17 139
= 1 649
= 649 1
s 496
= 652 115
refl 414
law 654
subst 653 413 5 622 655
addS 5 0
law 657
subst 651 414 6 656 658
refl 408
law 660
subst 650 408 6 659 661
subst 647 408 377 648 662
refl 7
law 664
subst 646 6 377 663 665
subst 619 440 627 645 666
subst 628 7 627 667 665
+ 5 140
+ 17 377
= 670 1
+ 17 140
= 672 641
+ 75 8
+ 5 76
= 674 675
all 676
spec 34 5 244
spec 677 139 678
spec 673 1 679
subst 671 441 627 639 680
= 616 25
refl 602
law 683
subst 682 115 140 427 684
subst 617 669 627 681 685
subst 617 627 7 668 686
subst 617 7 413 626 687
mp 603 615 688
mp 524 601 689
mp 62 244 690
intro 691
gen 692
mp 101 244 693
intro 694
dne 695
intro 696
gen 697
mp 104 599 698
intro 699
= 341 90
imp 701 62
all 702
imp 703 62
spec 702 1 244
+ 340 5
= 706 115
= 1 357
refl 25
law 709
subst 708 25 5 244 710
subst 366 5 25 711 368
= 706 1
+ 139 42
s 25
s 357
= 1 716
= 716 1
+ 42 139
+ 5 75
+ 720 139
= 721 1
+ 1 629
= 669 441
spec 34 1 244
spec 33 139 725
spec 724 17 726
+ 1 649
+ 5 450
= 729 8
= 76 370
spec 15 17 244
spec 731 139 732
refl 728
law 734
subst 730 649 629 733 735
+ 720 1
= 737 675
spec 23 1 244
spec 22 17 739
spec 738 139 740
subst 722 728 723 736 741
subst 722 723 714 727 742
s 42
= 1 721
+ 42 0
s 746
+ 720 0
s 748
= 749 115
add0 42
law 751
refl 747
law 753
subst 750 746 42 752 754
addS 42 0
law 756
subst 722 747 744 755 757
refl 719
law 759
subst 745 719 744 758 760
= 716 115
spec 731 1 732
refl 715
law 764
subst 762 25 42 763 765
subst 718 744 719 761 766
subst 718 719 714 743 767
subst 717 715 714 768 765
+ 433 5
= 770 1
+ 139 357
= 772 140
refl 641
law 774
subst 773 25 42 763 775
= 434 380
spec 443 17 444
spec 777 1 778
subst 771 641 714 776 779
= 706 13
= 340 1
= 1 450
= 450 1
= 456 115
refl 652
law 786
subst 785 496 17 498 787
addS 17 0
law 789
subst 784 652 90 788 790
refl 649
law 792
subst 783 649 90 791 793
subst 782 649 629 733 794
refl 91
law 796
subst 781 90 629 795 797
subst 713 640 714 780 798
subst 713 714 715 769 799
subst 707 25 5 712 800
mp 92 705 801
intro 802
mp 704 244 803
intro 804
gen 805
mp 70 244 806
intro 807
dne 808
intro 809
gen 810
gen 811
mp 98 700 812
intro 813
= 364 17
imp 815 62
all 816
imp 817 62
= 395 75
imp 819 62
all 820
imp 821 62
+ 145 8
= 823 17
spec 820 8 244
+ 228 18
= 826 1
= 1 381
refl 76
law 829
subst 828 76 17 244 830
subst 318 17 76 831 320
= 826 13
= 1 145
+ 228 17
= 1 835
refl 381
law 837
subst 836 381 75 244 838
refl 75
law 840
subst 834 75 381 839 841
+ 5 145
+ 1 843
+ 381 1
+ 835 5
= 1 846
= 846 1
+ 843 1
+ 17 228
+ 850 5
= 851 1
+ 5 384
spec 677 1 678
spec 32 145 854
+ 5 364
+ 228 5
+ 17 857
= 858 25
+ 1 228
= 395 860
spec 15 145 244
spec 861 1 862
refl 856
law 864
subst 859 364 384 863 865
+ 850 1
+ 17 395
= 867 868
+ 357 1
= 870 674
all 871
spec 23 5 244
spec 872 145 873
spec 869 1 874
subst 852 856 853 866 875
subst 852 853 844 855 876
= 846 13
spec 861 5 862
refl 845
law 880
subst 878 381 843 879 881
subst 848 849 844 877 882
subst 847 845 844 883 881
+ 145 13
+ 5 17
+ 228 886
= 887 1
+ 1 381
+ 5 835
= 890 8
refl 889
law 892
subst 891 381 843 879 893
v n6
+ 895 8
+ 895 1
+ 5 897
= 896 898
all 899
spec 34 145 244
spec 900 1 901
spec 397 5 902
subst 888 889 844 894 903
= 826 395
refl 823
law 906
subst 905 8 13 636 907
subst 827 885 844 904 908
subst 827 844 845 884 909
subst 833 381 75 842 910
subst 827 76 17 832 911
mp 824 825 912
intro 913
mp 822 244 914
intro 915
gen 916
mp 79 244 917
intro 918
dne 919
mp 818 244 920
intro 921
gen 922
mp 79 244 923
intro 924
dne 925
intro 926
intro 927
gen 928
gen 929
gen 930
mp 89 814 931
intro 932
= 413 1
spec 69 0 244
= 496 1
subst 936 5 1 244 622
mp 934 935 937
intro 938
intro 939
gen 940
gen 941
mp 74 933 942
intro 943
spec 63 1 244
spec 3 1 244
mp 3 945 946
intro 947
gen 948
mp 66 944 949
intro 950
* 5 115
* 115 5
= 952 953
imp 58 954
all 955
* 1 0
= 957 48
ind 58
* 5 0
= 960 1
* 0 5
= 1 962
spec 49 1 244
refl 48
law 965
subst 963 48 0 964 966
mul0 1
law 968
subst 961 0 48 967 969
mp 958 959 970
* 17 6
= 972 1
+ 52 5
+ 130 17
= 975 1
+ 57 5
* 6 17
= 1 978
spec 55 1 244
spec 54 5 980
refl 953
law 982
subst 979 953 977 981 983
= 975 42
refl 974
law 986
subst 985 52 57 244 987
subst 976 977 953 984 988
mulS 5 1
law 990
subst 973 974 953 989 991
intro 992
gen 993
mp 956 971 994
gen 995
mp 60 951 996
intro 997
* 6 115
+ 952 115
= 999 1000
imp 54 1001
all 1002
* 115 0
+ 957 0
= 1004 1005
ind 54
* 6 0
= 1008 1
+ 960 0
= 1 1010
add0 957
law 1012
refl 1005
law 1014
subst 1011 1005 957 1013 1015
= 1 960
refl 957
law 1018
subst 1017 957 0 969 1019
subst 249 957 1005 1016 1020
mul0 115
law 1022
subst 1009 0 1005 1021 1023
mp 1006 1007 1024
* 90 6
= 1026 1
+ 51 6
* 90 5
+ 1029 90
= 1030 1
+ 53 6
+ 130 5
+ 1033 90
= 1034 1
+ 53 5
s 1036
+ 1033 17
s 1038
= 1039 1
+ 974 1
s 1041
+ 975 5
s 1043
= 1044 1
+ 974 115
+ 975 6
= 1047 604
= 1 972
refl 952
law 1050
subst 1049 952 974 991 1051
refl 1046
law 1053
subst 1048 974 952 1052 1054
= 1 1047
addS 974 1
law 1057
subst 1056 1046 1042 1058 1054
subst 1045 1046 1000 1055 1059
= 1039 115
+ 1033 1
+ 131 5
= 1062 1063
+ 150 5
+ 1065 1
+ 151 5
= 1066 1067
all 1068
spec 29 52 244
spec 1069 1 1070
spec 1064 5 1071
refl 1037
law 1073
subst 1061 1036 1041 1072 1074
subst 1040 1042 1000 1060 1075
addS 53 5
law 1077
subst 1035 1037 1000 1076 1078
= 1030 608
refl 1028
law 1081
subst 1080 51 53 244 1082
subst 1031 1032 1000 1079 1083
mulS 6 1
law 1085
subst 1027 1028 1000 1084 1086
intro 1087
gen 1088
mp 1003 1025 1089
gen 1090
mp 56 998 1091
intro 1092
* 0 115
= 1094 0
imp 49 1095
all 1096
* 0 0
= 1098 0
ind 49
mul0 0
law 1101
mp 1099 1100 1102
* 0 6
= 1104 1
+ 48 0
+ 962 0
= 1107 1
add0 48
law 1109
subst 1108 48 0 244 1110
mulS 0 1
law 1112
subst 1105 1106 0 1111 1113
intro 1114
gen 1115
mp 1097 1103 1116
mp 50 1093 1117
intro 1118
= 76 25
= 75 17
imp 1120 1121
= 364 8
= 145 5
imp 1123 1124
all 1125
spec 40 17 244
spec 1126 5 1127
spec 1122 1 1128
= 357 1
= 720 1
spec 14 5 406
subst 1131 13 8 1132 244
subst 1130 42 8 1133 763
mp 36 1129 1134
intro 1135
gen 1136
gen 1137
gen 1138
mp 47 1119 1139
intro 1140
+ 17 115
= 1142 602
imp 1143 37
imp 38 1144
all 1145
= 413 411
imp 1147 67
ind 38
= 17 1
subst 936 411 1 417 244
subst 1150 413 1 1151 625
intro 1152
mp 1148 1149 1153
= 715 9
inj 25 8
law 1156
+ 75 6
= 1158 1
addS 5 1
law 1160
subst 1159 602 9 1161 244
= 1 1158
addS 17 1
law 1164
refl 1142
law 1166
subst 1163 1142 715 1165 1167
subst 718 1142 9 1162 1168
mp 1155 1157 1169
mp 36 244 1170
intro 1171
intro 1172
gen 1173
mp 1146 1154 1174
gen 1175
gen 1176
mp 41 1141 1177
intro 1178
+ 75 18
= 1180 1
+ 75 17
+ 1182 5
= 1183 1
+ 886 1
+ 17 75
+ 1186 1
+ 17 76
= 1187 1188
spec 872 17 873
spec 1189 1 1190
= 1183 13
spec 731 5 732
refl 19
law 1194
subst 1192 18 886 1193 1195
subst 1184 1185 31 1191 1196
= 1 1183
+ 1182 1
+ 75 25
= 1199 1200
= 845 823
all 1202
spec 23 17 244
spec 1203 5 1204
spec 1201 1 1205
subst 1198 19 20 1206 1195
subst 1181 19 31 1197 1207
gen 1208
gen 1209
gen 1210
mp 35 1179 1211
intro 1212
+ 17 13
+ 357 17
= 1 1215
spec 1203 1 1204
spec 871 5 1217
refl 26
law 1219
subst 1216 26 1214 1218 1220
= 1180 76
refl 20
law 1223
subst 1222 8 13 636 1224
subst 1181 1214 26 1221 1225
subst 1184 20 26 1226 1206
gen 1227
gen 1228
gen 1229
mp 30 1213 1230
intro 1231
+ 18 115
+ 17 602
= 1233 1234
imp 21 1235
all 1236
+ 8 0
+ 5 411
= 1238 1239
ind 21
+ 18 0
= 1242 1
= 18 25
= 1 413
refl 411
law 1246
subst 1245 411 1 417 1247
refl 8
law 1249
subst 1244 1 411 1248 1250
add0 8
law 1252
subst 1243 8 1239 1251 1253
mp 1240 1241 1254
+ 1182 6
= 1256 1
s 19
s 1183
= 1259 1
s 20
s 1180
= 1262 1
+ 17 9
s 18
+ 75 1265
= 1266 76
= 1 616
subst 1268 602 9 1161 684
refl 1264
law 1270
subst 1267 9 602 1269 1271
= 1 1266
addS 17 8
law 1274
subst 1273 1264 1261 1275 1271
subst 1263 1264 1234 1272 1276
= 1259 115
refl 1258
law 1279
subst 1278 19 20 244 1280
subst 1260 1261 1234 1277 1281
addS 18 1
law 1283
subst 1257 1258 1234 1282 1284
intro 1285
gen 1286
mp 1237 1255 1287
gen 1288
gen 1289
mp 24 1232 1290
intro 1291
+ 115 5
= 602 1293
imp 14 1294
all 1295
= 411 2
ind 14
+ 0 5
= 1 1299
refl 2
law 1301
subst 1300 2 1 946 1302
subst 934 1 2 1303 417
mp 1297 1298 1304
= 1265 1
s 13
+ 6 17
= 1 1308
spec 11 1 244
spec 10 5 1310
refl 1293
law 1312
subst 1309 1293 1307 1311 1313
= 1265 115
refl 9
law 1316
subst 1315 8 13 244 1317
subst 1306 1307 1293 1314 1318
subst 617 9 1293 1319 1161
intro 1320
gen 1321
mp 1296 1305 1322
gen 1323
mp 16 1292 1324
intro 1325
+ 6 115
s 602
= 1327 1328
imp 10 1329
all 1330
+ 115 0
= 1332 412
ind 10
+ 6 0
= 1335 1
subst 526 1 411 1248 549
add0 115
law 1338
subst 1336 115 412 1337 1339
mp 1333 1334 1340
+ 90 6
= 1342 1
s 7
s 618
= 1345 1
s 9
s 1265
= 1348 115
refl 1347
law 1350
subst 1349 9 602 1269 1351
= 1345 115
refl 1344
law 1354
subst 1353 7 9 244 1355
subst 1346 1347 1328 1352 1356
addS 6 1
law 1358
subst 1343 1344 1328 1357 1359
intro 1360
gen 1361
mp 1331 1341 1362
gen 1363
mp 12 1326 1364
intro 1365
+ 0 115
= 1367 115
imp 3 1368
all 1369
+ 0 0
= 1371 0
ind 3
add0 0
law 1374
mp 1372 1373 1375
+ 0 6
= 1377 1
s 2
s 1299
= 1380 115
refl 1379
law 1382
subst 1381 2 1 244 1383
addS 0 1
law 1385
subst 1378 1379 115 1384 1386
intro 1387
gen 1388
mp 1370 1376 1389
mp 4 1366 1390"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 = 0) → False) → ((((n1 = 0) → (n0 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → ((((n1 * n0) + n2) = (n0 * n1)) → False)) → False) → False)) → False)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 = 0) → False) → (((n1 = 0) → (n0 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → (∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (((n1 * n0) + n2) = (n0 * n1))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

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
