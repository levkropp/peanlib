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
s 1
s 5
+ 6 0
v n1
s 8
= 7 9
imp 10 3
all 11
imp 12 3
imp 4 13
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
= 2 5
bot
imp 76 77
all 78
imp 79 77
all 80
= 25 5
imp 82 77
all 83
imp 84 77
s 17
+ 86 1
= 87 6
imp 88 77
all 89
imp 90 77
imp 85 91
all 92
all 93
= 1 0
imp 95 77
s 1
= 5 97
imp 98 77
all 99
imp 100 77
imp 96 101
all 102
= 5 1
imp 104 77
= 87 5
imp 106 77
all 107
imp 108 77
imp 105 109
imp 85 110
all 111
all 112
+ 39 1
= 114 5
imp 115 77
all 116
imp 117 77
s 39
+ 119 1
= 120 6
imp 121 77
all 122
imp 123 77
imp 118 124
hyp
spec 93 39 126
spec 125 1 127
= 0 1
imp 129 77
imp 130 118
imp 80 131
spec 112 0 126
spec 132 1 133
spec 80 1 126
mp 80 134 135
refl 0
law 137
subst 95 0 1 126 138
mp 95 126 139
intro 140
mp 130 136 141
mp 118 128 142
intro 143
gen 144
intro 145
v n3
s 147
+ 148 1
= 149 17
imp 150 77
all 151
imp 152 77
spec 102 1 126
mp 96 154 126
v n4
s 156
+ 157 1
= 158 147
imp 159 77
all 160
imp 161 77
spec 160 1 126
+ 157 5
= 164 1
+ 147 5
= 1 147
+ 156 17
= 1 168
refl 166
law 170
subst 169 166 17 126 171
refl 17
law 173
subst 167 17 166 172 174
+ 156 1
= 164 176
= 1 17
refl 5
law 179
subst 178 5 97 126 180
+ 1 147
+ 39 182
+ 147 97
+ 156 6
= 1 185
= 185 1
+ 147 114
+ 39 5
+ 156 189
= 190 1
+ 147 1
+ 39 192
+ 156 5
+ 39 194
= 195 114
+ 1 156
= 176 197
spec 15 147 126
spec 198 1 199
refl 193
law 201
subst 196 192 182 200 202
+ 156 114
+ 39 176
= 204 205
v n5
+ 207 8
+ 207 1
+ 5 209
= 208 210
all 211
spec 34 147 126
spec 212 39 213
spec 206 1 214
subst 191 193 183 203 215
= 185 176
= 6 1
+ 1 39
spec 15 1 126
spec 14 39 220
+ 5 39
= 1 222
= 222 1
+ 1 0
s 225
+ 5 0
s 227
= 228 97
add0 1
law 230
refl 226
law 232
subst 229 225 1 231 233
addS 1 0
law 235
subst 224 226 97 234 236
refl 219
law 238
subst 223 219 97 237 239
subst 218 219 114 221 240
refl 184
law 242
subst 217 97 114 241 243
subst 187 188 183 216 244
subst 186 184 183 245 243
+ 39 147
+ 247 1
+ 39 156
+ 249 5
= 250 1
+ 249 1
= 252 205
+ 189 1
+ 39 8
= 254 255
all 256
spec 23 39 126
spec 257 147 258
spec 253 1 259
subst 251 193 183 203 260
= 164 13
= 157 1
+ 147 39
spec 198 39 199
+ 156 39
= 1 266
= 266 1
+ 147 0
s 269
+ 156 0
s 271
= 272 97
add0 147
law 274
refl 270
law 276
subst 273 269 147 275 277
addS 147 0
law 279
subst 268 270 148 278 280
refl 264
law 282
subst 267 264 148 281 283
subst 263 264 247 265 284
refl 149
law 286
subst 262 148 247 285 287
subst 165 248 183 261 288
subst 165 183 184 246 289
subst 177 97 5 181 290
subst 165 166 17 175 291
mp 150 163 292
intro 293
mp 162 126 294
intro 295
gen 296
mp 100 155 297
intro 298
dne 299
mp 153 126 300
intro 301
= 17 5
= 147 1
= 147 192
= 1 5
refl 1
law 307
subst 306 1 0 126 308
= 1 269
+ 17 0
add0 17
law 312
refl 311
law 314
subst 310 311 17 313 315
subst 305 0 1 309 316
subst 304 25 5 126 317
mp 303 126 318
intro 319
dne 320
mp 153 126 321
intro 322
mp 96 302 323
intro 324
dne 325
mp 153 126 326
intro 327
gen 328
mp 84 126 329
intro 330
dne 331
intro 332
intro 333
gen 334
gen 335
mp 113 146 336
intro 337
= 97 0
imp 339 77
= 6 97
imp 341 77
all 342
imp 343 77
imp 340 344
imp 102 345
all 346
= 0 0
imp 348 77
= 0 97
imp 350 77
all 351
imp 352 77
imp 349 353
ind 102
mp 348 126 138
intro 356
dne 357
intro 358
mp 354 355 359
= 97 97
spec 342 1 126
refl 97
law 363
mp 361 362 364
intro 365
intro 366
intro 367
gen 368
mp 347 360 369
mp 103 338 370
intro 371
= 149 86
imp 373 77
all 374
imp 375 77
spec 374 1 126
+ 148 5
= 378 97
= 1 166
refl 25
law 381
subst 380 25 5 126 382
subst 178 5 25 383 180
= 378 1
+ 1 17
+ 39 386
s 25
s 166
= 1 389
= 389 1
+ 386 39
+ 5 147
+ 393 39
= 394 1
+ 39 17
+ 1 396
+ 5 114
= 398 255
spec 34 1 126
spec 33 39 400
spec 399 17 401
+ 17 39
+ 1 403
+ 5 264
= 405 8
= 192 182
spec 15 17 126
spec 407 39 408
refl 404
law 410
subst 406 403 396 409 411
+ 393 1
+ 5 192
= 413 414
spec 23 1 126
spec 22 17 416
spec 415 39 417
subst 395 404 397 412 418
subst 395 397 387 402 419
s 386
= 1 394
+ 386 0
s 423
+ 393 0
s 425
= 426 97
add0 386
law 428
refl 424
law 430
subst 427 423 386 429 431
addS 386 0
law 433
subst 395 424 421 432 434
refl 392
law 436
subst 422 392 421 435 437
= 389 97
spec 407 1 408
refl 388
law 441
subst 439 25 386 440 442
subst 391 421 392 438 443
subst 391 392 387 420 444
subst 390 388 387 445 442
+ 396 1
+ 247 5
= 448 1
+ 39 25
+ 39 166
= 451 114
refl 450
law 453
subst 452 25 386 440 454
= 248 193
spec 257 17 258
spec 456 1 457
subst 449 450 387 455 458
= 378 13
= 148 1
= 1 264
= 264 1
s 311
= 270 97
refl 464
law 466
subst 465 311 17 313 467
addS 17 0
law 469
subst 463 464 86 468 470
refl 403
law 472
subst 462 403 86 471 473
subst 461 403 396 409 474
refl 87
law 476
subst 460 86 396 475 477
subst 385 447 387 459 478
subst 385 387 388 446 479
subst 379 25 5 384 480
mp 88 377 481
intro 482
mp 376 126 483
intro 484
gen 485
mp 84 126 486
intro 487
dne 488
intro 489
gen 490
gen 491
mp 94 372 492
intro 493
spec 78 1 126
spec 3 1 126
mp 3 495 496
intro 497
gen 498
mp 81 494 499
intro 500
* 57 97
* 5 97
* 17 503
= 502 504
imp 72 505
all 506
* 47 0
* 1 0
* 5 509
= 508 510
ind 72
* 57 0
= 513 1
* 5 0
* 17 0
= 516 58
= 1 515
mul0 1
law 519
refl 509
law 521
subst 518 509 0 520 522
refl 515
law 524
subst 517 0 509 523 525
= 1 516
mul0 5
law 528
subst 527 515 0 529 525
subst 129 515 510 526 530
mul0 47
law 532
subst 514 0 510 531 533
mp 511 512 534
* 147 17
* 536 6
= 537 1
+ 70 57
* 536 5
+ 540 536
= 541 1
+ 71 57
* 147 57
+ 544 536
= 545 1
+ 47 5
* 17 547
+ 57 17
* 147 549
* 147 1
= 550 551
* 17 6
= 1 553
mulS 5 1
law 555
refl 503
law 557
subst 554 503 547 556 558
refl 548
law 560
subst 552 547 503 559 561
= 1 550
+ 57 1
* 147 564
+ 544 551
= 565 566
* 156 8
* 156 5
* 156 1
+ 569 570
= 568 571
all 572
spec 62 17 126
spec 573 47 574
spec 567 5 575
subst 563 548 543 576 561
subst 546 548 504 562 577
+ 1 536
= 541 579
refl 539
law 581
subst 580 70 71 126 582
subst 542 543 504 578 583
mulS 57 1
law 585
subst 538 539 504 584 586
intro 587
gen 588
mp 507 535 589
gen 590
gen 591
mp 75 501 592
intro 593
+ 147 17
* 595 5
= 596 1
* 1 18
* 5 595
= 599 1
* 1 17
+ 601 52
* 5 147
* 5 17
+ 603 604
= 605 1
+ 58 52
* 147 5
+ 608 604
+ 608 1
= 609 610
spec 54 1 126
spec 53 5 612
refl 607
law 614
subst 611 52 47 613 615
+ 1 604
= 605 617
spec 53 17 612
refl 602
law 620
subst 618 601 58 619 621
subst 606 607 65 616 622
* 5 192
+ 603 47
= 624 625
spec 62 1 126
spec 61 17 627
spec 626 5 628
subst 600 602 65 623 629
* 595 1
* 1 595
= 631 632
spec 54 18 126
spec 633 1 634
subst 597 598 65 630 635
gen 636
gen 637
gen 638
mp 69 594 639
intro 640
+ 5 97
* 17 642
* 17 97
+ 57 644
= 643 645
imp 60 646
all 647
* 5 225
+ 47 515
= 649 650
ind 60
* 17 227
= 653 1
= 57 1
+ 47 0
+ 57 0
= 657 564
refl 656
law 659
subst 658 0 515 530 660
= 1 657
add0 47
law 663
subst 662 656 47 664 660
subst 655 656 650 661 665
= 653 58
refl 649
law 668
subst 667 225 1 231 669
subst 654 47 650 666 670
mp 651 652 671
+ 17 6
* 147 673
= 674 1
* 17 9
s 18
* 147 677
= 678 1
+ 56 17
* 147 18
+ 681 147
= 682 1
+ 59 17
+ 536 608
+ 685 147
= 686 1
+ 58 17
+ 57 688
+ 608 147
+ 536 690
+ 536 1
= 691 692
* 147 6
= 1 694
mulS 17 1
law 696
refl 644
law 698
subst 695 644 688 697 699
refl 689
law 701
subst 693 688 644 700 702
+ 685 1
+ 536 610
= 704 705
* 156 147
+ 707 5
+ 708 1
+ 707 8
= 709 710
all 711
spec 23 57 126
spec 712 58 713
spec 706 17 714
subst 687 689 645 703 715
= 682 182
refl 680
law 718
subst 717 56 59 126 719
subst 683 684 645 716 720
mulS 17 8
law 722
subst 679 680 645 721 723
= 674 551
addS 5 1
law 726
refl 643
law 728
subst 725 642 9 727 729
subst 675 676 645 724 730
intro 731
gen 732
mp 648 672 733
gen 734
gen 735
mp 63 641 736
intro 737
* 97 5
= 503 739
imp 53 740
all 741
= 509 36
ind 53
= 515 1
* 0 5
= 1 746
spec 37 1 126
refl 36
law 749
subst 747 36 0 748 750
subst 745 0 36 751 520
mp 743 744 752
= 553 1
= 549 1
+ 52 5
* 6 17
= 1 757
spec 50 1 126
spec 49 5 759
refl 739
law 761
subst 758 739 756 760 762
= 549 386
refl 547
law 765
subst 764 47 52 126 766
subst 755 756 739 763 767
subst 754 547 739 768 556
intro 769
gen 770
mp 742 753 771
gen 772
mp 55 738 773
intro 774
* 6 97
+ 503 97
= 776 777
imp 49 778
all 779
* 97 0
+ 509 0
= 781 782
ind 49
* 6 0
= 785 1
+ 515 0
= 1 787
add0 509
law 789
refl 782
law 791
subst 788 782 509 790 792
subst 129 509 782 793 523
mul0 97
law 795
subst 786 0 782 794 796
mp 783 784 797
* 86 6
= 799 1
+ 46 6
* 86 5
+ 802 86
= 803 1
+ 48 6
+ 57 5
+ 806 86
= 807 1
+ 48 5
s 809
+ 806 17
s 811
= 812 1
+ 547 1
s 814
+ 549 5
s 816
= 817 1
+ 547 97
+ 549 6
+ 1 6
= 820 821
refl 819
law 823
subst 822 547 503 559 824
= 1 820
addS 547 1
law 827
subst 826 819 815 828 824
subst 818 819 777 825 829
= 812 97
+ 806 1
+ 564 5
= 832 833
+ 536 5
+ 835 1
+ 692 5
= 836 837
all 838
spec 29 47 126
spec 839 1 840
spec 834 5 841
refl 810
law 843
subst 831 809 814 842 844
subst 813 815 777 830 845
addS 48 5
law 847
subst 808 810 777 846 848
+ 1 86
= 803 850
refl 801
law 852
subst 851 46 48 126 853
subst 804 805 777 849 854
mulS 6 1
law 856
subst 800 801 777 855 857
intro 858
gen 859
mp 780 798 860
gen 861
mp 51 775 862
intro 863
* 39 97
= 865 97
imp 44 866
all 867
* 39 0
= 869 0
ind 44
mul0 39
law 872
mp 870 871 873
* 39 6
= 875 1
+ 43 39
* 39 5
+ 878 39
= 879 1
+ 43 0
s 881
+ 878 0
s 883
= 884 1
s 43
s 878
= 887 97
refl 886
law 889
subst 888 43 1 126 890
= 884 97
add0 43
law 893
refl 882
law 895
subst 892 881 43 894 896
subst 885 886 97 891 897
addS 43 0
law 899
subst 880 882 97 898 900
mulS 39 1
law 902
subst 876 877 97 901 903
intro 904
gen 905
mp 868 874 906
mp 45 864 907
intro 908
* 5 39
= 910 1
+ 509 1
+ 515 5
= 913 1
= 913 13
refl 912
law 916
subst 915 509 0 520 917
subst 914 2 1 496 918
mulS 1 0
law 920
subst 911 912 1 919 921
gen 922
mp 42 909 923
intro 924
* 0 97
= 926 0
imp 37 927
all 928
* 0 0
= 930 0
ind 37
mul0 0
law 933
mp 931 932 934
* 0 6
= 936 1
+ 36 0
+ 746 0
= 939 1
add0 36
law 941
subst 940 36 0 126 942
mulS 0 1
law 944
subst 937 938 0 943 945
intro 946
gen 947
mp 929 935 948
mp 38 925 949
intro 950
+ 147 18
= 952 1
+ 595 5
= 954 1
+ 5 17
+ 956 1
+ 17 147
+ 958 1
+ 17 192
= 959 960
+ 166 1
+ 147 8
= 962 963
all 964
spec 23 5 126
spec 965 17 966
spec 961 1 967
= 954 13
spec 407 5 408
refl 19
law 971
subst 969 18 956 970 972
subst 955 957 31 968 973
= 1 954
+ 595 1
+ 147 25
= 976 977
+ 194 1
+ 156 8
= 979 980
all 981
spec 23 17 126
spec 982 5 983
spec 978 1 984
subst 975 19 20 985 972
subst 953 19 31 974 986
gen 987
gen 988
gen 989
mp 35 951 990
intro 991
+ 17 13
+ 166 17
= 1 994
spec 982 1 983
spec 964 5 996
refl 26
law 998
subst 995 26 993 997 999
= 952 192
= 25 386
spec 15 5 126
spec 1002 1 1003
refl 20
law 1005
subst 1001 8 13 1004 1006
subst 953 993 26 1000 1007
subst 955 20 26 1008 985
gen 1009
gen 1010
gen 1011
mp 30 992 1012
intro 1013
+ 18 97
+ 17 642
= 1015 1016
imp 21 1017
all 1018
+ 8 0
+ 5 225
= 1020 1021
ind 21
+ 18 0
= 1024 1
= 18 25
= 1 227
refl 225
law 1028
subst 1027 225 1 231 1029
refl 8
law 1031
subst 1026 1 225 1030 1032
add0 8
law 1034
subst 1025 8 1021 1033 1035
mp 1022 1023 1036
+ 595 6
= 1038 1
s 19
s 954
= 1041 1
s 20
s 952
= 1044 1
+ 17 9
+ 147 677
= 1047 192
= 1 673
refl 642
law 1050
subst 1049 642 9 727 1051
refl 1046
law 1053
subst 1048 9 642 1052 1054
= 1 1047
addS 17 8
law 1057
subst 1056 1046 1043 1058 1054
subst 1045 1046 1016 1055 1059
= 1041 97
refl 1040
law 1062
subst 1061 19 20 126 1063
subst 1042 1043 1016 1060 1064
addS 18 1
law 1066
subst 1039 1040 1016 1065 1067
intro 1068
gen 1069
mp 1019 1037 1070
gen 1071
gen 1072
mp 24 1014 1073
intro 1074
+ 97 5
= 642 1076
imp 14 1077
all 1078
= 225 2
ind 14
= 227 1
+ 0 5
= 1 1083
refl 2
law 1085
subst 1084 2 1 496 1086
subst 1082 1 2 1087 231
mp 1080 1081 1088
= 673 1
= 677 1
s 13
+ 6 17
= 1 1093
spec 11 1 126
spec 10 5 1095
refl 1076
law 1097
subst 1094 1076 1092 1096 1098
= 677 97
refl 9
law 1101
subst 1100 8 13 126 1102
subst 1091 1092 1076 1099 1103
subst 1090 9 1076 1104 727
intro 1105
gen 1106
mp 1079 1089 1107
gen 1108
mp 16 1075 1109
intro 1110
+ 6 97
s 642
= 1112 1113
imp 10 1114
all 1115
+ 97 0
= 1117 226
ind 10
+ 6 0
= 1120 1
subst 341 1 225 1030 364
add0 97
law 1123
subst 1121 97 226 1122 1124
mp 1118 1119 1125
+ 86 6
= 1127 1
s 7
+ 86 5
s 1130
= 1131 1
s 9
s 677
= 1134 97
refl 1133
law 1136
subst 1135 9 642 1052 1137
= 1131 97
refl 1129
law 1140
subst 1139 7 9 126 1141
subst 1132 1133 1113 1138 1142
addS 6 1
law 1144
subst 1128 1129 1113 1143 1145
intro 1146
gen 1147
mp 1116 1126 1148
gen 1149
mp 12 1111 1150
intro 1151
+ 0 97
= 1153 97
imp 3 1154
all 1155
+ 0 0
= 1157 0
ind 3
add0 0
law 1160
mp 1158 1159 1161
+ 0 6
= 1163 1
s 2
s 1083
= 1166 97
refl 1165
law 1168
subst 1167 2 1 126 1169
addS 0 1
law 1171
subst 1164 1165 97 1170 1172
intro 1173
gen 1174
mp 1156 1162 1175
mp 4 1152 1176"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((n0 = 0) → False) → ((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ n0)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((n0 = 0) → False) → (∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ n0))))) :=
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
