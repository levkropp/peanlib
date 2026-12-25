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



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace Peanis.ReplayBlock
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

end Peanis.ReplayBlock


namespace Replay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n3
s 0
v n2
* 1 2
v n0
+ 3 4
v n1
* 1 6
= 5 7
bot
imp 8 9
all 10
imp 11 9
+ 2 4
= 13 6
imp 14 9
all 15
imp 16 9
imp 12 17
imp 17 12
imp 19 9
imp 18 20
imp 21 9
all 22
all 23
all 24"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 5 1
= 25 5
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 1
= 102 17
imp 103 83
all 104
imp 105 83
= 102 5
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
v n4
+ 116 1
= 117 101
imp 118 83
all 119
imp 120 83
* 116 17
+ 122 1
* 101 5
= 123 124
imp 125 83
all 126
imp 127 83
imp 97 128
imp 121 129
all 130
all 131
all 132
all 133
s 17
+ 135 1
= 136 6
imp 137 83
all 138
imp 139 83
imp 97 140
all 141
all 142
= 7 5
imp 144 83
all 145
imp 146 83
imp 147 83
all 148
= 1 0
imp 150 83
s 1
= 5 152
imp 153 83
all 154
imp 155 83
imp 151 156
all 157
imp 97 83
= 8 17
imp 160 83
all 161
imp 162 83
imp 159 163
all 164
all 165
imp 93 83
= 136 5
imp 168 83
all 169
imp 170 83
imp 167 171
imp 97 172
all 173
all 174
imp 163 93
imp 97 176
all 177
all 178
= 8 0
imp 180 150
all 181
all 182
* 17 152
* 5 152
= 184 185
imp 186 37
imp 106 187
all 188
all 189
all 190
all 187
all 192
all 193
* 101 6
+ 195 1
* 17 6
= 196 197
imp 198 83
all 199
imp 200 83
imp 201 106
all 202
all 203
all 204
s 101
* 206 17
+ 207 1
* 206 5
= 208 209
imp 210 83
all 211
imp 212 83
imp 97 213
imp 213 97
hyp
* 17 206
+ 217 1
* 5 206
= 218 219
imp 220 83
all 221
imp 222 83
* 116 6
+ 224 1
= 225 197
imp 226 83
all 227
imp 228 83
= 117 17
imp 230 83
all 231
imp 232 83
imp 229 233
all 234
spec 204 5 216
spec 235 1 236
spec 202 17 237
mp 223 238 216
intro 239
s 116
* 17 241
= 8 242
imp 243 83
all 244
imp 245 83
* 135 5
* 5 135
= 1 217
= 217 1
* 5 17
+ 5 251
= 1 207
= 207 1
+ 51 17
* 255 5
+ 51 101
* 257 17
= 258 1
* 51 5
+ 260 69
* 51 17
* 101 17
+ 262 263
= 264 1
+ 5 69
+ 17 263
= 267 25
* 101 1
* 1 101
= 269 270
spec 66 17 216
spec 271 5 272
refl 266
law 274
subst 268 69 251 273 275
+ 1 263
= 264 277
spec 56 5 216
refl 261
law 280
subst 278 260 5 279 281
subst 265 266 252 276 282
* 257 1
+ 55 269
= 284 285
+ 51 5
* 287 1
+ 55 59
= 288 289
all 290
spec 80 51 216
spec 291 17 292
spec 286 5 293
subst 259 261 252 283 294
* 1 17
= 207 296
= 206 1
+ 17 51
+ 1 101
= 102 300
spec 15 17 216
spec 301 51 302
+ 101 51
= 1 304
= 304 1
+ 17 0
s 307
+ 101 0
s 309
= 310 152
add0 17
law 312
refl 308
law 314
subst 311 307 17 313 315
addS 17 0
law 317
subst 306 308 135 316 318
refl 299
law 320
subst 305 299 135 319 321
subst 298 299 255 303 322
refl 247
law 324
subst 297 135 255 323 325
subst 254 256 252 295 326
subst 253 247 252 327 325
* 5 255
* 17 257
= 330 1
* 5 51
+ 332 251
* 17 51
* 17 101
+ 334 335
+ 1 335
= 336 337
spec 53 5 216
refl 333
law 340
subst 338 332 5 339 341
+ 51 1
* 17 343
+ 334 70
= 344 345
* 101 8
+ 124 269
= 347 348
all 349
spec 74 5 216
spec 350 51 351
spec 346 17 352
subst 331 333 252 342 353
= 217 70
refl 248
law 356
subst 355 135 255 323 357
subst 250 329 252 354 358
subst 250 252 247 328 359
subst 249 248 247 360 357
* 241 101
+ 362 1
= 363 5
imp 364 83
all 365
imp 366 83
* 135 1
* 1 135
= 1 219
= 219 1
+ 1 296
= 1 209
= 209 1
* 255 1
* 257 5
= 376 1
+ 55 70
+ 260 124
= 379 1
+ 1 70
+ 5 124
= 382 8
spec 271 1 272
refl 381
law 385
subst 383 70 296 384 386
+ 1 124
= 379 388
spec 56 1 216
refl 378
law 391
subst 389 55 1 390 392
subst 380 381 372 387 393
spec 286 1 293
subst 377 378 372 394 395
= 209 64
refl 368
law 398
subst 397 135 255 323 399
subst 374 375 372 396 400
subst 373 368 372 401 399
* 1 255
* 5 257
= 404 1
+ 52 296
* 5 101
+ 332 407
+ 1 407
= 408 409
spec 53 1 216
refl 406
law 412
subst 410 52 1 411 413
* 5 343
+ 332 59
= 415 416
spec 74 1 216
spec 73 51 418
spec 417 17 419
subst 405 406 372 414 420
= 219 59
refl 369
law 423
subst 422 135 255 323 424
subst 371 403 372 421 425
subst 371 372 368 402 426
subst 370 369 368 427 424
subst 367 368 369 428 216
subst 246 247 248 361 429
mp 223 240 430
intro 431
mp 215 216 432
+ 206 1
= 434 206
imp 435 83
all 436
imp 437 83
+ 241 1
= 439 241
imp 440 83
all 441
imp 442 83
* 241 5
= 363 444
imp 445 83
all 446
imp 447 83
imp 110 448
imp 443 449
v n5
s 451
+ 452 1
= 453 452
imp 454 83
all 455
imp 456 83
* 452 17
+ 458 1
* 452 5
= 459 460
imp 461 83
all 462
imp 463 83
imp 97 464
imp 457 465
all 466
v n6
s 468
+ 469 1
= 470 101
imp 471 83
all 472
imp 473 83
* 469 17
+ 475 1
= 476 124
imp 477 83
all 478
imp 479 83
imp 97 480
imp 474 481
all 482
all 483
spec 133 135 216
spec 484 135 485
spec 467 5 486
spec 450 1 487
spec 86 135 216
mp 438 488 489
mp 97 490 216
intro 491
mp 214 433 492
intro 493
gen 494
gen 495
gen 496
intro 497
imp 106 83
= 101 1
= 117 5
imp 501 83
all 502
imp 503 83
imp 500 504
spec 99 17 216
spec 505 5 506
* 101 152
= 508 184
= 101 17
imp 509 510
* 116 152
= 512 185
= 116 5
imp 513 514
all 515
spec 193 17 216
spec 516 5 517
spec 511 1 518
+ 197 1
= 520 195
imp 521 83
all 522
imp 523 83
* 116 135
+ 525 1
= 526 5
imp 527 83
all 528
imp 529 83
= 8 525
imp 531 83
all 532
imp 533 83
= 195 1
imp 534 535
imp 530 536
spec 178 184 216
spec 537 185 538
mp 201 539 216
= 7 6
imp 541 83
all 542
imp 543 83
= 25 101
imp 545 83
all 546
imp 547 83
= 102 116
imp 549 83
all 550
imp 551 83
* 101 135
+ 553 1
* 116 5
= 554 555
imp 556 83
all 557
imp 558 83
imp 171 559
imp 552 560
= 117 451
imp 562 83
all 563
imp 564 83
* 451 5
= 123 566
imp 567 83
all 568
imp 569 83
imp 97 570
imp 565 571
all 572
+ 451 1
= 574 101
imp 575 83
all 576
imp 577 83
* 451 17
+ 579 1
= 580 124
imp 581 83
all 582
imp 583 83
imp 97 584
imp 578 585
all 586
all 587
spec 133 5 216
spec 588 17 589
spec 573 152 590
spec 561 152 591
imp 504 83
= 8 116
imp 594 83
all 595
imp 596 83
imp 593 597
spec 165 17 216
spec 598 5 599
mp 499 600 216
mp 548 592 601
spec 86 152 216
mp 544 602 603
mp 524 540 604
mp 186 519 605
mp 37 507 606
mp 106 216 607
intro 608
mp 106 216 216
intro 610
mp 499 609 611
intro 612
dne 613
intro 614
gen 615
gen 616
gen 617
mp 205 498 618
intro 619
= 1 17
= 185 184
= 184 508
= 17 101
imp 623 624
imp 552 625
= 508 185
= 101 5
imp 627 628
imp 233 629
all 630
spec 190 5 216
spec 631 17 632
spec 626 1 633
mp 548 634 601
= 1 195
refl 184
law 637
subst 636 184 185 216 638
mp 622 635 639
refl 5
law 641
subst 621 5 17 640 642
mp 37 216 643
intro 644
imp 121 511
= 574 17
imp 647 83
all 648
imp 649 83
imp 650 515
all 651
spec 190 17 216
spec 652 5 653
spec 646 1 654
mp 106 655 216
mp 186 656 216
mp 37 216 657
intro 658
mp 499 645 659
intro 660
dne 661
intro 662
gen 663
gen 664
gen 665
mp 194 620 666
intro 667
* 1 6
= 669 0
= 116 1
= 116 117
= 1 5
refl 1
law 674
subst 673 1 0 216 675
+ 116 0
= 1 677
add0 101
law 679
refl 309
law 681
subst 678 309 101 680 682
subst 672 0 1 676 683
subst 671 102 17 216 684
intro 685
+ 64 1
= 687 0
+ 251 1
= 689 0
imp 690 150
spec 182 64 216
spec 691 1 692
+ 251 5
= 694 1
= 1 248
mulS 1 5
law 697
refl 669
law 699
subst 696 669 687 698 700
subst 695 669 0 216 701
mp 688 693 702
mp 150 686 703
intro 704
+ 195 669
+ 195 0
= 706 707
+ 1 248
+ 1 0
= 709 710
= 248 0
imp 711 712
+ 1 217
= 714 13
= 217 5
imp 715 716
all 717
spec 46 669 216
spec 718 0 719
spec 713 195 720
+ 525 248
= 722 1
* 102 6
+ 116 5
* 725 135
= 726 1
= 553 1
+ 525 0
= 1 729
add0 195
law 731
refl 707
law 733
subst 730 707 195 732 734
= 1 525
refl 195
law 737
subst 736 195 197 216 738
subst 728 195 707 735 739
= 726 369
refl 724
law 742
subst 741 102 17 216 743
subst 727 197 707 740 744
+ 407 101
+ 64 746
+ 1 747
= 1 726
* 300 287
+ 5 116
* 751 255
= 752 1
+ 1 64
+ 754 746
+ 252 1
+ 5 689
= 756 757
spec 23 1 216
spec 22 64 759
spec 758 746 760
* 1 287
* 101 287
+ 762 763
* 116 255
+ 329 765
= 766 1
+ 754 763
+ 252 765
= 769 756
= 765 1
+ 101 407
+ 1 116
= 117 773
spec 15 101 216
spec 774 407 775
* 101 51
+ 777 124
* 116 51
+ 779 122
= 780 1
+ 101 124
+ 116 122
= 783 117
* 116 1
* 1 116
= 785 786
spec 66 101 216
spec 787 5 788
refl 782
law 790
subst 784 124 407 789 791
+ 1 122
= 780 793
spec 53 101 216
refl 778
law 796
subst 794 777 101 795 797
subst 781 782 772 792 798
* 116 343
+ 779 785
= 800 801
* 451 8
* 451 1
+ 566 804
= 803 805
all 806
spec 74 101 216
spec 807 51 808
spec 802 5 809
subst 771 778 772 799 810
subst 771 772 746 776 811
refl 768
law 813
subst 770 763 746 812 814
+ 1 765
= 766 816
= 329 1
+ 52 64
+ 1 251
= 333 820
refl 819
law 822
subst 821 52 1 411 823
spec 417 5 419
subst 818 819 754 824 825
refl 764
law 827
subst 817 762 754 826 828
subst 767 768 755 815 829
* 751 1
+ 59 785
= 831 832
spec 80 1 216
spec 79 101 834
spec 833 287 835
subst 753 764 755 830 836
subst 753 755 748 761 837
* 300 6
* 751 135
= 840 831
= 135 1
+ 5 51
= 25 42
spec 15 5 216
spec 844 51 845
= 1 299
= 299 1
+ 5 0
s 849
= 308 152
add0 5
law 852
refl 850
law 854
subst 851 849 5 853 855
addS 5 0
law 857
subst 848 850 6 856 858
refl 843
law 860
subst 847 843 6 859 861
subst 842 843 287 846 862
refl 839
law 864
subst 841 6 287 863 865
spec 774 1 775
subst 741 102 300 867 743
subst 727 839 750 866 868
subst 727 750 748 838 869
subst 749 724 748 870 743
+ 746 754
* 17 116
+ 873 116
+ 874 252
= 875 1
+ 64 101
+ 1 877
+ 407 878
+ 251 116
+ 5 880
+ 873 881
= 882 1
+ 407 877
+ 1 884
+ 873 880
+ 5 886
= 887 8
+ 873 689
+ 873 1
+ 251 890
= 889 891
* 101 451
+ 893 8
+ 893 1
+ 5 895
= 894 896
all 897
spec 34 407 216
spec 898 64 899
spec 892 101 900
refl 885
law 902
subst 888 884 747 901 903
+ 873 8
+ 5 890
= 905 906
spec 898 1 899
spec 907 877 908
subst 883 885 748 904 909
+ 101 754
+ 407 911
+ 116 252
+ 873 913
= 914 890
= 913 1
+ 101 64
+ 1 917
+ 116 251
+ 5 919
= 920 8
spec 774 64 775
refl 918
law 923
subst 921 917 877 922 924
+ 116 8
+ 5 117
= 926 927
+ 451 8
+ 5 574
= 929 930
all 931
spec 34 101 216
spec 932 1 933
spec 928 64 934
subst 916 918 878 925 935
refl 912
law 937
subst 915 911 878 936 938
+ 874 1
+ 873 117
= 940 941
+ 893 5
+ 943 1
= 944 894
all 945
spec 23 407 216
spec 946 101 947
spec 942 754 948
subst 876 912 879 939 949
subst 876 879 748 910 950
+ 746 669
+ 874 248
= 953 940
= 248 1
= 248 59
subst 956 6 287 863 700
subst 955 762 754 826 957
refl 952
law 959
subst 954 669 754 958 960
= 722 709
= 525 1
= 525 785
subst 964 6 287 863 738
subst 963 763 746 812 965
refl 706
law 967
subst 962 195 746 966 968
subst 723 952 872 961 969
subst 723 872 748 951 970
subst 723 748 724 871 971
subst 723 724 707 745 972
mp 708 721 973
mp 670 705 974
mp 510 216 975
intro 976
gen 977
mp 105 216 978
intro 979
dne 980
intro 981
intro 982
gen 983
gen 984
gen 985
mp 191 668 986
intro 987
+ 5 152
= 989 0
= 152 0
imp 990 991
imp 181 992
all 993
= 710 0
= 0 0
imp 995 996
ind 181
refl 0
law 999
intro 1000
mp 997 998 1001
= 9 0
nz 8
law 1004
s 18
= 1006 1
+ 17 6
= 1 1008
addS 5 1
law 1010
refl 989
law 1012
subst 1009 989 9 1011 1013
subst 1007 989 0 216 1014
mp 1003 1005 1015
intro 1016
dne 1017
intro 1018
intro 1019
gen 1020
mp 994 1002 1021
gen 1022
mp 183 988 1023
intro 1024
= 136 17
imp 1026 83
all 1027
imp 1028 83
spec 148 5 216
= 434 17
imp 1031 83
all 1032
imp 1033 83
= 434 5
imp 1035 83
all 1036
imp 1037 83
imp 97 1038
imp 1034 1039
= 439 17
imp 1041 83
all 1042
imp 1043 83
= 439 5
imp 1045 83
all 1046
imp 1047 83
imp 97 1048
imp 1044 1049
all 1050
spec 114 6 216
spec 1051 1 1052
spec 1040 5 1053
= 17 1
imp 1055 83
imp 1056 1038
imp 110 1057
spec 174 5 216
spec 1058 1 1059
mp 97 1060 216
mp 167 1061 216
mp 171 1054 1062
mp 163 1063 216
mp 1029 1030 1064
intro 1065
dne 1066
intro 1067
intro 1068
gen 1069
gen 1070
mp 179 1025 1071
intro 1072
spec 157 1 216
mp 151 1074 216
= 439 101
imp 1076 83
all 1077
imp 1078 83
spec 1077 1 216
+ 241 5
= 1081 1
+ 101 5
= 1 101
+ 116 17
= 1 1085
refl 1083
law 1087
subst 1086 1083 17 216 1088
refl 17
law 1090
subst 1084 17 1083 1089 1091
= 1081 117
subst 621 5 152 216 642
+ 51 300
+ 101 152
+ 116 6
= 1 1097
= 1097 1
+ 101 343
+ 116 287
= 1101 1
+ 51 102
+ 51 725
= 1104 343
refl 1103
law 1106
subst 1105 102 300 867 1107
+ 116 343
+ 51 117
= 1109 1110
spec 932 51 933
spec 1111 1 1112
subst 1102 1103 1095 1108 1113
= 1097 117
= 6 1
+ 1 51
spec 15 1 216
spec 14 51 1118
= 1 843
= 843 1
s 710
= 850 152
add0 1
law 1124
refl 1122
law 1126
subst 1123 710 1 1125 1127
addS 1 0
law 1129
subst 1121 1122 152 1128 1130
refl 1117
law 1132
subst 1120 1117 152 1131 1133
subst 1116 1117 343 1119 1134
refl 1096
law 1136
subst 1115 152 343 1135 1137
subst 1099 1100 1095 1114 1138
subst 1098 1096 1095 1139 1137
+ 257 1
+ 51 116
+ 1142 5
= 1143 1
+ 1142 1
= 1145 1110
+ 287 1
+ 51 8
= 1147 1148
all 1149
spec 23 51 216
spec 1150 101 1151
spec 1146 1 1152
subst 1144 1103 1095 1108 1153
= 1081 13
= 241 1
spec 774 51 775
+ 116 51
= 1 1158
= 1158 1
s 677
= 1161 152
refl 310
law 1163
subst 1162 309 101 680 1164
addS 101 0
law 1166
subst 1160 310 206 1165 1167
refl 304
law 1169
subst 1159 304 206 1168 1170
subst 1156 304 257 1157 1171
refl 434
law 1173
subst 1155 206 257 1172 1174
subst 1082 1141 1095 1154 1175
subst 1082 1095 1096 1140 1176
subst 1093 152 5 1094 1177
subst 1082 1083 17 1092 1178
mp 1031 1080 1179
intro 1180
mp 1079 216 1181
intro 1182
gen 1183
mp 155 1075 1184
intro 1185
dne 1186
mp 1034 216 1187
intro 1188
= 101 102
= 1 309
refl 307
law 1192
subst 1191 307 17 313 1193
subst 1190 0 1 676 1194
subst 500 25 5 216 1195
mp 37 216 1196
intro 1197
dne 1198
mp 1034 216 1199
intro 1200
mp 151 1189 1201
intro 1202
dne 1203
mp 1034 216 1204
intro 1205
gen 1206
mp 96 216 1207
intro 1208
dne 1209
intro 1210
intro 1211
gen 1212
gen 1213
mp 175 1073 1214
intro 1215
imp 171 83
= 8 135
imp 1218 83
all 1219
imp 1220 83
imp 1217 1221
all 1222
imp 165 1223
all 1224
imp 91 83
imp 180 83
all 1227
imp 1228 83
imp 1226 1229
all 1230
ind 165
spec 91 1 216
mp 91 216 1233
intro 1234
dne 1235
intro 1236
gen 1237
mp 1231 1232 1238
= 25 206
imp 1240 83
all 1241
imp 1242 83
= 8 241
imp 1244 83
all 1245
imp 1246 83
= 8 101
imp 1248 83
all 1249
imp 1250 83
spec 142 1 216
spec 141 17 1252
imp 110 83
spec 598 1 216
= 439 6
imp 1256 83
all 1257
imp 1258 83
imp 504 1259
spec 142 17 216
spec 1260 1 1261
mp 110 1262 216
subst 1048 152 5 1094 1263
mp 1034 216 1264
intro 1265
mp 1254 1255 1266
mp 1251 1253 1267
subst 1247 152 5 1094 1268
mp 1243 216 1269
intro 1270
gen 1271
mp 155 1075 1272
intro 1273
dne 1274
mp 1221 216 1275
intro 1276
= 8 206
imp 1278 83
all 1279
imp 1280 83
spec 91 6 216
subst 1281 0 1 676 1282
mp 1221 216 1283
intro 1284
mp 151 1277 1285
intro 1286
dne 1287
intro 1288
gen 1289
intro 1290
gen 1291
mp 1225 1239 1292
mp 166 1216 1293
intro 1294
imp 991 83
= 6 152
imp 1297 83
all 1298
imp 1299 83
imp 1296 1300
imp 157 1301
all 1302
imp 996 83
= 0 152
imp 1305 83
all 1306
imp 1307 83
imp 1304 1308
ind 157
mp 996 216 1000
intro 1311
dne 1312
intro 1313
mp 1309 1310 1314
= 152 152
spec 1298 1 216
refl 152
law 1318
mp 1316 1317 1319
intro 1320
intro 1321
intro 1322
gen 1323
mp 1303 1315 1324
mp 158 1295 1325
intro 1326
nz 1
law 1328
= 989 849
+ 1 6
= 1331 710
= 6 0
imp 1332 1333
+ 1 135
= 1335 13
= 135 5
imp 1336 1337
all 1338
spec 46 152 216
spec 1339 0 1340
spec 1334 5 1341
= 1008 1
+ 135 5
= 1344 1
= 1 307
refl 849
law 1347
subst 1346 849 5 853 1348
subst 1345 5 849 1349 216
+ 51 13
= 1 1344
+ 255 5
= 1353 1
+ 51 18
= 1355 343
spec 844 1 845
refl 1148
law 1358
subst 1356 8 13 1357 1359
+ 255 1
+ 51 25
= 1361 1362
spec 1150 5 1151
spec 1363 1 1364
subst 1354 1148 1351 1360 1365
= 1344 13
refl 7
law 1368
subst 1367 6 287 863 1369
subst 1345 1147 1351 1366 1370
subst 1352 7 1351 1371 1369
+ 5 343
+ 17 287
= 1374 1
+ 17 343
= 1376 1362
+ 101 8
+ 5 102
= 1378 1379
all 1380
spec 34 5 216
spec 1381 51 1382
spec 1377 1 1383
subst 1375 1148 1351 1360 1384
= 1008 25
subst 1386 152 343 1135 1013
subst 1343 1373 1351 1385 1387
subst 1343 1351 7 1372 1388
subst 1343 7 849 1350 1389
mp 1330 1342 1390
mp 991 1329 1391
mp 83 216 1392
intro 1393
gen 1394
mp 146 216 1395
intro 1396
dne 1397
intro 1398
gen 1399
mp 149 1327 1400
intro 1401
= 434 135
imp 1403 83
all 1404
imp 1405 83
spec 1404 1 216
+ 206 5
= 1408 152
= 1 1083
refl 25
law 1411
subst 1410 25 5 216 1412
subst 621 5 25 1413 642
= 1408 1
+ 51 42
s 25
s 1083
= 1 1418
= 1418 1
+ 42 51
+ 5 101
+ 1422 51
= 1423 1
+ 1 255
= 1373 1148
spec 34 1 216
spec 33 51 1427
spec 1426 17 1428
+ 1 299
+ 5 304
= 1431 8
refl 1430
law 1433
subst 1432 299 255 303 1434
+ 1422 1
= 1436 1379
spec 22 17 759
spec 1437 51 1438
subst 1424 1430 1425 1435 1439
subst 1424 1425 1416 1429 1440
s 42
= 1 1423
+ 42 0
s 1444
+ 1422 0
s 1446
= 1447 152
add0 42
law 1449
refl 1445
law 1451
subst 1448 1444 42 1450 1452
addS 42 0
law 1454
subst 1424 1445 1442 1453 1455
refl 1421
law 1457
subst 1443 1421 1442 1456 1458
= 1418 152
spec 301 1 302
refl 1417
law 1462
subst 1460 25 42 1461 1463
subst 1420 1442 1421 1459 1464
subst 1420 1421 1416 1441 1465
subst 1419 1417 1416 1466 1463
+ 257 5
= 1468 1
+ 51 1083
= 1470 343
refl 1362
law 1472
subst 1471 25 42 1461 1473
= 1141 1103
spec 1150 17 1151
spec 1475 1 1476
subst 1469 1362 1416 1474 1477
= 1408 13
refl 136
law 1480
subst 1479 135 255 323 1481
subst 1415 1361 1416 1478 1482
subst 1415 1416 1417 1467 1483
subst 1409 25 5 1414 1484
mp 137 1407 1485
intro 1486
mp 1406 216 1487
intro 1488
gen 1489
mp 96 216 1490
intro 1491
dne 1492
intro 1493
gen 1494
gen 1495
mp 143 1402 1496
intro 1497
* 451 101
+ 1499 1
= 1500 122
imp 1501 83
all 1502
imp 1503 83
* 468 116
+ 1505 1
= 1506 1499
imp 1507 83
all 1508
imp 1509 83
+ 407 785
+ 1499 1511
= 1512 122
spec 1508 1511 216
+ 873 64
+ 1505 1515
= 1516 270
+ 451 5
= 1 451
+ 468 17
= 1 1520
refl 1518
law 1522
subst 1521 1518 116 216 1523
refl 116
law 1525
subst 1519 116 1518 1524 1526
* 1520 5
+ 873 1528
+ 1505 1529
* 1520 1
= 1530 1531
= 1 725
refl 102
law 1534
subst 1533 102 17 216 1535
subst 1084 17 102 1536 1091
= 1530 1
* 1 451
+ 407 893
+ 1539 1540
+ 64 1541
* 1518 102
* 1520 725
= 1 1544
= 1544 1
+ 5 451
* 1547 300
+ 17 468
* 1549 751
= 1550 1
+ 64 407
+ 1539 893
+ 1552 1553
+ 251 873
* 5 468
* 116 468
+ 1556 1557
+ 1555 1558
= 1559 1
+ 407 1553
+ 64 1561
+ 873 1558
+ 251 1563
= 1564 689
+ 1556 1
+ 873 1566
+ 1556 890
= 1567 1568
spec 898 1539 899
spec 1569 893 1570
refl 1562
law 1572
subst 1565 1561 1541 1571 1573
+ 1555 1
= 1575 891
+ 335 5
+ 1577 1
+ 335 8
= 1578 1579
all 1580
spec 23 64 216
spec 1581 407 1582
spec 1576 1553 1583
subst 1560 1562 1542 1574 1584
* 5 300
* 451 300
+ 1586 1587
* 17 751
* 468 751
+ 1589 1590
= 1591 1
+ 1552 1587
+ 1555 1590
= 1594 1575
= 1590 1
+ 804 1499
* 468 5
+ 1598 1505
= 1599 1
+ 1539 1499
+ 1556 1505
= 1602 1566
* 468 1
* 1 468
= 1604 1605
spec 66 451 216
spec 1606 101 1607
refl 1601
law 1609
subst 1603 1499 893 1608 1610
+ 1 1505
= 1599 1612
spec 1606 1 1607
refl 1597
law 1615
subst 1613 804 1539 1614 1616
subst 1600 1601 1553 1611 1617
* 468 8
+ 1598 1604
= 1619 1620
v n7
* 1622 8
* 1622 5
* 1622 1
+ 1624 1625
= 1623 1626
all 1627
spec 74 451 216
spec 1628 1 1629
spec 1621 101 1630
subst 1596 1597 1553 1618 1631
refl 1593
law 1633
subst 1595 1587 1553 1632 1634
+ 1 1590
= 1591 1636
= 1589 1
+ 59 407
+ 69 873
+ 1 873
= 1640 1641
= 70 296
spec 66 5 216
spec 1643 1 1644
refl 1639
law 1646
subst 1642 59 64 1645 1647
spec 350 1 351
spec 72 101 1649
subst 1638 1639 1552 1648 1650
refl 1588
law 1652
subst 1637 1586 1552 1651 1653
subst 1592 1593 1554 1635 1654
* 1549 1
+ 70 1604
= 1656 1657
* 1083 1
+ 269 59
= 1659 1660
all 1661
spec 80 5 216
spec 1662 451 1663
spec 1658 300 1664
subst 1551 1588 1554 1655 1665
subst 1551 1554 1542 1585 1666
* 1547 102
* 1549 725
= 1669 1656
refl 1668
law 1671
subst 1670 102 300 867 1672
* 1 725
= 1544 1674
+ 468 1
+ 1 468
= 1676 1677
spec 15 451 216
spec 1678 5 1679
refl 1543
law 1681
subst 1675 1518 1547 1680 1682
subst 1546 1668 1548 1673 1683
subst 1546 1548 1542 1667 1684
subst 1545 1543 1542 1685 1682
+ 1539 407
+ 64 1687
+ 893 1688
+ 1556 873
+ 251 1690
+ 1557 1691
= 1692 1
+ 893 1687
+ 64 1694
+ 1557 1690
+ 251 1696
= 1697 689
= 1696 1
+ 893 407
+ 1539 1700
+ 1557 873
+ 1556 1702
= 1703 1566
+ 1557 1
+ 1 1557
= 1705 1706
spec 15 893 216
spec 1707 407 1708
refl 1701
law 1710
subst 1704 1700 1540 1709 1711
+ 1557 1566
+ 1556 1705
= 1713 1714
* 451 1622
+ 1716 8
+ 1716 1
+ 5 1718
= 1717 1719
all 1720
spec 34 893 216
spec 1721 1539 1722
spec 1715 407 1723
subst 1699 1701 1541 1712 1724
refl 1695
law 1726
subst 1698 1694 1541 1725 1727
+ 1557 689
+ 251 1705
= 1729 1730
spec 1721 64 1722
spec 1731 1687 1732
subst 1693 1695 1542 1728 1733
* 1518 1
+ 407 1735
+ 893 1736
+ 1557 1529
= 1738 1705
= 1529 1
+ 64 1539
+ 407 1741
+ 251 1556
+ 873 1743
= 1744 1
+ 407 1539
+ 64 1746
+ 873 1556
+ 251 1748
= 1749 689
= 890 1641
spec 15 407 216
spec 1751 1539 1752
refl 1747
law 1754
subst 1750 1746 1687 1753 1755
spec 892 1539 900
subst 1745 1747 1688 1756 1757
= 1529 890
= 1528 1
* 1547 1
* 1549 5
= 1762 1
+ 59 804
+ 69 1598
= 1765 1
+ 64 804
+ 251 1598
= 1768 689
refl 1767
law 1770
subst 1769 804 1539 1614 1771
+ 1 1598
= 1765 1773
refl 1764
law 1775
subst 1774 59 64 1645 1776
subst 1766 1767 1741 1772 1777
spec 1658 1 1664
subst 1763 1764 1741 1778 1779
= 1528 64
refl 1735
law 1782
subst 1781 1518 1547 1680 1783
subst 1760 1761 1741 1780 1784
refl 1736
law 1786
subst 1759 1735 1741 1785 1787
subst 1740 1742 1688 1758 1788
refl 1737
law 1790
subst 1739 1736 1688 1789 1791
+ 1 1529
= 1530 1793
+ 1499 1736
refl 1795
law 1796
subst 1794 1499 893 1608 1797
subst 1538 1737 1689 1792 1798
subst 1538 1689 1542 1734 1799
subst 1538 1542 1543 1686 1800
subst 1532 102 17 1537 1801
subst 1517 1518 116 1527 1802
mp 1513 1514 1803
intro 1804
mp 1510 216 1805
intro 1806
gen 1807
mp 105 216 1808
intro 1809
dne 1810
mp 1504 216 1811
intro 1812
gen 1813
mp 120 216 1814
intro 1815
dne 1816
intro 1817
intro 1818
gen 1819
gen 1820
gen 1821
gen 1822
mp 134 1498 1823
intro 1824
= 926 17
spec 576 8 216
+ 451 18
= 1828 1
= 1828 13
= 1 116
+ 451 17
= 1 1832
refl 725
law 1834
subst 1833 725 101 216 1835
refl 101
law 1837
subst 1831 101 725 1836 1838
+ 1 751
+ 725 1
+ 1832 5
= 1 1842
= 1842 1
+ 751 1
+ 17 451
+ 1846 5
= 1847 1
+ 5 773
spec 1381 1 1382
spec 32 116 1850
+ 17 1518
= 1852 25
+ 1 451
= 574 1854
spec 15 116 216
spec 1855 1 1856
refl 927
law 1858
subst 1853 117 773 1857 1859
+ 1846 1
+ 17 574
= 1861 1862
+ 1083 1
= 1864 1378
all 1865
spec 23 5 216
spec 1866 116 1867
spec 1863 1 1868
subst 1848 927 1849 1860 1869
subst 1848 1849 1840 1851 1870
= 1842 13
spec 1855 5 1856
refl 1841
law 1874
subst 1872 725 751 1873 1875
subst 1844 1845 1840 1871 1876
subst 1843 1841 1840 1877 1875
+ 116 13
+ 5 17
+ 451 1880
= 1881 1
+ 1 725
+ 5 1832
= 1884 8
refl 1883
law 1886
subst 1885 725 751 1873 1887
+ 468 8
+ 5 1676
= 1889 1890
all 1891
spec 34 116 216
spec 1892 1 1893
spec 931 5 1894
subst 1882 1883 1840 1888 1895
= 1828 574
refl 926
law 1898
subst 1897 8 13 1357 1899
subst 1829 1879 1840 1896 1900
subst 1829 1840 1841 1878 1901
subst 1830 725 101 1839 1902
subst 1829 102 17 1537 1903
mp 1826 1827 1904
intro 1905
mp 578 216 1906
intro 1907
gen 1908
mp 105 216 1909
intro 1910
dne 1911
mp 233 216 1912
intro 1913
gen 1914
mp 105 216 1915
intro 1916
dne 1917
intro 1918
intro 1919
gen 1920
gen 1921
gen 1922
mp 115 1825 1923
intro 1924
= 849 1
spec 95 0 216
= 307 1
subst 1928 5 1 216 853
mp 1926 1927 1929
intro 1930
intro 1931
gen 1932
gen 1933
mp 100 1925 1934
intro 1935
spec 89 1 216
spec 3 1 216
mp 3 1937 1938
intro 1939
gen 1940
mp 92 1936 1941
intro 1942
= 710 1
spec 84 0 216
mp 1944 1945 1125
intro 1946
gen 1947
mp 87 1943 1948
intro 1949
+ 101 17
* 1951 5
= 1952 1
* 1 18
* 5 1951
= 1955 1
+ 296 64
+ 407 251
= 1958 1
+ 70 64
+ 124 251
+ 124 1
= 1961 1962
spec 66 1 216
spec 65 5 1964
refl 1960
law 1966
subst 1963 64 59 1965 1967
= 1958 820
spec 65 17 1964
refl 1957
law 1971
subst 1969 296 70 1970 1972
subst 1959 1960 77 1968 1973
* 5 102
+ 407 59
= 1975 1976
spec 73 17 418
spec 1977 5 1978
subst 1956 1957 77 1974 1979
* 1951 1
* 1 1951
= 1981 1982
spec 66 18 216
spec 1983 1 1984
subst 1953 1954 77 1980 1985
gen 1986
gen 1987
gen 1988
mp 81 1950 1989
intro 1990
* 17 989
+ 69 184
= 1992 1993
imp 72 1994
all 1995
* 5 710
* 5 0
+ 59 1998
= 1997 1999
ind 72
* 17 849
= 2002 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 2006 2007
* 17 0
= 1 2009
mul0 5
law 2011
refl 1998
law 2013
subst 2010 1998 0 2012 2014
refl 2005
law 2016
subst 2008 0 1998 2015 2017
= 1 2006
add0 59
law 2020
subst 2019 2005 59 2021 2017
subst 2004 2005 1999 2018 2022
= 2002 70
refl 1997
law 2025
subst 2024 710 1 1125 2026
subst 2003 59 1999 2023 2027
mp 2000 2001 2028
* 101 1008
= 2030 1
* 17 9
* 101 1006
= 2033 1
+ 68 17
* 101 18
+ 2036 101
= 2037 1
+ 71 17
+ 263 124
+ 2040 101
= 2041 1
+ 70 17
+ 69 2043
+ 124 101
+ 263 2045
+ 263 1
= 2046 2047
mulS 17 1
law 2049
subst 636 184 2043 2050 638
refl 2044
law 2052
subst 2048 2043 184 2051 2053
+ 2040 1
+ 263 1962
= 2055 2056
* 116 101
+ 2058 5
+ 2059 1
+ 2058 8
= 2060 2061
all 2062
spec 23 69 216
spec 2063 70 2064
spec 2057 17 2065
subst 2042 2044 1993 2054 2066
= 2037 300
refl 2035
law 2069
subst 2068 68 71 216 2070
subst 2038 2039 1993 2067 2071
mulS 17 8
law 2073
subst 2034 2035 1993 2072 2074
= 2030 269
refl 1992
law 2077
subst 2076 989 9 1011 2078
subst 2031 2032 1993 2075 2079
intro 2080
gen 2081
mp 1996 2029 2082
gen 2083
gen 2084
mp 75 1991 2085
intro 2086
* 152 5
= 185 2088
imp 65 2089
all 2090
* 1 0
= 2092 48
ind 65
= 1998 1
* 0 5
= 1 2096
spec 49 1 216
refl 48
law 2099
subst 2097 48 0 2098 2100
mul0 1
law 2102
subst 2095 0 48 2101 2103
mp 2093 2094 2104
= 197 1
+ 59 5
+ 69 17
= 2108 1
+ 64 5
* 6 17
= 1 2111
spec 62 1 216
spec 61 5 2113
refl 2088
law 2115
subst 2112 2088 2110 2114 2116
= 2108 42
refl 2107
law 2119
subst 2118 59 64 216 2120
subst 2109 2110 2088 2117 2121
mulS 5 1
law 2123
subst 2106 2107 2088 2122 2124
intro 2125
gen 2126
mp 2091 2105 2127
gen 2128
mp 67 2087 2129
intro 2130
* 6 152
+ 185 152
= 2132 2133
imp 61 2134
all 2135
* 152 0
+ 2092 0
= 2137 2138
ind 61
* 6 0
= 2141 1
= 0 1
+ 1998 0
= 1 2144
add0 2092
law 2146
refl 2138
law 2148
subst 2145 2138 2092 2147 2149
= 1 1998
refl 2092
law 2152
subst 2151 2092 0 2103 2153
subst 2143 2092 2138 2150 2154
mul0 152
law 2156
subst 2142 0 2138 2155 2157
mp 2139 2140 2158
* 135 6
= 2160 1
+ 58 6
+ 247 135
= 2163 1
+ 60 6
+ 69 5
+ 2166 135
= 2167 1
+ 60 5
s 2169
+ 2166 17
s 2171
= 2172 1
+ 2107 1
s 2174
+ 2108 5
s 2176
= 2177 1
+ 2107 152
+ 2108 6
= 2180 1331
= 1 197
refl 185
law 2183
subst 2182 185 2107 2124 2184
refl 2179
law 2186
subst 2181 2107 185 2185 2187
= 1 2180
addS 2107 1
law 2190
subst 2189 2179 2175 2191 2187
subst 2178 2179 2133 2188 2192
= 2172 152
+ 2166 1
+ 2007 5
= 2195 2196
+ 263 5
+ 2198 1
+ 2047 5
= 2199 2200
all 2201
spec 29 59 216
spec 2202 1 2203
spec 2197 5 2204
refl 2170
law 2206
subst 2194 2169 2174 2205 2207
subst 2173 2175 2133 2193 2208
addS 60 5
law 2210
subst 2168 2170 2133 2209 2211
= 2163 1335
refl 2162
law 2214
subst 2213 58 60 216 2215
subst 2164 2165 2133 2212 2216
mulS 6 1
law 2218
subst 2161 2162 2133 2217 2219
intro 2220
gen 2221
mp 2136 2159 2222
gen 2223
mp 63 2131 2224
intro 2225
* 51 152
= 2227 152
imp 56 2228
all 2229
* 51 0
= 2231 0
ind 56
mul0 51
law 2234
mp 2232 2233 2235
* 51 6
= 2237 1
+ 55 51
+ 260 51
= 2240 1
+ 55 0
s 2242
+ 260 0
s 2244
= 2245 1
s 55
s 260
= 2248 152
refl 2247
law 2250
subst 2249 55 1 216 2251
= 2245 152
add0 55
law 2254
refl 2243
law 2256
subst 2253 2242 55 2255 2257
subst 2246 2247 152 2252 2258
addS 55 0
law 2260
subst 2241 2243 152 2259 2261
mulS 51 1
law 2263
subst 2238 2239 152 2262 2264
intro 2265
gen 2266
mp 2230 2236 2267
mp 57 2226 2268
intro 2269
= 332 1
+ 2092 1
+ 1998 5
= 2273 1
= 2273 13
refl 2272
law 2276
subst 2275 2092 0 2103 2277
subst 2274 2 1 1938 2278
mulS 1 0
law 2280
subst 2271 2272 1 2279 2281
gen 2282
mp 54 2270 2283
intro 2284
* 0 152
= 2286 0
imp 49 2287
all 2288
* 0 0
= 2290 0
ind 49
mul0 0
law 2293
mp 2291 2292 2294
* 0 6
= 2296 1
+ 48 0
+ 2096 0
= 2299 1
add0 48
law 2301
subst 2300 48 0 216 2302
mulS 0 1
law 2304
subst 2297 2298 0 2303 2305
intro 2306
gen 2307
mp 2289 2295 2308
mp 50 2285 2309
intro 2310
= 102 25
imp 2312 510
= 117 8
imp 2314 514
all 2315
spec 40 17 216
spec 2316 5 2317
spec 2313 1 2318
= 1083 1
= 1422 1
spec 14 5 1118
subst 2321 13 8 2322 216
subst 2320 42 8 2323 1461
mp 36 2319 2324
intro 2325
gen 2326
gen 2327
gen 2328
mp 47 2311 2329
intro 2330
+ 17 152
= 2332 989
imp 2333 37
imp 38 2334
all 2335
= 849 710
imp 2337 93
ind 38
subst 1928 710 1 1125 216
subst 1055 849 1 2340 1349
intro 2341
mp 2338 2339 2342
= 1417 9
inj 25 8
law 2345
+ 101 6
= 2347 1
subst 2348 989 9 1011 216
= 1 2347
addS 17 1
law 2351
refl 2332
law 2353
subst 2350 2332 1417 2352 2354
subst 1420 2332 9 2349 2355
mp 2344 2346 2356
mp 36 216 2357
intro 2358
intro 2359
gen 2360
mp 2336 2343 2361
gen 2362
gen 2363
mp 41 2331 2364
intro 2365
+ 101 18
= 2367 1
+ 1951 5
= 2369 1
+ 1880 1
+ 17 101
+ 2372 1
+ 17 102
= 2373 2374
spec 1866 17 1867
spec 2375 1 2376
= 2369 13
spec 301 5 302
refl 19
law 2380
subst 2378 18 1880 2379 2381
subst 2370 2371 31 2377 2382
= 1 2369
+ 1951 1
+ 101 25
= 2385 2386
= 1841 926
all 2388
spec 23 17 216
spec 2389 5 2390
spec 2387 1 2391
subst 2384 19 20 2392 2381
subst 2368 19 31 2383 2393
gen 2394
gen 2395
gen 2396
mp 35 2366 2397
intro 2398
+ 17 13
+ 1083 17
= 1 2401
spec 2389 1 2390
spec 1865 5 2403
refl 26
law 2405
subst 2402 26 2400 2404 2406
= 2367 102
refl 20
law 2409
subst 2408 8 13 1357 2410
subst 2368 2400 26 2407 2411
subst 2370 20 26 2412 2392
gen 2413
gen 2414
gen 2415
mp 30 2399 2416
intro 2417
+ 18 152
+ 17 989
= 2419 2420
imp 21 2421
all 2422
+ 8 0
+ 5 710
= 2424 2425
ind 21
+ 18 0
= 2428 1
= 18 25
= 1 849
refl 710
law 2432
subst 2431 710 1 1125 2433
refl 8
law 2435
subst 2430 1 710 2434 2436
add0 8
law 2438
subst 2429 8 2425 2437 2439
mp 2426 2427 2440
+ 1951 6
= 2442 1
s 19
s 2369
= 2445 1
s 20
s 2367
= 2448 1
+ 17 9
+ 101 1006
= 2451 102
refl 2450
law 2453
subst 2452 9 989 1014 2454
= 1 2451
addS 17 8
law 2457
subst 2456 2450 2447 2458 2454
subst 2449 2450 2420 2455 2459
= 2445 152
refl 2444
law 2462
subst 2461 19 20 216 2463
subst 2446 2447 2420 2460 2464
addS 18 1
law 2466
subst 2443 2444 2420 2465 2467
intro 2468
gen 2469
mp 2423 2441 2470
gen 2471
gen 2472
mp 24 2418 2473
intro 2474
+ 152 5
= 989 2476
imp 14 2477
all 2478
= 710 2
ind 14
+ 0 5
= 1 2482
refl 2
law 2484
subst 2483 2 1 1938 2485
subst 1926 1 2 2486 1125
mp 2480 2481 2487
s 13
+ 6 17
= 1 2490
spec 11 1 216
spec 10 5 2492
refl 2476
law 2494
subst 2491 2476 2489 2493 2495
= 1006 152
refl 9
law 2498
subst 2497 8 13 216 2499
subst 1007 2489 2476 2496 2500
subst 1343 9 2476 2501 1011
intro 2502
gen 2503
mp 2479 2488 2504
gen 2505
mp 16 2475 2506
intro 2507
+ 6 152
s 989
= 2509 2510
imp 10 2511
all 2512
+ 152 0
= 2514 1122
ind 10
+ 6 0
= 2517 1
subst 1297 1 710 2434 1319
add0 152
law 2520
subst 2518 152 1122 2519 2521
mp 2515 2516 2522
+ 135 6
= 2524 1
s 7
s 1344
= 2527 1
s 9
s 1006
= 2530 152
refl 2529
law 2532
subst 2531 9 989 1014 2533
= 2527 152
refl 2526
law 2536
subst 2535 7 9 216 2537
subst 2528 2529 2510 2534 2538
addS 6 1
law 2540
subst 2525 2526 2510 2539 2541
intro 2542
gen 2543
mp 2513 2523 2544
gen 2545
mp 12 2508 2546
intro 2547
+ 0 152
= 2549 152
imp 3 2550
all 2551
+ 0 0
= 2553 0
ind 3
add0 0
law 2556
mp 2554 2555 2557
+ 0 6
= 2559 1
s 2
s 2482
= 2562 152
refl 2561
law 2564
subst 2563 2 1 216 2565
addS 0 1
law 2567
subst 2560 2561 152 2566 2568
intro 2569
gen 2570
mp 2552 2558 2571
mp 4 2548 2572"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 7
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 7 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, (((((Nat.succ n0) * n1) + n3) = ((Nat.succ n0) * n2)) → False)) → False) → ((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False)) → ((((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((((Nat.succ n0) * n1) + n3) = ((Nat.succ n0) * n2)) → False)) → False)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, ((((Nat.succ n0) * n1) + n3) = ((Nat.succ n0) * n2))) → (∃ n3 : Nat, ((n1 + n3) = n2))) ∧ ((∃ n3 : Nat, ((n1 + n3) = n2)) → (∃ n3 : Nat, ((((Nat.succ n0) * n1) + n3) = ((Nat.succ n0) * n2)))))))) :=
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
