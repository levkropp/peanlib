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





/- Lemmas used for comparing an exported theorem to a familiar Lean
   statement. There is no import of Mathlib and no reference to a theorem
   being ported. The independent PA derivation needs none of this file. -/
namespace Peanlib.Compare
set_option genInjectivity false

def delta (x y : Nat) : Nat := x - y + (y - x)
def below (a b : Nat) : Prop := ∃ k : Nat, a + k = b
def gap (a b z : Nat) : Prop := (a + z = b → False) → b + z = a

theorem leIff (x y : Nat) : below x y ↔ x ≤ y :=
  ⟨fun ⟨_, e⟩ => Nat.le.intro e, Nat.le.dest⟩

theorem ltIff (x y : Nat) : below x.succ y ↔ x < y :=
  leIff _ _

theorem dvdIff (x y : Nat) : (∃ z : Nat, x * z = y) ↔ x ∣ y :=
  ⟨fun ⟨z,e⟩ => ⟨z,e.symm⟩, fun ⟨z,e⟩ => ⟨z,e.symm⟩⟩

theorem biIff {P Q R S : Prop} (h : P ↔ R) (k : Q ↔ S) :
    ((P → Q) ∧ (Q → P)) ↔ (R ↔ S) :=
  ⟨fun f => ⟨(imp_congr h k).mp f.1, (imp_congr k h).mp f.2⟩,
   fun f => ⟨(imp_congr h k).mpr f.mp, (imp_congr k h).mpr f.mpr⟩⟩

theorem orIff (em : ∀ P : Prop, P ∨ ¬P) {P Q R S : Prop} (h : P ↔ R) (k : Q ↔ S) :
    ((P → False) → Q) ↔ (R ∨ S) :=
  ⟨fun f => (em P).elim (fun p => .inl (h.mp p)) (fun n => .inr (k.mp (f n))),
   fun f n => f.elim (fun r => False.elim (n (h.mpr r))) k.mpr⟩

-- Prove these calculations from the recursion equations to avoid
-- importing extensionality through simplification lemmas.
theorem subZero {x y : Nat} (h : x ≤ y) : x - y = 0 := by
  induction x generalizing y with
  | zero => exact Nat.zero_sub _
  | succ x ih =>
    cases y with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ y => exact (Nat.succ_sub_succ x y).trans (ih (Nat.le_of_succ_le_succ h))

theorem undo (x z : Nat) : x + z - x = z := by
  induction x with
  | zero => exact Nat.zero_add z
  | succ x ih =>
    exact (congrArg (fun a => a - x.succ) (Nat.succ_add x z)).trans
      ((Nat.succ_sub_succ (x + z) x).trans ih)

theorem readSub {x y z : Nat} (h : x + z = y) : z = y - x :=
  (undo x z).symm.trans (congrArg (fun a => a - x) h)

theorem addSub {x y : Nat} (h : x ≤ y) : x + (y - x) = y :=
  let ⟨_,h⟩ := Nat.le.dest h
  (congrArg (fun a => x + a) (readSub h)).symm.trans h

theorem subIff (x y z : Nat) :
    ((below y x → y + z = x) ∧ (below x y → z = 0)) ↔ z = x - y := by
  constructor
  · intro h
    exact (Nat.le_total y x).elim
      (fun g => readSub (h.1 (Nat.le.dest g)))
      (fun g => (h.2 (Nat.le.dest g)).trans (subZero g).symm)
  · intro h
    subst z
    exact ⟨fun g => addSub ((leIff _ _).mp g), fun g => subZero ((leIff _ _).mp g)⟩

theorem distIff (x y z : Nat) : gap x y z ↔ z = delta x y := by
  constructor
  · intro h
    by_cases f : x + z = y
    · have e := subZero (Nat.le.intro f)
      exact (readSub f).trans ((Nat.zero_add _).symm.trans
        (congrArg (fun a => a + (y - x)) e.symm))
    · have g := h f
      exact (readSub g).trans (congrArg (fun a => (x - y) + a) (subZero (Nat.le.intro g)).symm)
  · intro h
    subst z
    intro f
    cases Nat.le_total x y with
    | inl le =>
      have e : delta x y = y - x :=
        (congrArg (fun a => a + (y - x)) (subZero le)).trans (Nat.zero_add _)
      exact False.elim (f ((congrArg (fun a => x + a) e).trans (addSub le)))
    | inr le =>
      have e : delta x y = x - y := congrArg (fun a => (x - y) + a) (subZero le)
      exact (congrArg (fun a => y + a) e).trans (addSub le)

theorem minRight {x y : Nat} (g : y ≤ x) : min x y = y := by
  by_cases h : x ≤ y
  · exact (Nat.min_eq_left h).trans (Nat.le_antisymm h g)
  · exact if_neg h

theorem maxLeft {x y : Nat} (g : y ≤ x) : max x y = x := by
  by_cases h : x ≤ y
  · exact (Nat.max_eq_right h).trans (Nat.le_antisymm g h)
  · exact if_neg h

theorem minIff (x y z : Nat) :
    ((below x y → z = x) ∧ (below y x → z = y)) ↔ z = min x y := by
  constructor
  · intro h
    exact (Nat.le_total x y).elim
      (fun g => (h.1 (Nat.le.dest g)).trans (Nat.min_eq_left g).symm)
      (fun g => (h.2 (Nat.le.dest g)).trans (minRight g).symm)
  · intro h
    exact ⟨fun g => h.trans (Nat.min_eq_left ((leIff _ _).mp g)),
           fun g => h.trans (minRight ((leIff _ _).mp g))⟩

theorem maxIff (x y z : Nat) :
    ((below x y → z = y) ∧ (below y x → z = x)) ↔ z = max x y := by
  constructor
  · intro h
    exact (Nat.le_total x y).elim
      (fun g => (h.1 (Nat.le.dest g)).trans (Nat.max_eq_right g).symm)
      (fun g => (h.2 (Nat.le.dest g)).trans (maxLeft g).symm)
  · intro h
    exact ⟨fun g => h.trans (Nat.max_eq_right ((leIff _ _).mp g)),
           fun g => h.trans (maxLeft ((leIff _ _).mp g))⟩

-- These statements use the unconditional negative export. Recover only
-- the specific decidable facts needed for this arithmetic fragment.
def nle (x y : Nat) : Prop := (∀ k : Nat, x + k = y → False) → False

theorem nleIff (x y : Nat) : nle x y ↔ x ≤ y :=
  ⟨fun h => Decidable.byContradiction (fun bad => h (fun _ e => bad (Nat.le.intro e))),
   fun h bad => let ⟨k,e⟩ := Nat.le.dest h; bad k e⟩

theorem nltIff (x y : Nat) : nle x.succ y ↔ x < y := nleIff _ _

theorem nside (x y a b c d : Nat) :
    (((nle x y → a = b) → (nle y x → c = d) → False) → False) ↔
      ((below x y → a = b) ∧ (below y x → c = d)) := by
  have xy := (nleIff x y).trans (leIff x y).symm
  have yx := (nleIff y x).trans (leIff y x).symm
  exact ⟨fun k => ⟨fun h => Decidable.byContradiction (fun f => k (fun p _ => f (p (xy.mpr h)))),
                    fun h => Decidable.byContradiction (fun f => k (fun _ q => f (q (yx.mpr h))))⟩,
         fun k f => f (fun h => k.1 (xy.mp h)) (fun h => k.2 (yx.mp h))⟩

theorem nsubIff (x y z : Nat) :
    (((nle y x → y + z = x) → (nle x y → z = 0) → False) → False) ↔ z = x - y :=
  (nside _ _ _ _ _ _).trans (subIff x y z)

theorem nminIff (x y z : Nat) :
    (((nle x y → z = x) → (nle y x → z = y) → False) → False) ↔ z = min x y :=
  (nside _ _ _ _ _ _).trans (minIff x y z)

theorem nmaxIff (x y z : Nat) :
    (((nle x y → z = y) → (nle y x → z = x) → False) → False) ↔ z = max x y :=
  (nside _ _ _ _ _ _).trans (maxIff x y z)

-- Quotients and remainders. The fuel arguments in the two Lean
-- definitions decrease in lockstep, so we can reason about both at once.
theorem splitFuel (m : Nat) (hm : 0 < m) (fuel n : Nat) (hn : n < fuel) :
    m * Nat.div.go m hm fuel n hn + Nat.modCore.go m hm fuel n hn = n := by
  induction fuel generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ k ih =>
    rw [Nat.div.go, Nat.modCore.go]
    by_cases h : m ≤ n
    · rw [dif_pos h, dif_pos h, Nat.mul_succ, Nat.add_comm (_ * _), Nat.add_assoc]
      exact (congrArg (fun r => m + r) (ih _ (Nat.div_rec_fuel_lemma hm h hn))).trans (addSub h)
    · rw [dif_neg h, dif_neg h]
      exact Nat.zero_add _

theorem splitCore {m : Nat} (hm : 0 < m) (n : Nat) :
    m * (n / m) + Nat.modCore n m = n := by
  change m * Nat.div n m + Nat.modCore n m = n
  unfold Nat.div Nat.modCore
  rw [dif_pos hm, dif_pos hm]
  exact splitFuel m hm _ n _

theorem remSmall {m n : Nat} (h : n < m) : Nat.modCore n m = n := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le n) h
  unfold Nat.modCore
  rw [dif_pos hm, Nat.modCore.go, dif_neg (Nat.not_le_of_lt h)]

theorem splitNat {m : Nat} (hm : 0 < m) (n : Nat) :
    m * (n / m) + n % m = n := by
  have e : n % m = Nat.modCore n m := by
    cases n with
    | zero => exact (remSmall hm).symm
    | succ n =>
      change (if m ≤ n.succ then Nat.modCore n.succ m else n.succ) = _
      by_cases h : m ≤ n.succ
      · exact if_pos h
      · exact (if_neg h).trans (remSmall (Nat.lt_of_not_ge h)).symm
  exact (congrArg (fun r => m * (n / m) + r) e).trans (splitCore hm n)

theorem byZero (n : Nat) : n / 0 = 0 := by
  change Nat.div n 0 = _
  unfold Nat.div
  exact dif_neg (Nat.not_lt_zero _)

theorem modZero (n : Nat) : n % 0 = n := by
  cases n with
  | zero => rfl
  | succ n =>
    change (if 0 ≤ n.succ then Nat.modCore n.succ 0 else n.succ) = n.succ
    unfold Nat.modCore
    rw [if_pos (Nat.zero_le _), dif_neg (Nat.not_lt_zero _)]

theorem smaller {m a b r s : Nat} (hlt : a < b) (h : r < m) :
    m * a + r < m * b + s :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h (m * a))
    (Nat.le_trans (Nat.mul_le_mul_left m hlt) (Nat.le_add_right _ _))

theorem splitUnique {m a b r s : Nat} (hr : r < m) (hs : s < m)
    (he : m * a + r = m * b + s) : a = b ∧ r = s := by
  have eq : a = b := by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he) (smaller h hs))
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he.symm) (smaller h hr))
  subst b
  exact ⟨rfl,(readSub he).trans (undo _ _)⟩
-- Decide divisibility via the remainder, without an axiom-dependent
-- decision instance. The zero-divisor case is included.
theorem dvdMod (m n : Nat) : m ∣ n ↔ n % m = 0 := by
  constructor
  · rintro ⟨q,hq⟩
    cases m with
    | zero => exact (modZero n).trans (hq.trans (Nat.zero_mul q))
    | succ m =>
      have h := Nat.succ_pos m
      exact (splitUnique (Nat.mod_lt n h) h ((splitNat h n).trans hq)).2
  · intro e
    cases m with
    | zero => exact ⟨0,(modZero n).symm.trans e⟩
    | succ m =>
      exact ⟨n / m.succ,(splitNat (Nat.succ_pos m) n).symm.trans (congrArg (_ + ·) e)⟩

class Stable (P : Prop) : Prop where
  take : (¬¬P) → P

instance eqStable (a b : Nat) : Stable (a = b) := ⟨Decidable.byContradiction⟩
instance ltStable (a b : Nat) : Stable (a < b) := ⟨Decidable.byContradiction⟩
instance leStable (a b : Nat) : Stable (a ≤ b) := ⟨Decidable.byContradiction⟩
instance notStable (p : Prop) : Stable (¬p) := ⟨fun h p => h (fun no => no p)⟩
instance falseStable : Stable False := ⟨fun h => h id⟩
instance dvdStable (a b : Nat) : Stable (a ∣ b) :=
  ⟨fun h => (dvdMod a b).mpr (Decidable.byContradiction fun k => h (fun p => k ((dvdMod _ _).mp p)))⟩
instance impStable {P Q : Prop} [Stable Q] : Stable (P → Q) :=
  ⟨fun h p => Stable.take fun f => h (fun k => f (k p))⟩
instance allStable {P : Nat → Prop} [∀ n, Stable (P n)] : Stable (∀ n, P n) :=
  ⟨fun h n => Stable.take fun f => h (fun k => f (k n))⟩
instance andStable {P Q : Prop} [Stable P] [Stable Q] : Stable (P ∧ Q) :=
  ⟨fun h => ⟨Stable.take fun f => h fun t => f t.1, Stable.take fun f => h fun t => f t.2⟩⟩
instance iffStable {P Q : Prop} [Stable P] [Stable Q] : Stable (P ↔ Q) :=
  ⟨fun h => ⟨fun p => Stable.take fun f => h fun t => f (t.mp p),
              fun q => Stable.take fun f => h fun t => f (t.mpr q)⟩⟩

theorem nDvdIff (a b : Nat) :
    ((∀ k : Nat, a * k = b → False) → False) ↔ a ∣ b :=
  ⟨fun k => Stable.take (fun f => k fun t h => f ⟨t,h.symm⟩),
   fun ⟨t,h⟩ k => k t h.symm⟩

theorem nAndIff {P Q R S : Prop} [Stable R] [Stable S] (a : P ↔ R) (b : Q ↔ S) :
    ((P → Q → False) → False) ↔ R ∧ S :=
  ⟨fun h => ⟨Stable.take fun k => h fun p _ => k (a.mp p),
             Stable.take fun k => h fun _ q => k (b.mp q)⟩,
   fun h k => k (a.mpr h.1) (b.mpr h.2)⟩

theorem nBiIff {P Q R S : Prop} [Stable R] [Stable S] (a : P ↔ R) (b : Q ↔ S) :
    (((P → Q) → (Q → P) → False) → False) ↔ (R ↔ S) :=
  (nAndIff (imp_congr a b) (imp_congr b a)).trans
    ⟨fun ⟨r,s⟩ => ⟨r,s⟩,fun h => ⟨h.mp,h.mpr⟩⟩

class Splits (P : Prop) : Prop where
  split : P ∨ ¬P

instance splitEq (a b : Nat) : Splits (a = b) := ⟨Decidable.em _⟩
instance splitLt (a b : Nat) : Splits (a < b) := ⟨Decidable.em _⟩
instance splitLe (a b : Nat) : Splits (a ≤ b) := ⟨Decidable.em _⟩
instance splitDvd (a b : Nat) : Splits (a ∣ b) :=
  ⟨(Decidable.em (b % a = 0)).elim
    (fun e => Or.inl ((dvdMod a b).mpr e))
    (fun e => Or.inr (fun h => e ((dvdMod a b).mp h)))⟩
instance orStable {P Q : Prop} [Splits P] [Stable Q] : Stable (P ∨ Q) :=
  ⟨fun h => Splits.split.elim Or.inl
    (fun f => Or.inr (Stable.take fun k => h (fun x => x.elim f k)))⟩

theorem nOrIff {P Q R S : Prop} [Splits R] (a : P ↔ R) (b : Q ↔ S) :
    ((P → False) → Q) ↔ (R ∨ S) :=
  ⟨fun h => Splits.split.elim Or.inl (fun e => Or.inr (b.mp (h fun p => e (a.mp p)))),
   fun h f => h.elim (fun r => False.elim (f (a.mpr r))) b.mpr⟩

theorem shifted {m : Nat} (h : 0 < m) (n u : Nat) :
    m * (u + n / m) + n % m = n + m * u :=
  (congrArg (· + n % m) (Nat.mul_add m u (n / m))).trans
    ((Nat.add_assoc _ _ _).trans ((congrArg (m*u + ·) (splitNat h n)).trans (Nat.add_comm _ _)))

theorem readBalanced {m a b u v : Nat} (h : a + m * u = b + m * v) :
    a % m = b % m := by
  cases m with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul] at h
    exact (modZero a).trans (h.trans (modZero b).symm)
  | succ m =>
    have p := Nat.succ_pos m
    exact (splitUnique (Nat.mod_lt a p) (Nat.mod_lt b p)
      ((shifted p a u).trans (h.trans (shifted p b v).symm))).2

theorem writeBalanced {m a b : Nat} (h : a % m = b % m) :
    a + m * (b / m) = b + m * (a / m) := by
  cases m with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul]
    exact (modZero a).symm.trans (h.trans (modZero b))
  | succ m =>
    have p := Nat.succ_pos m
    rw [← shifted p a, ← shifted p b, Nat.add_comm (b / m.succ), h]

abbrev sameMod (m a b : Nat) := a % m = b % m

theorem nModEqIff (m a b : Nat) :
    ((∀ u : Nat, ((∀ v : Nat, a + m * u = b + m * v → False) → False) → False) → False)
       ↔ a % m = b % m :=
  ⟨fun h => Decidable.byContradiction (fun bad => h fun _ k => k fun _ e => bad (readBalanced e)),
   fun e bad => bad (b / m) (fun k => k (a / m) (writeBalanced e))⟩

def nRem (a m r : Nat) : Prop :=
  ((m = 0 → r = a) →
    (nle 1 m → ((nle r.succ m → ((∀ q : Nat, m * q + r = a → False) → False) → False) → False)) →
    False) → False

theorem nmodIff (a m r : Nat) : nRem a m r ↔ r = a % m := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro bad
    apply h
    intro hz hp
    cases m with
    | zero => exact bad ((hz rfl).trans (modZero a).symm)
    | succ m =>
      have p := Nat.succ_pos m
      apply hp ((nltIff _ _).mpr p)
      intro hr ex
      apply ex
      intro q e
      exact bad (splitUnique ((nltIff _ _).mp hr) (Nat.mod_lt a p) (e.trans (splitNat p a).symm)).2
  · intro h
    subst r
    intro k
    apply k
    · intro e; subst m; exact modZero a
    · intro hm deny
      have p := (nltIff 0 m).mp hm
      exact deny ((nltIff _ _).mpr (Nat.mod_lt a p)) (fun no => no (a / m) (splitNat p a))

def nQuot (a m q : Nat) : Prop :=
  ((m = 0 → q = 0) →
    (nle 1 m → ((∀ r : Nat, ((nle r.succ m → m * q + r = a → False) → False) → False) → False)) →
    False) → False

theorem ndivIff (a m q : Nat) : nQuot a m q ↔ q = a / m := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro bad
    apply h
    intro hz hp
    cases m with
    | zero => exact bad ((hz rfl).trans (byZero a).symm)
    | succ m =>
      have p := Nat.succ_pos m
      apply hp ((nltIff _ _).mpr p)
      intro r hr
      apply hr
      intro lt e
      exact bad (splitUnique ((nltIff _ _).mp lt) (Nat.mod_lt a p) (e.trans (splitNat p a).symm)).1
  · intro h
    subst q
    intro k
    apply k
    · intro e; subst m; exact byZero a
    · intro hm deny
      have p := (nltIff 0 m).mp hm
      exact deny (a % m) (fun no => no ((nltIff _ _).mpr (Nat.mod_lt a p)) (splitNat p a))
-- Only recover an existential when its specific witness problem is
-- stable. An arbitrary double negated existential is insufficient.
theorem nExistsIff {P Q : Nat → Prop} [Stable (∃ n, Q n)] (h : ∀ n, P n ↔ Q n) :
    ((∀ n, P n → False) → False) ↔ ∃ n, Q n :=
  ⟨fun f => Stable.take fun no => f fun n p => no ⟨n,(h n).mp p⟩,
   fun ⟨n,q⟩ f => f n ((h n).mpr q)⟩

instance stableAddMul (a b c : Nat) : Stable (∃ n : Nat, c = b + a * n) :=
  ⟨fun h => by
    have le : b ≤ c := Stable.take (fun no => h (fun ⟨_,e⟩ => no (Nat.le.intro e.symm)))
    have dv : a ∣ c - b :=
      Stable.take (fun no => h (fun ⟨n,e⟩ => no ⟨n,(readSub e.symm).symm⟩))
    obtain ⟨n,t⟩ := dv
    exact ⟨n, (addSub le).symm.trans (congrArg (b + ·) t)⟩⟩
-- Parity can be decided by division even in the absence of a general
-- witness extraction principle.
abbrev twiceNat (a : Nat) := ∃ k : Nat, a = k + k

theorem double (n : Nat) : 2 * n = n + n := by
  rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_succ, Nat.mul_zero, Nat.zero_add]

theorem evenDvd (n : Nat) : twiceNat n ↔ 2 ∣ n :=
  ⟨fun ⟨k,h⟩ => ⟨k,h.trans (double k).symm⟩,
   fun ⟨k,h⟩ => ⟨k,h.trans (double k)⟩⟩

instance splitEven (a : Nat) : Splits (twiceNat a) :=
  ⟨(Splits.split (P := 2 ∣ a)).elim
    (fun h => Or.inl ((evenDvd a).mpr h))
    (fun h => Or.inr fun e => h ((evenDvd a).mp e))⟩

instance stableEven (a : Nat) : Stable (twiceNat a) :=
  ⟨fun h => (evenDvd a).mpr (Stable.take (fun no => h fun e => no ((evenDvd a).mp e)))⟩

theorem nEvenIff (a : Nat) :
    ((∀ k : Nat, a = k + k → False) → False) ↔ twiceNat a :=
  ⟨fun h => Stable.take (fun f => h fun k hk => f ⟨k,hk⟩),
   fun ⟨k,h⟩ no => no k h⟩
-- Work directly with the fuel used by Init's gcd implementation.
-- Its general recursion equation uses function extensionality. For
-- this step the recursive function is applied to just one smaller pair.
abbrev GKey := (_ : Nat) ×' Nat
abbrev measureG (p : GKey) : Nat := PSigma.casesOn p fun a _ => a
abbrev stepG : (p : GKey) → ((q : GKey) → measureG q < measureG p → Nat) → Nat :=
  fun p => PSigma.casesOn
    (motive := fun p => ((q : GKey) → measureG q < measureG p → Nat) → Nat) p
    (fun a b rec => if e : a = 0 then b else
      rec ⟨b % a,a⟩ (Nat.mod_lt b (Nat.pos_of_ne_zero e)))

abbrev runG (fuel a b : Nat) (h : a < fuel) : Nat :=
  WellFounded.Nat.fix.go (motive := fun _ => Nat) measureG stepG fuel ⟨a,b⟩ h

theorem gcdFuel (a b : Nat) :
    Nat.gcd a b = runG (WellFounded.Nat.eager (a + 1)) a b
      (by rw [WellFounded.Nat.eager_eq]; exact Nat.lt_succ_self _) := by
  delta Nat.gcd Nat.gcd._unary
  rfl

theorem mulAssoc (a b c : Nat) : a * b * c = a * (b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ b, Nat.mul_add, ih]

theorem dvdToZero (a : Nat) : a ∣ 0 := ⟨0,rfl⟩
theorem dvdSelf (a : Nat) : a ∣ a := ⟨1,(Nat.mul_one a).symm⟩
theorem dvdComposes {a b c : Nat} (h : a ∣ b) (k : b ∣ c) : a ∣ c := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p*q,hq.trans ((congrArg (· * q) hp).trans (mulAssoc _ _ _))⟩

theorem dvdSmaller {a b : Nat} (d : a ∣ b) (ne : b ≠ 0) : a ≤ b := by
  obtain ⟨k,e⟩ := d
  cases k with
  | zero => exact False.elim (ne e)
  | succ k => rw [e, Nat.mul_succ]; exact Nat.le_add_left _ _

theorem dvdEqual {a b : Nat} (d : a ∣ b) (e : b ∣ a) : a = b := by
  by_cases ha : a = 0
  · subst a
    obtain ⟨k,h⟩ := d
    exact (h.trans (Nat.zero_mul k)).symm
  by_cases hb : b = 0
  · subst b
    obtain ⟨k,h⟩ := e
    exact h.trans (Nat.zero_mul k)
  exact Nat.le_antisymm (dvdSmaller d hb) (dvdSmaller e ha)

theorem dvdModStep {a d : Nat} (b : Nat) (ha : 0 < a) (hd : d ∣ a) :
    d ∣ b % a ↔ d ∣ b := by
  obtain ⟨k,hk⟩ := hd
  have balanced : b % a + d * (k * (b / a)) = b + d * 0 := by
    rw [← mulAssoc, ← hk, Nat.add_comm]
    exact splitNat ha b
  exact (dvdMod d _).trans ((iff_of_eq (congrArg (· = 0) (readBalanced balanced))).trans (dvdMod d b).symm)

def greatest (a b g : Nat) := g ∣ a ∧ g ∣ b ∧ ∀ d : Nat, d ∣ a → d ∣ b → d ∣ g

theorem stepGreatest {a b g : Nat} (ha : 0 < a) (h : greatest (b % a) a g) :
    greatest a b g :=
  ⟨h.2.1,(dvdModStep b ha h.2.1).mp h.1,
    fun d x y => h.2.2 d ((dvdModStep b ha x).mpr y) x⟩

theorem runGreatest (fuel a b : Nat) (h : a < fuel) :
    greatest a b (runG fuel a b h) := by
  induction fuel generalizing a b with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel ih =>
    cases a with
    | zero => exact ⟨dvdToZero b, dvdSelf b, fun _ _ y => y⟩
    | succ a =>
      have p := Nat.succ_pos a
      exact stepGreatest p (ih (b % a.succ) a.succ
        (Nat.lt_of_lt_of_le (Nat.mod_lt b p) (Nat.le_of_lt_succ h)))

theorem gcdGreatest (a b : Nat) : greatest a b (Nat.gcd a b) := by
  rw [gcdFuel]
  exact runGreatest _ _ _ _

theorem greatestIff (a b g : Nat) : greatest a b g ↔ g = Nat.gcd a b := by
  have c := gcdGreatest a b
  exact ⟨fun h => dvdEqual (c.2.2 g h.1 h.2.1) (h.2.2 _ c.1 c.2.1),
    fun e => e.symm ▸ c⟩

abbrev nPair (P Q : Prop) := (P → Q → False) → False
abbrev nDvd (a b : Nat) := (∀ k : Nat, a * k = b → False) → False

theorem nGcdIff (a b g : Nat) :
    nPair (nDvd g a) (nPair (nDvd g b) (∀ d, nDvd d a → nDvd d b → nDvd d g)) ↔
    g = Nat.gcd a b :=
  (nAndIff (nDvdIff _ _) (nAndIff (nDvdIff _ _)
    (forall_congr' fun d : Nat =>
      imp_congr (nDvdIff d a) (imp_congr (nDvdIff d b) (nDvdIff d g))))).trans (greatestIff a b g)

theorem nCoprimeIff (a b : Nat) :
    (∀ d, nDvd d a → nDvd d b → d = 1) ↔ Nat.Coprime a b := by
  have c := gcdGreatest a b
  constructor
  · intro h
    exact h _ ((nDvdIff _ _).mpr c.1) ((nDvdIff _ _).mpr c.2.1)
  · intro e d da db
    have k := c.2.2 d ((nDvdIff _ _).mp da) ((nDvdIff _ _).mp db)
    change Nat.gcd a b = 1 at e
    rw [e] at k
    exact dvdEqual k ⟨d,(Nat.one_mul _).symm⟩

instance stableTrue : Stable True := ⟨fun _ => True.intro⟩
theorem nTrueIff : (False → False) ↔ True := ⟨fun _ => True.intro, fun _ h => h⟩
-- Scaling and removing a common factor use cancellation only at a
-- positive factor. Treat the zero cases by the defining equations.
theorem mulCancel {k x y : Nat} (p : 0 < k) (e : k*x = k*y) : x = y :=
  (splitUnique p p (a := x) (b := y) e).1

theorem mulSwap (x y z : Nat) : x * (y*z) = y * (x*z) :=
  (mulAssoc _ _ _).symm.trans ((congrArg (· * z) (Nat.mul_comm x y)).trans (mulAssoc _ _ _))

theorem cancelDvd {a b k : Nat} (p : 0 < k) (h : k*a ∣ k*b) : a ∣ b := by
  obtain ⟨t,e⟩ := h
  exact ⟨t,mulCancel p (e.trans (mulAssoc _ _ _))⟩

theorem scaledCommon {a b d k : Nat} (x : d ∣ k*a) (y : d ∣ k*b) :
    d ∣ k * Nat.gcd a b := by
  by_cases hk : k = 0
  · rw [hk, Nat.zero_mul]
    exact dvdToZero d
  have h := gcdGreatest (k*a) (k*b)
  have kg := h.2.2 k ⟨a,rfl⟩ ⟨b,rfl⟩
  apply dvdComposes (h.2.2 d x y)
  obtain ⟨g,eg⟩ := kg
  have ga := h.1
  have gb := h.2.1
  rw [eg] at ga gb ⊢
  have pk := Nat.pos_of_ne_zero hk
  obtain ⟨q,hq⟩ := (gcdGreatest a b).2.2 g (cancelDvd pk ga) (cancelDvd pk gb)
  exact ⟨q,(congrArg (k * ·) hq).trans (mulAssoc _ _ _).symm⟩

theorem mulQuot {k a : Nat} (h : k ∣ a) : k * (a / k) = a := by
  by_cases hk : k = 0
  · subst k
    obtain ⟨t,e⟩ := h
    exact (Nat.zero_mul _).trans (e.trans (Nat.zero_mul t)).symm
  have e := splitNat (Nat.pos_of_ne_zero hk) a
  rw [(dvdMod k a).mp h] at e
  exact e

theorem lcmIdentity (a b : Nat) : Nat.gcd a b * Nat.lcm a b = a * b :=
  mulQuot (dvdComposes (gcdGreatest a b).1 ⟨b,rfl⟩)

def leastCommon (a b l : Nat) := a ∣ l ∧ b ∣ l ∧ ∀ n : Nat, a ∣ n → b ∣ n → l ∣ n

theorem lcmLeast (a b : Nat) : leastCommon a b (Nat.lcm a b) := by
  have g := gcdGreatest a b
  have e := lcmIdentity a b
  by_cases hz : Nat.gcd a b = 0
  · have z : Nat.lcm a b = 0 := by
      change a*b / Nat.gcd a b = 0
      rw [hz,byZero]
    rw [z]
    refine ⟨dvdToZero _,dvdToZero _,fun _ h _ => ?_⟩
    rw [hz] at g
    exact dvdComposes g.1 h
  have p := Nat.pos_of_ne_zero hz
  refine ⟨?_,?_,?_⟩
  · obtain ⟨q,t⟩ := g.2.1
    exact ⟨q,mulCancel p (e.trans ((congrArg (a * ·) t).trans (mulSwap _ _ _)))⟩
  · obtain ⟨q,t⟩ := g.1
    exact ⟨q,mulCancel p (e.trans ((Nat.mul_comm a b).trans
      ((congrArg (b * ·) t).trans (mulSwap _ _ _))))⟩
  · intro n h j
    obtain ⟨t,f⟩ := h
    have x : b ∣ t*a := by rw [Nat.mul_comm, ← f]; exact j
    have y : b ∣ t*b := ⟨t,Nat.mul_comm _ _⟩
    obtain ⟨q,hq⟩ := scaledCommon x y
    refine ⟨q,mulCancel p ?_⟩
    rw [f, mulSwap, Nat.mul_comm (Nat.gcd a b) t, hq, ← mulAssoc, ← e, mulAssoc]

theorem nLcmIff (a b l : Nat) :
    nPair (nDvd a l) (nPair (nDvd b l) (∀ d, nDvd a d → nDvd b d → nDvd l d)) ↔
    l = Nat.lcm a b := by
  have c := lcmLeast a b
  have h : leastCommon a b l ↔ l = Nat.lcm a b :=
    ⟨fun k => dvdEqual (k.2.2 _ c.1 c.2.1) (c.2.2 _ k.1 k.2.1), fun e => e.symm ▸ c⟩
  exact (nAndIff (nDvdIff _ _) (nAndIff (nDvdIff _ _)
    (forall_congr' fun d : Nat =>
      imp_congr (nDvdIff a d) (imp_congr (nDvdIff b d) (nDvdIff l d))))).trans h

instance splitPair {P Q : Prop} [Splits P] [Splits Q] : Splits (P ∧ Q) :=
  ⟨(Splits.split (P := P)).elim
    (fun hp => (Splits.split (P := Q)).elim
      (fun hq => Or.inl ⟨hp,hq⟩) (fun hq => Or.inr fun h => hq h.2))
    (fun hp => Or.inr fun h => hp h.1)⟩

-- Negative interpretations of beta-table computations. No choice of
-- representative is necessary. Graph totality is itself a PA theorem.
abbrev nEx (P : Nat → Prop) := (∀ x, P x → False) → False
abbrev cellMod (b i : Nat) := (i.succ * b).succ
abbrev nCell (a b i x : Nat) :=
  nPair (nle x.succ (cellMod b i)) (nEx fun q => a = q * cellMod b i + x)
abbrev nTrace (step : Nat → Nat → Nat) (n z : Nat) :=
  nEx fun a => nEx fun b => nPair (nCell a b 0 1)
    (nPair (∀ i x, nle i.succ n → nCell a b i x → nCell a b i.succ (step i x))
      (nCell a b n z))

theorem singleCell {a b i x y : Nat} (p : nCell a b i x) (q : nCell a b i y) :
    x = y := by
  apply Decidable.byContradiction
  intro ne
  apply p
  intro hx ex
  apply q
  intro hy ey
  apply ex
  intro u eu
  apply ey
  intro v ev
  have e : cellMod b i * u + x = cellMod b i * v + y := by
    rw [Nat.mul_comm (cellMod b i) u, Nat.mul_comm (cellMod b i) v]
    exact eu.symm.trans ev
  exact ne (splitUnique ((nltIff _ _).mp hx) ((nltIff _ _).mp hy) e).2

theorem readTrace {step : Nat → Nat → Nat} {f : Nat → Nat}
    (init : f 0 = 1) (next : ∀ i, f i.succ = step i (f i))
    {n z : Nat} (trace : nTrace step n z) : z = f n := by
  apply Decidable.byContradiction
  intro bad
  apply trace
  intro a row
  apply row
  intro b cells
  apply cells
  intro first rest
  apply rest
  intro advance last
  have atIndex (i : Nat) (hi : i ≤ n) : nCell a b i (f i) := by
    induction i with
    | zero => rw [init]; exact first
    | succ i ih =>
      rw [next]
      exact advance i _ ((nltIff i n).mpr hi) (ih (Nat.le_of_lt hi))
  exact bad (singleCell last (atIndex n (Nat.le_refl n)))

theorem traceIff {step : Nat → Nat → Nat} {f : Nat → Nat}
    (init : f 0 = 1) (next : ∀ i, f i.succ = step i (f i))
    (n z : Nat) (total : nEx (nTrace step n)) : nTrace step n z ↔ z = f n :=
  ⟨readTrace init next, fun e no => total fun k h =>
    have eq : k = z := (readTrace init next h).trans e.symm
    (eq ▸ h : nTrace step n z) no⟩

def facNat : Nat → Nat
  | 0 => 1
  | Nat.succ n => Nat.succ n * facNat n

theorem nPowerIff
    (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n))
    (a n z : Nat) : nTrace (fun _ x => x*a) n z ↔ z = a ^ n :=
  traceIff (f := fun i => a ^ i) rfl (fun _ => rfl) n z (total a n)
theorem nFactorialIff
    (total : ∀ n, nEx (nTrace (fun i x => i.succ*x) n))
    (n z : Nat) : nTrace (fun i x => i.succ*x) n z ↔ z = facNat n :=
  traceIff (f := facNat) rfl (fun _ => rfl) n z (total n)

-- Bounds on floor division, the binary logarithm and Newton's method.
-- We use the defining recursions and elementary arithmetic throughout.
theorem cancelAdd {a b c : Nat} (h : a + b ≤ a + c) : b ≤ c :=
  Nat.le_of_not_gt fun lt => Nat.not_lt_of_ge h (Nat.add_lt_add_left lt a)

theorem divLower (n k : Nat) : k * (n / k) ≤ n := by
  cases k with
  | zero => rw [Nat.zero_mul]; exact Nat.zero_le _
  | succ k =>
    exact Nat.le.intro (splitNat (Nat.succ_pos k) n)

theorem divUpper (n : Nat) {k : Nat} (hk : 0 < k) : n < k * (n / k + 1) := by
  have e := Nat.add_lt_add_left (Nat.mod_lt n hk) (k * (n / k))
  rw [splitNat hk n] at e
  rw [Nat.mul_succ]
  exact e

theorem halfBounds {n : Nat} (h : 2 ≤ n) : 0 < n / 2 ∧ n / 2 < n := by
  have p : 0 < n / 2 := by
    apply Nat.pos_of_ne_zero
    intro e
    have t := divUpper n (Nat.succ_pos 1)
    rw [e] at t
    exact Nat.not_lt_of_ge h t
  have t := Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ Nat.zero_lt_one) p
  rw [Nat.one_mul] at t
  exact ⟨p,Nat.lt_of_lt_of_le t (divLower n 2)⟩

noncomputable abbrev logFuel (fuel n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ f t => (Nat.ble 2 t).rec 0 (f (t / 2)).succ) fuel n

def logSpec (n l : Nat) :=
  n < 2 ^ l.succ ∧ (0 < n → 2 ^ l ≤ n) ∧ (n = 0 → l = 0)

theorem logNext {n l : Nat} (p : 2 ≤ n) (h : logSpec (n / 2) l) :
    logSpec n l.succ := by
  have e (u : Nat) : 2 ^ u.succ = 2 * 2 ^ u := Nat.mul_comm _ _
  refine ⟨?_,fun _ => ?_,fun eq => ?_⟩
  · rw [e]
    exact Nat.lt_of_lt_of_le (divUpper n (Nat.succ_pos 1)) (Nat.mul_le_mul_left 2 h.1)
  · rw [e]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 (h.2.1 (halfBounds p).1)) (divLower n 2)
  · subst n
    exact False.elim (Nat.not_lt_zero _ p)

theorem logZero : logSpec 0 0 :=
  ⟨Nat.succ_pos 1, fun p => p,fun _ => rfl⟩

theorem logBounds (fuel n : Nat) (p : n ≤ fuel) : logSpec n (logFuel fuel n) := by
  induction fuel generalizing n with
  | zero => cases p; exact logZero
  | succ k ih =>
    cases n with
    | zero => exact logZero
    | succ n =>
      cases n with
      | zero => exact ⟨Nat.lt_succ_self _,fun _ => Nat.le_refl _,fun e => nomatch e⟩
      | succ n =>
        have h : 2 ≤ n.succ.succ := Nat.succ_le_succ (Nat.succ_pos _)
        exact logNext h (ih _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (halfBounds h).2 p)))

theorem binaryLogSpec (n : Nat) : logSpec n n.log2 :=
  logBounds n n (Nat.le_refl n)

theorem twoMono {m n : Nat} (e : m ≤ n) : 2 ^ m ≤ 2 ^ n := by
  induction e with
  | refl => exact Nat.le_refl _
  | @step n _ ih =>
    exact Nat.le_trans ih (Nat.le.intro (congrArg (· + 2^n) (Nat.mul_one (2^n)).symm))

theorem twoAdd (a b : Nat) : 2 ^ (a+b) = 2^a * 2^b := by
  induction b with
  | zero => exact (Nat.mul_one _).symm
  | succ b ih =>
    exact (congrArg (· * 2) ih).trans (mulAssoc _ _ _)

theorem shiftNat (v n : Nat) : v <<< n = v * 2^n := by
  induction n generalizing v with
  | zero => exact (Nat.mul_one _).symm
  | succ i ih =>
    change (2*v) <<< i = v * (2^i * 2)
    rw [ih, mulAssoc, Nat.mul_comm 2, mulAssoc]

theorem shiftBound (n : Nat) :
    n < (1 <<< (n.log2 / 2 + 1)) * (1 <<< (n.log2 / 2 + 1)) := by
  have h := divUpper n.log2 (Nat.succ_pos 1)
  have l := (binaryLogSpec n).1
  have v := Nat.lt_of_lt_of_le l (twoMono h)
  rw [double,twoAdd] at v
  rw [shiftNat,Nat.one_mul]
  exact v

theorem halfAM {a b t : Nat} (ha : a ≤ t) (h : a + b ≤ t + t) : a*b ≤ t*t := by
  obtain ⟨u,e⟩ := Nat.le.dest ha
  have hb : b ≤ t + u := by
    apply cancelAdd (a := a)
    rw [Nat.add_comm t u, ← Nat.add_assoc, e]
    exact h
  apply Nat.le_trans (Nat.mul_le_mul_left a hb)
  rw [Nat.mul_add, Nat.mul_comm a t]
  have v := Nat.add_le_add_left (Nat.mul_le_mul_right u ha) (t*a)
  rw [← Nat.mul_add, e] at v
  exact v

theorem productBound {a b t : Nat} (h : a + b ≤ t + t) : a*b ≤ t*t := by
  by_cases ha : a ≤ t
  · exact halfAM ha h
  have hb : b ≤ t := Nat.le_of_not_gt fun e =>
    Nat.not_lt_of_ge h (Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left e t) (Nat.add_le_add_right (Nat.le_of_lt (Nat.lt_of_not_ge ha)) b))
  rw [Nat.mul_comm,Nat.add_comm a b] at *
  exact halfAM hb h

abbrev newGuess (n k : Nat) := (k + n/k)/2
def safe (n k : Nat) := n < k.succ * k.succ
theorem guessSafe {n k : Nat} (p : 0 < k) : safe n (newGuess n k) := by
  have e := divUpper (k + n/k) (Nat.succ_pos 1)
  rw [double] at e
  exact Nat.lt_of_lt_of_le (divUpper n p)
    (productBound (a := k) (b := n/k + 1) (t := (newGuess n k).succ) e)

theorem guessStops {n k : Nat} (h : ¬newGuess n k < k) : k*k ≤ n := by
  have v := Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_of_not_gt h))
    (divLower (k + n/k) 2)
  rw [double] at v
  exact Nat.le_trans (Nat.mul_le_mul_left k (cancelAdd v)) (divLower n k)

abbrev rootStep (n k : Nat) (cont : (j : Nat) → j < k → Nat) :=
  if e : newGuess n k < k then cont (newGuess n k) e else k

abbrev rootRun (n fuel k : Nat) (h : k < fuel) : Nat :=
  WellFounded.Nat.fix.go (motive := fun _ => Nat) (fun x => x) (rootStep n) fuel k h

theorem rootFuel (n k : Nat) : Nat.sqrt.iter n k =
    rootRun n (WellFounded.Nat.eager (k+1)) k (by rw [WellFounded.Nat.eager_eq]; exact Nat.lt_succ_self _) := by
  delta Nat.sqrt.iter
  rfl

abbrev rootSpec (n k : Nat) := k*k ≤ n ∧ n < k.succ*k.succ

theorem runRootSpec (n fuel k : Nat) (h : k < fuel) (upper : safe n k) :
    rootSpec n (rootRun n fuel k h) := by
  induction fuel generalizing k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ f ih =>
    have dec (e : newGuess n k < k) : newGuess n k < f :=
      Nat.lt_of_lt_of_le e (Nat.le_of_lt_succ h)
    change rootSpec n (if e : newGuess n k < k then rootRun n f _ (dec e) else k)
    by_cases e : newGuess n k < k
    · rw [dif_pos e]
      exact ih _ _ (guessSafe (Nat.lt_of_le_of_lt (Nat.zero_le _) e))
    · rw [dif_neg e]
      exact ⟨guessStops e, upper⟩

theorem rootCorrect (n : Nat) : rootSpec n n.sqrt := by
  unfold Nat.sqrt
  by_cases small : n ≤ 1
  · rw [if_pos small]
    cases n with
    | zero => exact ⟨Nat.le_refl _,Nat.zero_lt_one⟩
    | succ n =>
      cases Nat.le_of_succ_le_succ small
      exact ⟨Nat.le_refl _,Nat.succ_le_succ (Nat.succ_pos _)⟩
  · rw [if_neg small, rootFuel]
    exact runRootSpec n _ _ _ (Nat.lt_of_lt_of_le (shiftBound n)
      (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)))

theorem rootOnly {n r s : Nat} (a : rootSpec n r) (b : rootSpec n s) : r = s :=
  Nat.le_antisymm
    (Nat.le_of_not_gt fun h => Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul h h) a.1) b.2)
    (Nat.le_of_not_gt fun h => Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul h h) b.1) a.2)

theorem nSqrtIff (n r : Nat) :
    nPair (nle (r*r) n) (nle n.succ (r.succ*r.succ)) ↔ r = n.sqrt :=
  (nAndIff (nleIff _ _) (nltIff _ _)).trans
    ⟨fun h => rootOnly h (rootCorrect n), fun e => e.symm ▸ rootCorrect n⟩

-- A square witness, if there is one, must be the integer square root.
theorem rootOfSquare {n r : Nat} (e : r*r = n) : n.sqrt = r := by
  subst n
  exact rootOnly (rootCorrect _) ⟨Nat.le_refl _, Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left r (Nat.le_succ _))
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self r) (Nat.succ_pos r))⟩

instance stableSquare (n : Nat) : Stable (∃ r : Nat, r*r = n) :=
  ⟨fun h => ⟨n.sqrt,Decidable.byContradiction fun bad => h fun ⟨_,e⟩ =>
    bad ((congrArg (fun x => x*x) (rootOfSquare e)).trans e)⟩⟩

theorem squarePow (r : Nat) : r ^ 2 = r*r :=
  congrArg (· * r) (Nat.one_mul r)

instance stableSquarePow (n : Nat) : Stable (∃ r : Nat, r ^ 2 = n) :=
  ⟨fun h => by
    have f : ∃ r : Nat, r*r = n :=
      Stable.take fun no => h fun ⟨r,e⟩ => no ⟨r,(squarePow r).symm.trans e⟩
    exact ⟨n.sqrt, (squarePow _).trans (by
      obtain ⟨r,e⟩ := f
      exact (congrArg (fun x => x*x) (rootOfSquare e)).trans e)⟩⟩

theorem binaryLogOnly {n r : Nat} (hn : 0 < n) (lo : 2 ^ r ≤ n)
    (hi : n < 2 ^ r.succ) : r = n.log2 :=
  Nat.le_antisymm
    (Nat.le_of_not_gt fun h => Nat.not_lt_of_ge (Nat.le_trans (twoMono h) lo) (binaryLogSpec n).1)
    (Nat.le_of_not_gt fun h =>
      Nat.not_lt_of_ge (Nat.le_trans (twoMono h) ((binaryLogSpec n).2.1 hn)) hi)

abbrev nLog2 (n z : Nat) := nPair (nle 2 1 → z = 0)
  (nPair (n = 0 → z = 0) (nle 2 2 → nle 1 n →
    nEx fun t => nPair (nTrace (fun _ x => x * 2) z t)
      (nPair (nle t n) (nle n.succ (t * 2)))))

theorem nLog2Iff (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n))
    (n z : Nat) : nLog2 n z ↔ z = n.log2 := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro no
    apply h
    intro _ rest
    apply rest
    intro atZero atPos
    by_cases e : n = 0
    · exact no ((atZero e).trans ((binaryLogSpec n).2.2 e).symm)
    have p := Nat.pos_of_ne_zero e
    apply atPos ((nleIff 2 2).mpr (Nat.le_refl _)) ((nltIff _ _).mpr p)
    intro t ht
    apply ht
    intro hp size
    have eq := (nPowerIff total _ _ _).mp hp
    subst t
    apply size
    intro lo hi
    exact no (binaryLogOnly p ((nleIff _ _).mp lo) ((nltIff _ _).mp hi))
  · intro h
    subst z
    intro f
    apply f
    · intro h
      exact False.elim (Nat.not_lt_of_ge (Nat.le_refl 1) ((nleIff 2 1).mp h))
    · intro g
      apply g (binaryLogSpec n).2.2
      intro _ hn deny
      apply deny (2 ^ n.log2)
      intro k
      apply k ((nPowerIff total _ _ _).mpr rfl)
      intro j
      exact j ((nleIff _ _).mpr ((binaryLogSpec n).2.1 ((nltIff _ _).mp hn)))
        ((nltIff _ _).mpr (binaryLogSpec n).1)

-- Integer logarithms. The auxiliary computations deliberately mirror the
-- kernel definitions at the pinned revision. Reprove their specifications
-- here using only Nat arithmetic in stock Lean.
def floorAux (n : Nat) : Nat → Nat → Nat × Nat
  | _, 0 => (n, 0)
  | b, k+1 =>
    if n < b then (n, 0) else
      let (q, e) := floorAux n (b*b) k
      if q < b then (q, 2*e) else (q/b, 2*e+1)

def floorLog (b n : Nat) :=
  if b ≤ 1 then 0 else (floorAux n b n).2

def ceilAux (n : Nat) : Nat → Nat → Nat × Nat
  | b, 0 => (b/n, 0)
  | b, k+1 =>
    if n ≤ b then (b/n, 0) else
      let (q, e) := ceilAux n (b*b) k
      if q < b then (q, 2*e+1) else (q/b, 2*e)

def ceilLog (b n : Nat) :=
  if 1 < b ∧ 1 < n then (ceilAux n b n).2 + 1 else 0

theorem powDouble (b e : Nat) : b^(2*e) = (b*b)^e := by
  induction e with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ]
    exact (mulAssoc (b^(2*k)) b b).trans (congrArg (· * (b*b)) ih)

theorem nextFuel {n b k : Nat} (hb : 1 < b)
    (fuel : n < b^k.succ) (enough : b ≤ n) : n < (b*b)^k := by
  cases k with
  | zero =>
    have e : b^1 = b := Nat.one_mul b
    exact False.elim (Nat.not_lt_of_ge enough (e ▸ fuel))
  | succ k =>
    rw [← powDouble]
    have h : k.succ.succ ≤ 2*k.succ := by
      rw [Nat.mul_succ, Nat.mul_comm 2 k, Nat.mul_succ k 1, Nat.mul_one]
      exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.le_add_right _ _))
    exact Nat.lt_of_lt_of_le fuel (Nat.pow_le_pow_right (Nat.lt_trans Nat.zero_lt_one hb) h)

theorem baseGrow {b : Nat} (hb : 1 < b) : b < b*b := by
  have h := Nat.mul_lt_mul_of_pos_right hb (Nat.lt_trans Nat.zero_lt_one hb)
  rw [Nat.one_mul] at h
  exact h

theorem fuelBound {b : Nat} (hb : 1 < b) (n : Nat) : n < b^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have h := Nat.mul_lt_mul_of_pos_right hb (Nat.lt_of_le_of_lt (Nat.zero_le _) ih)
    rw [Nat.one_mul, Nat.mul_comm] at h
    exact Nat.lt_of_le_of_lt ih h

theorem quotPositive {q b : Nat} (hb : 0 < b) (hq : b ≤ q) : 0 < q/b := by
  apply Nat.pos_of_ne_zero
  intro eq
  have t := divUpper q hb
  rw [eq, Nat.mul_one] at t
  exact Nat.not_lt_of_ge hq t

theorem quotBelow {q b : Nat} (hq : q < b*b) : q/b < b := by
  apply Nat.lt_of_not_ge
  intro e
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ e) (divLower _ _)) hq

def floorRange (n b : Nat) (r : Nat × Nat) : Prop :=
  0 < r.1 ∧ r.1 < b ∧ b^r.2*r.1 ≤ n ∧ n < b^r.2*r.1.succ

theorem floorRangeNext {n b q e : Nat} (hb : 1 < b)
    (h : floorRange n (b*b) (q,e)) :
    floorRange n b (if q < b then (q, 2*e) else (q/b, 2*e+1)) := by
  have bp := Nat.lt_trans Nat.zero_lt_one hb
  obtain ⟨p,size,left,right⟩ := h
  by_cases small : q < b
  · rw [if_pos small]
    refine ⟨p,small,?_,?_⟩
    · change b^(2*e)*q ≤ n
      rw [powDouble]
      exact left
    · change n < b^(2*e)*q.succ
      rw [powDouble]
      exact right
  · rw [if_neg small]
    refine ⟨quotPositive bp (Nat.le_of_not_lt small),quotBelow size,?_,?_⟩
    · change b^(2*e)*b*(q/b) ≤ n
      rw [powDouble, mulAssoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (divLower _ _)) left
    · change n < b^(2*e)*b*(q/b).succ
      rw [powDouble, mulAssoc]
      exact Nat.lt_of_lt_of_le right (Nat.mul_le_mul_left _ (divUpper _ bp))

theorem floorRangeProof {b n : Nat} (hb : 1 < b)
    (hn : 0 < n) (k : Nat) (fuel : n < b^k) : floorRange n b (floorAux n b k) := by
  induction k generalizing b with
  | zero => exact False.elim (Nat.not_lt_of_ge hn fuel)
  | succ k ih =>
    rw [floorAux]
    by_cases small : n < b
    · rw [if_pos small]
      refine ⟨hn,small,?_,?_⟩
      · change 1*n ≤ n
        rw [Nat.one_mul]
        exact Nat.le_refl _
      · change n < 1*n.succ
        rw [Nat.one_mul]
        exact Nat.lt_succ_self _
    · rw [if_neg small]
      have t := ih (Nat.lt_trans hb (baseGrow hb)) (nextFuel hb fuel (Nat.le_of_not_lt small))
      cases h : floorAux n (b*b) k with
      | mk q e =>
        rw [h] at t
        exact floorRangeNext hb t

theorem floorRangeBounds {n b : Nat} {r : Nat × Nat} (h : floorRange n b r) :
    b^r.2 ≤ n ∧ n < b^r.2.succ := by
  refine ⟨?_,Nat.lt_of_lt_of_le h.2.2.2 (Nat.mul_le_mul_left _ h.2.1)⟩
  have p := Nat.mul_le_mul_left (b^r.2) h.1
  rw [Nat.mul_one] at p
  exact Nat.le_trans p h.2.2.1

theorem floorBounds {n b : Nat} (hb : 1 < b) (hn : 0 < n) :
    b^(floorLog b n) ≤ n ∧ n < b^(floorLog b n).succ := by
  rw [floorLog, if_neg (Nat.not_le_of_lt hb)]
  exact floorRangeBounds (floorRangeProof hb hn n (fuelBound hb n))

theorem floorSmall {b : Nat} (hb : b ≤ 1) (n : Nat) : floorLog b n = 0 := by
  rw [floorLog, if_pos hb]

theorem floorZero (b : Nat) : floorLog b 0 = 0 := by
  by_cases hb : b ≤ 1
  · exact floorSmall hb _
  · rw [floorLog, if_neg hb]
    rfl

theorem floorOnly {b n z : Nat} (hb : 1 < b) (hn : 0 < n)
    (lo : b^z ≤ n) (hi : n < b^z.succ) : z = floorLog b n := by
  have bp := Nat.lt_trans Nat.zero_lt_one hb
  obtain ⟨low,high⟩ := floorBounds hb hn
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt fun e =>
      Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right bp e) lo) high
  · exact Nat.le_of_not_gt fun e =>
      Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right bp e) low) hi

abbrev nLog (b n z : Nat) := nPair (nle b 1 → z = 0)
  (nPair (n = 0 → z = 0) (nle 2 b → nle 1 n →
    nEx fun t => nPair (nTrace (fun _ x => x * b) z t)
      (nPair (nle t n) (nle n.succ (t * b)))))

theorem nLogIff (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n))
    (b n z : Nat) : nLog b n z ↔ z = floorLog b n := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro no
    apply h
    intro small rest
    by_cases hb : b ≤ 1
    · exact no ((small ((nleIff _ _).mpr hb)).trans (floorSmall hb n).symm)
    have big := Nat.lt_of_not_ge hb
    apply rest
    intro zero positive
    by_cases hn : n = 0
    · subst n
      exact no ((zero rfl).trans (floorZero b).symm)
    have p := Nat.pos_of_ne_zero hn
    apply positive ((nltIff _ _).mpr big) ((nltIff _ _).mpr p)
    intro t ht
    apply ht
    intro trace size
    have eq := (nPowerIff total _ _ _).mp trace
    subst t
    apply size
    intro lo hi
    exact no (floorOnly big p ((nleIff _ _).mp lo) ((nltIff _ _).mp hi))
  · intro h
    subst z
    intro f
    apply f
    · intro hb
      exact floorSmall ((nleIff _ _).mp hb) n
    · intro g
      apply g
      · intro e
        subst n
        exact floorZero b
      · intro hb hn deny
        have h := floorBounds ((nltIff _ _).mp hb) ((nltIff _ _).mp hn)
        apply deny (b ^ floorLog b n)
        intro k
        apply k ((nPowerIff total _ _ _).mpr rfl)
        intro j
        exact j ((nleIff _ _).mpr h.1) ((nltIff _ _).mpr h.2)

-- For a ceiling logarithm the accumulated quotient runs in the other
-- direction. The exponent stored by ceilAux is the predecessor.
def ceilRange (n b : Nat) (r : Nat × Nat) : Prop :=
  0 < r.1 ∧ r.1 < b ∧ n*r.1 ≤ b^r.2.succ ∧ b^r.2.succ < n*r.1.succ

theorem ceilStart {b n : Nat} (hn : 1 < n) (h : n ≤ b) :
    ceilRange n b (b/n, 0) := by
  have np := Nat.lt_trans Nat.zero_lt_one hn
  refine ⟨quotPositive np h,?_,?_,?_⟩
  · apply Nat.lt_of_not_ge
    intro g
    have less := Nat.mul_lt_mul_of_pos_right hn (Nat.lt_of_lt_of_le np h)
    rw [Nat.one_mul] at less
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left n g) (divLower _ _)) less
  · change n*(b/n) ≤ 1*b
    rw [Nat.one_mul]
    exact divLower _ _
  · change 1*b < n*(b/n).succ
    rw [Nat.one_mul]
    exact divUpper _ np

theorem powLift (b e : Nat) : b^(2*e+1)*b = (b*b)^e.succ := by
  exact (mulAssoc (b^(2*e)) b b).trans (congrArg (· * (b*b)) (powDouble b e))

theorem ceilRangeNext {n b q e : Nat} (hb : 1 < b)
    (h : ceilRange n (b*b) (q,e)) :
    ceilRange n b (if q < b then (q,2*e+1) else (q/b,2*e)) := by
  have bp := Nat.lt_trans Nat.zero_lt_one hb
  obtain ⟨p,size,left,right⟩ := h
  by_cases small : q < b
  · rw [if_pos small]
    refine ⟨p,small,?_,?_⟩
    · change n*q ≤ b^(2*e+1)*b
      rw [powLift]
      exact left
    · change b^(2*e+1)*b < n*q.succ
      rw [powLift]
      exact right
  · rw [if_neg small]
    refine ⟨quotPositive bp (Nat.le_of_not_lt small),quotBelow size,?_,?_⟩
    · change n*(q/b) ≤ b^(2*e+1)
      apply Nat.le_of_not_gt
      intro lt
      have less := Nat.mul_lt_mul_of_pos_right lt bp
      rw [powLift, mulAssoc, Nat.mul_comm (q/b)] at less
      exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ (divLower _ _)) left) less
    · change b^(2*e+1) < n*(q/b).succ
      apply Nat.lt_of_not_ge
      intro ge
      have upper := Nat.mul_le_mul_right b ge
      rw [powLift, mulAssoc, Nat.mul_comm (q/b).succ] at upper
      exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ (divUpper _ bp)) upper) right

theorem ceilRangeProof {b n : Nat} (hb : 1 < b)
    (hn : 1 < n) (k : Nat) (fuel : n < b^k) : ceilRange n b (ceilAux n b k) := by
  induction k generalizing b with
  | zero => exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt hn) fuel)
  | succ k ih =>
    rw [ceilAux]
    by_cases small : n ≤ b
    · rw [if_pos small]
      exact ceilStart hn small
    · rw [if_neg small]
      have t := ih (Nat.lt_trans hb (baseGrow hb)) (nextFuel hb fuel
        (Nat.le_of_lt (Nat.lt_of_not_ge small)))
      cases h : ceilAux n (b*b) k with
      | mk q e =>
        rw [h] at t
        exact ceilRangeNext hb t

theorem ceilRangeBounds {n b : Nat} {r : Nat × Nat} (h : ceilRange n b r) :
    b^r.2 < n ∧ n ≤ b^r.2.succ := by
  constructor
  · apply Nat.lt_of_not_ge
    intro ge
    exact Nat.not_lt_of_ge (Nat.mul_le_mul ge h.2.1) h.2.2.2
  · have p := Nat.mul_le_mul_left n h.1
    rw [Nat.mul_one] at p
    exact Nat.le_trans p h.2.2.1

theorem ceilBounds {n b : Nat} (hb : 1 < b) (hn : 1 < n) :
    ∃ r, r.succ = ceilLog b n ∧ b^r < n ∧ n ≤ b^r.succ := by
  rw [ceilLog, if_pos (And.intro hb hn)]
  exact ⟨_,rfl,ceilRangeBounds (ceilRangeProof hb hn n (fuelBound hb n))⟩

theorem ceilOnly {n b r : Nat} (hb : 1 < b) (hn : 1 < n)
    (lo : b^r < n) (hi : n ≤ b^r.succ) : r.succ = ceilLog b n := by
  obtain ⟨k,e,low,high⟩ := ceilBounds hb hn
  have bp := Nat.lt_trans Nat.zero_lt_one hb
  have eq : r = k := Nat.le_antisymm
    (Nat.le_of_not_gt fun lt =>
      Nat.not_lt_of_ge (Nat.le_trans high (Nat.pow_le_pow_right bp lt)) lo)
    (Nat.le_of_not_gt fun lt =>
      Nat.not_lt_of_ge (Nat.le_trans hi (Nat.pow_le_pow_right bp lt)) low)
  exact (congrArg Nat.succ eq).trans e

theorem ceilSmall {b n : Nat} (h : ¬(1 < b ∧ 1 < n)) : ceilLog b n = 0 := by
  rw [ceilLog, if_neg h]

abbrev nClog (b n z : Nat) := nPair (nle b 1 → z = 0)
  (nPair (nle n 1 → z = 0) (nle 2 b → nle 2 n →
    nEx fun r => nEx fun t => nPair (r.succ = z)
      (nPair (nTrace (fun _ x => x * b) r t)
        (nPair (nle t.succ n) (nle n (t * b))))))

theorem nClogIff (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n))
    (b n z : Nat) : nClog b n z ↔ z = ceilLog b n := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro no
    apply h
    intro small rest
    by_cases hb : b ≤ 1
    · exact no ((small ((nleIff _ _).mpr hb)).trans
        (ceilSmall (fun h => Nat.not_lt_of_ge hb h.1)).symm)
    apply rest
    intro low big
    by_cases hn : n ≤ 1
    · exact no ((low ((nleIff _ _).mpr hn)).trans
        (ceilSmall (fun h => Nat.not_lt_of_ge hn h.2)).symm)
    have a := Nat.lt_of_not_ge hb
    have p := Nat.lt_of_not_ge hn
    apply big ((nltIff _ _).mpr a) ((nltIff _ _).mpr p)
    intro r hr
    apply hr
    intro t ht
    apply ht
    intro e data
    apply data
    intro trace size
    have eq := (nPowerIff total _ _ _).mp trace
    subst t
    apply size
    intro left right
    exact no (e.symm.trans (ceilOnly a p ((nltIff _ _).mp left) ((nleIff _ _).mp right)))
  · intro h
    subst z
    intro f
    apply f
    · intro hb
      exact ceilSmall (fun p => Nat.not_lt_of_ge ((nleIff _ _).mp hb) p.1)
    · intro g
      apply g
      · intro hn
        exact ceilSmall (fun p => Nat.not_lt_of_ge ((nleIff _ _).mp hn) p.2)
      · intro hb hn no
        obtain ⟨r,e,left,right⟩ := ceilBounds ((nltIff _ _).mp hb) ((nltIff _ _).mp hn)
        apply no r
        intro deny
        apply deny (b^r)
        intro k
        apply k e
        intro l
        apply l ((nPowerIff total _ _ _).mpr rfl)
        intro j
        exact j ((nltIff _ _).mpr left) ((nleIff _ _).mpr right)

instance splitNeg {P : Prop} [Splits P] : Splits (¬P) :=
  ⟨(Splits.split (P := P)).elim (fun p => .inr (fun h => h p)) Or.inl⟩

theorem npredIff (n k : Nat) :
    nPair (nle 1 n → 1 + k = n) (nle n 1 → k = 0) ↔ k = n.pred := by
  have e : n.pred = n - 1 := by cases n <;> rfl
  rw [e]
  exact nsubIff n 1 k

-- A Fibonacci table starts with 0 and 1, unlike the one-step
-- recurrences used by powers and factorials.
def iterNat {α : Sort u} (f : α → α) : Nat → α → α
  | 0, a => a
  | k+1, a => iterNat f k (f a)

def fibStep (p : Nat × Nat) : Nat × Nat := (p.2, p.1 + p.2)
def fibNat (n : Nat) := (iterNat fibStep n (0,1)).1

theorem iterateOnce (n : Nat) (p : Nat × Nat) :
    iterNat fibStep n.succ p = fibStep (iterNat fibStep n p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [iterNat, iterNat.eq_2 fibStep p n]
    exact ih _

theorem fibNext (n : Nat) : fibNat n.succ.succ = fibNat n + fibNat n.succ := by
  unfold fibNat
  rw [iterateOnce n.succ, iterateOnce n]
  rfl

abbrev nFib (n z : Nat) :=
  nEx fun a => nEx fun b => nPair (nCell a b 0 0) (nPair (nCell a b 1 1)
    (nPair (∀ i x y, nle i.succ.succ n → nCell a b i x → nCell a b i.succ y →
      nCell a b i.succ.succ (x+y)) (nCell a b n z)))

theorem fibRead {n z : Nat} (p : nFib n z) : z = fibNat n := by
  apply Decidable.byContradiction
  intro bad
  apply p
  intro a ha
  apply ha
  intro b hb
  apply hb
  intro zero more
  apply more
  intro one rest
  apply rest
  intro next last
  have paired (i : Nat) (hi : i ≤ n) :
      nCell a b i (fibNat i) ∧ (i.succ ≤ n → nCell a b i.succ (fibNat i.succ)) := by
    induction i with
    | zero => exact ⟨zero,fun _ => one⟩
    | succ i ih =>
      obtain ⟨l,r⟩ := ih (Nat.le_of_lt hi)
      refine ⟨r hi,fun h => ?_⟩
      rw [fibNext]
      exact next i _ _ ((nleIff _ _).mpr h) l (r hi)
  exact bad (singleCell last (paired n (Nat.le_refl _)).1)

theorem nFibIff (total : ∀ n, nEx (nFib n)) (n z : Nat) : nFib n z ↔ z = fibNat n :=
  ⟨fibRead, fun e bad => total n fun k h =>
    have eq : k = z := (fibRead h).trans e.symm
    (eq ▸ h : nFib n z) bad⟩

-- The stock recurrence has the same reduction equations as the
-- Peano natural-number binomial coefficient in the pinned source.
def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => chooseNat n k + chooseNat n (k+1)

theorem chooseEmpty {n k : Nat} (h : n < k) : chooseNat n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ k =>
      have a := Nat.lt_of_succ_lt_succ h
      rw [chooseNat, ih a, ih (Nat.lt_succ_of_lt a)]

theorem chooseSelf (n : Nat) : chooseNat n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chooseNat, ih, chooseEmpty (Nat.lt_succ_self _)]

theorem facPos (n : Nat) : 0 < facNat n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [facNat]
    exact Nat.mul_pos (Nat.succ_pos _) ih

theorem facStepProd {n k r : Nat} (sum : k.succ + r.succ = n.succ)
    (h : facNat k * facNat r.succ * chooseNat n k = facNat n)
    (j : facNat k.succ * facNat r * chooseNat n k.succ = facNat n) :
    facNat k.succ * facNat r.succ * chooseNat n.succ k.succ = facNat n.succ := by
  have a : facNat k.succ * facNat r.succ * chooseNat n k = k.succ * facNat n := by
    rw [facNat.eq_2 k, mulAssoc k.succ, mulAssoc k.succ, h]
  have b : facNat k.succ * facNat r.succ * chooseNat n k.succ = r.succ * facNat n := by
    rw [facNat.eq_2 r, mulSwap _ r.succ, mulAssoc r.succ, j]
  rw [chooseNat, Nat.mul_add, a, b, Nat.mul_comm k.succ, Nat.mul_comm r.succ, ← Nat.mul_add, sum,
    Nat.mul_comm, facNat.eq_2 n]

theorem facSplit (n k r : Nat) (sum : k + r = n) :
    facNat k * facNat r * chooseNat n k = facNat n := by
  induction n generalizing k r with
  | zero =>
    cases k with
    | zero =>
      rw [Nat.zero_add] at sum
      subst r
      rfl
    | succ k =>
      rw [Nat.succ_add] at sum
      exact nomatch sum
  | succ n ih =>
    cases k with
    | zero =>
      rw [Nat.zero_add] at sum
      subst r
      rw [facNat.eq_1, Nat.one_mul, chooseNat, Nat.mul_one]
    | succ k =>
      cases r with
      | zero =>
        rw [Nat.add_zero] at sum
        rw [sum, facNat.eq_1, Nat.mul_one, chooseSelf, Nat.mul_one]
      | succ r =>
        have left : k + r.succ = n := Nat.succ.inj ((Nat.succ_add _ _).symm.trans sum)
        have right : k.succ + r = n := Nat.succ.inj ((Nat.add_succ _ _).symm.trans sum)
        exact facStepProd sum (ih _ _ left) (ih _ _ right)

abbrev nFac (n : Nat) := nTrace (fun i x => i.succ*x) n

abbrev nChoose (n k z : Nat) := nPair
  (nle n.succ k → z = 0)
  (nle k n → nEx fun r => nEx fun x => nEx fun y => nEx fun w =>
    nPair (k+r = n) (nPair (nFac n x) (nPair (nFac k y)
      (nPair (nFac r w) (y*w*z = x)))))

theorem nChooseIff (total : ∀ n, nEx (nFac n))
    (n k z : Nat) : nChoose n k z ↔ z = chooseNat n k := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro bad
    apply h
    intro zero pos
    by_cases order : k ≤ n
    · apply pos ((nleIff _ _).mpr order)
      intro r er
      apply er
      intro x ex
      apply ex
      intro y ey
      apply ey
      intro w witnesses
      apply witnesses
      intro e more
      apply more
      intro h₁ rest
      apply rest
      intro h₂ last
      apply last
      intro h₃ value
      have a := (nFactorialIff total _ _).mp h₁
      have b := (nFactorialIff total _ _).mp h₂
      have c := (nFactorialIff total _ _).mp h₃
      rw [a,b,c] at value
      exact bad (mulCancel (Nat.mul_pos (facPos k) (facPos r))
        (value.trans (facSplit n k r e).symm))
    · have lt := Nat.lt_of_not_ge order
      exact bad ((zero ((nltIff _ _).mpr lt)).trans (chooseEmpty lt).symm)
  · intro h
    subst z
    intro f
    apply f
    · exact fun e => chooseEmpty ((nltIff _ _).mp e)
    · intro le no
      obtain ⟨r,e⟩ := Nat.le.dest ((nleIff _ _).mp le)
      apply no r
      intro nx
      apply nx (facNat n)
      intro ny
      apply ny (facNat k)
      intro nw
      apply nw (facNat r)
      intro p
      apply p e
      intro q
      apply q ((nFactorialIff total _ _).mpr rfl)
      intro s
      apply s ((nFactorialIff total _ _).mpr rfl)
      intro t
      exact t ((nFactorialIff total _ _).mpr rfl) (facSplit n k r e)

-- A constructive finite search is enough to recover bounded witnesses
-- from the negative interpretation. No choice of a global witness function.
theorem splitWindow (P : Nat → Prop) [∀ k, Splits (P k)] (n : Nat) :
    (∃ k, k < n ∧ P k) ∨ ¬ (∃ k, k < n ∧ P k) := by
  induction n with
  | zero => exact .inr (fun ⟨_,h,_⟩ => Nat.not_lt_zero _ h)
  | succ n ih =>
    cases ih with
    | inl f =>
      obtain ⟨k,h,p⟩ := f
      exact .inl ⟨k,Nat.lt_succ_of_lt h,p⟩
    | inr no =>
      cases Splits.split (P := P n) with
      | inl hn => exact .inl ⟨n,Nat.lt_succ_self n,hn⟩
      | inr hn =>
        exact .inr fun ⟨k,h,p⟩ =>
          (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).elim
            (fun e => no ⟨k,e,p⟩) (fun e => hn (e ▸ p))

instance boundedStable (P : Nat → Prop) [∀ k, Splits (P k)] (n : Nat) :
    Stable (∃ k, k < n ∧ P k) :=
  ⟨fun h => (splitWindow P n).elim id (fun no => False.elim (h no))⟩

theorem splitReduced (P : Nat → Prop) [∀ k, Splits (P k)] (n : Nat)
    (shrink : ∀ i, P i → ∃ j, j < n ∧ P j) : (∃ k, P k) ∨ ¬ (∃ k, P k) :=
  (splitWindow P n).elim (fun ⟨i,_,p⟩ => .inl ⟨i,p⟩)
    (fun no => .inr (fun ⟨i,p⟩ => no (shrink i p)))

theorem reduceFactor {x a c : Nat} (le : x * a ≤ c) :
    ∃ y, y < c.succ ∧ y * a = x * a := by
  cases a with
  | zero => exact ⟨0,Nat.succ_pos _,rfl⟩
  | succ a =>
    exact ⟨x,Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left _ _) le),rfl⟩

instance splitLinearTail (t b c : Nat) : Splits (∃ y : Nat, t + y*b = c) :=
  ⟨splitReduced (fun y => t + y*b = c) c.succ (fun y h => by
    obtain ⟨z,lt,e⟩ := reduceFactor (show y*b ≤ c from h ▸ Nat.le_add_left _ _)
    exact ⟨z,lt,(congrArg (t + ·) e).trans h⟩)⟩

instance linearTailStable (t b c : Nat) : Stable (∃ y : Nat, t + y*b = c) :=
  ⟨fun h => Splits.split.elim id (fun no => False.elim (h no))⟩

instance linearPairStable (a b c : Nat) : Stable (∃ x y : Nat, x*a + y*b = c) :=
  ⟨fun h => (splitReduced (fun x => ∃ y : Nat, x*a + y*b = c) c.succ (fun x ⟨y,w⟩ => by
    obtain ⟨z,lt,e⟩ := reduceFactor (show x*a ≤ c from Nat.le.intro w)
    exact ⟨z,lt,y,(congrArg (· + y*b) e).trans w⟩)).elim id (fun no => False.elim (h no))⟩

instance splitsOr {P Q : Prop} [Splits P] [Splits Q] : Splits (P ∨ Q) :=
  ⟨(Splits.split (P := P)).elim (fun p => .inl (.inl p))
    (fun f => (Splits.split (P := Q)).elim (fun q => .inl (.inr q))
      (fun g => .inr (fun h => h.elim f g)))⟩

instance stableDoubleChoice (a : Nat) : Stable (∃ k : Nat, a = 2*k ∨ a = 2*k+1) :=
  ⟨fun h => (splitReduced (fun k => a = 2*k ∨ a = 2*k+1) a.succ (fun k p => by
    have le : 2*k ≤ a := p.elim (fun e => Nat.le_of_eq e.symm) (fun e => Nat.le.intro e.symm)
    have sm : k ≤ 2*k := Nat.mul_comm k 2 ▸ (show k ≤ k*2 from Nat.le_add_left _ _)
    exact ⟨k,Nat.lt_succ_of_le (Nat.le_trans sm le),p⟩)).elim id (fun no => False.elim (h no))⟩

-- The arithmetic definitions here are independent of the algebraic
-- structures behind the Mathlib spelling. All logic is constructive.
abbrev oddNat (n : Nat) : Prop := ∃ a : Nat, n = 2*a + 1

instance splitOdd (n : Nat) : Splits (oddNat n) :=
  ⟨splitReduced (fun a => n = 2*a + 1) n.succ (fun a e => by
    have small : a ≤ 2*a := (double a).symm ▸ Nat.le_add_left a a
    exact ⟨a,Nat.lt_succ_of_le (Nat.le_trans small (Nat.le.intro e.symm)),e⟩)⟩

instance stableOdd (n : Nat) : Stable (oddNat n) :=
  ⟨fun f => Splits.split.elim id (fun no => False.elim (f no))⟩

theorem nOddIff (n : Nat) :
    ((∀ a : Nat, n = 2*a + 1 → False) → False) ↔ oddNat n :=
  ⟨fun h => Stable.take (fun no => h fun a e => no ⟨a,e⟩),
   fun ⟨a,e⟩ f => f a e⟩

def primeNat (n : Nat) : Prop := 1 < n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

theorem nPrimeIff (n : Nat) :
    ((nle 2 n → (∀ d : Nat, nDvd d n → (d = 1 → False) → d = n) → False) → False) ↔
      primeNat n :=
  nAndIff (nltIff 1 n) (forall_congr' fun d : Nat =>
    imp_congr (nDvdIff d n) (nOrIff Iff.rfl Iff.rfl))

instance splitNot {P : Prop} [Splits P] : Splits (¬P) :=
  ⟨Splits.split.elim (fun p => Or.inr fun f => f p) Or.inl⟩

instance splitCoprime (a b : Nat) : Splits (Nat.Coprime a b) :=
  splitEq (Nat.gcd a b) 1

instance splitPrime (n : Nat) : Splits (primeNat n) := by
  constructor
  by_cases h : 1 < n
  · have nz : n ≠ 0 := Nat.ne_of_gt (Nat.lt_trans (Nat.succ_pos 0) h)
    cases splitWindow (fun d => d ∣ n ∧ ¬(d = 1 ∨ d = n)) n.succ with
    | inl bad =>
      obtain ⟨d,_,w,no⟩ := bad
      exact .inr fun p => no (p.2 d w)
    | inr good =>
      refine .inl ⟨h,fun d hd => ?_⟩
      exact Stable.take fun no => good ⟨d,Nat.lt_succ_of_le (dvdSmaller hd nz),hd,no⟩
  · exact .inr fun p => h p.1

instance stablePrime (n : Nat) : Stable (primeNat n) :=
  ⟨fun f => Splits.split.elim id (fun no => False.elim (f no))⟩

-- Recovering an existential needs a valid search bound, not just a
-- decision for each numeral. Include the unbounded divisors of zero.
theorem smallFactor (p : Nat) (lo : 1 < p) (hi : p ≤ 3) : primeNat p := by
  refine ⟨lo,fun d h => ?_⟩
  have nz : p ≠ 0 := Nat.ne_of_gt (Nat.lt_trans (Nat.succ_pos 0) lo)
  have le := dvdSmaller h nz
  match d with
  | 0 =>
    obtain ⟨k,e⟩ := h
    exact False.elim (nz (e.trans (Nat.zero_mul _)))
  | 1 => exact .inl rfl
  | 2 =>
    cases Nat.lt_or_eq_of_le (show 2 ≤ p from lo) with
    | inr e => exact .inr e
    | inl hlt =>
      have e := Nat.le_antisymm hi (show 3 ≤ p from hlt)
      have f : 2 ∣ 3 := e ▸ h
      exact False.elim (Nat.noConfusion ((dvdMod 2 3).mp f))
  | Nat.succ (Nat.succ (Nat.succ k)) =>
    exact .inr (Nat.le_antisymm le (Nat.le_trans hi
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))))))

theorem byBound {P : Nat → Prop} [∀ i, Splits (P i)] (n : Nat)
    (cut : ∀ i, P i → ∃ j, j < n ∧ P j) : Stable (∃ i, P i) :=
  ⟨fun h => (splitReduced P n cut).elim id (fun no => False.elim (h no))⟩

instance boundedFactors (n : Nat) : Stable (∃ p, primeNat p ∧ p ∣ n) := by
  cases n with
  | zero =>
    exact ⟨fun _ => ⟨2,smallFactor 2 (Nat.le_refl _) (Nat.le_succ _),dvdToZero 2⟩⟩
  | succ k =>
    exact byBound (P := fun p => primeNat p ∧ p ∣ k.succ) k.succ.succ fun p h =>
      ⟨p,Nat.lt_succ_of_le (dvdSmaller h.2 (Nat.ne_of_gt (Nat.succ_pos _))),h⟩

instance boundedOddFactors (n : Nat) : Stable (∃ p, primeNat p ∧ p ∣ n ∧ oddNat p) := by
  cases n with
  | zero =>
    exact ⟨fun _ => ⟨3,smallFactor 3 (Nat.le_succ _) (Nat.le_refl _),dvdToZero 3,1,rfl⟩⟩
  | succ k =>
    exact byBound (P := fun p => primeNat p ∧ p ∣ k.succ ∧ oddNat p) k.succ.succ fun p h =>
      ⟨p,Nat.lt_succ_of_le (dvdSmaller h.2.1 (Nat.ne_of_gt (Nat.succ_pos _))),h⟩

instance boundedCommon (a b : Nat) : Stable (∃ p, primeNat p ∧ p ∣ a ∧ p ∣ b) := by
  by_cases x : a = 0
  · by_cases y : b = 0
    · subst a; subst b
      exact ⟨fun _ => ⟨2,smallFactor 2 (Nat.le_refl _) (Nat.le_succ _),dvdToZero 2,dvdToZero 2⟩⟩
    · exact byBound (P := fun p => primeNat p ∧ p ∣ a ∧ p ∣ b) b.succ fun p h =>
        ⟨p,Nat.lt_succ_of_le (dvdSmaller h.2.2 y),h⟩
  · exact byBound (P := fun p => primeNat p ∧ p ∣ a ∧ p ∣ b) a.succ fun p h =>
      ⟨p,Nat.lt_succ_of_le (dvdSmaller h.2.1 x),h⟩

instance boundedProper (n : Nat) : Stable (∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n) := by
  by_cases x : n = 0
  · subst n
    exact ⟨fun _ => ⟨2,dvdToZero 2,fun h => Nat.noConfusion (Nat.succ.inj h),Nat.ne_of_gt (Nat.succ_pos _)⟩⟩
  · exact byBound (P := fun d => d ∣ n ∧ d ≠ 1 ∧ d ≠ n) n.succ fun d h =>
      ⟨d,Nat.lt_succ_of_le (dvdSmaller h.1 x),h⟩

instance boundedProperLt (n : Nat) : Stable (∃ d : Nat, d ∣ n ∧ 2 ≤ d ∧ d < n) :=
  byBound (P := fun d => d ∣ n ∧ 2 ≤ d ∧ d < n) n fun d h => ⟨d,h.2.2,h⟩

instance boundedInterval (a b : Nat) : Stable (∃ p : Nat, primeNat p ∧ a < p ∧ p ≤ b) :=
  byBound (P := fun p => primeNat p ∧ a < p ∧ p ≤ b) b.succ fun p h => ⟨p,Nat.lt_succ_of_le h.2.2,h⟩

instance splitFactorPair (n d : Nat) : Splits (∃ e, d < n ∧ e < n ∧ d*e = n) :=
  ⟨splitReduced (fun e => d < n ∧ e < n ∧ d*e = n) n fun e h => ⟨e,h.2.1,h⟩⟩

instance stablePairInner (n d : Nat) : Stable (∃ e, d < n ∧ e < n ∧ d*e = n) :=
  ⟨fun h => (splitFactorPair n d).split.elim id fun no => False.elim (h no)⟩

instance stableFactors (n : Nat) : Stable (∃ d e, d < n ∧ e < n ∧ d*e = n) :=
  byBound (P := fun d => ∃ e, d < n ∧ e < n ∧ d*e = n) n
    fun d h => ⟨d,h.elim (fun _ q => q.1),h⟩
-- From a witness, isolate a least one by finite search below that
-- witness. The later PA bound on this least element never presupposes
-- that a prime above the threshold exists.
theorem leastGiven (P : Nat → Prop) [∀ i, Splits (P i)] {m : Nat} (h : P m) :
    ∃ p, P p ∧ ∀ i, P i → p ≤ i := by
  suffices ∀ n : Nat, (∃ i, i < n ∧ P i) → ∃ p, P p ∧ ∀ i, P i → p ≤ i from
    this m.succ ⟨m,Nat.lt_succ_self m,h⟩
  intro n
  induction n with
  | zero => exact fun ⟨i,lt,_⟩ => False.elim (Nat.not_lt_zero i lt)
  | succ n ih =>
    intro e
    cases splitWindow P n with
    | inl f => exact ih f
    | inr small =>
      obtain ⟨i,lt,p⟩ := e
      exact ⟨i,p,fun k q => Nat.le_trans (Nat.le_of_lt_succ lt)
        (Nat.le_of_not_gt (fun hk => small ⟨k,hk,q⟩))⟩

abbrev nPrime (p : Nat) : Prop :=
  (nle 2 p → (∀ d : Nat, nDvd d p → (d = 1 → False) → d = p) → False) → False

theorem primeWindowIff
    (total : ∀ n, nEx (nTrace (fun i x => i.succ*x) n))
    (limit : ∀ n p x, nPrime p → nle n p →
      (∀ q, nPrime q → nle n q → nle p q) →
      nTrace (fun i x => i.succ*x) n x → nle p (x+1)) :
    (∀ n, nEx (fun p => nPair (nle n p) (nPrime p))) ↔
      ∀ n, ∃ p, n ≤ p ∧ primeNat p := by
  refine forall_congr' fun n => ?_
  let P := fun p => n ≤ p ∧ primeNat p
  have cut : ∀ i, P i → ∃ p, p < (facNat n + 1).succ ∧ P p := by
    intro i given
    obtain ⟨p,hp,least⟩ := leastGiven P given
    have bound := limit n p (facNat n) ((nPrimeIff _).mpr hp.2) ((nleIff _ _).mpr hp.1)
      (fun q hq ge => (nleIff _ _).mpr
        (least q ⟨(nleIff _ _).mp ge,(nPrimeIff _).mp hq⟩))
      ((nFactorialIff total n _).mpr rfl)
    exact ⟨p,Nat.lt_succ_of_le ((nleIff _ _).mp bound),hp⟩
  letI : Stable (∃ p, n ≤ p ∧ primeNat p) := byBound (P := P) _ cut
  exact nExistsIff fun p => nAndIff (nleIff n p) (nPrimeIff p)

-- Finset.card of a filtered range reduces to this list computation.
-- Work directly with it so theorems depend only on natural arithmetic.
def coprimeTest (n i : Nat) : Bool := decide (Nat.gcd n i = 1)
def phiNat (n : Nat) : Nat := ((List.range n).filter (coprimeTest n)).length

def tally (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => if p i then (tally p i).succ else tally p i

theorem filteredHead (p : Nat → Bool) (n : Nat) (xs : List Nat) :
    (n :: xs).filter p = if p n then n :: xs.filter p else xs.filter p := by
  have e : (n :: xs).filter p =
      (match p n with | true => n :: xs.filter p | false => xs.filter p) := rfl
  rw [e]
  cases p n <;> rfl

theorem tallyLength (p : Nat → Bool) (n : Nat) (xs : List Nat) :
    ((List.range.loop n xs).filter p).length = tally p n + (xs.filter p).length := by
  induction n generalizing xs with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih =>
    change ((List.range.loop n (n :: xs)).filter p).length = _
    rw [ih, filteredHead, tally]
    by_cases h : p n = true
    · rw [if_pos h,if_pos h,List.length_cons,Nat.succ_add,Nat.add_succ]
    · rw [if_neg h,if_neg h]

theorem phiValue (n : Nat) : phiNat n = tally (coprimeTest n) n :=
  tallyLength (coprimeTest n) n []

abbrev nCop (n i : Nat) := ∀ d : Nat, nDvd d n → nDvd d i → d = 1

abbrev nCount (n k z : Nat) :=
  nEx fun a => nEx fun b => nPair (nCell a b 0 0)
    (nPair (∀ i x, nle i.succ k → nCell a b i x →
      nPair (nCop n i → nCell a b i.succ x.succ)
        ((nCop n i → False) → nCell a b i.succ x))
      (nCell a b k z))

theorem readCount {n k z : Nat} (trace : nCount n k z) : z = tally (coprimeTest n) k := by
  apply Decidable.byContradiction
  intro bad
  apply trace
  intro a row
  apply row
  intro b cells
  apply cells
  intro first rest
  apply rest
  intro advance last
  have atIndex (i : Nat) (hi : i ≤ k) : nCell a b i (tally (coprimeTest n) i) := by
    induction i with
    | zero => exact first
    | succ i ih =>
      have step := advance i _ ((nltIff i k).mpr hi) (ih (Nat.le_of_lt hi))
      rw [tally]
      intro reject
      apply step
      intro yes no
      by_cases h : Nat.gcd n i = 1
      · rw [if_pos (show coprimeTest n i = true from decide_eq_true h)] at reject
        exact yes ((nCoprimeIff _ _).mpr h) reject
      · have miss : ¬ coprimeTest n i = true := fun e => h (of_decide_eq_true e)
        rw [if_neg miss] at reject
        exact no (fun c => h ((nCoprimeIff _ _).mp c)) reject
  exact bad (singleCell last (atIndex k (Nat.le_refl k)))

theorem nTotientIff (total : ∀ n, nEx (nCount n n)) (n z : Nat) :
    nCount n n z ↔ z = phiNat n :=
  ⟨fun h => (readCount h).trans (phiValue n).symm, fun e no => total n fun x h =>
    have eq : x = z := (readCount h).trans ((phiValue n).symm.trans e.symm)
    (eq ▸ h : nCount n n z) no⟩

-- The lexicographic recursion is made explicit so each equation uses
-- only WellFounded.fix_eq and the two elementary predecessor steps.
abbrev spot := (_ : Nat) ×' Nat
abbrev steps : WellFoundedRelation spot :=
  invImage (fun x => PSigma.casesOn x (fun a b => (a, b))) Prod.instWellFoundedRelation

def multiBody (x : spot) : ((y : spot) → steps.rel y x → Nat) → Nat :=
  PSigma.casesOn (motive := fun x => ((y : spot) → steps.rel y x → Nat) → Nat)
    x fun a b go =>
      (match (motive := (a b : Nat) → ((y : spot) → steps.rel y ⟨a,b⟩ → Nat) → Nat) a,b with
        | _, 0 => fun _ => 1
        | 0, _+1 => fun _ => 0
        | n+1, k+1 => fun f =>
          f ⟨n,k+1⟩ (Prod.Lex.left _ _ (Nat.lt_succ_self _)) +
          f ⟨n+1,k⟩ (Prod.Lex.right _ (Nat.lt_succ_self _))) go

def multiNat (m n : Nat) : Nat := steps.wf.fix (C := fun _ => Nat) multiBody ⟨m,n⟩

theorem multiZero (m : Nat) : multiNat m 0 = 1 := by
  unfold multiNat
  rw [WellFounded.fix_eq]
  rfl

theorem multiEmpty (n : Nat) : multiNat 0 (n+1) = 0 := by
  unfold multiNat
  rw [WellFounded.fix_eq]
  rfl

theorem multiAdd (m n : Nat) :
    multiNat (m+1) (n+1) = multiNat m (n+1) + multiNat (m+1) n := by
  unfold multiNat
  rw [WellFounded.fix_eq]
  rfl

theorem multiValue (m n : Nat) : multiNat m n = chooseNat (m+n-1) n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact multiZero 0
    | succ n =>
      rw [multiEmpty, Nat.zero_add]
      exact (chooseEmpty (Nat.lt_succ_self n)).symm
  | succ m ih =>
    induction n with
    | zero => rw [multiZero, chooseNat]
    | succ n inner =>
      rw [multiAdd, ih, inner]
      change chooseNat (m+n.succ-1) n.succ + chooseNat (m.succ+n-1) n =
        chooseNat (m.succ+n.succ-1) n.succ
      rw [Nat.succ_add m n, Nat.succ_add m n.succ, Nat.add_succ m n]
      change chooseNat (m+n) n.succ + chooseNat (m+n) n =
        chooseNat (m+n).succ n.succ
      rw [chooseNat, Nat.add_comm]

def ascend (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (n+k) * ascend n k
def descend (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (n-k) * descend n k

theorem ascendSplit (r k : Nat) :
    facNat r * ascend (r+1) k = facNat (r+k) := by
  induction k with
  | zero => rw [ascend, Nat.mul_one, Nat.add_zero]
  | succ k ih =>
    rw [ascend, Nat.succ_add, mulSwap, ih, Nat.add_succ, facNat]

theorem descendSplit (n k r : Nat) (gap : k+r = n) :
    facNat r * descend n k = facNat n := by
  induction k generalizing r with
  | zero =>
    rw [Nat.zero_add] at gap
    subst r
    rw [descend, Nat.mul_one]
  | succ k ih =>
    have step : k + r.succ = n := (Nat.add_succ _ _).trans ((Nat.succ_add _ _).symm.trans gap)
    have e : n - k = r.succ := (readSub step).symm
    rw [descend, e, ← mulAssoc, Nat.mul_comm _ r.succ, ← facNat.eq_2, ih r.succ step]

theorem descendEmpty {n k : Nat} (h : n < k) : descend n k = 0 := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl e => subst n; rw [descend, Nat.sub_self, Nat.zero_mul]
    | inr lt => rw [descend, ih lt, Nat.mul_zero]

theorem descendValue (n k : Nat) : descend n k = facNat k * chooseNat n k := by
  by_cases h : k ≤ n
  · obtain ⟨r,e⟩ := Nat.le.dest h
    apply mulCancel (facPos r)
    rw [descendSplit _ _ _ e, ← mulAssoc, Nat.mul_comm (facNat r), facSplit _ _ _ e]
  · have lt := Nat.lt_of_not_ge h
    rw [descendEmpty lt, chooseEmpty lt, Nat.mul_zero]

theorem ascendValue (n k : Nat) : ascend n k = facNat k * multiNat n k := by
  cases n with
  | zero =>
    induction k with
    | zero => rw [ascend, multiZero, facNat.eq_1, Nat.mul_one]
    | succ k ih =>
      rw [ascend, ih, multiEmpty, Nat.mul_zero]
      cases k with
      | zero => rw [Nat.zero_add, Nat.zero_mul]
      | succ k => rw [multiEmpty, Nat.mul_zero, Nat.mul_zero]
  | succ n =>
    rw [multiValue, Nat.succ_add]
    change ascend n.succ k = facNat k * chooseNat (n+k) k
    apply mulCancel (facPos n)
    rw [ascendSplit, ← mulAssoc, Nat.mul_comm (facNat n), facSplit _ _ _ (Nat.add_comm k n)]

abbrev nMulti (n k z : Nat) := nEx fun row => nPair
  (nPair (nle 1 (n+k) → 1+row = n+k) (nle (n+k) 1 → row = 0))
  (nChoose row k z)

theorem nMultiIff (total : ∀ n, nEx (nFac n)) (n k z : Nat) :
    nMulti n k z ↔ z = multiNat n k := by
  rw [multiValue]
  constructor
  · intro h
    apply Decidable.byContradiction
    intro bad
    apply h
    intro row pair
    apply pair
    intro sub chosen
    have e := (nsubIff (n+k) 1 row).mp sub
    subst row
    exact bad ((nChooseIff total _ _ _).mp chosen)
  · intro e reject
    exact reject (n+k-1) (fun f => f ((nsubIff _ _ _).mpr rfl) ((nChooseIff total _ _ _).mpr e))

def centralNat (n : Nat) := chooseNat (2*n) n

theorem nCentralIff (total : ∀ n, nEx (nFac n)) (n z : Nat) :
    nChoose (2*n) n z ↔ z = centralNat n :=
  nChooseIff total _ _ _

abbrev nOrdered (P : Nat → Prop) (k z : Nat) :=
  nEx fun f => nEx fun y => nPair (nFac k f) (nPair (P y) (z = f*y))

theorem nOrderedIff (total : ∀ n, nEx (nFac n)) {P : Nat → Prop}
    {x : Nat} (read : ∀ y, P y ↔ y = x) (k z : Nat) :
    nOrdered P k z ↔ z = facNat k * x := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro bad
    apply h
    intro f next
    apply next
    intro y row
    apply row
    intro fac last
    apply last
    intro chosen e
    have hf := (nFactorialIff total _ _).mp fac
    have hy := (read _).mp chosen
    subst f
    subst y
    exact bad e
  · intro e reject
    exact reject (facNat k) fun more =>
      more x (fun f => f ((nFactorialIff total _ _).mpr rfl) fun g => g ((read _).mpr rfl) e)

theorem nAscIff (total : ∀ n, nEx (nFac n)) (n k z : Nat) :
    nOrdered (nMulti n k) k z ↔ z = ascend n k := by
  rw [ascendValue]
  exact nOrderedIff total (nMultiIff total _ _) _ _

theorem nDescIff (total : ∀ n, nEx (nFac n)) (n k z : Nat) :
    nOrdered (nChoose n k) k z ↔ z = descend n k := by
  rw [descendValue]
  exact nOrderedIff total (nChooseIff total _ _) _ _

end Peanlib.Compare

open Lean in
run_cmd do
  let env ← getEnv
  let mut checked := 0
  for (n, d) in env.constants.map₂.toList do
    if (Name.isPrefixOf `Peanlib.Compare n) && d.isTheorem then
      checked := checked + 1
      let deps ← collectAxioms n
      unless deps.isEmpty do throwError "unexpected axioms in {n} = {deps}"
  unless checked ≥ 15 do throwError "incomplete comparison audit"
  IO.println s!"Checked {checked} comparison lemmas with zero axioms."


namespace Peanlib.Checked.power_total
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n7
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
imp 102 9
all 103
imp 104 9
all 105
all 106"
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
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
= 722 859
imp 892 89
all 893
imp 894 89
+ 864 112
= 17 896
imp 897 89
all 898
imp 899 89
imp 900 89
imp 895 901
imp 902 89
imp 903 89
imp 853 904
imp 905 89
imp 906 89
imp 232 907
imp 908 89
imp 909 89
all 910
imp 911 89
imp 912 89
all 913
imp 914 89
imp 915 89
all 916
imp 917 89
imp 891 918
all 919
* 5 569
s 921
+ 922 1
= 923 258
imp 924 89
all 925
imp 926 89
+ 263 921
= 127 928
imp 929 89
all 930
imp 931 89
imp 932 89
imp 927 933
imp 934 89
imp 251 935
imp 236 936
all 937
all 938
= 722 219
imp 940 89
all 941
imp 942 89
+ 224 112
= 17 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 943 949
imp 950 89
imp 951 89
imp 939 952
imp 953 89
imp 954 89
imp 232 955
imp 956 89
imp 957 89
all 958
imp 959 89
imp 960 89
all 961
imp 962 89
imp 963 89
all 964
imp 965 89
ind 891
hyp
spec 964 51 968
spec 287 1 968
mp 287 969 970
intro 971
mp 966 967 972
s 576
= 169 974
imp 975 89
all 976
imp 977 89
* 5 747
s 979
+ 980 1
= 981 258
imp 982 89
all 983
imp 984 89
+ 263 979
= 127 986
imp 987 89
all 988
imp 989 89
imp 990 89
imp 985 991
imp 992 89
imp 251 993
imp 978 994
all 995
all 996
s 620
* 998 5
s 999
= 722 1000
imp 1001 89
all 1002
imp 1003 89
* 1 1000
+ 1005 112
= 17 1006
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 1004 1011
imp 1012 89
imp 1013 89
imp 997 1014
imp 1015 89
imp 1016 89
imp 232 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
* 1 17
spec 1026 1029 968
= 169 576
imp 1031 89
all 1032
imp 1033 89
imp 1034 994
all 1035
all 1036
* 620 5
s 1038
= 722 1039
imp 1040 89
all 1041
imp 1042 89
* 1 1039
+ 1044 112
= 17 1045
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
imp 1043 1050
imp 1051 89
imp 1052 89
imp 1037 1053
imp 1054 89
imp 1055 89
imp 232 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
* 112 569
s 1065
+ 1066 1
= 1067 1000
imp 1068 89
all 1069
imp 1070 89
+ 1005 1065
= 17 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 1071 1077
imp 1078 89
imp 1079 89
imp 997 1080
imp 1081 89
imp 1082 89
imp 232 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1064 1091
* 5 780
s 1093
+ 1094 1
= 1095 258
imp 1096 89
all 1097
imp 1098 89
+ 263 1093
= 127 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1099 1105
imp 1106 89
imp 251 1107
imp 740 1108
all 1109
all 1110
imp 1111 834
imp 1112 89
imp 1113 89
imp 232 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 850 1108
all 1123
all 1124
* 112 576
s 1126
+ 1127 1
= 1128 859
imp 1129 89
all 1130
imp 1131 89
+ 864 1126
= 17 1133
imp 1134 89
all 1135
imp 1136 89
imp 1137 89
imp 1132 1138
imp 1139 89
imp 1140 89
imp 1125 1141
imp 1142 89
imp 1143 89
imp 232 1144
imp 1145 89
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
all 1150
imp 1151 89
imp 1122 1152
all 1153
spec 887 17 968
spec 1154 5 1155
spec 1092 1 1156
mp 845 1157 968
mp 884 1030 1158
intro 1159
mp 1028 968 1160
intro 1161
gen 1162
mp 890 968 1163
intro 1164
dne 1165
intro 1166
gen 1167
mp 920 973 1168
gen 1169
intro 1170
* 127 569
s 1172
+ 1173 1
= 1174 1000
imp 1175 89
all 1176
imp 1177 89
+ 1005 1172
= 17 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 89
imp 1178 1184
imp 1185 89
imp 1186 89
imp 997 1187
imp 1188 89
imp 1189 89
imp 232 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
s 747
= 169 1199
imp 1200 89
all 1201
imp 1202 89
imp 1203 1108
all 1204
all 1205
* 252 576
s 1207
+ 1208 1
s 846
* 1210 5
s 1211
= 1209 1212
imp 1213 89
all 1214
imp 1215 89
* 1 1212
+ 1217 1207
= 17 1218
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
imp 1216 1223
imp 1224 89
imp 1225 89
imp 1206 1226
imp 1227 89
imp 1228 89
imp 232 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
= 7 438
imp 1238 89
all 1239
imp 1240 89
* 1 438
+ 1242 5
= 569 1243
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
imp 1241 1248
imp 1249 89
imp 1250 251
imp 1203 1251
all 1252
all 1253
imp 1254 89
imp 1225 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
all 1261
s 974
* 1263 5
s 1264
= 722 1265
imp 1266 89
all 1267
imp 1268 89
* 1 1265
+ 1270 112
= 17 1271
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
imp 1269 1276
imp 1277 89
s 780
= 169 1279
imp 1280 89
all 1281
imp 1282 89
imp 585 251
imp 1283 1284
all 1285
all 1286
imp 1287 89
imp 1278 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
* 17 127
= 780 749
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
imp 746 1302
imp 1303 89
imp 1304 251
imp 740 1305
all 1306
all 1307
imp 1308 89
imp 736 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
all 1317
all 1318
spec 772 5 968
spec 1319 1 1320
spec 770 356 1321
spec 1296 1297 1322
v n10
* 5 1324
s 1325
+ 1326 1
= 1327 258
imp 1328 89
all 1329
imp 1330 89
+ 263 1325
= 127 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
imp 1331 1337
imp 1338 89
imp 251 1339
imp 1283 1340
all 1341
all 1342
* 569 747
s 1344
+ 1345 1
= 1346 1265
imp 1347 89
all 1348
imp 1349 89
+ 1270 1344
= 17 1351
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
imp 1350 1356
imp 1357 89
imp 1358 89
imp 1343 1359
imp 1360 89
imp 1361 89
imp 232 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
s 1324
= 169 1371
imp 1372 89
all 1373
imp 1374 89
v n11
* 5 1376
s 1377
+ 1378 1
= 1379 258
imp 1380 89
all 1381
imp 1382 89
+ 263 1377
= 127 1384
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
imp 1383 1389
imp 1390 89
imp 251 1391
imp 1375 1392
all 1393
all 1394
* 576 780
s 1396
+ 1397 1
s 1199
* 1399 5
s 1400
= 1398 1401
imp 1402 89
all 1403
imp 1404 89
* 1 1401
+ 1406 1396
= 17 1407
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
imp 1405 1412
imp 1413 89
imp 1414 89
imp 1395 1415
imp 1416 89
imp 1417 89
imp 232 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
= 112 225
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
imp 223 1431
imp 1432 89
= 252 244
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
imp 242 1438
imp 1439 89
= 252 1332
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
imp 1331 1445
imp 1446 89
imp 1440 1447
imp 1283 1448
all 1449
all 1450
= 112 1351
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
imp 1350 1456
imp 1457 89
imp 1458 89
imp 1451 1459
imp 1460 89
imp 1461 89
imp 1433 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
spec 1424 5 968
spec 1465 1 968
* 51 112
s 1470
= 217 1471
imp 1472 89
all 1473
imp 1474 89
* 1 1471
+ 1476 51
= 127 1477
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
imp 1475 1482
imp 1483 89
= 289 846
imp 1485 89
all 1486
imp 1487 89
= 289 974
imp 1489 89
all 1490
imp 1491 89
* 51 127
s 1493
= 7 1494
imp 1495 89
all 1496
imp 1497 89
* 1 1494
+ 1499 5
= 252 1500
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
imp 1498 1505
imp 1506 89
* 51 17
s 1508
= 7 1509
imp 1510 89
all 1511
imp 1512 89
* 1 1509
+ 1514 5
= 112 1515
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
imp 1513 1520
imp 1521 89
imp 1507 1522
imp 1492 1523
spec 1253 0 968
spec 1524 51 1525
spec 293 252 968
mp 1488 1526 1527
mp 1484 1528 968
mp 232 968 1529
= 5 576
imp 1531 89
= 169 747
imp 1533 89
all 1534
imp 1535 89
* 256 252
s 1537
= 1095 1538
imp 1539 89
all 1540
imp 1541 89
* 1 1538
+ 1543 1093
= 569 1544
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1542 1549
imp 1550 89
+ 256 1
= 1552 1199
imp 1553 89
all 1554
imp 1555 89
s 356
+ 1557 1
= 1558 1279
imp 1559 89
all 1560
imp 1561 89
* 1557 569
s 1563
= 7 1564
imp 1565 89
all 1566
imp 1567 89
* 1 1564
+ 1569 5
= 576 1570
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
imp 1568 1575
imp 1576 89
* 1557 127
s 1578
= 7 1579
imp 1580 89
all 1581
imp 1582 89
* 1 1579
+ 1584 5
= 252 1585
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
imp 1583 1590
imp 1591 89
imp 1577 1592
imp 1562 1593
* 1 747
imp 756 1250
imp 1375 1596
all 1597
spec 1598 6 968
spec 1594 1595 1599
= 722 5
imp 1601 89
all 1602
imp 1603 89
= 1558 6
imp 1605 89
all 1606
imp 1607 89
imp 1604 1608
spec 175 6 968
spec 1609 576 1610
mp 1536 1611 968
mp 1556 1600 1612
= 722 780
imp 1614 89
all 1615
imp 1616 89
* 356 569
s 1618
= 7 1619
imp 1620 89
all 1621
imp 1622 89
* 1 1619
+ 1624 5
= 576 1625
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
imp 1623 1630
imp 1631 89
= 1327 1564
imp 1633 89
all 1634
imp 1635 89
+ 1569 1325
= 576 1637
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
imp 1636 1642
imp 1643 89
imp 1632 1644
imp 1617 1645
= 169 1324
imp 1647 89
all 1648
imp 1649 89
* 256 576
s 1651
= 1379 1652
imp 1653 89
all 1654
imp 1655 89
* 1 1652
+ 1657 1377
= 747 1658
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
imp 1656 1663
imp 1664 89
imp 756 1665
imp 1650 1666
all 1667
spec 1668 5 968
spec 1646 1 1669
mp 1536 1670 968
all 1598
s 1376
= 169 1673
imp 1674 89
all 1675
imp 1676 89
imp 1677 790
all 1678
all 1679
= 722 1279
imp 1681 89
all 1682
imp 1683 89
imp 681 1632
imp 1684 1685
imp 1680 1686
v n12
s 1688
= 169 1689
imp 1690 89
all 1691
imp 1692 89
* 168 780
s 1694
= 7 1695
imp 1696 89
all 1697
imp 1698 89
* 1 1695
+ 1700 5
= 1324 1701
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
imp 1699 1706
imp 1707 89
imp 1708 756
imp 1693 1709
all 1710
all 1711
imp 1250 756
imp 1375 1713
imp 1712 1714
all 1715
* 168 1324
s 1717
= 7 1718
imp 1719 89
all 1720
imp 1721 89
* 1 1718
+ 1723 5
= 1376 1724
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
imp 1722 1729
imp 1730 89
imp 1731 789
imp 568 1732
all 1733
all 1734
imp 585 789
imp 797 1736
imp 1735 1737
all 1738
all 1739
* 168 1376
s 1741
= 7 1742
imp 1743 89
all 1744
imp 1745 89
* 1 1742
+ 1747 5
= 1688 1748
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 1746 1753
imp 1754 89
= 1324 578
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
imp 575 1760
imp 1761 89
imp 1755 1762
imp 568 1763
all 1764
all 1765
= 747 700
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
imp 698 1771
imp 1772 89
imp 1773 1708
imp 797 1774
imp 1766 1775
all 1776
all 1777
all 1778
* 168 1688
s 1780
= 7 1781
imp 1782 89
all 1783
imp 1784 89
v n13
* 1 1781
+ 1787 5
= 1786 1788
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
imp 1785 1793
imp 1794 89
imp 1795 585
imp 568 1796
all 1797
all 1798
imp 804 1731
imp 797 1800
imp 1799 1801
all 1802
all 1803
all 1804
all 1805
v n14
= 1807 782
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 779 1812
imp 1813 89
imp 1814 585
imp 568 1815
all 1816
all 1817
= 1688 578
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
imp 575 1823
imp 1824 89
imp 804 1825
imp 797 1826
imp 1818 1827
all 1828
all 1829
all 1830
all 1831
all 1832
spec 813 252 968
spec 1833 127 1834
spec 1806 112 1835
spec 1779 17 1836
spec 1740 974 1837
spec 1716 5 1838
spec 1687 1 1839
mp 1672 1840 968
mp 1203 1841 968
mp 251 1842 968
mp 1250 1671 1843
mp 1551 1613 1844
intro 1845
= 25 747
imp 1847 89
all 1848
imp 1849 89
= 17 1
imp 1851 89
imp 1852 1604
imp 121 1853
spec 210 5 968
spec 1854 576 1855
= 722 6
imp 1857 89
all 1858
imp 1859 89
imp 1860 121
spec 325 5 968
spec 1861 576 1862
mp 1203 1863 968
mp 1850 1856 1864
mp 1532 1865 968
mp 1536 1846 1866
mp 1107 968 1867
intro 1868
* 17 1324
s 1870
+ 1871 1
s 6
* 1873 127
s 1874
= 1872 1875
imp 1876 89
all 1877
imp 1878 89
* 1 1875
+ 1880 1870
= 252 1881
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
imp 1879 1886
imp 1887 89
= 1 17
refl 5
law 1890
subst 1889 5 576 968 1891
s 1279
* 1893 127
s 1894
= 1327 1895
imp 1896 89
all 1897
imp 1898 89
* 1 1895
+ 1900 1325
= 252 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
imp 1899 1906
imp 1907 89
* 1199 112
s 1909
= 7 1910
imp 1911 89
all 1912
imp 1913 89
* 1 1910
+ 1915 5
= 127 1916
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
imp 1914 1921
imp 1922 89
+ 974 1
= 1924 1910
imp 1925 89
all 1926
imp 1927 89
+ 1915 576
= 127 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1928 1934
imp 1935 89
+ 1199 1
* 1279 127
s 1938
= 1937 1939
imp 1940 89
all 1941
imp 1942 89
* 1 1939
+ 1944 747
= 252 1945
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
imp 1943 1950
imp 1951 89
= 7 1939
imp 1953 89
all 1954
imp 1955 89
+ 1944 5
= 252 1957
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
imp 1956 1962
imp 1963 89
= 576 1
imp 1964 1965
imp 1952 1966
* 1371 252
s 1968
= 169 1969
imp 1970 89
all 1971
imp 1972 89
* 1 1969
+ 1974 17
= 569 1975
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
imp 1973 1980
imp 1981 89
= 7 1969
imp 1983 89
all 1984
imp 1985 89
+ 1974 5
= 569 1987
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
imp 1986 1992
imp 1993 89
imp 1994 104
imp 1982 1995
all 1996
= 169 1619
imp 1998 89
all 1999
imp 2000 89
+ 1624 17
= 576 2002
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
imp 2001 2007
imp 2008 89
imp 1632 104
imp 2009 2010
all 2011
all 2012
= 747 519
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
imp 517 2018
imp 2019 89
= 747 674
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
imp 673 2025
imp 2026 89
imp 2027 104
imp 2020 2028
all 2029
all 2030
all 2031
spec 687 112 968
spec 2032 17 2033
spec 2013 576 2034
spec 1997 569 2035
spec 1967 1 2036
* 1199 252
s 2038
= 1924 2039
imp 2040 89
all 2041
imp 2042 89
* 1 2039
+ 2044 576
= 569 2045
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
imp 2043 2050
imp 2051 89
= 1937 1199
imp 2053 89
all 2054
imp 2055 89
+ 1279 1
= 2057 1279
imp 2058 89
all 2059
imp 2060 89
* 1279 569
s 2062
= 7 2063
imp 2064 89
all 2065
imp 2066 89
* 1 2063
+ 2068 5
= 576 2069
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
imp 2067 2074
imp 2075 89
imp 2076 1964
imp 2061 2077
spec 1598 576 968
spec 2078 569 2079
spec 92 974 968
mp 2056 2080 2081
mp 2052 2082 968
mp 1936 2037 2083
= 169 482
imp 2085 89
all 2086
imp 2087 89
* 1 482
+ 2089 17
= 252 2090
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
imp 2088 2095
imp 2096 89
subst 2097 5 576 968 968
mp 1923 2084 2098
subst 1908 569 1 2099 968
subst 1888 576 5 1892 2100
mp 1107 968 2101
intro 2102
mp 1532 1869 2103
intro 2104
dne 2105
intro 2106
intro 2107
gen 2108
gen 2109
mp 1206 968 2110
mp 1225 2111 968
intro 2112
mp 1228 1530 2113
intro 2114
mp 1231 1469 2115
intro 2116
mp 1467 1468 2117
intro 2118
intro 2119
mp 1254 968 968
intro 2121
intro 2122
mp 1256 968 2123
intro 2124
dne 2125
mp 1254 2120 2126
intro 2127
mp 1225 968 968
intro 2129
intro 2130
mp 1256 968 2131
intro 2132
dne 2133
mp 1225 2128 2134
intro 2135
mp 1257 2136 968
mp 1426 968 2137
intro 2138
gen 2139
mp 1259 968 2140
intro 2141
dne 2142
mp 1370 968 2143
intro 2144
gen 2145
mp 1262 1323 2146
intro 2147
dne 2148
intro 2149
mp 736 968 968
intro 2151
intro 2152
mp 835 968 2153
intro 2154
dne 2155
mp 736 2150 2156
intro 2157
mp 833 968 968
intro 2159
intro 2160
mp 835 968 2161
intro 2162
dne 2163
mp 833 2158 2164
intro 2165
mp 836 968 968
intro 2167
intro 2168
mp 838 968 2169
intro 2170
dne 2171
mp 836 2166 2172
intro 2173
mp 232 968 968
intro 2175
intro 2176
mp 838 968 2177
intro 2178
dne 2179
mp 232 2174 2180
intro 2181
mp 839 2182 968
mp 1237 968 2183
intro 2184
gen 2185
mp 841 968 2186
intro 2187
dne 2188
mp 1198 968 2189
intro 2190
gen 2191
mp 844 968 2192
intro 2193
dne 2194
intro 2195
gen 2196
gen 2197
gen 2198
mp 888 1171 2199
intro 2200
* 356 576
s 2202
= 7 2203
imp 2204 89
all 2205
imp 2206 89
* 1 2203
+ 2208 5
= 747 2209
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 2207 2214
imp 2215 89
imp 2216 89
all 2217
imp 789 89
all 2219
imp 2220 89
= 1324 244
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
imp 242 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
all 2231
spec 393 569 968
spec 2232 252 2233
spec 2221 5 2234
= 169 2203
imp 2236 89
all 2237
imp 2238 89
+ 2208 17
= 747 2240
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
imp 2239 2245
imp 2246 89
* 618 747
s 2248
= 7 2249
imp 2250 89
all 2251
imp 2252 89
* 1 2249
+ 2254 5
= 780 2255
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
imp 2253 2260
imp 2261 89
= 169 441
imp 2263 89
all 2264
imp 2265 89
* 1 441
+ 2267 17
= 569 2268
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
imp 2266 2273
imp 2274 89
= 7 441
imp 2276 89
all 2277
imp 2278 89
+ 2267 5
= 569 2280
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
imp 2279 2285
imp 2286 89
* 618 569
s 2288
= 169 2289
imp 2290 89
all 2291
imp 2292 89
* 1 2289
+ 2294 17
= 576 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2293 2300
imp 2301 89
= 7 2289
imp 2303 89
all 2304
imp 2305 89
+ 2294 5
= 576 2307
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
imp 2306 2312
imp 2313 89
imp 2314 104
imp 2302 2315
* 620 576
s 2317
= 169 2318
imp 2319 89
all 2320
imp 2321 89
* 1 2318
+ 2323 17
= 747 2324
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
imp 2322 2329
imp 2330 89
= 7 2318
imp 2332 89
all 2333
imp 2334 89
+ 2323 5
= 747 2336
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
imp 2335 2341
imp 2342 89
imp 2343 104
imp 2331 2344
all 2345
* 356 747
s 2347
= 169 2348
imp 2349 89
all 2350
imp 2351 89
* 1 2348
+ 2353 17
= 780 2354
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
imp 2352 2359
imp 2360 89
= 7 2348
imp 2362 89
all 2363
imp 2364 89
+ 2353 5
= 780 2366
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
imp 2365 2371
imp 2372 89
imp 2373 104
imp 2361 2374
all 2375
all 2376
= 1324 519
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
imp 517 2382
imp 2383 89
= 1324 674
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
imp 673 2389
imp 2390 89
imp 2391 104
imp 2384 2392
all 2393
all 2394
all 2395
spec 687 252 968
spec 2396 127 2397
spec 2377 17 2398
spec 2346 1 2399
spec 2316 5 2400
= 722 127
imp 2402 89
all 2403
imp 2404 89
= 619 252
imp 2406 89
all 2407
imp 2408 89
imp 2262 2314
imp 2409 2410
imp 740 1709
all 2412
spec 2413 17 968
spec 2411 1 2414
mp 2405 2415 968
mp 2216 2416 968
mp 2287 2401 2417
mp 2275 2418 968
subst 2262 1 5 2419 968
mp 2247 968 2420
intro 2421
gen 2422
mp 2218 2235 2423
intro 2424
dne 2425
intro 2426
intro 2427
intro 2428
gen 2429
gen 2430
gen 2431
gen 2432
gen 2433
gen 2434
gen 2435
mp 814 2201 2436
intro 2437
imp 421 341
imp 302 2439
all 2440
+ 252 17
+ 2442 1
= 2443 5
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
imp 2441 2448
imp 2449 89
imp 2450 89
imp 302 2451
imp 2452 89
imp 2453 89
all 2454
+ 569 112
+ 2456 1
= 2457 5
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
imp 344 2462
imp 2463 89
imp 2464 89
imp 302 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
spec 354 113 968
spec 2470 5 2471
= 619 1039
imp 2473 89
all 2474
imp 2475 89
+ 1044 127
= 17 2477
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
imp 2476 2482
imp 2483 89
imp 789 251
imp 1034 2485
all 2486
all 2487
imp 2488 89
imp 2484 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 756 707
imp 740 2498
all 2499
all 2500
imp 2501 89
all 2502
+ 252 1
= 2504 5
imp 2505 89
all 2506
imp 2507 89
= 8 252
imp 2509 89
all 2510
imp 2511 89
imp 2512 341
imp 302 2513
all 2514
+ 569 1
= 2516 5
imp 2517 89
all 2518
imp 2519 89
imp 789 707
imp 1034 2521
all 2522
all 2523
imp 2524 89
all 2525
imp 2526 89
imp 2520 2527
imp 2515 2528
imp 302 2529
+ 576 1
= 2531 5
imp 2532 89
all 2533
imp 2534 89
imp 1708 707
imp 568 2536
all 2537
all 2538
imp 2539 89
all 2540
imp 2541 89
imp 2535 2542
imp 344 2543
imp 302 2544
all 2545
+ 747 1
= 2547 5
imp 2548 89
all 2549
imp 2550 89
= 1376 578
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 575 2556
imp 2557 89
imp 2558 707
imp 568 2559
all 2560
all 2561
imp 2562 89
all 2563
imp 2564 89
imp 2551 2565
imp 344 2566
imp 302 2567
all 2568
all 2569
spec 720 127 968
spec 2570 112 2571
spec 2546 17 2572
spec 2530 1 2573
mp 302 2574 968
mp 2441 2575 968
= 2504 2442
imp 2577 89
all 2578
imp 2579 89
= 2516 2456
imp 2581 89
all 2582
imp 2583 89
imp 2461 2520
imp 2584 2585
= 2531 17
imp 2587 89
all 2588
imp 2589 89
imp 108 2535
imp 2590 2591
all 2592
+ 127 5
spec 125 127 968
spec 2593 2594 2595
spec 2586 1 2596
= 2594 2594
spec 2578 5 968
refl 2594
law 2600
mp 2598 2599 2601
intro 2602
mp 2580 2597 2603
mp 2447 2604 968
mp 2508 2576 2605
+ 620 1
* 846 5
s 2608
= 2607 2609
imp 2610 89
all 2611
imp 2612 89
* 1 2609
+ 2614 252
= 17 2615
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
imp 2613 2620
imp 2621 89
imp 1708 251
imp 1536 2623
all 2624
all 2625
imp 2626 89
imp 2622 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
* 620 112
s 2636
= 619 2637
imp 2638 89
all 2639
imp 2640 89
* 1 2637
+ 2642 127
= 5 2643
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
imp 2641 2648
imp 2649 89
= 127 1243
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
imp 1241 2655
imp 2656 89
= 112 1243
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
imp 1241 2662
imp 2663 89
imp 2657 2664
imp 1034 2665
all 2666
all 2667
imp 2668 89
imp 2650 2669
imp 2670 89
imp 2671 89
all 2672
imp 2512 473
imp 302 2674
all 2675
= 8 569
imp 2677 89
all 2678
imp 2679 89
imp 2680 554
imp 302 2681
all 2682
* 846 127
s 2684
= 169 2685
imp 2686 89
all 2687
imp 2688 89
* 1 2685
+ 2690 17
= 5 2691
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
imp 2689 2696
imp 2697 89
= 252 578
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 575 2703
imp 2704 89
imp 2705 592
imp 1536 2706
all 2707
all 2708
imp 2709 89
imp 2698 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 337 2715
imp 2683 2716
imp 550 2717
imp 337 425
imp 302 2719
all 2720
= 5 2268
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
imp 2266 2726
imp 2727 89
= 569 749
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
imp 746 2733
imp 2734 89
= 112 749
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 746 2740
imp 2741 89
imp 2735 2742
imp 568 2743
all 2744
all 2745
imp 2746 89
imp 2728 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 421 2752
imp 2721 2753
imp 417 2754
all 2755
spec 608 1 968
spec 607 5 2757
spec 2756 112 2758
spec 2718 17 2759
mp 298 2760 968
mp 2676 2761 968
= 2457 17
imp 2763 89
all 2764
imp 2765 89
= 113 2456
imp 2767 89
all 2768
imp 2769 89
+ 576 127
= 128 2771
imp 2772 89
all 2773
imp 2774 89
+ 2771 1
= 2776 5
imp 2777 89
all 2778
imp 2779 89
imp 2780 692
imp 2775 2781
= 2504 17
imp 2783 89
all 2784
imp 2785 89
imp 108 2508
imp 2786 2787
all 2788
spec 125 17 968
spec 2789 2442 2790
spec 2782 5 2791
+ 17 252
= 2793 2442
spec 2768 252 968
+ 1 112
= 113 2796
spec 15 17 968
spec 2797 252 2798
mp 2794 2795 2799
intro 2800
mp 2770 2792 2801
mp 2766 2802 968
mp 117 2762 2803
+ 846 1
* 974 5
s 2806
= 2805 2807
imp 2808 89
all 2809
imp 2810 89
* 1 2807
+ 2812 569
= 17 2813
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
imp 2811 2818
imp 2819 89
= 169 780
imp 2821 89
all 2822
imp 2823 89
imp 1731 251
imp 2824 2825
all 2826
all 2827
imp 2828 89
imp 2820 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
spec 2835 1 968
imp 789 2664
imp 1034 2839
all 2840
all 2841
imp 2842 89
imp 2650 2843
imp 2844 89
spec 2630 17 968
mp 2650 968 968
= 722 747
imp 2848 89
all 2849
imp 2850 89
= 252 1625
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 1623 2856
imp 2857 89
= 127 1625
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
imp 1623 2863
imp 2864 89
imp 2858 2865
imp 2851 2866
= 252 749
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
imp 746 2872
imp 2873 89
imp 2735 2874
imp 2824 2875
all 2876
spec 2877 5 968
spec 2867 1 2878
mp 1034 2879 968
* 356 780
s 2881
= 7 2882
imp 2883 89
all 2884
imp 2885 89
* 1 2882
+ 2887 5
= 1324 2888
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
imp 2886 2893
imp 2894 89
imp 2895 2858
imp 2851 2896
imp 1731 2735
imp 2824 2898
all 2899
spec 2900 5 968
spec 2897 1 2901
mp 1034 2902 968
mp 789 2903 968
mp 2657 2880 2904
intro 2905
intro 2906
gen 2907
gen 2908
mp 2842 2847 2909
intro 2910
mp 2845 2846 2911
intro 2912
mp 2632 2838 2913
intro 2914
intro 2915
mp 2668 968 968
intro 2917
intro 2918
mp 2670 968 2919
intro 2920
dne 2921
mp 2668 2916 2922
intro 2923
intro 2847
intro 2925
mp 2670 968 2926
intro 2927
dne 2928
mp 2650 2924 2929
intro 2930
mp 2671 2931 968
mp 2837 968 2932
intro 2933
gen 2934
mp 2673 2804 2935
intro 2936
dne 2937
mp 2635 968 2938
intro 2939
gen 2940
mp 2503 2606 2941
intro 2942
dne 2943
intro 2944
mp 2447 968 968
intro 2946
intro 2947
mp 2449 968 2948
intro 2949
dne 2950
mp 2447 2945 2951
intro 2952
mp 2441 968 968
intro 2954
intro 2955
mp 2449 968 2956
intro 2957
dne 2958
mp 2441 2953 2959
intro 2960
mp 2450 968 968
intro 2962
intro 2963
mp 2452 968 2964
intro 2965
dne 2966
mp 2450 2961 2967
intro 2968
mp 302 968 968
intro 2970
intro 2971
mp 2452 968 2972
intro 2973
dne 2974
mp 302 2969 2975
intro 2976
mp 2453 2977 968
mp 2497 968 2978
intro 2979
gen 2980
mp 2455 2472 2981
intro 2982
dne 2983
gen 2984
gen 2985
gen 2986
gen 2987
mp 773 2438 2988
intro 2989
= 169 127
imp 2991 89
all 2992
imp 2993 89
imp 756 2664
imp 2994 2995
all 2996
all 2997
imp 2998 89
all 2999
imp 3000 89
imp 337 3001
all 3002
= 25 17
imp 3004 89
all 3005
imp 3006 89
spec 3002 5 968
spec 92 5 968
mp 3007 3008 3009
intro 3010
= 169 618
imp 3012 89
all 3013
imp 3014 89
imp 3015 2995
all 3016
all 3017
imp 3018 89
all 3019
imp 3020 89
imp 480 3021
imp 3002 3022
all 3023
= 2 17
imp 3025 89
all 3026
imp 3027 89
imp 236 708
all 3029
all 3030
imp 3031 89
all 3032
imp 3033 89
imp 3028 3034
ind 3002
= 0 244
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
imp 242 3041
imp 3042 89
imp 1250 3043
imp 236 3044
all 3045
all 3046
spec 3032 0 968
= 169 17
imp 3049 89
all 3050
imp 3051 89
spec 181 5 968
= 722 0
imp 3054 89
all 3055
imp 3056 89
imp 97 1604
imp 3057 3058
= 619 17
imp 3060 89
all 3061
imp 3062 89
= 619 5
imp 3064 89
all 3065
imp 3066 89
imp 108 3067
imp 3063 3068
all 3069
spec 125 6 968
spec 3070 0 3071
spec 3059 5 3072
mp 236 3073 968
spec 97 5 968
mp 3028 3074 3075
mp 3052 3053 3076
intro 3077
dne 3078
intro 3079
intro 3080
gen 3081
gen 3082
mp 3047 3048 3083
intro 3084
intro 3085
mp 3035 3036 3086
mp 337 968 968
= 169 620
imp 3089 89
all 3090
imp 3091 89
imp 789 592
imp 3092 3093
all 3094
all 3095
imp 3096 89
all 3097
imp 3098 89
imp 1632 89
all 3100
imp 756 89
all 3102
imp 3103 89
= 780 244
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
imp 242 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
all 3114
spec 393 252 968
spec 3115 127 3116
spec 3104 5 3117
imp 1708 2742
imp 850 3119
all 3120
all 3121
imp 3122 89
all 3123
imp 3124 89
* 618 252
s 3126
= 169 3127
imp 3128 89
all 3129
imp 3130 89
* 1 3127
+ 3132 17
= 5 3133
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
imp 3131 3138
imp 3139 89
imp 2874 2742
imp 740 3141
all 3142
all 3143
imp 3144 89
imp 3140 3145
imp 3146 89
imp 3147 89
all 3148
= 289 252
imp 3150 89
all 3151
imp 3152 89
= 59 569
imp 3154 89
all 3155
imp 3156 89
imp 2512 3157
imp 302 3158
all 3159
* 620 569
s 3161
= 169 3162
imp 3163 89
all 3164
imp 3165 89
* 1 3162
+ 3167 17
= 5 3168
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
imp 3166 3173
imp 3174 89
= 569 782
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
imp 779 3180
imp 3181 89
= 112 782
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 779 3187
imp 3188 89
imp 3182 3189
imp 1034 3190
all 3191
all 3192
imp 3193 89
imp 3175 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 2512 3199
imp 3160 3200
imp 3153 3201
= 289 569
imp 3203 89
all 3204
imp 3205 89
= 59 576
imp 3207 89
all 3208
imp 3209 89
imp 337 3210
imp 302 3211
all 3212
= 5 2240
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 2239 3218
imp 3219 89
= 576 1701
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
imp 1699 3225
imp 3226 89
= 112 1701
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
imp 1699 3232
imp 3233 89
imp 3227 3234
imp 568 3235
all 3236
all 3237
imp 3238 89
imp 3220 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 2680 3244
imp 3213 3245
imp 3206 3246
all 3247
= 747 578
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
imp 575 3253
imp 3254 89
imp 3255 592
imp 568 3256
all 3257
all 3258
imp 3259 89
imp 564 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 337 3265
imp 557 3266
imp 550 3267
all 3268
all 3269
spec 608 5 968
spec 3270 112 3271
spec 3248 17 3272
spec 3202 1 3273
mp 417 3274 968
= 8 576
imp 3276 89
all 3277
imp 3278 89
imp 3279 3157
imp 302 3280
spec 3281 1 968
mp 302 3282 968
= 128 569
imp 3284 89
all 3285
imp 3286 89
= 25 252
imp 3288 89
all 3289
imp 3290 89
imp 2508 108
imp 3291 3292
spec 125 1 968
spec 124 112 3294
spec 3293 252 3295
mp 421 3296 968
mp 3287 3297 968
mp 2680 3283 3298
intro 3299
intro 3300
gen 3301
mp 428 3275 3302
= 2531 127
imp 3304 89
all 3305
imp 3306 89
imp 2551 108
imp 1850 3308
spec 124 569 3294
spec 3309 112 3310
* 618 576
s 3312
= 7 3313
imp 3314 89
all 3315
imp 3316 89
* 1 3313
+ 3318 5
= 747 3319
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
imp 3317 3324
imp 3325 89
= 8 747
imp 3327 89
all 3328
imp 3329 89
imp 3326 3330
= 8 780
imp 3332 89
all 3333
imp 3334 89
imp 789 3335
all 3336
= 8 1324
imp 3338 89
all 3339
imp 3340 89
imp 2228 3341
all 3342
all 3343
spec 613 569 968
spec 3344 252 3345
spec 3337 17 3346
spec 3331 1 3347
mp 1632 3348 968
mp 3279 3311 3349
mp 3307 3350 968
mp 421 3303 3351
imp 1731 3189
imp 978 3353
all 3354
all 3355
imp 3356 89
all 3357
imp 3358 89
spec 3357 1 968
= 5 252
imp 3361 89
= 722 576
imp 3363 89
all 3364
imp 3365 89
= 569 2366
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
imp 2365 3371
imp 3372 89
= 127 2366
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
imp 2365 3378
imp 3379 89
imp 3373 3380
imp 3366 3381
= 252 1701
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
imp 1699 3387
imp 3388 89
imp 3227 3389
imp 1536 3390
all 3391
spec 3392 5 968
spec 3382 1 3393
mp 740 3394 968
* 356 1324
s 3396
= 7 3397
imp 3398 89
all 3399
imp 3400 89
* 1 3397
+ 3402 5
= 1376 3403
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
imp 3401 3408
imp 3409 89
imp 3410 3373
imp 3366 3411
imp 1755 3227
imp 1536 3413
all 3414
spec 3415 5 968
spec 3412 1 3416
mp 740 3417 968
mp 1708 3418 968
mp 2874 3395 3419
intro 3420
= 25 569
imp 3422 89
all 3423
imp 3424 89
spec 1854 252 1855
spec 1861 252 1862
mp 850 3427 968
mp 3425 3426 3428
mp 3362 3429 968
mp 740 3421 3430
mp 2742 968 3431
intro 3432
* 6 747
s 3434
= 169 3435
imp 3436 89
all 3437
imp 3438 89
* 1 3435
+ 3440 17
= 127 3441
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
imp 3439 3446
imp 3447 89
subst 1889 5 252 968 1891
* 846 780
s 3450
= 7 3451
imp 3452 89
all 3453
imp 3454 89
* 1 3451
+ 3456 5
= 1324 3457
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
imp 3455 3462
imp 3463 89
* 974 747
s 3465
= 7 3466
imp 3467 89
all 3468
imp 3469 89
* 1 3466
+ 3471 5
= 127 3472
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
imp 3470 3477
imp 3478 89
= 619 3451
imp 3480 89
all 3481
imp 3482 89
+ 3456 127
= 1324 3484
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
imp 3483 3489
imp 3490 89
* 974 1324
s 3492
= 2607 3493
imp 3494 89
all 3495
imp 3496 89
* 1 3493
+ 3498 252
= 1376 3499
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
imp 3497 3504
imp 3505 89
= 7 3493
imp 3507 89
all 3508
imp 3509 89
+ 3498 5
= 1376 3511
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
imp 3510 3516
imp 3517 89
= 127 1
imp 3518 3519
imp 3506 3520
* 1199 1376
s 3522
= 169 3523
imp 3524 89
all 3525
imp 3526 89
* 1 3523
+ 3528 17
= 1688 3529
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
imp 3527 3534
imp 3535 89
= 7 3523
imp 3537 89
all 3538
imp 3539 89
+ 3528 5
= 1688 3541
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
imp 3540 3546
imp 3547 89
imp 3548 104
imp 3536 3549
all 3550
* 356 1688
s 3552
= 169 3553
imp 3554 89
all 3555
imp 3556 89
* 1 3553
+ 3558 17
= 1786 3559
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
imp 3557 3564
imp 3565 89
= 7 3553
imp 3567 89
all 3568
imp 3569 89
+ 3558 5
= 1786 3571
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
imp 3570 3576
imp 3577 89
imp 3578 104
imp 3566 3579
all 3580
all 3581
= 1807 519
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
imp 517 3587
imp 3588 89
= 1807 674
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
imp 673 3594
imp 3595 89
imp 3596 104
imp 3589 3597
all 3598
all 3599
all 3600
spec 687 780 968
spec 3601 747 3602
spec 3582 252 3603
spec 3551 112 3604
spec 3521 1 3605
mp 3491 3606 968
mp 3464 3607 968
subst 3479 112 1 3608 968
intro 3609
* 6 1324
s 3611
= 169 3612
imp 3613 89
all 3614
imp 3615 89
* 1 3612
+ 3617 17
= 1376 3618
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
imp 3616 3623
imp 3624 89
= 1 569
refl 252
law 3627
subst 3626 252 5 3449 3628
subst 3625 5 252 3629 968
mp 3464 3610 3630
subst 3448 252 5 3449 3631
mp 2742 968 3632
intro 3633
mp 3362 3433 3634
intro 3635
dne 3636
intro 3637
intro 3638
gen 3639
gen 3640
mp 3122 3360 3641
intro 3642
intro 3643
mp 3144 968 968
intro 3645
intro 3646
mp 3146 968 3647
intro 3648
dne 3649
mp 3144 3644 3650
intro 3651
mp 3140 968 968
intro 3653
intro 3654
mp 3146 968 3655
intro 3656
dne 3657
mp 3140 3652 3658
intro 3659
mp 3147 3660 968
mp 3359 968 3661
intro 3662
gen 3663
mp 3149 3352 3664
intro 3665
dne 3666
mp 3125 968 3667
intro 3668
gen 3669
mp 3101 3118 3670
intro 3671
dne 3672
mp 3099 968 3673
intro 3674
gen 3675
mp 3000 3088 3676
intro 3677
dne 3678
intro 3679
= 25 168
imp 3681 89
all 3682
imp 3683 89
imp 186 108
imp 3684 3685
spec 124 193 3294
spec 3686 17 3687
spec 102 1 968
mp 102 3688 3689
mp 480 3690 968
mp 337 3680 3691
intro 3692
intro 3693
gen 3694
mp 3024 3087 3695
mp 3003 3011 3696
intro 3697
intro 3698
intro 3699
gen 3700
gen 3701
gen 3702
gen 3703
mp 721 2990 3704
intro 3705
+ 527 5
= 3707 252
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
imp 673 3712
imp 3713 89
+ 527 17
= 3715 252
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
imp 517 3720
imp 3721 89
= 722 3127
imp 3723 89
all 3724
imp 3725 89
* 3127 1
+ 3727 112
= 3728 569
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
imp 3726 3733
imp 3734 89
= 7 3127
imp 3736 89
all 3737
imp 3738 89
+ 3727 5
= 3740 569
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
imp 3739 3745
imp 3746 89
imp 3747 1851
imp 3735 3748
* 3162 1
+ 3750 17
= 3751 576
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
imp 3166 3756
imp 3757 89
= 7 3162
imp 3759 89
all 3760
imp 3761 89
+ 3750 5
= 3763 576
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
imp 3762 3768
imp 3769 89
imp 3770 104
imp 3758 3771
all 3772
= 644 747
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
imp 643 3778
imp 3779 89
= 362 747
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
imp 360 3785
imp 3786 89
imp 3787 104
imp 3780 3788
all 3789
all 3790
spec 663 127 968
spec 3791 237 3792
spec 3773 5 3793
spec 3749 1 3794
+ 3132 5
= 569 3796
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
imp 3739 3801
imp 3802 89
imp 3803 3747
* 571 1
+ 3805 5
= 3806 576
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
imp 575 3811
imp 3812 89
imp 585 3813
all 3814
= 747 244
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 242 3820
imp 3821 89
= 376 747
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
imp 242 3827
imp 3828 89
imp 3822 3829
all 3830
all 3831
spec 668 127 968
spec 3832 112 3833
spec 3815 17 3834
spec 3804 5 3835
mp 526 3836 968
mp 3722 3795 3837
spec 3804 1 3835
mp 681 3839 968
mp 3714 3838 3840
intro 3841
intro 3842
gen 3843
gen 3844
gen 3845
gen 3846
gen 3847
mp 688 3706 3848
intro 3849
mp 242 968 968
intro 3851
intro 3852
mp 250 968 3853
intro 3854
dne 3855
mp 242 968 3856
mp 248 968 968
intro 3858
intro 3859
mp 250 968 3860
intro 3861
dne 3862
spec 3717 1 968
* 485 5
+ 3865 17
= 3866 1
= 1 252
refl 127
law 3869
subst 3868 127 244 968 3870
= 3866 42
= 527 518
spec 66 238 968
spec 3873 1 3874
refl 376
law 3876
subst 3872 375 243 3875 3877
subst 3867 244 127 3871 3878
mp 377 3864 3879
intro 3880
mp 3719 968 3881
intro 3882
gen 3883
mp 247 3863 3884
intro 3885
dne 3886
mp 380 3857 3887
intro 3888
intro 3889
gen 3890
gen 3891
gen 3892
gen 3893
mp 669 3850 3894
intro 3895
imp 630 89
all 3897
= 112 17
+ 625 17
= 626 3900
+ 1 127
= 3902 2796
= 127 112
imp 3903 3904
+ 1 252
= 3906 13
= 252 5
imp 3907 3908
all 3909
spec 46 112 968
spec 3910 17 3911
spec 3905 625 3912
* 620 17
+ 3914 127
= 3915 1
= 569 1
* 620 1
+ 3918 112
+ 3914 112
= 3919 3920
= 1 5
imp 337 1851
imp 121 3923
spec 214 5 968
spec 3924 1 3925
= 722 620
imp 3927 89
all 3928
imp 3929 89
= 619 846
imp 3931 89
all 3932
imp 3933 89
+ 1038 112
= 3935 569
+ 3918 127
= 3937 569
imp 3938 204
imp 3936 3939
imp 3934 3940
= 2607 974
imp 3942 89
all 3943
imp 3944 89
+ 2608 127
= 3946 576
* 846 1
+ 3948 252
= 3949 576
imp 3950 204
imp 3947 3951
imp 3945 3952
all 3953
= 2805 1199
imp 3955 89
all 3956
imp 3957 89
+ 2806 252
= 3959 747
* 974 1
+ 3961 17
= 3962 747
imp 3963 204
imp 3960 3964
imp 3958 3965
all 3966
all 3967
= 619 1279
imp 3969 89
all 3970
imp 3971 89
* 1199 5
+ 3973 112
= 3974 780
* 1199 1
+ 3976 17
= 3977 780
imp 3978 204
imp 3975 3979
imp 3972 3980
all 3981
all 3982
all 3983
= 626 1324
= 629 1324
imp 3986 204
imp 3985 3987
imp 624 3988
all 3989
all 3990
all 3991
all 3992
spec 638 252 968
spec 3993 127 3994
spec 3984 17 3995
spec 3968 112 3996
spec 3954 1 3997
spec 3941 5 3998
mp 3930 3999 968
mp 630 4000 968
mp 627 4001 968
mp 108 3926 4002
= 2607 846
imp 4004 89
all 4005
imp 4006 89
= 3915 569
= 3919 569
imp 4009 337
imp 4008 4010
imp 4007 4011
= 2805 974
imp 4013 89
all 4014
imp 4015 89
+ 2608 252
= 4017 576
+ 3948 127
= 4019 576
imp 4020 204
imp 4018 4021
imp 4016 4022
all 4023
= 1924 1199
imp 4025 89
all 4026
imp 4027 89
+ 2806 569
= 4029 747
imp 4030 3964
imp 4028 4031
all 4032
all 4033
spec 3984 112 3995
spec 4034 17 4035
spec 4024 5 4036
spec 4012 1 4037
mp 624 4038 968
mp 627 4039 968
mp 630 4040 968
mp 204 4003 4041
subst 1889 5 1 4042 1891
refl 1
law 4044
subst 3922 1 5 4043 4045
refl 3900
law 4047
subst 3921 5 1 4046 4048
= 1 3935
refl 629
law 4051
subst 4050 629 252 968 4052
subst 3917 629 3900 4049 4053
subst 3916 252 3900 4054 968
mp 3901 3913 4055
mp 3899 968 4056
intro 4057
gen 4058
mp 3898 968 4059
intro 4060
dne 4061
mp 37 968 4062
intro 4063
gen 4064
mp 647 968 4065
intro 4066
dne 4067
intro 4068
mp 655 968 968
intro 4070
intro 4071
mp 657 968 4072
intro 4073
dne 4074
mp 655 4069 4075
intro 4076
mp 360 968 968
intro 4078
intro 4079
mp 657 968 4080
intro 4081
dne 4082
mp 360 4077 4083
intro 4084
mp 658 4085 968
intro 4086
mp 648 968 968
intro 4088
intro 4089
mp 650 968 4090
intro 4091
dne 4092
mp 648 4087 4093
intro 4094
mp 643 968 968
intro 4096
intro 4097
mp 650 968 4098
intro 4099
dne 4100
mp 643 4095 4101
intro 4102
mp 651 4103 968
intro 4104
intro 4105
gen 4106
gen 4107
gen 4108
gen 4109
mp 664 3896 4110
intro 4111
s 3915
+ 4113 1
= 4114 3915
imp 4115 89
all 4116
imp 4117 89
spec 181 626 968
+ 3935 1
= 4120 3915
imp 4121 89
all 4122
imp 4123 89
= 4114 3935
imp 4125 89
all 4126
imp 4127 89
* 846 112
+ 4129 252
s 4130
+ 4131 1
* 846 17
+ 4133 127
= 4132 4134
imp 4135 89
all 4136
imp 4137 89
+ 4134 1
= 4139 5
imp 4140 89
all 4141
imp 4142 89
= 4132 5
imp 4144 89
all 4145
imp 4146 89
imp 4143 4147
imp 4138 4148
* 974 127
+ 4150 569
s 4151
+ 4152 1
= 4153 17
imp 4154 89
all 4155
imp 4156 89
= 4153 5
imp 4158 89
all 4159
imp 4160 89
imp 108 4161
imp 4157 4162
all 4163
s 626
spec 125 4165 968
spec 4164 629 4166
spec 4149 626 4167
+ 3914 620
+ 4169 1
= 4170 3935
imp 4171 89
all 4172
imp 4173 89
= 4114 4169
imp 4175 89
all 4176
imp 4177 89
+ 4129 846
= 4132 4179
imp 4180 89
all 4181
imp 4182 89
+ 4179 1
= 4184 5
imp 4185 89
all 4186
imp 4187 89
imp 4188 4147
imp 4183 4189
+ 625 618
spec 4164 4191 4166
spec 4190 629 4192
+ 3914 618
+ 4194 1
= 4195 4169
imp 4196 89
all 4197
imp 4198 89
= 4114 4194
imp 4200 89
all 4201
imp 4202 89
+ 4129 620
= 4132 4204
imp 4205 89
all 4206
imp 4207 89
+ 4204 1
= 4209 5
imp 4210 89
all 4211
imp 4212 89
imp 4213 4147
imp 4208 4214
+ 625 356
spec 4164 4216 4166
spec 4215 4191 4217
= 4165 4216
= 4113 1
imp 4220 4147
spec 110 4165 968
spec 4221 4216 4222
= 1 4194
addS 625 112
law 4225
refl 4216
law 4227
subst 4224 4216 4165 4226 4228
mp 4219 4223 4229
mp 4203 4218 4230
+ 3914 1
= 4232 3914
imp 4233 89
all 4234
imp 4235 89
+ 4129 1
= 4237 4129
imp 4238 89
all 4239
imp 4240 89
= 2607 5
imp 4242 89
all 4243
imp 4244 89
+ 4129 5
= 4209 4246
imp 4247 89
all 4248
imp 4249 89
imp 4245 4250
imp 4241 4251
+ 4150 1
= 4253 4150
imp 4254 89
all 4255
imp 4256 89
+ 4150 17
+ 4258 1
+ 4150 5
= 4259 4260
imp 4261 89
all 4262
imp 4263 89
imp 108 4264
imp 4257 4265
all 4266
+ 2038 1
= 4268 112
imp 4269 89
all 4270
imp 4271 89
+ 2038 17
+ 4273 1
= 4274 135
imp 4275 89
all 4276
imp 4277 89
imp 108 4278
imp 4272 4279
all 4280
all 4281
spec 144 625 968
spec 4282 625 4283
spec 4267 356 4284
spec 4252 618 4285
spec 92 625 968
mp 4236 4286 4287
mp 624 4288 968
mp 4199 4231 4289
mp 4178 4193 4290
+ 1038 1
= 4292 3935
imp 4293 89
all 4294
imp 4295 89
= 4170 1038
imp 4297 89
all 4298
imp 4299 89
= 4184 4133
imp 4301 89
all 4302
imp 4303 89
+ 4133 1
= 4305 5
imp 4306 89
all 4307
imp 4308 89
imp 4309 4188
imp 4304 4310
+ 4150 974
+ 4312 1
= 4313 17
imp 4314 89
all 4315
imp 4316 89
= 4313 5
imp 4318 89
all 4319
imp 4320 89
imp 108 4321
imp 4317 4322
all 4323
spec 125 4191 968
spec 4324 628 4325
spec 4311 629 4326
* 620 168
+ 4328 1
= 4329 1038
imp 4330 89
all 4331
imp 4332 89
= 4170 4328
imp 4334 89
all 4335
imp 4336 89
* 846 356
= 4184 4338
imp 4339 89
all 4340
imp 4341 89
+ 4338 1
= 4343 5
imp 4344 89
all 4345
imp 4346 89
imp 4347 4188
imp 4342 4348
* 618 6
spec 4324 4350 4325
spec 4349 628 4351
= 4191 4350
= 4169 1
imp 4354 4188
spec 110 4191 968
spec 4355 4350 4356
= 1 4328
mulS 618 5
law 4359
refl 4350
law 4361
subst 4358 4350 4191 4360 4362
mp 4353 4357 4363
mp 4337 4352 4364
= 2607 620
imp 4366 89
all 4367
imp 4368 89
= 2805 846
imp 4370 89
all 4371
imp 4372 89
= 4343 2608
imp 4374 89
all 4375
imp 4376 89
imp 1604 4377
imp 4373 4378
= 1924 974
imp 4380 89
all 4381
imp 4382 89
* 974 17
+ 4384 1
= 4385 2806
imp 4386 89
all 4387
imp 4388 89
imp 108 4389
imp 4383 4390
all 4391
= 1937 112
imp 4393 89
all 4394
imp 4395 89
* 1199 17
+ 4397 1
= 4398 148
imp 4399 89
all 4400
imp 4401 89
imp 108 4402
imp 4396 4403
all 4404
all 4405
spec 157 618 968
spec 4406 618 4407
spec 4392 6 4408
spec 4379 1 4409
spec 92 618 968
mp 4369 4410 4411
mp 186 4412 968
mp 4333 4365 4413
mp 4300 4327 4414
= 629 629
spec 4294 17 968
mp 4416 4417 4052
intro 4418
mp 4296 4415 4419
mp 4174 4291 4420
mp 4128 4168 4421
= 629 626
= 3935 1
imp 4424 4143
spec 110 629 968
spec 4425 626 4426
= 1 3915
refl 626
law 4429
subst 4428 626 252 968 4430
subst 4424 252 626 4431 968
mp 4423 4427 4432
mp 4124 4422 4433
mp 4118 4119 4434
intro 4435
imp 204 89
spec 616 1 968
spec 615 5 4438
mp 4437 4439 968
mp 186 4436 4440
intro 4441
dne 4442
intro 4443
intro 4444
intro 4445
gen 4446
gen 4447
gen 4448
gen 4449
gen 4450
gen 4451
mp 639 4112 4452
intro 4453
imp 3922 89
spec 210 1 968
spec 209 5 4456
imp 345 337
spec 206 5 968
spec 4458 1 4459
mp 200 4460 968
mp 204 4457 4461
imp 1851 121
spec 110 5 968
spec 4463 1 4464
subst 3922 1 5 968 4045
mp 104 4465 4466
mp 108 968 4467
intro 4468
mp 4455 4462 4469
intro 4470
gen 4471
gen 4472
mp 617 4454 4473
intro 4474
+ 5 243
= 4476 127
spec 3289 243 968
* 5 485
+ 17 4479
= 4480 1
= 25 42
spec 15 5 968
spec 4482 243 4483
subst 4481 244 127 3871 4484
mp 4477 4478 4485
intro 4486
mp 3291 968 4487
intro 4488
gen 4489
mp 247 3863 4490
intro 4491
dne 4492
intro 4493
gen 4494
gen 4495
gen 4496
gen 4497
mp 614 4475 4498
intro 4499
= 7 127
imp 4501 89
all 4502
imp 4503 89
* 6 252
s 4505
* 4506 1
* 3127 17
s 4508
= 4507 4509
imp 4510 89
all 4511
imp 4512 89
imp 4504 4513
all 4514
imp 4515 89
all 4516
imp 204 425
imp 302 4518
all 4519
* 6 569
s 4521
* 4522 1
* 1619 17
s 4524
= 4523 4525
imp 4526 89
all 4527
imp 4528 89
imp 480 4529
all 4530
imp 4531 89
all 4532
imp 4533 89
imp 4520 4534
imp 417 4535
spec 499 17 968
spec 4536 5 4537
mp 550 4538 968
mp 557 4539 968
+ 3132 112
= 5 4541
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
imp 3726 4546
imp 4547 89
imp 756 2742
imp 740 4549
all 4550
all 4551
imp 4552 89
imp 4548 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
s 3865
* 484 252
+ 4560 17
* 4559 4561
+ 252 4562
= 4563 519
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
imp 517 4568
imp 4569 89
* 3162 112
s 4571
* 3161 576
+ 4573 127
* 4572 4574
+ 576 4575
= 4576 578
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
imp 575 4581
imp 4582 89
imp 585 4583
imp 568 4584
all 4585
all 4586
imp 4587 89
imp 4570 4588
imp 4589 89
s 375
* 237 127
+ 4592 5
* 4591 4593
+ 127 4594
spec 4556 4595 968
= 25 484
imp 4597 89
all 4598
imp 4599 89
imp 121 1860
spec 175 5 968
spec 4601 237 4602
= 128 484
imp 4604 89
all 4605
imp 4606 89
= 25 127
imp 4608 89
all 4609
imp 4610 89
= 113 252
imp 4612 89
all 4613
imp 4614 89
imp 2508 121
imp 4615 4616
= 128 17
imp 4618 89
all 4619
imp 4620 89
imp 108 692
imp 4621 4622
all 4623
spec 125 5 968
spec 4624 112 4625
spec 4617 237 4626
mp 4611 4627 968
+ 1493 1
= 4629 484
imp 4630 89
all 4631
imp 4632 89
= 128 1493
imp 4634 89
all 4635
imp 4636 89
* 51 252
= 2504 4638
imp 4639 89
all 4640
imp 4641 89
+ 4638 1
= 4643 5
imp 4644 89
all 4645
imp 4646 89
imp 4647 2508
imp 4642 4648
= 2516 17
imp 4650 89
all 4651
imp 4652 89
imp 108 2520
imp 4653 4654
all 4655
spec 125 112 968
spec 4656 1470 4657
spec 4649 237 4658
= 112 1470
imp 3519 2508
spec 110 112 968
spec 4661 1470 4662
= 1 1493
spec 56 112 968
refl 1470
law 4666
subst 4664 1470 112 4665 4667
mp 4660 4663 4668
mp 4637 4659 4669
= 128 127
imp 4671 89
all 4672
imp 4673 89
= 289 356
imp 4675 89
all 4676
imp 4677 89
= 289 618
imp 4679 89
all 4680
imp 4681 89
= 4643 625
imp 4683 89
all 4684
imp 4685 89
imp 2508 4686
imp 4682 4687
= 289 620
imp 4689 89
all 4690
imp 4691 89
+ 1508 1
= 4693 1038
imp 4694 89
all 4695
imp 4696 89
imp 108 4697
imp 4692 4698
all 4699
= 4693 148
imp 4701 89
all 4702
imp 4703 89
imp 108 4704
imp 550 4705
all 4706
all 4707
spec 157 51 968
spec 4708 168 4709
spec 4700 112 4710
spec 4688 112 4711
spec 293 17 968
mp 4678 4712 4713
spec 92 112 968
mp 4674 4714 4715
mp 4633 4670 4716
mp 4607 4628 4717
mp 4600 4603 4718
mp 517 968 4719
* 1 4593
+ 4721 127
* 4722 238
+ 4723 5
= 4595 4724
spec 4565 4722 968
s 527
* 4727 4561
+ 252 4728
* 1 4561
+ 4730 252
* 4731 485
+ 4732 17
= 4729 4733
s 3727
* 3126 569
+ 4736 5
* 4735 4737
+ 569 4738
* 1 4737
+ 4740 569
* 4741 3127
+ 4742 5
= 4739 4743
all 4744
s 3750
* 3161 17
+ 4747 5
* 4746 4748
+ 17 4749
* 1 4748
+ 4751 17
* 4752 3162
+ 4753 5
= 4750 4754
all 4755
all 4756
spec 512 237 968
spec 4757 127 4758
spec 4745 5 4759
spec 4734 1 4760
mp 4725 4726 4761
intro 4762
mp 4567 4720 4763
intro 4764
mp 4570 968 4765
= 3805 4575
imp 4767 89
all 4768
imp 4769 89
* 2203 1
= 4771 5
imp 4772 89
all 4773
imp 4774 89
+ 747 5
= 4776 2240
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
imp 2239 4781
imp 4782 89
imp 4775 4783
imp 2247 4784
+ 4736 112
* 4509 4786
= 169 2249
imp 4788 89
all 4789
imp 4790 89
+ 2254 17
= 780 4792
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
imp 4791 4797
imp 4798 89
* 2249 1
= 4800 5
imp 4801 89
all 4802
imp 4803 89
+ 780 5
= 4805 4792
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
imp 4791 4810
imp 4811 89
imp 4804 4812
imp 4799 4813
all 4814
= 169 2882
imp 4816 89
all 4817
imp 4818 89
+ 2887 17
= 1324 4820
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
imp 4819 4825
imp 4826 89
* 2882 1
= 4828 5
imp 4829 89
all 4830
imp 4831 89
+ 1324 5
= 4833 4820
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
imp 4819 4838
imp 4839 89
imp 4832 4840
imp 4827 4841
all 4842
all 4843
= 1376 519
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
imp 517 4849
imp 4850 89
+ 1376 5
= 4852 519
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
imp 517 4857
imp 4858 89
imp 531 4859
imp 4851 4860
all 4861
all 4862
all 4863
spec 545 569 968
spec 4864 252 4865
spec 4844 5 4866
spec 4815 1 4867
spec 4785 4787 4868
mp 585 4869 968
= 3805 4572
imp 4871 89
all 4872
imp 4873 89
* 846 576
s 4875
* 4876 127
s 4877
= 4771 4878
imp 4879 89
all 4880
imp 4881 89
* 4878 5
= 4771 4883
imp 4884 89
all 4885
imp 4886 89
imp 4882 4887
= 4800 17
imp 4889 89
all 4890
imp 4891 89
= 4800 69
imp 4893 89
all 4894
imp 4895 89
imp 4892 4896
all 4897
spec 322 4506 968
spec 4898 4509 4899
spec 4888 4786 4900
= 7 569
imp 4902 89
all 4903
imp 4904 89
* 6 576
s 4906
* 4907 1
= 4908 4878
imp 4909 89
all 4910
imp 4911 89
imp 4905 4912
spec 4913 5 968
mp 568 4914 968
mp 4874 4901 4915
mp 4770 4870 4916
intro 4917
intro 4918
gen 4919
gen 4920
mp 4587 4766 4921
intro 4922
mp 4590 4596 4923
intro 4924
mp 4558 968 4925
intro 4926
gen 4927
mp 4517 4540 4928
intro 4929
dne 4930
intro 4931
intro 4932
intro 4933
gen 4934
gen 4935
gen 4936
gen 4937
mp 609 4500 4938
intro 4939
mp 517 968 968
intro 4941
intro 4942
mp 525 968 4943
intro 4944
dne 4945
mp 517 968 4946
mp 523 968 968
intro 4948
intro 4949
mp 525 968 4950
intro 4951
dne 4952
+ 569 17
= 4954 4541
imp 4955 89
all 4956
imp 4957 89
= 3727 17
imp 4959 89
all 4960
+ 576 112
+ 3167 127
= 4962 4963
imp 4964 89
all 4965
imp 4966 89
* 8 3127
+ 4968 112
= 4954 4969
spec 4965 8 968
* 18 3162
+ 4972 127
= 2796 4973
* 5 3127
+ 4975 112
= 1 576
refl 569
law 4978
subst 4977 569 4976 968 4979
* 17 3162
+ 4981 127
+ 4982 1
= 4983 4973
= 1 112
* 3162 5
= 1 4986
refl 3727
law 4988
subst 4987 3727 17 968 4989
refl 17
law 4991
subst 4985 17 3727 4990 4992
+ 4982 4986
= 4994 1
* 127 252
* 1 4996
* 1 252
* 5 4996
+ 253 112
+ 4999 5000
+ 5 5001
+ 4998 5002
+ 4997 5003
+ 1 5004
= 1 4973
= 4973 1
+ 4999 253
+ 5 5008
+ 4998 5009
+ 4997 5010
+ 1 5011
+ 5012 112
* 252 569
* 5 5014
* 17 5014
* 17 569
+ 5016 5017
+ 17 5018
+ 921 5019
+ 5015 5020
+ 5 5021
+ 5022 127
= 5023 1
+ 5011 112
+ 1 5025
+ 5021 127
+ 5 5027
= 5028 8
= 5027 1
+ 5010 112
+ 4997 5031
+ 5020 127
+ 5015 5033
+ 5015 1
= 5034 5035
= 5033 1
+ 5009 112
+ 4998 5038
+ 5019 127
+ 921 5040
+ 921 1
= 5041 5042
= 5040 1
+ 5008 112
+ 5 5045
+ 5018 127
+ 17 5047
= 5048 25
+ 5018 1
+ 5017 1
+ 5016 5051
= 5050 5052
* 569 576
* 112 5054
+ 5055 5
+ 5056 1
+ 5055 8
= 5057 5058
all 5059
spec 23 4999 968
spec 5060 253 5061
spec 5053 112 5062
refl 5046
law 5064
subst 5049 5045 5001 5063 5065
+ 5019 1
+ 17 5050
= 5067 5068
+ 112 8
= 159 5070
all 5071
spec 23 5 968
spec 5072 5008 5073
spec 5069 112 5074
subst 5044 5046 5002 5066 5075
refl 5039
law 5077
subst 5043 5038 5002 5076 5078
+ 5020 1
+ 921 5067
= 5080 5081
* 17 576
+ 5083 5
+ 5084 1
+ 5083 8
= 5085 5086
all 5087
spec 23 4998 968
spec 5088 5009 5089
spec 5082 112 5090
subst 5037 5039 5003 5079 5091
refl 5032
law 5093
subst 5036 5031 5003 5092 5094
+ 5021 1
+ 5015 5080
= 5096 5097
* 17 5054
+ 5099 5
+ 5100 1
+ 5099 8
= 5101 5102
all 5103
spec 23 4997 968
spec 5104 5010 5105
spec 5098 112 5106
subst 5030 5032 5004 5095 5107
refl 5026
law 5109
subst 5029 5025 5004 5108 5110
+ 5022 1
+ 5 5096
= 5112 5113
spec 23 1 968
spec 22 5011 5115
spec 5114 112 5116
subst 5024 5026 5005 5111 5117
= 4973 3902
= 4972 1
+ 4996 252
+ 51 5121
* 13 5122
+ 5 17
+ 5014 569
+ 51 5125
* 5124 5126
= 5127 1
+ 4997 4998
+ 1 5129
+ 5130 5009
+ 5015 921
+ 5 5132
+ 5133 5019
= 5134 1
+ 5129 5009
+ 1 5136
+ 5132 5019
+ 5 5138
= 5139 8
+ 5132 1
+ 5015 5042
= 5141 5142
spec 5104 4998 5105
spec 5143 5009 5144
refl 5137
law 5146
subst 5140 5136 5011 5145 5147
+ 5133 1
+ 5 5141
= 5149 5150
spec 22 5129 5115
spec 5151 5009 5152
subst 5135 5137 5012 5148 5153
* 1 5122
* 5 5122
+ 5155 5156
* 5 5126
* 17 5126
+ 5158 5159
= 5160 1
+ 5130 5156
+ 5133 5159
= 5163 5149
= 5159 1
* 5 51
* 5 5121
+ 5166 5167
* 17 51
* 17 5125
+ 5169 5170
= 5171 1
+ 5 5167
+ 17 5170
= 5174 25
+ 5014 1
* 17 5176
+ 5016 70
= 5177 5178
* 112 8
+ 148 311
= 5180 5181
all 5182
spec 74 5 968
spec 5183 4996 5184
spec 5179 252 5185
refl 5173
law 5187
subst 5175 5167 5008 5186 5188
+ 1 5170
= 5171 5190
spec 53 5 968
refl 5168
law 5193
subst 5191 5166 5 5192 5194
subst 5172 5173 5009 5189 5195
* 17 289
+ 5169 70
= 5197 5198
spec 5183 51 5184
spec 5199 5121 5200
subst 5165 5168 5009 5196 5201
refl 5162
law 5203
subst 5164 5156 5009 5202 5204
+ 1 5159
= 5160 5206
= 5158 1
* 1 5121
+ 52 5209
* 5 5125
+ 5166 5211
= 5212 1
+ 1 5209
+ 5 5211
= 5215 8
* 5 5176
+ 5015 59
= 5217 5218
spec 74 1 968
spec 73 4996 5220
spec 5219 252 5221
refl 5214
law 5223
subst 5216 5209 5129 5222 5224
+ 1 5211
= 5212 5226
spec 53 1 968
refl 5210
law 5229
subst 5227 52 1 5228 5230
subst 5213 5214 5130 5225 5231
* 5 289
+ 5166 59
= 5233 5234
spec 73 51 5220
spec 5235 5121 5236
subst 5208 5210 5130 5232 5237
refl 5157
law 5239
subst 5207 5155 5130 5238 5240
subst 5161 5162 5131 5205 5241
* 5124 1
+ 59 70
= 5243 5244
spec 80 1 968
spec 79 5 5246
spec 5245 5122 5247
subst 5128 5157 5131 5242 5248
subst 5128 5131 5012 5154 5249
* 13 3127
* 5124 3162
= 5252 5243
= 3162 1
+ 5121 51
+ 5125 51
= 5256 1
+ 51 252
+ 4996 5258
+ 5014 289
+ 51 5176
= 5260 5261
+ 5054 8
+ 5054 1
+ 5 5264
= 5263 5265
all 5266
spec 34 4996 968
spec 5267 51 5268
spec 5262 252 5269
+ 252 51
+ 4996 5271
+ 569 51
+ 5014 5273
= 5274 5176
+ 1 569
= 2516 5276
spec 15 252 968
spec 5277 51 5278
refl 5272
law 5280
subst 5275 5271 5258 5279 5281
+ 5125 1
+ 5014 2516
= 5283 5284
+ 5054 5
+ 5286 1
= 5287 5263
all 5288
spec 23 4996 968
spec 5289 252 5290
spec 5285 51 5291
subst 5257 5272 5259 5282 5292
subst 5257 5259 5122 5270 5293
s 5121
= 1 5256
+ 5121 0
s 5297
+ 5125 0
s 5299
= 5300 193
add0 5121
law 5302
refl 5298
law 5304
subst 5301 5297 5121 5303 5305
addS 5121 0
law 5307
subst 5257 5298 5295 5306 5308
refl 5255
law 5310
subst 5296 5255 5295 5309 5311
= 3162 193
= 3161 1
+ 51 127
* 5315 252
* 5258 569
= 5317 1
+ 252 4996
spec 5277 4996 5278
+ 4638 4996
* 51 569
+ 5322 5014
+ 1 5014
= 5323 5324
spec 56 252 968
refl 5321
law 5327
subst 5325 4638 252 5326 5328
* 5258 1
* 252 1
+ 55 5331
= 5330 5332
+ 51 5
* 5334 1
+ 55 59
= 5335 5336
all 5337
spec 80 51 968
spec 5338 127 5339
spec 5333 252 5340
subst 5318 5321 5319 5329 5341
subst 5318 5319 5121 5320 5342
* 1 569
= 3161 5344
= 620 1
+ 127 51
= 2504 3906
spec 15 127 968
spec 5348 51 5349
= 1 5271
= 5271 1
+ 127 0
s 5353
+ 252 0
s 5355
= 5356 193
add0 127
law 5358
refl 5354
law 5360
subst 5357 5353 127 5359 5361
addS 127 0
law 5363
subst 5352 5354 618 5362 5364
refl 5347
law 5366
subst 5351 5347 618 5365 5367
subst 5346 5347 5315 5350 5368
refl 3126
law 5370
subst 5345 618 5315 5369 5371
subst 5314 5316 5121 5343 5372
refl 3127
law 5374
subst 5313 3126 5121 5373 5375
subst 5254 5295 5255 5312 5376
subst 5254 5255 5122 5294 5377
refl 5251
law 5379
subst 5253 3127 5122 5378 5380
= 4972 3167
spec 4482 1 4483
refl 4968
law 5384
subst 5382 8 13 5383 5385
subst 5120 5251 5123 5381 5386
subst 5120 5123 5012 5250 5387
refl 4969
law 5389
subst 5119 4968 5012 5388 5390
subst 5007 5013 5005 5118 5391
subst 5006 4969 5005 5392 5390
+ 5002 5130
+ 5017 127
+ 5016 5395
+ 17 5396
+ 5397 5133
= 5398 1
+ 4998 5001
+ 4997 5400
+ 1 5401
+ 5 5402
+ 921 5396
+ 5015 5404
+ 5 5405
+ 17 5406
= 5407 1
+ 5 5401
+ 1 5409
+ 17 5405
+ 5 5411
= 5412 8
= 5411 1
+ 5 5400
+ 4997 5415
+ 17 5404
+ 5015 5417
= 5418 5035
+ 17 5042
+ 921 25
= 5420 5421
+ 5 113
= 5070 5423
all 5424
spec 34 5 968
spec 5425 4998 5426
spec 5422 5001 5427
refl 5416
law 5429
subst 5419 5415 5003 5428 5430
+ 17 5035
+ 5015 25
= 5432 5433
spec 5425 4997 5426
spec 5434 5400 5435
subst 5414 5416 5004 5431 5436
refl 5410
law 5438
subst 5413 5409 5004 5437 5439
spec 5425 1 5426
spec 32 5401 5441
subst 5408 5410 5005 5440 5442
+ 5001 5130
+ 5 5444
+ 5396 5133
+ 17 5446
= 5447 25
= 5446 1
+ 4998 5000
+ 4997 5450
+ 1 5451
+ 4999 5452
+ 921 5395
+ 5015 5454
+ 5 5455
+ 5016 5456
= 5457 1
+ 4999 5451
+ 1 5459
+ 5016 5455
+ 5 5461
= 5462 8
= 5461 1
+ 4999 5450
+ 4997 5465
+ 5016 5454
+ 5015 5467
= 5468 5035
+ 5016 5042
+ 5016 1
+ 921 5471
= 5470 5472
+ 5055 1
+ 5 5474
= 5058 5475
all 5476
spec 34 4999 968
spec 5477 4998 5478
spec 5473 5000 5479
refl 5466
law 5481
subst 5469 5465 5400 5480 5482
+ 5016 5035
+ 5015 5471
= 5484 5485
spec 5477 4997 5478
spec 5486 5450 5487
subst 5464 5466 5401 5483 5488
refl 5460
law 5490
subst 5463 5459 5401 5489 5491
+ 5016 8
+ 5 5471
= 5493 5494
spec 5477 1 5478
spec 5495 5451 5496
subst 5458 5460 5402 5492 5497
+ 5000 5130
+ 4999 5499
+ 5395 5133
+ 5016 5501
= 5502 5471
= 5501 1
+ 4998 112
+ 4997 5505
+ 1 5506
+ 253 5507
+ 921 127
+ 5015 5509
+ 5 5510
+ 5017 5511
= 5512 1
+ 253 5506
+ 1 5514
+ 5017 5510
+ 5 5516
= 5517 8
= 5516 1
+ 253 5505
+ 4997 5520
+ 5017 5509
+ 5015 5522
= 5523 5035
+ 5017 5042
+ 921 5051
= 5525 5526
+ 1126 8
+ 1126 1
+ 5 5529
= 5528 5530
all 5531
spec 34 253 968
spec 5532 4998 5533
spec 5527 112 5534
refl 5521
law 5536
subst 5524 5520 5450 5535 5537
+ 5017 5035
+ 5015 5051
= 5539 5540
spec 5532 4997 5533
spec 5541 5505 5542
subst 5519 5521 5451 5538 5543
refl 5515
law 5545
subst 5518 5514 5451 5544 5546
+ 5017 8
+ 5 5051
= 5548 5549
spec 5532 1 5533
spec 5550 5506 5551
subst 5513 5515 5452 5547 5552
+ 112 5130
+ 253 5554
+ 127 5133
+ 5017 5556
= 5557 5051
= 5556 1
+ 112 5129
+ 1 5560
+ 127 5132
+ 5 5562
= 5563 8
= 5562 1
+ 112 4998
+ 4997 5566
+ 127 921
+ 5015 5568
= 5569 5035
= 128 3902
spec 15 112 968
spec 5571 4998 5572
refl 5567
law 5574
subst 5570 5566 5505 5573 5575
+ 127 5035
+ 5015 128
= 5577 5578
+ 252 8
+ 5 2504
= 5580 5581
all 5582
spec 34 112 968
spec 5583 4997 5584
spec 5579 4998 5585
subst 5565 5567 5506 5576 5586
refl 5561
law 5588
subst 5564 5560 5506 5587 5589
+ 127 8
+ 5 128
= 5591 5592
spec 5583 1 5584
spec 5593 5129 5594
subst 5559 5561 5507 5590 5595
refl 5555
law 5597
subst 5558 5554 5507 5596 5598
+ 5395 1
+ 5017 128
= 5600 5601
+ 1126 5
+ 5603 1
= 5604 5528
all 5605
spec 23 253 968
spec 5606 112 5607
spec 5602 5130 5608
subst 5504 5555 5508 5599 5609
subst 5504 5508 5452 5553 5610
refl 5500
law 5612
subst 5503 5499 5452 5611 5613
+ 5396 1
+ 5016 5600
= 5615 5616
spec 5060 5000 5061
spec 5617 5130 5618
subst 5449 5500 5453 5614 5619
subst 5449 5453 5402 5498 5620
refl 5445
law 5622
subst 5448 5444 5402 5621 5623
+ 5397 1
+ 17 5615
= 5625 5626
spec 5072 5001 5073
spec 5627 5130 5628
subst 5399 5445 5403 5624 5629
subst 5399 5403 5005 5443 5630
+ 5002 3727
+ 5397 4986
= 5633 5625
= 4986 1
* 5122 1
* 5126 5
= 5637 1
* 5121 1
+ 55 5639
* 5125 5
+ 218 5641
= 5642 1
+ 1 5639
+ 5 5641
= 5645 8
= 5641 1
* 4996 1
+ 5648 5331
* 5014 5
* 569 5
+ 5650 5651
= 5652 1
+ 4997 5331
+ 5015 5651
= 5655 5035
* 569 1
= 5657 5344
spec 66 252 968
spec 5658 1 5659
refl 5654
law 5661
subst 5656 5331 4998 5660 5662
+ 1 5651
= 5652 5664
= 5650 1
* 127 4998
* 252 921
= 5668 1
* 1 127
* 5670 252
* 253 1
* 5 5331
= 5672 5673
spec 86 1 968
spec 85 127 5675
spec 5674 252 5676
* 127 1
* 5678 252
* 252 5
* 5680 569
= 5681 5344
= 5331 4998
spec 66 127 968
spec 5683 1 5684
refl 5679
law 5686
subst 5682 5678 5670 5685 5687
= 1 5681
* 5680 1
* 252 59
= 5690 5691
* 5651 1
* 569 59
= 5693 5694
all 5695
spec 86 127 968
spec 5696 1 5697
spec 5692 252 5698
subst 5689 5679 5667 5699 5687
subst 5669 5679 5671 5688 5700
subst 5669 5671 4997 5677 5701
* 127 5331
* 252 5651
= 5704 5331
refl 5703
law 5706
subst 5705 5331 4998 5660 5707
* 5014 1
* 252 5657
= 5709 5710
spec 5696 252 5697
spec 5711 1 5712
subst 5666 5703 5667 5708 5713
subst 5666 5667 4997 5702 5714
refl 5649
law 5716
subst 5665 5648 4997 5715 5717
subst 5653 5654 5129 5663 5718
* 5125 1
+ 5709 5657
= 5720 5721
* 5286 1
* 5054 1
+ 5724 59
= 5723 5725
all 5726
spec 80 4996 968
spec 5727 252 5728
spec 5722 1 5729
subst 5647 5649 5129 5719 5730
refl 5644
law 5732
subst 5646 5639 5129 5731 5733
+ 1 5641
= 5642 5735
spec 56 1 968
refl 5640
law 5738
subst 5736 55 1 5737 5739
subst 5643 5644 5130 5734 5740
* 5126 1
+ 55 5720
= 5742 5743
spec 5338 5121 5339
spec 5744 1 5745
subst 5638 5640 5130 5741 5746
= 4986 64
subst 5748 3127 5122 5378 4989
subst 5635 5636 5130 5747 5749
refl 5632
law 5751
subst 5634 3727 5130 5750 5752
+ 1 4986
= 4994 5754
= 4982 1
= 4982 3902
= 4981 1
= 4981 70
refl 4975
law 5760
subst 5759 3127 5122 5378 5761
subst 5758 5156 5009 5202 5762
refl 4976
law 5764
subst 5757 4975 5009 5763 5765
subst 5756 5038 5002 5076 5766
+ 4976 3727
refl 5768
law 5769
subst 5755 4976 5002 5767 5770
subst 4995 5632 5394 5753 5771
subst 4995 5394 5005 5631 5772
subst 4995 5005 4969 5393 5773
subst 4984 3727 17 4993 5774
subst 4974 4976 569 4980 5775
mp 4970 4971 5776
intro 5777
mp 4967 968 5778
intro 5779
gen 5780
mp 4961 968 5781
intro 5782
dne 5783
mp 4958 968 5784
intro 5785
gen 5786
mp 522 4953 5787
intro 5788
dne 5789
mp 536 4947 5790
intro 5791
intro 5792
intro 5793
gen 5794
gen 5795
gen 5796
gen 5797
gen 5798
mp 546 4940 5799
intro 5800
* 127 112
+ 5802 17
* 723 5803
+ 112 5804
= 5805 1
* 5 112
* 1 5807
* 17 112
* 1 5809
* 112 112
* 17 5811
* 1 5812
+ 17 5809
+ 5 5814
+ 5813 5815
+ 5810 5816
+ 5808 5817
+ 64 5818
* 5 5803
+ 5820 112
* 5821 618
+ 5822 17
= 1 5823
= 5823 1
+ 5813 5814
+ 5810 5826
+ 5808 5827
+ 64 5828
+ 5829 5
* 5 17
* 5 1297
* 112 127
* 5 5833
* 127 127
* 112 5835
* 5 5836
+ 112 5833
+ 5837 5838
+ 5834 5839
+ 5832 5840
+ 5831 5841
+ 5842 17
= 5843 1
+ 5828 5
+ 64 5845
+ 5841 17
+ 5831 5847
+ 5831 1
= 5848 5849
= 5847 1
+ 5827 5
+ 5808 5852
+ 5840 17
+ 5832 5854
+ 5832 1
= 5855 5856
= 5854 1
+ 5826 5
+ 5810 5859
+ 5839 17
+ 5834 5861
+ 5834 1
= 5862 5863
= 5861 1
+ 5814 5
+ 5813 5866
+ 5838 17
+ 5837 5868
+ 5837 1
= 5869 5870
= 5868 1
+ 5 5809
+ 17 5873
+ 112 25
+ 17 113
= 5875 5876
all 5593
spec 34 17 968
spec 5878 5 5879
spec 5877 5809 5880
+ 5809 5
+ 17 5882
+ 5833 17
+ 112 5884
= 5885 113
+ 5833 1
+ 1 5833
= 5887 5888
spec 15 5809 968
spec 5889 5 5890
refl 5883
law 5892
subst 5886 5882 5873 5891 5893
+ 5838 1
+ 112 5887
= 5895 5896
+ 2594 1
= 5898 5591
all 5899
spec 23 17 968
spec 5900 5809 5901
spec 5897 5 5902
subst 5872 5883 5874 5894 5903
subst 5872 5874 5815 5881 5904
refl 5867
law 5906
subst 5871 5866 5815 5905 5907
+ 5839 1
+ 5837 5895
= 5909 5910
* 252 252
* 127 5912
* 17 5913
+ 5914 5
+ 5915 1
+ 5914 8
= 5916 5917
all 5918
spec 23 5813 968
spec 5919 5814 5920
spec 5911 5 5921
subst 5865 5867 5816 5908 5922
refl 5860
law 5924
subst 5864 5859 5816 5923 5925
+ 5840 1
+ 5834 5909
= 5927 5928
* 17 4996
+ 5930 5
+ 5931 1
+ 5930 8
= 5932 5933
all 5934
spec 23 5810 968
spec 5935 5826 5936
spec 5929 5 5937
subst 5858 5860 5817 5926 5938
refl 5853
law 5940
subst 5857 5852 5817 5939 5941
+ 5841 1
+ 5832 5927
= 5943 5944
* 17 854
+ 5946 5
+ 5947 1
+ 5946 8
= 5948 5949
all 5950
spec 23 5808 968
spec 5951 5827 5952
spec 5945 5 5953
subst 5851 5853 5818 5942 5954
refl 5846
law 5956
subst 5850 5845 5818 5955 5957
+ 5842 1
+ 5831 5943
= 5959 5960
+ 5882 1
+ 5809 8
= 5962 5963
all 5964
spec 23 64 968
spec 5965 5828 5966
spec 5961 5 5967
subst 5844 5846 5819 5958 5968
= 5823 42
= 5822 1
+ 5810 17
+ 64 5972
+ 51 112
* 5973 5974
+ 5834 112
+ 5831 5976
* 5977 5315
= 5978 1
+ 64 5808
+ 5980 5827
+ 5831 5832
+ 5982 1
+ 5831 5856
= 5983 5984
spec 5965 5808 5966
spec 5985 5827 5986
* 64 5974
* 5972 5974
+ 5988 5989
* 5831 5315
* 5976 5315
+ 5991 5992
= 5993 1
+ 5980 5989
+ 5982 5992
= 5996 5983
= 5992 1
+ 5810 5813
+ 5999 5814
+ 5834 5837
+ 6001 1
+ 5834 5870
= 6002 6003
spec 5935 5813 5936
spec 6004 5814 6005
* 5810 5974
* 17 5974
+ 6007 6008
* 5834 5315
* 112 5315
+ 6010 6011
= 6012 1
+ 5999 6008
+ 6001 6011
= 6015 6002
= 6011 1
+ 5169 5809
* 112 51
+ 6019 5833
= 6020 5888
spec 53 17 968
refl 6018
law 6023
subst 6021 5169 17 6022 6024
* 112 289
+ 6019 311
= 6026 6027
* 127 8
* 127 5
+ 6030 5678
= 6029 6031
all 6032
spec 74 17 968
spec 6033 51 6034
spec 6028 112 6035
subst 6017 6018 5814 6025 6036
refl 6014
law 6038
subst 6016 6008 5814 6037 6039
+ 1 6011
= 6012 6041
= 6010 1
* 5810 51
* 5810 112
+ 6044 6045
* 5834 51
* 5834 127
+ 6047 6048
= 6049 1
+ 5810 6045
+ 5834 6048
= 6052 5863
= 6048 1
* 5809 112
* 1 6055
* 5833 127
* 5 6057
= 6058 59
* 5833 1
* 112 5678
= 6060 6061
* 6030 1
* 127 59
= 6063 6064
all 6065
spec 86 17 968
spec 6066 112 6067
spec 6062 112 6068
refl 6056
law 6070
subst 6059 6055 5812 6069 6071
* 5834 1
* 5 6060
= 6073 6074
spec 85 5809 5675
spec 6075 112 6076
subst 6054 6056 5813 6072 6077
refl 6051
law 6079
subst 6053 6045 5813 6078 6080
+ 1 6048
= 6049 6082
spec 53 5810 968
refl 6046
law 6085
subst 6083 6044 5810 6084 6086
subst 6050 6051 5999 6081 6087
* 5834 289
+ 6047 6073
= 6089 6090
* 5930 8
* 5930 5
* 5930 1
+ 6093 6094
= 6092 6095
all 6096
spec 74 5810 968
spec 6097 51 6098
spec 6091 112 6099
subst 6043 6046 5999 6088 6100
refl 6009
law 6102
subst 6042 6007 5999 6101 6103
subst 6013 6014 6000 6040 6104
* 5976 1
+ 6073 311
= 6106 6107
* 5931 1
+ 6094 59
= 6109 6110
all 6111
spec 80 5810 968
spec 6112 17 6113
spec 6108 5974 6114
subst 5998 6009 6000 6105 6115
subst 5998 6000 5827 6006 6116
refl 5995
law 6118
subst 5997 5989 5827 6117 6119
+ 1 5992
= 5993 6121
= 5991 1
* 64 51
* 64 112
+ 6124 6125
* 5831 51
* 5831 127
+ 6127 6128
= 6129 1
+ 64 6125
+ 5831 6128
= 6132 5849
* 5831 1
* 5 70
= 6134 6135
spec 85 5 5675
spec 6136 112 6137
refl 6131
law 6139
subst 6133 6125 5808 6138 6140
+ 1 6128
= 6129 6142
spec 53 64 968
refl 6126
law 6145
subst 6143 6124 64 6144 6146
subst 6130 6131 5980 6141 6147
* 5831 289
+ 6127 6134
= 6149 6150
* 5809 8
* 5809 5
* 5809 1
+ 6153 6154
= 6152 6155
all 6156
spec 74 64 968
spec 6157 51 6158
spec 6151 112 6159
subst 6123 6126 5980 6148 6160
refl 5990
law 6162
subst 6122 5988 5980 6161 6163
subst 5994 5995 5981 6120 6164
* 5977 1
+ 6134 6106
= 6166 6167
* 5882 1
+ 6154 59
= 6169 6170
all 6171
spec 80 64 968
spec 6172 5972 6173
spec 6168 5974 6174
subst 5979 5990 5981 6165 6175
subst 5979 5981 5829 5987 6176
* 5973 356
* 5977 618
= 6179 6166
= 618 1
+ 112 51
spec 5571 51 5572
= 1 5347
= 5347 1
+ 112 0
s 6186
= 5354 193
add0 112
law 6189
refl 6187
law 6191
subst 6188 6186 112 6190 6192
addS 112 0
law 6194
subst 6185 6187 356 6193 6195
refl 6182
law 6197
subst 6184 6182 356 6196 6198
subst 6181 6182 5974 6183 6199
refl 6178
law 6201
subst 6180 356 5974 6200 6202
* 1 618
= 5822 6204
= 5821 1
+ 64 5810
+ 6207 17
+ 5831 5834
+ 6209 1
+ 5831 5863
= 6210 6211
spec 5965 5810 5966
spec 6212 17 6213
= 5821 2796
= 5820 1
* 1 5873
* 5 25
+ 5831 59
= 6218 6219
spec 73 5 5220
spec 6220 5809 6221
= 5820 59
= 5803 1
= 5803 42
= 5678 5670
spec 66 112 968
spec 6226 17 6227
refl 502
law 6229
subst 6225 406 5809 6228 6230
subst 6224 5882 5873 5891 6231
refl 505
law 6233
subst 6223 502 5873 6232 6234
subst 6216 6217 6207 6222 6235
refl 506
law 6237
subst 6215 505 6207 6236 6238
subst 6206 6208 5973 6214 6239
refl 507
law 6241
subst 6205 506 5973 6240 6242
subst 5971 6178 5975 6203 6243
subst 5971 5975 5829 6177 6244
refl 508
law 6246
subst 5970 507 5829 6245 6247
subst 5825 5830 5819 5969 6248
subst 5824 508 5819 6249 6247
+ 5813 5873
+ 5810 6251
+ 5808 6252
+ 64 6253
+ 17 6254
+ 17 5833
+ 5837 6256
+ 5834 6257
+ 5832 6258
+ 5831 6259
+ 112 6260
= 6261 1
+ 17 6253
+ 64 6263
+ 112 6259
+ 5831 6265
= 6266 5849
= 6265 1
+ 17 6252
+ 5808 6269
+ 112 6258
+ 5832 6271
= 6272 5856
= 6271 1
+ 17 6251
+ 5810 6275
+ 112 6257
+ 5834 6277
= 6278 5863
= 6277 1
+ 5813 5874
+ 112 6256
+ 5837 6282
= 6283 5870
refl 6281
law 6285
subst 6284 5874 5815 5881 6286
+ 112 5870
+ 5837 113
= 6288 6289
spec 5878 5813 5879
spec 6290 5873 6291
subst 6280 6281 5816 6287 6292
refl 6276
law 6294
subst 6279 6275 5816 6293 6295
+ 112 5863
+ 5834 113
= 6297 6298
spec 5878 5810 5879
spec 6299 6251 6300
subst 6274 6276 5817 6296 6301
refl 6270
law 6303
subst 6273 6269 5817 6302 6304
+ 112 5856
+ 5832 113
= 6306 6307
spec 5878 5808 5879
spec 6308 6252 6309
subst 6268 6270 5818 6305 6310
refl 6264
law 6312
subst 6267 6263 5818 6311 6313
+ 112 5849
+ 5831 113
= 6315 6316
spec 5878 64 5879
spec 6317 6253 6318
subst 6262 6264 5819 6314 6319
= 5805 113
= 5804 1
* 1 112
+ 1 6323
+ 51 6324
* 6325 5873
* 5 127
+ 5 6327
+ 51 6328
* 6329 6256
= 6330 1
+ 5808 5999
+ 64 6332
+ 5873 6333
+ 5832 6001
+ 5831 6335
+ 6256 6336
= 6337 1
+ 5813 5809
+ 5810 6339
+ 5808 6340
+ 64 6341
+ 5 6342
+ 5837 5833
+ 5834 6344
+ 5832 6345
+ 5831 6346
+ 17 6347
= 6348 1
+ 5 6341
+ 64 6350
+ 17 6346
+ 5831 6352
= 6353 5849
= 6352 1
+ 5 6340
+ 5808 6356
+ 17 6345
+ 5832 6358
= 6359 5856
= 6358 1
+ 5 6339
+ 5810 6362
+ 17 6344
+ 5834 6364
= 6365 5863
+ 17 5870
+ 5837 25
= 6367 6368
spec 5425 5813 5426
spec 6369 5809 6370
refl 6363
law 6372
subst 6366 6362 6251 6371 6373
+ 17 5863
+ 5834 25
= 6375 6376
spec 5425 5810 5426
spec 6377 6339 6378
subst 6361 6363 6252 6374 6379
refl 6357
law 6381
subst 6360 6356 6252 6380 6382
+ 17 5856
+ 5832 25
= 6384 6385
spec 5425 5808 5426
spec 6386 6340 6387
subst 6355 6357 6253 6383 6388
refl 6351
law 6390
subst 6354 6350 6253 6389 6391
+ 17 5849
+ 5831 25
= 6393 6394
spec 5425 64 5426
spec 6395 6341 6396
subst 6349 6351 6254 6392 6397
+ 5809 6333
+ 5 6399
+ 5833 6336
+ 17 6401
= 6402 25
= 6401 1
+ 5809 6332
+ 64 6405
+ 5833 6335
+ 5831 6407
= 6408 5849
= 6407 1
+ 5809 5999
+ 5808 6411
+ 5833 6001
+ 5832 6413
= 6414 5856
= 6413 1
+ 5809 5813
+ 5810 6417
+ 5833 5837
+ 5834 6419
= 6420 5863
spec 5889 5813 5890
refl 6418
law 6423
subst 6421 6417 6339 6422 6424
+ 5833 5863
+ 5834 5887
= 6426 6427
+ 4996 8
+ 4996 1
+ 5 6430
= 6429 6431
all 6432
spec 34 5809 968
spec 6433 5810 6434
spec 6428 5813 6435
subst 6416 6418 6340 6425 6436
refl 6412
law 6438
subst 6415 6411 6340 6437 6439
+ 5833 5856
+ 5832 5887
= 6441 6442
spec 6433 5808 6434
spec 6443 5999 6444
subst 6410 6412 6341 6440 6445
refl 6406
law 6447
subst 6409 6405 6341 6446 6448
+ 5833 5849
+ 5831 5887
= 6450 6451
spec 6433 64 6434
spec 6452 6332 6453
subst 6404 6406 6342 6449 6454
refl 6400
law 6456
subst 6403 6399 6342 6455 6457
+ 6256 1
+ 17 5887
= 6459 6460
spec 5072 5809 5073
spec 6461 6333 6462
subst 6338 6400 6343 6458 6463
subst 6338 6343 6254 6398 6464
* 51 5873
* 6324 5873
+ 6466 6467
* 51 6256
* 6328 6256
+ 6469 6470
= 6471 1
+ 5873 6467
+ 6256 6470
= 6474 6459
= 6470 1
+ 5808 5813
+ 6207 6477
+ 5832 5837
+ 6209 6479
= 6480 1
+ 5810 6477
+ 64 6482
+ 5834 6479
+ 5831 6484
= 6485 5849
+ 5834 5856
+ 5832 5863
= 6487 6488
+ 5930 1
+ 5 6490
= 5933 6491
all 6492
spec 34 5810 968
spec 6493 5808 6494
spec 6489 5813 6495
refl 6483
law 6497
subst 6486 6482 6332 6496 6498
spec 6212 6477 6213
subst 6481 6483 6333 6499 6500
* 6323 5873
+ 6217 6502
* 5 6256
* 6327 6256
+ 6504 6505
= 6506 1
+ 6207 6502
+ 6209 6505
= 6509 6210
= 6505 1
* 6323 5
* 6323 5809
+ 6512 6513
* 6327 17
* 6327 5833
+ 6515 6516
= 6517 1
+ 5808 6513
+ 5832 6516
= 6520 5856
= 6516 1
* 112 5809
* 1 6523
* 127 5833
* 5 6525
= 6526 59
= 6525 1
* 406 112
* 5802 127
= 6530 5670
refl 6529
law 6532
subst 6531 406 5809 6228 6533
= 1 6530
* 5802 1
* 127 311
= 6536 6537
all 5692
spec 86 112 968
spec 6539 17 6540
spec 6538 112 6541
subst 6535 6529 6523 6542 6533
subst 6528 6529 6055 6534 6543
subst 6528 6055 5812 6069 6544
refl 6524
law 6546
subst 6527 6523 5812 6545 6547
* 6327 1
* 5 5678
= 6549 6550
spec 85 112 5675
spec 6551 5809 6552
subst 6522 6524 5813 6548 6553
refl 6519
law 6555
subst 6521 6513 5813 6554 6556
+ 1 6516
= 6517 6558
= 6515 1
* 1 148
* 5 146
= 6562 59
spec 6226 5 6227
refl 6561
law 6565
subst 6563 148 5807 6564 6566
spec 6551 5 6552
subst 6560 6561 5808 6567 6568
refl 6514
law 6570
subst 6559 6512 5808 6569 6571
subst 6518 6519 6477 6557 6572
* 6327 25
+ 6515 6549
= 6574 6575
* 17 252
* 6577 8
* 6577 5
* 6577 1
+ 6579 6580
= 6578 6581
all 6582
spec 74 6323 968
spec 6583 5 6584
spec 6576 5809 6585
subst 6511 6514 6477 6573 6586
refl 6508
law 6588
subst 6510 6502 6477 6587 6589
+ 1 6505
= 6506 6591
refl 6503
law 6593
subst 6592 6217 6207 6222 6594
subst 6507 6508 6478 6590 6595
* 6328 1
+ 59 6549
= 6597 6598
spec 79 6323 5246
spec 6599 5873 6600
subst 6476 6503 6478 6596 6601
subst 6476 6478 6333 6501 6602
refl 6473
law 6604
subst 6475 6467 6333 6603 6605
+ 1 6470
= 6471 6607
= 6469 1
* 51 5809
+ 218 6610
* 51 5833
+ 1508 6612
= 6613 1
+ 5 6610
+ 17 6612
= 6616 25
spec 56 5809 968
refl 6615
law 6619
subst 6617 6610 5809 6618 6620
+ 1 6612
= 6613 6622
spec 56 5 968
refl 6611
law 6625
subst 6623 218 5 6624 6626
subst 6614 6615 5873 6621 6627
* 51 25
+ 1508 55
= 6629 6630
* 51 8
+ 218 55
= 6632 6633
all 6634
spec 74 51 968
spec 6635 5 6636
spec 6631 5809 6637
subst 6609 6611 5873 6628 6638
refl 6468
law 6640
subst 6608 6466 5873 6639 6641
subst 6472 6473 6334 6606 6642
* 6329 1
+ 55 6597
= 6644 6645
spec 5338 6324 5339
spec 6646 5873 6647
subst 6331 6468 6334 6643 6648
subst 6331 6334 6254 6465 6649
* 6325 502
* 6329 5803
= 6652 6644
refl 6651
law 6654
subst 6653 502 5873 6232 6655
* 1 5803
= 5804 6657
= 723 1
+ 6324 51
+ 6328 51
= 6661 1
+ 51 6323
+ 1 6663
+ 5 289
+ 51 8
= 6665 6666
spec 34 1 968
spec 33 51 6668
spec 6667 6323 6669
+ 6323 51
+ 1 6671
+ 6327 51
+ 5 6673
= 6674 8
+ 6327 1
+ 1 6327
= 6676 6677
spec 15 6323 968
spec 6678 51 6679
refl 6672
law 6681
subst 6675 6671 6663 6680 6682
+ 6328 1
+ 5 6676
= 6684 6685
spec 22 6323 5115
spec 6686 51 6687
subst 6662 6672 6664 6683 6688
subst 6662 6664 6325 6670 6689
s 6324
= 1 6661
+ 6324 0
s 6693
+ 6328 0
s 6695
= 6696 193
add0 6324
law 6698
refl 6694
law 6700
subst 6697 6693 6324 6699 6701
addS 6324 0
law 6703
subst 6662 6694 6691 6702 6704
refl 6660
law 6706
subst 6692 6660 6691 6705 6707
= 723 193
= 625 1
* 5974 1
* 5315 5
= 6712 1
+ 55 311
+ 218 6030
= 6715 1
+ 1 311
+ 5 6030
= 6718 8
spec 6226 1 6227
refl 6717
law 6721
subst 6719 311 6323 6720 6722
+ 1 6030
= 6715 6724
refl 6714
law 6726
subst 6725 55 1 5737 6727
subst 6716 6717 6324 6723 6728
* 5315 1
+ 55 5678
= 6730 6731
spec 5338 112 5339
spec 6732 1 6733
subst 6713 6714 6324 6729 6734
= 625 64
refl 361
law 6737
subst 6736 356 5974 6200 6738
subst 6710 6711 6324 6735 6739
refl 501
law 6741
subst 6709 361 6324 6740 6742
subst 6659 6691 6660 6708 6743
subst 6659 6660 6325 6690 6744
refl 503
law 6746
subst 6658 501 6325 6745 6747
subst 6322 6651 6326 6656 6748
subst 6322 6326 6254 6650 6749
refl 504
law 6751
subst 6321 503 6254 6750 6752
subst 5806 6255 5819 6320 6753
subst 5806 5819 508 6250 6754
gen 6755
gen 6756
gen 6757
gen 6758
mp 513 5801 6759
intro 6760
imp 480 4513
all 6762
imp 6763 89
all 6764
imp 6765 89
imp 204 6766
all 6767
spec 6767 1 968
spec 92 1 968
mp 92 6769 6770
intro 6771
imp 360 4513
all 6773
imp 6774 89
all 6775
imp 6776 89
imp 436 6777
imp 6767 6778
all 6779
= 7 0
imp 6781 89
all 6782
imp 6783 89
imp 6784 491
all 6785
imp 6786 89
all 6787
imp 6788 89
imp 97 6789
ind 6767
* 6 112
s 6792
* 6793 1
* 238 0
s 6795
= 6794 6796
imp 6797 89
all 6798
imp 6799 89
imp 6784 6800
all 6801
spec 6787 0 968
spec 181 1 968
imp 97 186
imp 236 6805
= 722 17
imp 6807 89
all 6808
imp 6809 89
imp 108 1604
imp 6810 6811
all 6812
spec 125 193 968
spec 6813 0 6814
spec 6806 1 6815
mp 6784 6816 968
spec 97 1 968
mp 97 6817 6818
mp 180 6804 6819
intro 6820
dne 6821
intro 6822
gen 6823
mp 6802 6803 6824
intro 6825
intro 6826
mp 6790 6791 6827
spec 3686 5 3687
mp 102 6829 3689
mp 436 6830 968
mp 204 968 6831
= 7 618
imp 6833 89
all 6834
imp 6835 89
* 3162 17
s 6837
= 4523 6838
imp 6839 89
all 6840
imp 6841 89
imp 6836 6842
all 6843
imp 6844 89
all 6845
imp 6846 89
* 441 5
= 6848 4735
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
all 6853
= 113 112
imp 6855 89
all 6856
imp 6857 89
* 571 5
= 6859 4746
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 4504 6866
imp 4674 6867
imp 3160 6868
imp 3153 6869
imp 2680 3210
imp 302 6871
all 6872
* 742 5
s 4771
= 6874 6875
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
imp 436 6882
imp 3291 6883
imp 6873 6884
imp 3206 6885
all 6886
= 289 576
imp 6888 89
all 6889
imp 6890 89
= 59 747
imp 6892 89
all 6893
imp 6894 89
imp 421 6895
imp 302 6896
all 6897
* 775 5
* 2348 1
s 6900
= 6899 6901
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
all 6906
imp 6907 89
imp 436 6908
imp 432 6909
imp 6898 6910
imp 6891 6911
all 6912
all 6913
spec 457 112 968
spec 6914 17 6915
spec 6887 17 6916
spec 6870 5 6917
mp 417 6918 968
mp 428 6919 968
spec 92 17 968
mp 6858 6920 6921
mp 797 6922 968
= 7 620
imp 6924 89
all 6925
imp 6926 89
* 4876 17
s 6928
= 4908 6929
imp 6930 89
all 6931
imp 6932 89
imp 6927 6933
all 6934
imp 6935 89
all 6936
imp 6937 89
= 7 846
imp 6939 89
all 6940
imp 6941 89
* 3435 1
* 3466 17
s 6944
= 6943 6945
imp 6946 89
all 6947
imp 6948 89
imp 6942 6949
all 6950
imp 6951 89
all 6952
imp 6953 89
* 127 6929
+ 6955 17
* 4876 6956
s 6957
= 4908 6958
imp 6959 89
all 6960
imp 6961 89
imp 6927 6962
all 6963
* 17 4735
+ 6965 1
spec 6952 6966 968
* 775 1
= 6968 5
imp 6969 89
all 6970
imp 6971 89
s 4986
* 4572 6973
* 112 6973
+ 6975 5
* 3162 6976
s 6977
= 1 6958
* 4876 1
s 6980
* 127 6981
+ 6982 1
* 4876 6983
s 6984
* 4878 6981
= 6985 6986
* 3466 1
s 6988
* 5 6989
+ 6990 1
* 3466 6991
s 6992
* 3466 5
s 6994
* 6995 6989
= 6993 6996
all 6997
spec 468 3162 968
spec 6998 112 6999
spec 6987 5 7000
refl 6978
law 7002
subst 6979 6978 6974 7001 7003
= 1 127
imp 7005 89
* 4878 6929
= 4908 7007
imp 7008 89
all 7009
imp 7010 89
* 3466 252
s 7012
= 6968 7013
imp 7014 89
all 7015
imp 7016 89
* 7013 5
= 6968 7018
imp 7019 89
all 7020
imp 7021 89
imp 7017 7022
= 4828 17
imp 7024 89
all 7025
imp 7026 89
= 4828 69
imp 7028 89
all 7029
imp 7030 89
imp 7027 7031
all 7032
* 193 569
s 7034
spec 322 7035 968
spec 7033 4572 7036
spec 7023 6973 7037
= 7 252
imp 7039 89
all 7040
imp 7041 89
= 6943 7013
imp 7043 89
all 7044
imp 7045 89
imp 4905 7046
spec 7047 1 968
spec 209 127 4456
spec 325 1 968
spec 324 127 7050
mp 6927 7051 968
mp 2512 7049 7052
mp 7006 7053 968
mp 7042 7048 7054
mp 4912 7038 7055
mp 7011 968 7056
intro 7057
* 3466 112
s 7059
* 7013 7060
= 6943 7061
imp 7062 89
all 7063
imp 7064 89
subst 3922 1 127 968 4045
* 846 747
s 7067
* 7068 1
= 7069 5
imp 7070 89
all 7071
imp 7072 89
* 6973 4572
= 1 7007
* 4878 1
* 1 4878
= 7076 7077
spec 66 4572 968
spec 7078 6973 7079
refl 6974
law 7081
subst 7075 6974 7074 7080 7082
* 2318 1
= 7084 6929
imp 7085 89
all 7086
imp 7087 89
= 7069 7060
imp 7089 89
all 7090
imp 7091 89
* 7060 5
= 7069 7093
imp 7094 89
all 7095
imp 7096 89
imp 7092 7097
* 974 780
s 7099
* 7100 1
= 7101 17
imp 7102 89
all 7103
imp 7104 89
= 7101 69
imp 7106 89
all 7107
imp 7108 89
imp 7105 7109
all 7110
spec 322 2289 968
spec 7111 6973 7112
spec 7098 4572 7113
* 2289 17
= 7115 6973
spec 7086 17 968
mp 7116 7117 968
intro 7118
mp 7088 7114 7119
subst 7073 7074 6974 7083 7120
subst 7065 127 1 7066 7121
mp 7011 968 7122
intro 7123
mp 7006 7058 7124
intro 7125
dne 7126
subst 6972 6974 6978 7004 7127
intro 7128
gen 7129
mp 6964 6967 7130
intro 7131
mp 6954 968 7132
intro 7133
gen 7134
mp 6851 968 7135
intro 7136
dne 7137
mp 6938 968 7138
intro 7139
gen 7140
mp 6854 6923 7141
intro 7142
dne 7143
mp 6847 968 7144
intro 7145
gen 7146
mp 6765 6832 7147
intro 7148
dne 7149
intro 7150
intro 7151
gen 7152
mp 6780 6828 7153
mp 6768 6772 7154
intro 7155
intro 7156
gen 7157
gen 7158
mp 500 6761 7159
intro 7160
s 148
* 17 7162
+ 7163 5
* 112 7164
s 7165
= 7166 1
* 17 17
* 5 7168
* 1 7169
+ 1029 5831
+ 7170 7171
+ 51 7172
s 406
* 7174 7162
= 1 7175
= 7175 1
+ 51 5831
+ 51 1029
* 7178 7179
+ 51 5809
+ 51 5807
* 7181 7182
= 7183 1
+ 7170 5831
+ 7179 7185
* 5 5812
+ 7187 5809
+ 7182 7188
= 7189 1
+ 1029 7185
+ 51 7191
+ 5807 7188
+ 51 7193
= 7194 289
+ 7187 1
+ 5807 7196
+ 5807 1
+ 7187 7198
= 7197 7199
+ 1297 8
+ 1297 1
+ 5 7202
= 7201 7203
all 7204
spec 34 1029 968
spec 7205 7170 7206
spec 7200 5831 7207
refl 7192
law 7209
subst 7195 7191 7172 7208 7210
+ 7182 1
+ 51 7198
= 7212 7213
+ 5334 1
= 7215 6666
all 7216
spec 23 51 968
spec 7217 1029 7218
spec 7214 7185 7219
subst 7190 7192 7173 7211 7220
* 51 7179
* 5831 7179
+ 7222 7223
* 51 7182
* 5809 7182
+ 7225 7226
= 7227 1
+ 7179 7223
+ 7182 7226
= 7230 7212
= 7226 1
+ 5831 7170
+ 5809 1
+ 1 5809
= 7234 7235
spec 15 5831 968
spec 7236 7170 7237
* 5831 1029
+ 6127 7239
* 5809 51
* 5809 5807
+ 7241 7242
= 7243 1
+ 5831 7239
+ 5809 7242
= 7246 7234
= 7242 1
* 1 7168
* 5 7249
* 5 5811
* 17 7251
= 7252 1
* 64 7168
spec 6136 7168 6137
* 59 7168
* 69 5811
* 1 5811
= 7257 7258
= 70 1029
spec 66 5 968
spec 7260 1 7261
refl 7256
law 7263
subst 7259 59 64 7262 7264
= 1 7257
* 148 1
* 112 59
= 7267 7268
all 7269
spec 86 5 968
spec 7270 1 7271
spec 84 7168 7272
subst 7266 7256 7250 7273 7264
subst 7253 7256 7254 7265 7274
subst 7253 7254 7170 7255 7275
* 17 1029
* 5 7277
* 112 5807
* 17 7279
= 7280 70
= 7279 1
* 1029 17
* 5807 1
* 5 311
= 7284 7285
spec 85 17 5675
spec 7286 17 7287
* 70 17
* 148 112
= 7290 6323
= 311 6323
spec 66 17 968
spec 7292 1 7293
refl 7289
law 7295
subst 7291 70 1029 7294 7296
= 1 7290
spec 6066 1 6067
spec 7269 17 7299
subst 7298 7289 7277 7300 7296
subst 7282 7289 7283 7297 7301
subst 7282 7283 7249 7288 7302
refl 7278
law 7304
subst 7281 7277 7249 7303 7305
* 17 311
= 6154 7307
spec 7270 17 7271
spec 7308 1029 7309
subst 7248 7278 7250 7306 7310
subst 7248 7250 7170 7276 7311
refl 7245
law 7313
subst 7247 7239 7170 7312 7314
+ 1 7242
= 7243 7316
spec 53 5831 968
refl 7240
law 7319
subst 7317 6127 5831 7318 7320
subst 7244 7245 7233 7315 7321
* 5809 289
+ 7241 6154
= 7323 7324
* 5833 8
* 5833 5
+ 7327 6060
= 7326 7328
all 7329
spec 74 5831 968
spec 7330 51 7331
spec 7325 1029 7332
subst 7232 7240 7233 7322 7333
subst 7232 7233 7185 7238 7334
refl 7229
law 7336
subst 7231 7223 7185 7335 7337
+ 1 7226
= 7227 7339
= 7225 1
* 51 51
* 51 1029
+ 7342 7343
* 51 5807
+ 7342 7345
= 7346 1
+ 51 7343
+ 51 7345
= 7349 289
spec 56 1029 968
refl 7348
law 7352
subst 7350 7343 1029 7351 7353
+ 1 7345
= 7346 7355
spec 56 51 968
refl 7344
law 7358
subst 7356 7342 51 7357 7359
subst 7347 7348 7179 7354 7360
* 51 289
+ 7342 55
= 7362 7363
spec 6635 51 6636
spec 7364 1029 7365
subst 7341 7344 7179 7361 7366
refl 7224
law 7368
subst 7340 7222 7179 7367 7369
subst 7228 7229 7186 7338 7370
* 7181 1
+ 55 6154
= 7372 7373
spec 5338 5831 5339
spec 7374 7179 7375
subst 7184 7224 7186 7371 7376
subst 7184 7186 7173 7221 7377
* 7178 459
* 7181 7162
= 7380 7372
= 7162 1
+ 1029 51
+ 1 5807
= 7198 7384
spec 15 1029 968
spec 7385 51 7386
s 1029
+ 5807 51
= 1 7389
= 7389 1
+ 1029 0
s 7392
+ 5807 0
s 7394
= 7395 193
add0 1029
law 7397
refl 7393
law 7399
subst 7396 7392 1029 7398 7400
addS 1029 0
law 7402
subst 7391 7393 7388 7401 7403
refl 7383
law 7405
subst 7390 7383 7388 7404 7406
= 7162 193
refl 459
law 7409
subst 7408 70 1029 7294 7410
subst 7382 7388 7383 7407 7411
subst 7382 7383 7179 7387 7412
refl 7379
law 7414
subst 7381 459 7179 7413 7415
* 1 7162
= 7175 7417
= 7174 1
+ 5831 51
spec 7236 51 7237
s 5831
+ 5809 51
= 1 7423
= 7423 1
+ 5831 0
s 7426
+ 5809 0
s 7428
= 7429 193
add0 5831
law 7431
refl 7427
law 7433
subst 7430 7426 5831 7432 7434
addS 5831 0
law 7436
subst 7425 7427 7422 7435 7437
refl 7420
law 7439
subst 7424 7420 7422 7438 7440
= 7174 193
spec 7292 5 7293
refl 464
law 7444
subst 7442 69 5831 7443 7445
subst 7419 7422 7420 7441 7446
subst 7419 7420 7178 7421 7447
refl 465
law 7449
subst 7418 464 7178 7448 7450
subst 7177 7379 7180 7416 7451
subst 7177 7180 7173 7378 7452
subst 7176 465 7173 7453 7450
+ 7172 51
+ 5807 5809
+ 7187 7456
+ 7457 51
= 7458 1
+ 51 7171
+ 7170 7460
+ 7187 289
+ 51 7196
= 7462 7463
* 17 5836
+ 7465 8
+ 7465 1
+ 5 7467
= 7466 7468
all 7469
spec 34 7170 968
spec 7470 51 7471
spec 7464 7171 7472
+ 7171 51
+ 7170 7474
+ 7456 51
+ 7187 7476
= 7477 7196
= 7476 1
+ 1029 7178
+ 5807 289
= 7481 7213
spec 7205 51 7206
spec 7482 5831 7483
+ 1029 7420
+ 5807 7423
= 7486 7198
refl 7485
law 7488
subst 7487 7420 7178 7421 7489
+ 7456 1
+ 5807 7234
= 7491 7492
+ 1297 5
+ 7494 1
= 7495 7201
all 7496
spec 23 1029 968
spec 7497 5831 7498
spec 7493 51 7499
subst 7479 7485 7480 7490 7500
subst 7479 7480 7460 7484 7501
refl 7475
law 7503
subst 7478 7474 7460 7502 7504
+ 7457 1
+ 7187 7491
= 7506 7507
+ 7465 5
+ 7509 1
= 7510 7466
all 7511
spec 23 7170 968
spec 7512 7171 7513
spec 7508 51 7514
subst 7459 7475 7461 7505 7515
subst 7459 7461 7173 7473 7516
s 7172
= 1 7458
+ 7172 0
s 7520
+ 7457 0
s 7522
= 7523 193
add0 7172
law 7525
refl 7521
law 7527
subst 7524 7520 7172 7526 7528
addS 7172 0
law 7530
subst 7459 7521 7518 7529 7531
refl 7455
law 7533
subst 7519 7455 7518 7532 7534
= 7166 193
= 7165 1
* 1 5831
+ 7538 5
+ 1 7539
* 17 7540
* 5 5809
+ 7542 17
+ 5 7543
* 112 7544
= 7545 1
* 17 7539
+ 70 7547
* 112 7543
+ 148 7549
= 7550 1
+ 1029 7547
+ 5807 7549
= 7553 7198
= 7549 1
* 17 7538
+ 7556 69
* 112 7542
+ 7558 406
= 7559 1
+ 7170 69
+ 7187 406
= 7562 7196
refl 7561
law 7564
subst 7563 69 5831 7443 7565
+ 1 406
= 7559 7567
= 7558 1
* 17 5831
* 1 7570
* 5 6523
= 7572 59
= 6523 1
* 5831 17
spec 7308 17 7309
* 69 17
= 6529 6323
refl 7577
law 7579
subst 7578 69 5831 7443 7580
= 1 6529
* 406 1
* 112 70
= 7583 7584
spec 6066 5 6067
spec 7585 17 7586
subst 7582 7577 7570 7587 7580
subst 7574 7577 7575 7581 7588
subst 7574 7575 7169 7576 7589
refl 7571
law 7591
subst 7573 7570 7169 7590 7592
* 1029 5831
spec 7286 5831 7287
* 70 5831
* 148 5809
= 7597 5810
refl 7596
law 7599
subst 7598 70 1029 7294 7600
= 1 7597
spec 7269 5831 7299
subst 7602 7596 7556 7603 7600
subst 7569 7596 7594 7601 7604
subst 7569 7594 7571 7595 7605
subst 7569 7571 7170 7593 7606
refl 7557
law 7608
subst 7568 7556 7170 7607 7609
subst 7560 7561 7185 7566 7610
+ 7542 1
* 112 7612
+ 7558 311
= 7613 7614
spec 6033 7538 6034
spec 7615 5 7616
subst 7555 7557 7185 7611 7617
refl 7552
law 7619
subst 7554 7547 7185 7618 7620
+ 1 7549
= 7550 7622
refl 7548
law 7624
subst 7623 70 1029 7294 7625
subst 7551 7552 7191 7621 7626
spec 6033 1 6034
spec 5182 7539 7628
subst 7546 7548 7191 7627 7629
subst 7546 7191 7172 7208 7630
= 7165 311
= 7164 1
+ 7539 1
+ 7543 5
= 7635 1
+ 7538 13
+ 7542 8
+ 5 7612
= 7638 7639
* 17 5833
+ 7641 8
+ 7641 1
+ 5 7643
= 7642 7644
all 7645
spec 34 7538 968
spec 7646 1 7647
spec 7640 5 7648
+ 7538 8
+ 7542 18
= 7651 7612
refl 7650
law 7653
subst 7652 8 13 5383 7654
+ 7543 1
+ 7542 25
= 7656 7657
+ 7641 5
+ 7659 1
= 7660 7642
all 7661
spec 23 7538 968
spec 7662 5 7663
spec 7658 1 7664
subst 7636 7650 7637 7655 7665
subst 7636 7637 7540 7649 7666
= 7164 13
= 7163 1
* 5 7179
* 17 7182
= 7671 1
+ 5 7538
spec 4482 7538 4483
* 5 1029
+ 5166 7675
* 17 5807
+ 5169 7677
= 7678 1
+ 5 7675
+ 17 7677
= 7681 25
= 7677 1
* 64 17
spec 6136 17 6137
* 59 17
* 69 112
= 7687 6323
refl 7686
law 7689
subst 7688 59 64 7262 7690
= 1 7687
spec 84 17 7272
subst 7692 7686 7675 7693 7690
subst 7683 7686 7684 7691 7694
subst 7683 7684 7538 7685 7695
refl 7680
law 7697
subst 7682 7675 7538 7696 7698
+ 1 7677
= 7678 7700
refl 7676
law 7702
subst 7701 5166 5 5192 7703
subst 7679 7680 7673 7699 7704
spec 5199 1029 5200
subst 7672 7676 7673 7705 7706
subst 7672 7673 7539 7674 7707
= 7163 70
refl 460
law 7710
subst 7709 459 7179 7413 7711
subst 7669 7670 7539 7708 7712
refl 461
law 7714
subst 7668 460 7539 7713 7715
subst 7633 7634 7540 7667 7716
refl 462
law 7718
subst 7632 461 7540 7717 7719
subst 7537 7541 7172 7631 7720
refl 463
law 7722
subst 7536 462 7172 7721 7723
subst 7167 7518 7455 7535 7724
subst 7167 7455 7173 7517 7725
subst 7167 7173 465 7454 7726
gen 7727
gen 7728
gen 7729
mp 469 7161 7730
intro 7731
* 1619 5
* 2289 1
s 7734
= 7733 7735
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
= 58 252
imp 7743 89
all 7744
spec 3159 193 968
spec 293 1 968
mp 293 7746 7747
= 113 127
imp 7749 89
all 7750
imp 7751 89
imp 692 186
imp 2994 7753
spec 6813 17 6814
spec 7754 112 7755
+ 193 5
= 7757 17
spec 478 5 968
+ 6 17
= 7760 1
+ 51 13
+ 168 5
= 1 7763
= 7763 1
+ 51 17
+ 7766 5
= 7767 1
+ 51 18
= 7769 289
refl 6666
law 7771
subst 7770 8 13 5383 7772
+ 7766 1
+ 51 25
= 7774 7775
spec 7217 5 7218
spec 7776 1 7777
subst 7768 6666 7762 7773 7778
= 7763 13
= 168 1
+ 5 51
spec 4482 51 4483
+ 17 51
= 1 7784
= 7784 1
+ 5 0
s 7787
+ 17 0
s 7789
= 7790 193
add0 5
law 7792
refl 7788
law 7794
subst 7791 7787 5 7793 7795
addS 5 0
law 7797
subst 7786 7788 6 7796 7798
refl 7782
law 7800
subst 7785 7782 6 7799 7801
subst 7781 7782 5334 7783 7802
refl 7
law 7804
subst 7780 6 5334 7803 7805
subst 7765 7215 7762 7779 7806
subst 7764 7 7762 7807 7805
+ 289 5
spec 7217 1 7218
spec 7216 5 7810
= 7760 42
= 6 1
+ 1 51
spec 15 1 968
spec 14 51 7815
= 1 7782
= 7782 1
+ 1 0
s 7819
= 7788 193
add0 1
law 7822
refl 7820
law 7824
subst 7821 7819 1 7823 7825
addS 1 0
law 7827
subst 7818 7820 193 7826 7828
refl 7814
law 7830
subst 7817 7814 193 7829 7831
subst 7813 7814 289 7816 7832
refl 7757
law 7834
subst 7812 193 289 7833 7835
subst 7761 7809 7762 7811 7836
subst 7761 7762 7 7808 7837
subst 7761 7 17 968 7838
mp 7758 7759 7839
intro 7840
mp 480 7756 7841
mp 7752 7842 968
mp 4504 7748 7843
* 3313 5
s 7084
= 7845 7846
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
all 7851
imp 7852 89
* 1619 1
* 1618 1618
* 1618 7855
s 7856
= 7854 7857
imp 7858 89
all 7859
= 289 1618
imp 7861 89
all 7862
imp 7863 89
spec 404 437 968
= 289 625
imp 7866 89
all 7867
imp 7868 89
imp 302 7869
imp 4682 7870
spec 309 168 968
spec 7871 252 7872
mp 4678 7873 4713
mp 3206 7874 968
mp 7864 7865 7875
* 620 747
s 7877
* 7878 5
s 7069
= 7879 7880
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
* 618 17
* 618 3312
* 7888 7889
+ 7890 5
* 3313 7891
= 7892 7846
imp 7893 89
all 7894
imp 7895 89
* 356 5
* 356 1618
* 7897 7898
+ 7899 1
spec 7885 7900 968
* 1619 7900
* 2289 7899
s 7903
= 7902 7904
spec 7894 7899 968
= 7892 1
* 1619 7899
+ 7908 7854
* 3313 7890
+ 7910 7845
= 7911 1
+ 7908 7857
* 3312 3312
* 3312 7914
s 7915
+ 7910 7916
= 7917 1
* 570 7899
s 7919
+ 7908 7920
* 2202 7890
s 7922
+ 7910 7923
= 7924 1
+ 1619 570
* 7926 7899
s 7927
+ 3313 2202
* 7929 7890
s 7930
* 1 7890
s 7932
= 7931 7933
= 1 2318
= 2318 1
+ 356 168
* 7937 569
s 7938
+ 618 356
* 7940 576
s 7941
= 7942 1
+ 1618 570
s 7944
= 1 7929
+ 3313 1
+ 3312 1
s 7948
= 7947 7949
spec 11 1618 968
spec 7950 570 7951
refl 7926
law 7953
subst 7946 7926 7945 7952 7954
= 7942 193
* 7940 1
+ 628 361
= 7957 7958
+ 620 5
* 7960 1
+ 3918 59
= 7961 7962
all 7963
spec 80 356 968
spec 7964 168 7965
spec 7959 569 7966
refl 7939
law 7968
subst 7956 7938 7944 7967 7969
subst 7943 7945 7926 7955 7970
* 1 576
s 7972
= 2318 7973
+ 356 17
s 7975
= 1 7940
addS 356 17
law 7978
refl 7937
law 7980
subst 7977 7937 7976 7979 7981
= 620 193
+ 618 112
= 1 7984
refl 7975
law 7986
subst 7985 7975 127 968 7987
refl 618
law 7989
subst 7983 127 7975 7988 7990
subst 5346 7976 7937 7982 7991
refl 2289
law 7993
subst 7974 618 7937 7992 7994
subst 7936 7939 7926 7971 7995
subst 7935 2289 7926 7996 7994
refl 7928
law 7998
subst 7934 7926 2289 7997 7999
+ 7908 7919
s 8001
+ 7910 7922
s 8003
= 8004 193
= 1 7930
* 7929 1
* 3313 1
* 2202 1
+ 8008 8009
= 8007 8010
+ 7878 5
* 8012 1
* 7878 1
+ 8014 59
= 8013 8015
all 8016
spec 80 1619 968
spec 8017 570 8018
spec 8011 7899 8019
refl 7927
law 8021
subst 8006 7927 8001 8020 8022
refl 8002
law 8024
subst 8005 8001 7927 8023 8025
addS 7908 7919
law 8027
subst 7925 8002 7928 8026 8028
subst 7925 7928 7904 8000 8029
+ 7910 193
= 7917 8031
= 1 7922
= 7922 1
* 168 7897
* 569 7898
* 8035 8036
* 576 7889
* 1 8038
= 8039 7915
* 356 7888
= 1 8041
= 8041 1
* 168 5
* 356 8044
* 356 17
* 618 8046
= 8047 628
refl 8045
law 8049
subst 8048 8044 569 968 8050
+ 7542 5807
+ 5831 8052
+ 5 8053
= 1 8047
= 8047 1
+ 5 5831
* 5974 8057
* 5315 5814
= 8059 1
+ 8057 8052
+ 5814 1
+ 17 7234
= 8062 8063
spec 5072 5831 5073
spec 8064 8052 8065
* 51 8057
* 112 8057
+ 8067 8068
* 51 5814
* 127 5814
+ 8070 8071
= 8072 1
+ 8057 8068
+ 5814 8071
= 8075 8062
= 8071 1
+ 5807 7542
+ 1 1297
= 7202 8079
spec 15 5807 968
spec 8080 7542 8081
* 112 5831
+ 148 8083
* 127 5809
+ 146 8085
= 8086 1
+ 5807 8083
+ 1297 8085
= 8089 7202
= 8085 1
* 5 406
* 17 5802
= 8093 70
refl 8092
law 8095
subst 8094 406 5809 6228 8096
* 5807 17
* 1297 1
* 17 5678
= 8099 8100
spec 7270 112 7271
spec 8101 17 8102
* 148 17
* 146 112
= 8105 6323
refl 8104
law 8107
subst 8106 148 5807 6564 8108
= 1 8105
* 146 1
* 127 70
= 8111 8112
spec 6539 5 6540
spec 8113 17 8114
subst 8110 8104 8083 8115 8108
subst 8091 8104 8098 8109 8116
subst 8091 8098 8092 8103 8117
subst 8091 8092 7542 8097 8118
refl 8088
law 8120
subst 8090 8083 7542 8119 8121
+ 1 8085
= 8086 8123
refl 8084
law 8125
subst 8124 148 5807 6564 8126
subst 8087 8088 8078 8122 8127
* 127 25
+ 146 5678
= 8129 8130
* 252 8
+ 5680 5331
= 8132 8133
all 8134
spec 74 112 968
spec 8135 5 8136
spec 8131 5831 8137
subst 8077 8084 8078 8128 8138
subst 8077 8078 8052 8082 8139
refl 8074
law 8141
subst 8076 8068 8052 8140 8142
+ 1 8071
= 8072 8144
= 8070 1
* 51 5831
+ 218 8147
+ 1508 6610
= 8149 1
+ 5 8147
+ 17 6610
= 8152 25
spec 56 5831 968
refl 8151
law 8155
subst 8153 8147 5831 8154 8156
+ 1 6610
= 8149 8158
refl 8148
law 8160
subst 8159 218 5 6624 8161
subst 8150 8151 8057 8157 8162
spec 6631 5831 6637
subst 8146 8148 8057 8163 8164
refl 8069
law 8166
subst 8145 8067 8057 8165 8167
subst 8073 8074 8061 8143 8168
spec 6732 8057 6733
subst 8060 8069 8061 8169 8170
subst 8060 8061 8054 8066 8171
* 5974 8044
* 5315 8046
= 8174 6730
= 8046 1
* 7766 5
* 5974 17
= 8178 1
+ 218 69
+ 1508 406
= 8181 1
+ 5 69
+ 17 406
= 8184 25
refl 8183
law 8186
subst 8185 69 5831 7443 8187
= 8181 7567
refl 8180
law 8190
subst 8189 218 5 6624 8191
subst 8182 8183 8057 8188 8192
= 6711 6714
spec 5338 17 5339
spec 8194 5 8195
subst 8179 8180 8057 8193 8196
= 8046 1029
= 356 1
spec 2797 51 2798
= 1 6182
= 6182 1
= 6187 193
add0 17
law 8204
refl 7790
law 8206
subst 8203 7789 17 8205 8207
addS 17 0
law 8209
subst 8202 7790 168 8208 8210
refl 7784
law 8212
subst 8201 7784 168 8211 8213
subst 8199 7784 7766 8200 8214
refl 8044
law 8216
subst 8198 168 7766 8215 8217
subst 8176 8177 8057 8197 8218
refl 8173
law 8220
subst 8175 8044 8057 8219 8221
* 1 8046
= 8047 8223
subst 8224 356 5974 6200 8050
subst 8056 8173 8058 8222 8225
subst 8056 8058 8054 8172 8226
subst 8055 8045 8054 8227 8050
+ 5 5807
* 7766 8229
+ 17 1297
* 5974 8231
= 8232 1
+ 5831 7542
+ 8229 8234
+ 5809 7641
+ 8231 8236
= 8237 1
+ 5807 8234
+ 5 8239
+ 1297 8236
+ 17 8241
= 8242 25
= 8241 1
+ 5831 8078
+ 1297 7641
+ 5809 8246
= 8247 7234
refl 8245
law 8249
subst 8248 8078 8052 8082 8250
+ 1297 7234
+ 5809 7202
= 8252 8253
+ 854 8
+ 854 1
+ 5 8256
= 8255 8257
all 8258
spec 34 5807 968
spec 8259 5831 8260
spec 8254 7542 8261
subst 8244 8245 8053 8251 8262
refl 8240
law 8264
subst 8243 8239 8053 8263 8265
+ 8231 1
+ 17 7202
= 8267 8268
spec 5072 5807 5073
spec 8269 8234 8270
subst 8238 8240 8054 8266 8271
* 51 8229
* 17 8229
+ 8273 8274
* 51 8231
* 112 8231
+ 8276 8277
= 8278 1
+ 8229 8274
+ 8231 8277
= 8281 8267
= 8277 1
+ 69 7677
* 112 1297
+ 406 8285
= 8286 1
+ 5831 7677
+ 5809 8285
= 8289 7234
= 8285 1
* 5831 112
spec 7308 112 7309
* 406 127
= 8294 5670
refl 7687
law 8296
subst 8295 69 5831 7443 8297
= 1 8294
spec 7585 112 7586
subst 8299 7687 7677 8300 8297
subst 8291 7687 8292 8298 8301
subst 8291 8292 7542 8293 8302
refl 8288
law 8304
subst 8290 7677 7542 8303 8305
+ 1 8285
= 8286 8307
refl 8284
law 8309
subst 8308 69 5831 7443 8310
subst 8287 8288 8234 8306 8311
* 112 25
+ 406 311
= 8313 8314
spec 6033 5 6034
spec 8315 5807 8316
subst 8283 8284 8234 8312 8317
refl 8280
law 8319
subst 8282 8274 8234 8318 8320
+ 1 8277
= 8278 8322
= 8276 1
+ 218 7345
* 51 1297
+ 1508 8326
= 8327 1
+ 5 7345
+ 17 8326
= 8330 25
spec 56 5807 968
refl 8329
law 8333
subst 8331 7345 5807 8332 8334
+ 1 8326
= 8327 8336
refl 8325
law 8338
subst 8337 218 5 6624 8339
subst 8328 8329 8229 8335 8340
spec 6631 5807 6637
subst 8324 8325 8229 8341 8342
refl 8275
law 8344
subst 8323 8273 8229 8343 8345
subst 8279 8280 8235 8321 8346
spec 8194 8229 8195
subst 8233 8275 8235 8347 8348
subst 8233 8235 8054 8272 8349
* 7766 7897
* 5974 7888
= 8352 6711
= 7888 1
* 5974 5
* 5315 17
= 8356 1
+ 218 148
+ 1508 146
= 8359 1
+ 5 148
+ 17 146
= 8362 25
refl 8361
law 8364
subst 8363 148 5807 6564 8365
+ 1 146
= 8359 8367
refl 8358
law 8369
subst 8368 218 5 6624 8370
subst 8360 8361 8229 8366 8371
spec 6732 5 6733
subst 8357 8358 8229 8372 8373
= 7888 1029
refl 7897
law 8376
subst 8375 356 5974 6200 8377
subst 8354 8355 8229 8374 8378
refl 8351
law 8380
subst 8353 7897 8229 8379 8381
* 1 7888
= 8041 8383
refl 8035
law 8385
subst 8384 168 7766 8215 8386
subst 8043 8351 8230 8382 8387
subst 8043 8230 8054 8350 8388
subst 8043 8054 8045 8228 8389
subst 8043 8045 1618 8051 8390
subst 8042 8035 1618 8391 8386
* 3312 1
= 8393 7915
= 1 8038
= 8038 1
* 569 356
* 8397 1618
* 576 618
* 8399 3312
* 1 3312
= 8400 8401
* 576 1
= 8403 7972
spec 66 569 968
spec 8404 356 8405
refl 8398
law 8407
subst 8402 8397 1618 8406 8408
= 1 8400
* 8399 1
* 576 628
= 8411 8412
* 747 5
* 8414 1
* 747 59
= 8415 8416
all 8417
spec 86 569 968
spec 8418 356 8419
spec 8413 1618 8420
subst 8410 8398 8036 8421 8408
subst 8396 8398 7855 8409 8422
refl 8036
law 8424
subst 8395 8036 7855 8423 8425
refl 7856
law 8427
subst 8394 7855 8036 8426 8428
subst 8040 1618 8035 8392 8429
* 7888 1
* 2202 8431
* 8041 8403
= 8432 8433
* 2248 59
* 747 1
* 625 8436
= 8435 8437
all 8438
* 3914 59
* 1038 70
= 8440 8441
all 8442
all 8443
spec 412 168 968
spec 8444 569 8445
spec 8439 7897 8446
spec 8434 7898 8447
subst 8034 8037 7856 8430 8448
refl 7919
law 8450
subst 8033 7919 7856 8449 8451
refl 7913
law 8453
subst 8032 7856 7919 8452 8454
subst 7918 7921 7904 8030 8455
+ 7910 1
= 7911 8457
refl 7909
law 8459
subst 8458 7854 7857 968 8460
subst 7912 7913 7904 8456 8461
+ 7890 1
* 3313 8463
+ 7910 8008
= 8464 8465
* 7878 8
+ 7879 8014
= 8467 8468
all 8469
spec 74 1619 968
spec 8470 7899 8471
spec 8466 1 8472
subst 7907 7909 7904 8462 8473
mp 7905 7906 8474
intro 8475
mp 7896 7901 8476
intro 8477
mp 7887 968 8478
intro 8479
gen 8480
mp 7860 7876 8481
intro 8482
dne 8483
mp 7853 968 8484
intro 8485
gen 8486
mp 7745 7844 8487
intro 8488
dne 8489
mp 7742 968 8490
intro 8491
gen 8492
mp 435 968 8493
intro 8494
dne 8495
intro 8496
intro 8497
intro 8498
intro 8499
gen 8500
gen 8501
gen 8502
gen 8503
mp 458 7732 8504
intro 8505
* 5802 69
= 8507 1
* 112 83
* 112 69
* 127 8510
= 8511 1
* 112 6135
* 146 148
= 1 8514
spec 8113 70 8114
refl 408
law 8517
subst 8515 408 8513 8516 8518
= 8511 5678
= 8510 1
* 17 148
= 1 8522
= 8522 1
= 8522 70
refl 6135
law 8526
subst 8525 70 1029 7294 8527
subst 8524 7675 7538 7696 8528
subst 8523 6135 7538 8529 8527
* 17 64
= 8083 1
* 1 69
= 8092 59
refl 8533
law 8535
subst 8534 69 5831 7443 8536
* 1029 5
spec 7286 5 7287
* 70 5
= 8104 1029
refl 8540
law 8542
subst 8541 70 1029 7294 8543
= 1 8104
spec 7269 5 7299
subst 8545 8540 8531 8546 8543
subst 8532 8540 8538 8544 8547
subst 8532 8538 8533 8539 8548
subst 8532 8533 7538 8537 8549
= 8510 311
refl 83
law 8552
subst 8551 59 64 7262 8553
subst 8521 8531 7538 8550 8554
subst 8521 7538 6135 8530 8555
refl 8509
law 8557
subst 8520 83 6135 8556 8558
subst 8512 8513 408 8519 8559
spec 6538 59 6541
subst 8508 8509 408 8560 8561
gen 8562
gen 8563
gen 8564
gen 8565
mp 413 8506 8566
intro 8567
spec 395 1 968
mp 302 8569 968
* 168 1
* 17 7168
s 8572
= 8571 8573
imp 8574 89
all 8575
imp 8576 89
s 59
* 6 8578
= 8579 399
spec 8575 8578 968
s 64
* 193 8582
* 1 1
* 1 8584
s 8585
= 8583 8586
subst 1889 5 193 968 1891
* 6 5
s 8589
* 1873 8590
= 8591 1
+ 8584 8585
+ 8584 8593
+ 8584 8594
+ 1 8595
+ 1 8596
+ 1 8597
+ 51 8598
+ 51 8599
* 193 193
* 193 8601
s 8602
* 6 6
* 6 8604
s 8605
= 1 8606
= 8606 1
+ 8599 51
+ 397 398
+ 397 8610
+ 397 8611
+ 5 8612
+ 5 8613
+ 5 8614
+ 51 8615
+ 8616 51
= 8617 1
+ 8598 51
+ 51 8619
+ 8615 51
+ 51 8621
= 8622 289
= 8621 1
+ 51 8597
+ 1 8625
spec 6667 8597 6669
+ 8597 51
+ 1 8628
+ 8614 51
+ 5 8630
= 8631 8
= 8630 1
+ 51 8596
+ 1 8634
spec 6667 8596 6669
+ 8596 51
+ 1 8637
+ 8613 51
+ 5 8639
= 8640 8
= 8639 1
+ 51 8595
+ 1 8643
spec 6667 8595 6669
+ 8595 51
+ 1 8646
+ 8612 51
+ 5 8648
= 8649 8
= 8648 1
+ 51 8594
+ 8584 8652
+ 397 289
+ 397 1
+ 51 8655
= 8654 8656
+ 7168 8
+ 7168 1
+ 5 8659
= 8658 8660
all 8661
spec 34 8584 968
spec 8662 51 8663
spec 8657 8594 8664
+ 8594 51
+ 8584 8666
+ 8611 51
+ 397 8668
= 8669 8655
= 8668 1
+ 51 8593
+ 8584 8672
spec 8657 8593 8664
+ 8593 51
+ 8584 8675
+ 8610 51
+ 397 8677
= 8678 8655
= 8677 1
+ 51 8585
+ 8584 8681
spec 8657 8585 8664
+ 8585 51
+ 8584 8684
+ 398 51
+ 397 8686
= 8687 8655
+ 398 1
+ 1 398
= 8689 8690
spec 15 8585 968
spec 8691 51 8692
refl 8685
law 8694
subst 8688 8684 8681 8693 8695
+ 8610 1
+ 397 8689
= 8697 8698
+ 7168 5
+ 8700 1
= 8701 8658
all 8702
spec 23 8584 968
spec 8703 8585 8704
spec 8699 51 8705
subst 8680 8685 8682 8696 8706
subst 8680 8682 8672 8683 8707
refl 8676
law 8709
subst 8679 8675 8672 8708 8710
+ 8611 1
+ 397 8697
= 8712 8713
spec 8703 8593 8704
spec 8714 51 8715
subst 8671 8676 8673 8711 8716
subst 8671 8673 8652 8674 8717
refl 8667
law 8719
subst 8670 8666 8652 8718 8720
+ 8612 1
+ 397 8712
= 8722 8723
spec 8703 8594 8704
spec 8724 51 8725
subst 8651 8667 8653 8721 8726
subst 8651 8653 8643 8665 8727
refl 8647
law 8729
subst 8650 8646 8643 8728 8730
+ 8613 1
+ 5 8722
= 8732 8733
spec 22 8595 5115
spec 8734 51 8735
subst 8642 8647 8644 8731 8736
subst 8642 8644 8634 8645 8737
refl 8638
law 8739
subst 8641 8637 8634 8738 8740
+ 8614 1
+ 5 8732
= 8742 8743
spec 22 8596 5115
spec 8744 51 8745
subst 8633 8638 8635 8741 8746
subst 8633 8635 8625 8636 8747
refl 8629
law 8749
subst 8632 8628 8625 8748 8750
+ 8615 1
+ 5 8742
= 8752 8753
spec 22 8597 5115
spec 8754 51 8755
subst 8624 8629 8626 8751 8756
subst 8624 8626 8599 8627 8757
refl 8620
law 8759
subst 8623 8619 8599 8758 8760
+ 8616 1
+ 51 8752
= 8762 8763
spec 7217 8598 7218
spec 8764 51 8765
subst 8618 8620 8600 8761 8766
s 8599
= 1 8617
+ 8599 0
s 8770
+ 8616 0
s 8772
= 8773 193
add0 8599
law 8775
refl 8771
law 8777
subst 8774 8770 8599 8776 8778
addS 8599 0
law 8780
subst 8618 8771 8768 8779 8781
refl 8609
law 8783
subst 8769 8609 8768 8782 8784
= 8606 193
= 8605 1
+ 1 8584
+ 1 8788
+ 51 8789
* 289 8790
+ 5 397
+ 5 8792
+ 51 8793
* 5334 8794
= 8795 1
+ 1 8594
+ 8790 8797
+ 5 8611
+ 8794 8799
= 8800 1
+ 8789 8797
+ 51 8802
+ 8793 8799
+ 51 8804
= 8805 289
= 8804 1
+ 8788 8797
+ 1 8808
+ 8792 8799
+ 5 8810
= 8811 8
= 8810 1
+ 8584 8797
+ 1 8814
+ 397 8799
+ 5 8816
= 8817 8
+ 397 8
+ 5 8655
= 8819 8820
spec 8662 1 8663
spec 8821 8594 8822
refl 8815
law 8824
subst 8818 8814 8596 8823 8825
+ 8792 1
= 8827 8820
spec 22 8584 5115
spec 8828 8797 8829
subst 8813 8815 8597 8826 8830
refl 8809
law 8832
subst 8812 8808 8597 8831 8833
+ 8793 1
+ 5 8827
= 8835 8836
spec 22 8788 5115
spec 8837 8797 8838
subst 8807 8809 8598 8834 8839
refl 8803
law 8841
subst 8806 8802 8598 8840 8842
+ 8794 1
+ 51 8835
= 8844 8845
spec 7217 8789 7218
spec 8846 8797 8847
subst 8801 8803 8599 8843 8848
* 51 8790
* 1 8790
+ 8850 8851
* 51 8794
* 5 8794
+ 8853 8854
= 8855 1
+ 8790 8851
+ 8794 8854
= 8858 8844
= 8854 1
* 1 8789
+ 52 8861
* 5 8793
+ 5166 8863
= 8864 1
+ 1 8861
+ 5 8863
= 8867 8
= 8863 1
* 1 8788
+ 8584 8870
* 5 8792
+ 397 8872
= 8873 8655
* 5 8
+ 397 59
= 8875 8876
spec 73 1 5220
spec 8877 8584 8878
refl 8871
law 8880
subst 8874 8870 8593 8879 8881
spec 8877 8788 8878
subst 8869 8871 8594 8882 8883
refl 8866
law 8885
subst 8868 8861 8594 8884 8886
+ 1 8863
= 8864 8888
refl 8862
law 8890
subst 8889 52 1 5228 8891
subst 8865 8866 8797 8887 8892
spec 5235 8789 5236
subst 8860 8862 8797 8893 8894
refl 8857
law 8896
subst 8859 8851 8797 8895 8897
+ 1 8854
= 8855 8899
= 8853 1
* 51 8789
+ 7342 8902
* 51 8793
+ 7342 8904
= 8905 1
+ 51 8902
+ 51 8904
= 8908 289
= 8904 1
* 51 8788
+ 55 8911
* 51 8792
+ 218 8913
= 8914 1
+ 1 8911
+ 5 8913
= 8917 8
= 8913 1
* 51 8584
+ 55 8920
* 51 397
+ 218 8922
= 8923 1
+ 1 8920
+ 5 8922
= 8926 8
spec 56 8584 968
refl 8925
law 8929
subst 8927 8920 8584 8928 8930
+ 1 8922
= 8923 8932
refl 8921
law 8934
subst 8933 55 1 5737 8935
subst 8924 8925 8788 8931 8936
spec 6635 1 6636
spec 6634 8584 8938
subst 8919 8921 8788 8937 8939
refl 8916
law 8941
subst 8918 8911 8788 8940 8942
+ 1 8913
= 8914 8944
refl 8912
law 8946
subst 8945 55 1 5737 8947
subst 8915 8916 8789 8943 8948
spec 6634 8788 8938
subst 8910 8912 8789 8949 8950
refl 8907
law 8952
subst 8909 8902 8789 8951 8953
+ 1 8904
= 8905 8955
refl 8903
law 8957
subst 8956 7342 51 7357 8958
subst 8906 8907 8790 8954 8959
spec 7364 8789 7365
subst 8901 8903 8790 8960 8961
refl 8852
law 8963
subst 8900 8850 8790 8962 8964
subst 8856 8857 8798 8898 8965
spec 5338 1 5339
spec 5337 8790 8967
subst 8796 8852 8798 8966 8968
subst 8796 8798 8599 8849 8969
* 289 8601
* 5334 8604
= 8972 5335
= 8604 1
* 289 289
* 5334 5334
= 8976 1
+ 289 8788
spec 7216 8788 7810
* 1 289
+ 7362 8980
* 51 5334
* 5 5334
+ 8982 8983
= 8984 1
+ 289 8980
+ 5334 8983
= 8987 7215
= 8983 1
+ 52 8584
+ 5166 397
+ 1 397
= 8991 8992
refl 8990
law 8994
subst 8993 52 1 5228 8995
spec 5235 1 5236
subst 8989 8990 8788 8996 8997
refl 8986
law 8999
subst 8988 8980 8788 8998 9000
+ 1 8983
= 8984 9002
= 8982 1
+ 7342 218
= 9005 1
+ 51 55
+ 51 218
= 9008 289
refl 9007
law 9010
subst 9009 55 1 5737 9011
+ 1 218
= 9005 9013
refl 7363
law 9015
subst 9014 7342 51 7357 9016
subst 9006 9007 289 9012 9017
spec 7364 1 7365
subst 9004 7363 289 9018 9019
refl 8981
law 9021
subst 9003 7362 289 9020 9022
subst 8985 8986 8978 9001 9023
spec 5337 289 8967
subst 8977 8981 8978 9024 9025
subst 8977 8978 8790 8979 9026
* 289 193
* 5334 6
= 9029 5335
refl 9028
law 9031
subst 9030 193 289 7833 9032
* 1 6
= 8604 9034
refl 8601
law 9036
subst 9035 193 289 7833 9037
subst 8974 9028 8975 9033 9038
subst 8974 8975 8790 9027 9039
refl 8971
law 9041
subst 8973 8601 8790 9040 9042
* 1 8604
= 8605 9044
refl 8602
law 9046
subst 9045 193 289 7833 9047
subst 8787 8971 8791 9043 9048
subst 8787 8791 8599 8970 9049
refl 8603
law 9051
subst 8786 8602 8599 9050 9052
subst 8608 8768 8609 8785 9053
subst 8608 8609 8600 8767 9054
subst 8607 8603 8600 9055 9052
+ 51 289
+ 51 8788
* 9057 9058
+ 51 5334
+ 51 8792
* 9060 9061
= 9062 1
+ 1 8797
+ 51 9064
+ 9058 9065
+ 5 8799
+ 51 9067
+ 9061 9068
= 9069 1
+ 8788 9065
+ 51 9071
+ 8792 9068
+ 51 9073
= 9074 289
= 9073 1
+ 8584 9065
+ 1 9077
+ 397 9068
+ 5 9079
= 9080 8
= 9079 1
+ 8584 9064
+ 51 9083
+ 397 9067
+ 51 9085
= 9086 289
= 9085 1
spec 8821 8797 8822
subst 9088 8815 8597 8826 9089
refl 9084
law 9091
subst 9087 9083 8597 9090 9092
spec 8657 9064 8664
subst 9082 9084 8625 9093 9094
refl 9078
law 9096
subst 9081 9077 8625 9095 9097
spec 8828 9065 8829
subst 9076 9078 8626 9098 9099
subst 9076 8626 8599 8627 9100
refl 9072
law 9102
subst 9075 9071 8599 9101 9103
+ 9061 1
+ 51 8827
= 9105 9106
spec 7217 8788 7218
spec 9107 9065 9108
subst 9070 9072 8600 9104 9109
* 51 9058
* 289 9058
+ 9111 9112
* 51 9061
* 5334 9061
+ 9114 9115
= 9116 1
+ 9058 9112
+ 9061 9115
= 9119 9105
= 9115 1
+ 1 8593
+ 9058 9122
+ 5 8610
+ 9061 9124
= 9125 1
+ 8788 9122
+ 51 9127
+ 8792 9124
+ 51 9129
= 9130 289
= 9129 1
+ 8584 9122
+ 1 9133
+ 397 9124
+ 5 9135
= 9136 8
spec 8821 8593 8822
refl 9134
law 9139
subst 9137 9133 8797 9138 9140
spec 8828 9122 8829
subst 9132 9134 9064 9141 9142
refl 9128
law 9144
subst 9131 9127 9064 9143 9145
spec 9107 9122 9108
subst 9126 9128 9065 9146 9147
* 1 9058
+ 9111 9149
* 5 9061
+ 9114 9151
= 9152 1
+ 9058 9149
+ 9061 9151
= 9155 9105
= 9151 1
+ 52 8870
+ 5166 8872
= 9159 1
+ 1 8870
+ 5 8872
= 9162 8
refl 9161
law 9164
subst 9163 8870 8593 8879 9165
+ 1 8872
= 9159 9167
refl 9158
law 9169
subst 9168 52 1 5228 9170
subst 9160 9161 9122 9166 9171
spec 5235 8788 5236
subst 9157 9158 9122 9172 9173
refl 9154
law 9175
subst 9156 9149 9122 9174 9176
+ 1 9151
= 9152 9178
= 9114 1
+ 7342 8911
+ 7342 8913
= 9182 1
+ 51 8911
+ 51 8913
= 9185 289
refl 9184
law 9187
subst 9186 8911 8788 8940 9188
= 9182 8944
refl 9181
law 9191
subst 9190 7342 51 7357 9192
subst 9183 9184 9058 9189 9193
spec 7364 8788 7365
subst 9180 9181 9058 9194 9195
refl 9150
law 9197
subst 9179 9111 9058 9196 9198
subst 9153 9154 9123 9177 9199
spec 5337 9058 8967
subst 9121 9150 9123 9200 9201
subst 9121 9123 9065 9148 9202
refl 9118
law 9204
subst 9120 9112 9065 9203 9205
+ 1 9115
= 9116 9207
refl 9113
law 9209
subst 9208 9111 9058 9196 9210
subst 9117 9118 9066 9206 9211
* 9060 1
+ 55 5335
= 9213 9214
spec 5338 289 5339
spec 9215 9058 9216
subst 9063 9113 9066 9212 9217
subst 9063 9066 8600 9110 9218
* 193 1
s 9220
* 9057 9221
* 9060 8590
= 9223 9213
= 8590 1
+ 8788 51
+ 8792 51
= 9227 1
+ 51 8584
+ 1 9229
spec 6667 8584 6669
+ 8584 51
+ 1 9232
+ 397 51
+ 5 9234
= 9235 8
= 8655 8992
spec 15 8584 968
spec 9237 51 9238
refl 9233
law 9240
subst 9236 9232 9229 9239 9241
spec 8828 51 8829
subst 9228 9233 9230 9242 9243
subst 9228 9230 9058 9231 9244
s 8788
= 1 9227
+ 8788 0
s 9248
+ 8792 0
s 9250
= 9251 193
add0 8788
law 9253
refl 9249
law 9255
subst 9252 9248 8788 9254 9256
addS 8788 0
law 9258
subst 9228 9249 9246 9257 9259
refl 9226
law 9261
subst 9247 9226 9246 9260 9262
= 8590 193
= 8589 1
* 289 1
* 5334 5
= 9267 1
+ 55 8584
+ 218 397
= 9270 8992
refl 9269
law 9272
subst 9271 55 1 5737 9273
spec 5337 1 8967
subst 9268 9269 8788 9274 9275
= 8589 64
refl 9220
law 9278
subst 9277 193 289 7833 9279
subst 9265 9266 8788 9276 9280
refl 9221
law 9282
subst 9264 9220 8788 9281 9283
subst 9225 9246 9226 9263 9284
subst 9225 9226 9058 9245 9285
refl 9222
law 9287
subst 9224 9221 9058 9286 9288
* 1 8590
= 8591 9290
s 193
= 1873 1
+ 289 51
+ 5334 51
= 9295 1
+ 51 7814
+ 51 7782
= 9298 289
refl 9297
law 9300
subst 9299 7814 289 7816 9301
spec 7216 51 7810
subst 9296 9297 9057 9302 9303
s 289
= 1 9295
+ 289 0
s 9307
+ 5334 0
s 9309
= 9310 193
add0 289
law 9312
refl 9308
law 9314
subst 9311 9307 289 9313 9315
addS 289 0
law 9317
subst 9296 9308 9305 9316 9318
refl 9294
law 9320
subst 9306 9294 9305 9319 9321
= 1873 193
refl 9292
law 9324
subst 9323 193 289 7833 9325
subst 9293 9305 9294 9322 9326
subst 9293 9294 9057 9304 9327
* 9292 9221
refl 9329
law 9330
subst 9291 9292 9057 9328 9331
subst 8592 9222 9059 9289 9332
subst 8592 9059 8600 9219 9333
subst 8592 8600 8603 9056 9334
subst 8587 193 5 8588 9335
mp 8580 8581 9336
intro 9337
mp 8577 968 9338
intro 9339
gen 9340
mp 196 8570 9341
intro 9342
dne 9343
intro 9344
gen 9345
mp 405 8568 9346
intro 9347
spec 198 1 968
= 0 1
imp 9350 89
imp 302 9351
spec 189 0 968
spec 9352 1 9353
mp 302 9354 968
subst 3922 1 0 968 4045
mp 9350 9355 9356
intro 9357
mp 192 9349 9358
intro 9359
gen 9360
mp 396 9348 9361
intro 9362
imp 383 89
all 9364
= 3707 17
imp 9366 89
all 9367
imp 9368 89
imp 9369 89
imp 673 9370
imp 9371 89
imp 9372 89
all 9373
imp 9374 89
* 193 5
spec 373 9376 968
spec 9375 17 9377
imp 681 89
all 9379
imp 9380 89
spec 9379 1 968
imp 3714 681
* 438 1
+ 9384 5
= 9385 569
imp 9386 89
all 9387
imp 9388 89
imp 9389 89
imp 1241 9390
imp 9391 89
imp 9392 1250
all 9393
= 376 576
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
imp 242 9399
imp 9400 89
= 576 244
imp 9402 89
all 9403
imp 9404 89
imp 9405 89
imp 242 9406
imp 9407 89
imp 9401 9408
all 9409
all 9410
spec 387 112 968
spec 9411 17 9412
spec 9394 5 9413
spec 9383 1 9414
mp 383 9415 968
mp 251 9382 9416
intro 9417
mp 9381 968 9418
intro 9419
gen 9420
mp 9365 9378 9421
intro 9422
dne 9423
gen 9424
gen 9425
gen 9426
mp 394 9363 9427
intro 9428
mp 382 968 3853
intro 9430
dne 9431
mp 242 968 9432
mp 380 968 968
intro 9434
intro 9435
mp 382 968 9436
intro 9437
dne 9438
spec 521 1 968
= 252 1
= 1 3866
subst 9442 376 127 968 3877
subst 9441 376 244 3878 9443
mp 245 9440 9444
intro 9445
mp 523 968 9446
intro 9447
gen 9448
mp 379 9439 9449
intro 9450
dne 9451
mp 248 9433 9452
intro 9453
intro 9454
gen 9455
gen 9456
gen 9457
gen 9458
mp 388 9429 9459
intro 9460
= 362 168
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
imp 360 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 372 9471
all 9472
= 7 168
imp 9474 89
all 9475
imp 9476 89
+ 8571 5
= 9478 0
imp 9479 89
all 9480
imp 9481 89
imp 9482 89
imp 9477 9483
imp 9484 89
imp 9485 89
all 9486
imp 9487 89
ind 372
+ 58 0
= 9490 0
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
imp 293 9495
imp 9496 89
spec 9486 0 968
mp 293 968 7747
* 193 0
+ 9500 0
= 9501 0
spec 9492 0 968
* 6 0
+ 9504 0
= 9505 1
mul0 193
law 9507
add0 9500
law 9509
subst 9506 9500 0 9508 9510
mp 9502 9503 9511
intro 9512
mp 9494 9499 9513
intro 9514
mp 9497 9498 9515
intro 9516
mp 9488 9489 9517
+ 628 5
= 9519 356
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
imp 6836 9524
imp 9525 89
imp 9526 89
all 9527
imp 9528 89
mp 366 968 968
intro 9530
intro 9531
mp 368 968 9532
intro 9533
dne 9534
+ 3918 5
= 9536 618
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
imp 6927 9541
imp 9542 89
imp 9543 89
all 9544
imp 9545 89
= 6 356
imp 9547 89
= 1552 618
imp 9549 89
all 9550
imp 9551 89
+ 628 168
= 9553 356
imp 9554 89
all 9555
imp 9556 89
imp 9557 89
imp 9552 9558
imp 9559 89
spec 9544 6 968
imp 7781 89
= 1558 5
imp 9563 89
all 9564
imp 9565 89
imp 9562 9566
imp 1604 9567
spec 210 6 968
spec 9568 356 9569
mp 3015 9570 968
mp 9548 9571 968
mp 9552 968 9572
+ 361 6
= 9574 168
spec 9555 1 968
+ 625 168
= 9577 1
s 362
s 3900
= 9580 193
refl 9579
law 9582
subst 9581 362 17 968 9583
addS 361 5
law 9585
subst 9578 9579 168 9584 9586
mp 9575 9576 9587
intro 9588
mp 9557 9573 9589
intro 9590
mp 9560 9561 9591
intro 9592
mp 9546 968 9593
intro 9594
+ 628 0
= 9596 356
imp 9597 89
all 9598
imp 9599 89
imp 9600 89
imp 4682 9601
imp 9602 89
spec 9544 0 968
spec 293 112 968
mp 4682 968 9605
* 356 193
+ 9607 0
= 9608 168
spec 9598 193 968
+ 4350 0
= 9611 1
+ 361 356
= 4191 1
+ 64 1
+ 64 168
= 9615 9616
= 1 618
= 1 168
refl 6
law 9620
subst 9619 6 356 968 9621
refl 356
law 9623
subst 9618 356 6 9622 9624
+ 58 6
refl 9626
law 9627
subst 9617 6 356 9625 9628
subst 9614 9574 168 9587 9629
mulS 356 1
law 9631
add0 9607
law 9633
subst 9612 9607 9613 9632 9634
subst 9612 9613 168 9630 9635
mp 9609 9610 9636
intro 9637
mp 9600 9606 9638
intro 9639
mp 9603 9604 9640
intro 9641
mp 9546 968 9642
intro 9643
mp 9548 9595 9644
intro 9645
dne 9646
mp 9546 968 9647
intro 9648
gen 9649
mp 365 9535 9650
intro 9651
dne 9652
intro 9653
mp 368 968 4080
intro 9655
dne 9656
mp 360 9654 9657
mp 9529 968 9658
intro 9659
gen 9660
mp 371 968 9661
intro 9662
dne 9663
intro 9664
gen 9665
mp 9473 9518 9666
gen 9667
mp 374 9461 9668
intro 9669
= 8 356
imp 9671 89
all 9672
imp 9673 89
imp 9674 341
imp 302 9675
all 9676
imp 9677 345
imp 9678 89
imp 9679 89
imp 302 9680
imp 9681 89
imp 9682 89
all 9683
imp 9684 89
imp 353 9685
all 9686
= 8 0
imp 9688 89
all 9689
imp 9690 89
imp 9691 341
imp 302 9692
all 9693
imp 9694 200
imp 9695 89
imp 9696 89
imp 302 9697
imp 9698 89
imp 9699 89
all 9700
imp 9701 89
ind 353
= 59 168
imp 9704 89
all 9705
imp 9706 89
imp 9691 9707
imp 302 9708
all 9709
imp 102 89
imp 9710 9711
imp 9712 89
imp 9713 89
imp 293 9714
imp 9715 89
spec 9700 193 968
= 289 0
imp 9718 89
all 9719
imp 9720 89
spec 181 0 968
imp 108 302
imp 298 9723
all 9724
spec 125 51 968
spec 9725 1 9726
spec 9724 0 9727
mp 302 9728 968
mp 9691 9729 968
mp 9721 9722 9730
intro 9731
dne 9732
intro 9733
intro 9734
gen 9735
mp 9710 968 9736
mp 102 9737 3689
intro 9738
mp 9713 9499 9739
intro 9740
mp 9716 9717 9741
intro 9742
mp 9702 9703 9743
= 8 618
imp 9745 89
all 9746
imp 9747 89
imp 9748 341
imp 302 9749
all 9750
imp 692 89
imp 9751 9752
imp 9753 89
imp 9754 89
imp 302 9755
imp 9756 89
imp 9757 89
all 9758
imp 9759 89
* 5 168
= 289 9761
imp 9762 89
all 9763
imp 9764 89
* 17 356
= 59 9766
imp 9767 89
all 9768
imp 9769 89
imp 9674 9770
imp 302 9771
all 9772
= 113 9761
imp 9774 89
all 9775
imp 9776 89
imp 9777 89
imp 9773 9778
imp 9779 89
imp 9780 89
imp 9765 9781
imp 9782 89
spec 9758 9034 968
= 289 168
imp 9785 89
all 9786
imp 9787 89
spec 309 1 968
spec 308 6 9789
mp 302 9790 968
spec 293 5 968
mp 9788 9791 9792
mp 9765 968 9793
imp 9619 89
= 70 112
imp 9796 89
all 9797
imp 9798 89
= 70 148
imp 9800 89
all 9801
imp 9802 89
imp 9799 9803
spec 322 1 968
spec 321 5 9805
spec 9804 168 9806
imp 421 473
imp 302 9808
spec 9809 1 968
mp 302 9810 968
spec 324 17 7050
spec 209 168 4456
mp 9674 9813 968
mp 9795 9814 968
mp 360 9812 9815
mp 337 9811 9816
mp 341 9807 9817
mp 9770 968 9818
intro 9819
= 64 9761
spec 9768 5 968
= 1029 9766
subst 3922 1 168 968 4045
* 1 356
= 361 9825
spec 66 168 968
spec 9826 5 9827
subst 9823 168 1 9824 9828
mp 9821 9822 9829
intro 9830
mp 9770 968 9831
intro 9832
mp 9795 9820 9833
intro 9834
dne 9835
intro 9836
intro 9837
gen 9838
mp 9773 968 9839
= 8 9761
imp 9841 89
all 9842
imp 9843 89
spec 2789 1 2790
spec 4623 9034 9845
mp 121 9846 968
spec 332 1 968
spec 331 6 9848
mp 9788 9849 9792
mp 9844 9847 9850
mp 9777 9840 9851
intro 9852
mp 9780 9794 9853
intro 9854
mp 9783 9784 9855
intro 9856
intro 9857
mp 121 968 968
intro 9859
intro 9860
mp 346 968 9861
intro 9862
dne 9863
mp 121 9858 9864
intro 9865
mp 344 968 968
intro 9867
intro 9868
mp 346 968 9869
intro 9870
dne 9871
mp 344 9866 9872
intro 9873
mp 347 968 968
intro 9875
intro 9876
mp 349 968 9877
intro 9878
dne 9879
mp 347 9874 9880
intro 9881
mp 349 968 2972
intro 9883
dne 9884
mp 302 9882 9885
intro 9886
mp 350 9887 968
mp 9760 968 9888
intro 9889
gen 9890
mp 352 968 9891
intro 9892
dne 9893
intro 9894
gen 9895
mp 9687 9744 9896
gen 9897
mp 355 9670 9898
intro 9899
+ 5169 1
= 9901 69
imp 9902 89
all 9903
imp 9904 89
= 25 5169
imp 9906 89
all 9907
imp 9908 89
= 113 6019
imp 9910 89
all 9911
imp 9912 89
+ 6019 1
= 9914 5
imp 9915 89
all 9916
imp 9917 89
imp 9918 121
imp 9913 9919
spec 4624 5166 4625
spec 9920 59 9921
= 5 5166
spec 4463 5166 4464
= 1 5169
refl 5166
law 9926
subst 9925 5166 5 5192 9927
mp 9923 9924 9928
mp 9909 9922 9929
= 9914 148
imp 9931 89
all 9932
imp 9933 89
imp 302 9934
imp 6858 9935
= 147 6030
imp 9937 89
all 9938
imp 9939 89
imp 108 9940
imp 4674 9941
all 9942
= 2504 112
imp 9944 89
all 9945
imp 9946 89
* 252 17
+ 9948 1
= 9949 148
imp 9950 89
all 9951
imp 9952 89
imp 108 9953
imp 9947 9954
all 9955
all 9956
spec 157 5 968
spec 9957 5 9958
spec 9943 51 9959
spec 9936 1 9960
mp 3007 9961 3009
mp 302 9962 968
mp 9905 9930 9963
intro 9964
gen 9965
gen 9966
mp 333 9900 9967
intro 9968
+ 7784 1
= 9970 7782
imp 9971 89
all 9972
imp 9973 89
= 5898 18
imp 9975 89
all 9976
imp 9977 89
imp 9978 4621
all 9979
spec 166 5 968
spec 9980 1 9981
spec 164 51 9982
= 169 7782
imp 9984 89
all 9985
imp 9986 89
= 9970 168
imp 9988 89
all 9989
imp 9990 89
+ 6182 1
= 9992 356
imp 9993 89
all 9994
imp 9995 89
= 9992 5
imp 9997 89
all 9998
imp 9999 89
imp 1604 10000
imp 9996 10001
+ 5347 1
= 10003 17
imp 10004 89
all 10005
imp 10006 89
= 10003 5
imp 10008 89
all 10009
imp 10010 89
imp 108 10011
imp 10007 10012
all 10013
spec 125 7782 968
spec 10014 6 10015
spec 10002 7814 10016
= 7782 6
imp 7786 10000
spec 110 7782 968
spec 10019 6 10020
subst 9619 6 5334 7803 9621
subst 7786 5334 6 10022 7783
mp 10018 10021 10023
mp 9991 10017 10024
= 7 7782
imp 10026 89
all 10027
imp 10028 89
= 722 168
imp 10030 89
all 10031
imp 10032 89
imp 186 1604
imp 10033 10034
spec 3070 193 3071
spec 10035 7814 10036
mp 173 10037 968
= 193 7814
imp 7813 186
spec 110 193 968
spec 10040 7814 10041
subst 7817 7814 289 7816 7831
subst 7813 289 7814 10043 7833
mp 10039 10042 10044
mp 10029 10038 10045
mp 9987 10025 10046
mp 9974 9983 10047
intro 10048
gen 10049
gen 10050
mp 326 9969 10051
intro 10052
= 5678 406
imp 10054 89
all 10055
imp 10056 89
* 112 64
= 10058 69
spec 10055 64 968
* 127 5831
= 10061 1
* 311 5
* 6030 17
= 10064 1029
refl 10063
law 10066
subst 10065 311 17 968 10067
= 1 10064
spec 6539 1 6540
spec 6065 5 10070
subst 10069 10063 10058 10071 10067
subst 10062 10063 69 10068 10072
mp 10059 10060 10073
intro 10074
mp 10057 968 10075
intro 10076
gen 10077
mp 314 968 10078
intro 10079
dne 10080
intro 10081
gen 10082
gen 10083
gen 10084
mp 323 10053 10085
intro 10086
+ 7342 1
= 10088 69
imp 10089 89
all 10090
imp 10091 89
= 289 7342
imp 10093 89
all 10094
imp 10095 89
= 10088 5
imp 10097 89
all 10098
imp 10099 89
imp 10100 302
imp 10096 10101
spec 9725 7342 9726
spec 10102 59 10103
= 51 7342
= 51 1
imp 10106 302
spec 110 51 968
spec 10107 7342 10108
= 1 7342
refl 7342
law 10111
subst 10110 7342 51 7357 10112
mp 10105 10109 10113
mp 10096 10104 10114
= 10088 148
imp 10116 89
all 10117
imp 10118 89
imp 302 10119
imp 550 10120
= 4693 6030
imp 10122 89
all 10123
imp 10124 89
imp 108 10125
imp 417 10126
all 10127
spec 4708 5 4709
spec 10128 51 10129
spec 10121 1 10130
mp 298 10131 968
mp 302 10132 968
mp 10092 10115 10133
intro 10134
intro 10135
gen 10136
gen 10137
mp 310 10087 10138
intro 10139
imp 97 293
spec 175 0 968
spec 10141 1 10142
mp 97 10143 6818
gen 10144
mp 294 10140 10145
intro 10146
= 51 225
imp 10148 89
all 10149
imp 10150 89
imp 10151 89
imp 223 10152
imp 10153 89
= 51 244
imp 10155 89
all 10156
imp 10157 89
imp 10158 89
imp 242 10159
imp 10160 89
s 6327
+ 10162 1
= 10163 258
imp 10164 89
all 10165
imp 10166 89
+ 263 6327
= 51 10168
imp 10169 89
all 10170
imp 10171 89
imp 10172 89
imp 10167 10173
imp 10174 89
imp 10161 10175
imp 236 10176
all 10177
all 10178
imp 10154 89
imp 10179 10180
imp 10181 89
imp 10182 89
imp 10154 10183
imp 10184 89
imp 10185 89
all 10186
imp 10187 89
spec 285 51 968
s 7342
= 217 10190
imp 10191 89
all 10192
imp 10193 89
* 1 10190
+ 10195 51
= 51 10196
imp 10197 89
all 10198
imp 10199 89
imp 10200 89
imp 10194 10201
imp 10202 89
* 168 51
s 10204
= 7 10205
imp 10206 89
all 10207
imp 10208 89
* 1 10205
+ 10210 5
= 51 10211
imp 10212 89
all 10213
imp 10214 89
imp 10215 89
imp 10209 10216
imp 10217 89
s 5807
+ 10219 1
* 256 51
s 10221
= 10220 10222
imp 10223 89
all 10224
imp 10225 89
* 1 10222
+ 10227 5807
= 51 10228
imp 10229 89
all 10230
imp 10231 89
imp 10232 89
imp 10226 10233
imp 10234 89
imp 10218 10235
imp 236 10236
all 10237
all 10238
imp 10203 89
imp 10239 10240
imp 10241 89
imp 10242 89
imp 10203 10243
imp 10244 89
spec 10186 51 968
+ 216 0
= 10247 10190
spec 10192 0 968
= 10247 1
+ 51 51
= 1 10190
= 10190 1
= 1 10251
= 10251 1
+ 51 0
s 10256
= 10257 193
add0 51
law 10259
refl 10257
law 10261
subst 10258 10256 51 10260 10262
addS 51 0
law 10264
subst 10255 10257 216 10263 10265
refl 10251
law 10267
subst 10254 10251 216 10266 10268
= 10190 193
refl 10190
law 10271
subst 10270 7342 51 7357 10272
subst 10253 216 10251 10269 10273
subst 10252 10190 10251 10274 10272
+ 10251 0
add0 10251
law 10277
= 10247 7819
refl 10247
law 10280
subst 10279 216 10251 10269 10281
subst 10250 10276 10251 10278 10282
subst 10250 10251 10190 10275 10283
mp 10248 10249 10284
intro 10285
mp 10194 968 10286
* 0 10190
+ 10288 51
= 51 10289
spec 10198 0 968
= 1 10289
= 10289 1
+ 0 51
spec 3 51 968
= 10289 7814
= 10288 1
* 0 10251
spec 49 10251 968
= 10288 48
refl 10288
law 10301
subst 10300 10190 10251 10274 10302
subst 10297 10298 0 10299 10303
refl 10289
law 10305
subst 10296 10288 0 10304 10306
subst 10293 10294 51 10295 10307
subst 10292 10289 51 10308 10306
mp 10290 10291 10309
intro 10310
mp 10200 10287 10311
intro 10312
mp 10203 968 10313
mp 10239 968 3083
mp 10203 10315 10313
intro 10316
mp 10242 10314 10317
intro 10318
mp 10245 10246 10319
intro 10320
mp 10188 10189 10321
intro 10322
gen 10323
mp 288 10147 10324
intro 10325
spec 3070 1 3071
spec 6812 5 10327
spec 1854 1 1855
mp 108 10329 968
mp 187 10330 968
mp 186 10328 10331
mp 204 10332 968
mp 3052 3053 10333
intro 10334
dne 10335
intro 10336
intro 10337
gen 10338
gen 10339
mp 215 10326 10340
intro 10341
mp 192 9349 968
= 619 112
imp 10344 89
all 10345
imp 10346 89
spec 10345 1 968
+ 618 5
= 10349 1
= 1 133
refl 135
law 10352
subst 10351 135 17 968 10353
subst 4985 17 135 10354 4992
= 10349 128
+ 51 2796
+ 112 193
+ 127 6
= 1 10359
= 10359 1
+ 112 289
+ 127 5334
= 10363 1
+ 51 113
+ 51 2594
= 10366 289
spec 5571 1 5572
refl 10365
law 10369
subst 10367 113 2796 10368 10370
+ 127 289
+ 51 128
= 10372 10373
spec 5583 51 5584
spec 10374 1 10375
subst 10364 10365 10357 10371 10376
= 10359 128
refl 10358
law 10379
subst 10378 193 289 7833 10380
subst 10361 10362 10357 10377 10381
subst 10360 10358 10357 10382 10380
+ 5974 1
+ 5315 5
= 10385 1
+ 5315 1
= 10387 10373
spec 7217 112 7218
spec 10388 1 10389
subst 10386 10365 10357 10371 10390
= 10349 13
refl 722
law 10393
subst 10392 356 5974 6200 10394
subst 10350 10384 10357 10391 10395
subst 10350 10357 10358 10383 10396
subst 10356 193 5 8588 10397
subst 10350 135 17 10355 10398
mp 6807 10348 10399
intro 10400
mp 10347 968 10401
intro 10402
gen 10403
mp 196 10343 10404
intro 10405
dne 10406
mp 6810 968 10407
intro 10408
= 112 1
= 112 113
= 1 6186
refl 7789
law 10413
subst 10412 7789 17 8205 10414
subst 10411 0 1 9356 10415
subst 10410 25 5 968 10416
mp 37 968 10417
intro 10418
dne 10419
mp 6810 968 10420
intro 10421
mp 192 10409 10422
intro 10423
dne 10424
mp 6810 968 10425
intro 10426
gen 10427
mp 107 968 10428
intro 10429
dne 10430
intro 10431
intro 10432
gen 10433
gen 10434
mp 211 10342 10435
intro 10436
imp 186 89
= 8 168
imp 10439 89
all 10440
imp 10441 89
imp 10438 10442
all 10443
imp 206 10444
all 10445
imp 97 89
imp 10447 9691
all 10448
ind 206
mp 97 968 6818
intro 10451
dne 10452
intro 10453
gen 10454
mp 10449 10450 10455
= 25 356
imp 10457 89
all 10458
imp 10459 89
spec 175 1 968
spec 174 17 10461
imp 9752 421
spec 10463 1 968
= 619 6
imp 10465 89
all 10466
imp 10467 89
imp 692 10468
spec 175 17 968
spec 10469 1 10470
mp 121 10471 968
subst 3067 193 5 8588 10472
mp 6810 968 10473
intro 10474
mp 345 10464 10475
mp 337 10462 10476
subst 9748 193 5 8588 10477
mp 10460 968 10478
intro 10479
gen 10480
mp 196 10343 10481
intro 10482
dne 10483
mp 10442 968 10484
intro 10485
spec 97 6 968
subst 9674 0 1 9356 10487
mp 10442 968 10488
intro 10489
mp 192 10486 10490
intro 10491
dne 10492
intro 10493
gen 10494
intro 10495
gen 10496
mp 10446 10456 10497
mp 207 10437 10498
intro 10499
= 193 0
imp 10501 89
= 6 193
imp 10503 89
all 10504
imp 10505 89
imp 10502 10506
imp 198 10507
all 10508
= 0 0
imp 10510 89
= 0 193
imp 10512 89
all 10513
imp 10514 89
imp 10511 10515
ind 198
refl 0
law 10518
mp 10510 968 10519
intro 10520
dne 10521
intro 10522
mp 10516 10517 10523
= 193 193
spec 10504 1 968
refl 193
law 10527
mp 10525 10526 10528
intro 10529
intro 10530
intro 10531
gen 10532
mp 10509 10524 10533
mp 199 10500 10534
intro 10535
mp 186 10328 968
spec 110 1 968
spec 109 5 10538
subst 1889 5 1 968 1891
mp 3922 10539 10540
mp 204 10537 10541
mp 3052 3053 10542
intro 10543
intro 10544
gen 10545
gen 10546
mp 190 10536 10547
intro 10548
nz 1
law 10550
+ 5 193
= 10552 7787
+ 1 6
= 10554 7819
= 6 0
imp 10555 10556
+ 1 168
= 10558 13
= 168 5
imp 10559 10560
all 10561
spec 46 193 968
spec 10562 0 10563
spec 10557 5 10564
+ 17 6
= 10566 1
= 1 7789
refl 7787
law 10569
subst 10568 7787 5 7793 10570
subst 7765 5 7787 10571 968
+ 17 5334
= 10573 1
+ 17 289
= 10575 7775
spec 5425 51 5426
spec 10576 1 10577
subst 10574 6666 7762 7773 10578
= 10566 25
refl 10552
law 10581
subst 10580 193 289 7833 10582
subst 10567 6665 7762 10579 10583
subst 10567 7762 7 7808 10584
subst 10567 7 7787 10572 10585
mp 10553 10565 10586
mp 10501 10551 10587
mp 89 968 10588
intro 10589
gen 10590
mp 179 968 10591
intro 10592
dne 10593
intro 10594
gen 10595
mp 182 10549 10596
intro 10597
spec 10031 1 968
+ 356 5
= 10600 193
= 1 135
refl 25
law 10603
subst 10602 25 5 968 10604
subst 1889 5 25 10605 1891
= 10600 1
+ 51 42
s 25
s 135
= 1 10610
= 10610 1
+ 42 51
+ 5 112
+ 10614 51
= 10615 1
+ 1 7766
spec 6667 17 6669
+ 1 7784
+ 5 6182
= 10620 8
refl 10619
law 10622
subst 10621 7784 7766 8200 10623
+ 10614 1
= 10625 5423
spec 22 17 5115
spec 10626 51 10627
subst 10616 10619 10617 10624 10628
subst 10616 10617 10608 10618 10629
s 42
= 1 10615
+ 42 0
s 10633
+ 10614 0
s 10635
= 10636 193
add0 42
law 10638
refl 10634
law 10640
subst 10637 10633 42 10639 10641
addS 42 0
law 10643
subst 10616 10634 10631 10642 10644
refl 10613
law 10646
subst 10632 10613 10631 10645 10647
= 10610 193
spec 2797 1 2798
refl 10609
law 10651
subst 10649 25 42 10650 10652
subst 10612 10631 10613 10648 10653
subst 10612 10613 10608 10630 10654
subst 10611 10609 10608 10655 10652
+ 5974 5
= 10657 1
+ 51 135
= 10659 289
refl 7775
law 10661
subst 10660 25 42 10650 10662
= 10384 10365
spec 7217 17 7218
spec 10664 1 10665
subst 10658 7775 10608 10663 10666
= 10600 13
refl 169
law 10669
subst 10668 168 7766 8215 10670
subst 10607 7774 10608 10667 10671
subst 10607 10608 10609 10656 10672
subst 10601 25 5 10606 10673
mp 170 10599 10674
intro 10675
mp 10033 968 10676
intro 10677
gen 10678
mp 107 968 10679
intro 10680
dne 10681
intro 10682
gen 10683
gen 10684
mp 176 10598 10685
intro 10686
spec 130 1 968
+ 113 5
= 10689 18
= 5898 113
= 2594 112
imp 10691 10692
= 2443 8
= 2442 5
imp 10694 10695
all 10696
spec 40 113 968
spec 10697 17 10698
spec 10693 5 10699
+ 2594 17
= 10701 1
+ 1 10614
+ 133 5
= 1 10704
= 10704 1
+ 17 127
+ 10707 5
= 10708 1
+ 5 2796
spec 32 112 5441
+ 17 2594
= 10712 25
refl 5423
law 10714
subst 10713 113 2796 10368 10715
+ 10707 1
+ 17 128
= 10717 10718
spec 5072 112 5073
spec 10719 1 10720
subst 10709 5423 10710 10716 10721
subst 10709 10710 10703 10711 10722
= 10704 13
spec 5571 5 5572
refl 159
law 10726
subst 10724 135 10614 10725 10727
subst 10706 10625 10703 10723 10728
subst 10705 159 10703 10729 10727
+ 2796 5
+ 5 127
+ 10732 17
= 10733 1
+ 1 135
+ 5 133
= 10736 8
refl 10735
law 10738
subst 10737 135 10614 10725 10739
+ 10732 1
= 10741 5592
spec 22 112 5115
spec 10742 5 10743
subst 10734 10735 10703 10740 10744
= 10701 42
refl 10689
law 10747
subst 10746 113 2796 10368 10748
subst 10702 10731 10703 10745 10749
subst 10702 10703 159 10730 10750
subst 10702 159 18 968 10751
mp 10690 10700 10752
mp 114 10688 10753
intro 10754
mp 132 968 10755
intro 10756
gen 10757
mp 162 968 10758
intro 10759
dne 10760
intro 10761
gen 10762
gen 10763
gen 10764
mp 167 10687 10765
intro 10766
* 252 112
+ 10768 1
= 10769 146
imp 10770 89
all 10771
imp 10772 89
* 569 127
+ 10774 1
= 10775 10768
imp 10776 89
all 10777
imp 10778 89
+ 5807 5678
+ 10768 10780
= 10781 146
spec 10777 10780 968
+ 1297 64
+ 10774 10784
= 10785 6323
= 1 4954
refl 532
law 10788
subst 10787 532 127 968 10789
subst 3868 127 532 10790 3870
* 4954 5
+ 1297 10792
+ 10774 10793
* 4954 1
= 10794 10795
= 1 2594
refl 113
law 10798
subst 10797 113 17 968 10799
subst 4985 17 113 10800 4992
= 10794 1
+ 5807 854
+ 4998 10803
+ 64 10804
* 532 113
* 4954 2594
= 1 10807
= 10807 1
+ 5 252
* 10810 2796
+ 17 569
* 10812 10732
= 10813 1
+ 64 5807
+ 4998 854
+ 10815 10816
+ 5831 1297
+ 921 1172
+ 10818 10819
= 10820 1
+ 5807 10816
+ 64 10822
+ 1297 10819
+ 5831 10824
= 10825 5849
+ 1297 5042
+ 921 7202
= 10827 10828
spec 8259 4998 8260
spec 10829 854 10830
refl 10823
law 10832
subst 10826 10822 10804 10831 10833
+ 10818 1
+ 5831 7202
= 10835 10836
spec 5965 5807 5966
spec 10837 10816 10838
subst 10821 10823 10805 10834 10839
* 5 2796
* 252 2796
+ 10841 10842
* 17 10732
* 569 10732
+ 10844 10845
= 10846 1
+ 10815 10842
+ 10818 10845
= 10849 10835
= 10845 1
+ 5331 10768
+ 5651 10774
= 10853 1
+ 4998 10768
+ 921 10774
= 10856 5042
spec 5658 112 5659
refl 10855
law 10859
subst 10857 10768 854 10858 10860
+ 1 10774
= 10853 10862
refl 10852
law 10864
subst 10863 5331 4998 5660 10865
subst 10854 10855 10816 10861 10866
* 569 8
+ 5651 5657
= 10868 10869
* 576 8
* 576 5
+ 10872 8403
= 10871 10873
all 10874
spec 74 252 968
spec 10875 1 10876
spec 10870 112 10877
subst 10851 10852 10816 10867 10878
refl 10848
law 10880
subst 10850 10842 10816 10879 10881
+ 1 10845
= 10846 10883
= 10844 1
+ 59 5807
+ 69 1297
= 10887 8079
refl 10886
law 10889
subst 10888 59 64 7262 10890
spec 5183 1 5184
spec 72 112 10892
subst 10885 10886 10815 10891 10893
refl 10843
law 10895
subst 10884 10841 10815 10894 10896
subst 10847 10848 10817 10882 10897
* 10812 1
+ 70 5657
= 10899 10900
* 135 1
+ 311 59
= 10902 10903
all 10904
spec 80 5 968
spec 10905 252 10906
spec 10901 2796 10907
subst 10814 10843 10817 10898 10908
subst 10814 10817 10805 10840 10909
* 10810 113
* 10812 2594
= 10912 10899
refl 10911
law 10914
subst 10913 113 2796 10368 10915
* 1 2594
= 10807 10917
spec 5277 5 5278
refl 10806
law 10920
subst 10918 532 10810 10919 10921
subst 10809 10911 10811 10916 10922
subst 10809 10811 10805 10910 10923
subst 10808 10806 10805 10924 10921
+ 4998 5807
+ 64 10926
+ 854 10927
+ 921 1297
+ 5831 10929
+ 1172 10930
= 10931 1
+ 854 10926
+ 64 10933
+ 1172 10929
+ 5831 10935
= 10936 5849
= 10935 1
+ 854 5807
+ 4998 10939
+ 1172 1297
+ 921 10941
= 10942 5042
+ 1172 1
+ 1 1172
= 10944 10945
spec 15 854 968
spec 10946 5807 10947
refl 10940
law 10949
subst 10943 10939 10803 10948 10950
+ 1172 5042
+ 921 10944
= 10952 10953
+ 1207 8
+ 1207 1
+ 5 10956
= 10955 10957
all 10958
spec 34 854 968
spec 10959 4998 10960
spec 10954 5807 10961
subst 10938 10940 10804 10951 10962
refl 10934
law 10964
subst 10937 10933 10804 10963 10965
+ 1172 5849
+ 5831 10944
= 10967 10968
spec 10959 64 10960
spec 10969 10926 10970
subst 10932 10934 10805 10966 10971
* 532 1
+ 5807 10973
+ 854 10974
+ 1172 10793
= 10976 10944
= 10793 1
+ 64 4998
+ 5807 10979
+ 5831 921
+ 1297 10981
= 10982 1
+ 5807 4998
+ 64 10984
+ 1297 921
+ 5831 10986
= 10987 5849
spec 8080 4998 8081
refl 10985
law 10990
subst 10988 10984 10926 10989 10991
+ 1297 5849
= 10993 10836
spec 8259 64 8260
spec 10994 4998 10995
subst 10983 10985 10927 10992 10996
= 10793 7202
= 10792 1
* 10810 1
* 10812 5
= 11001 1
+ 59 5331
+ 69 5651
= 11004 1
+ 64 5331
+ 5831 5651
= 11007 5849
refl 11006
law 11009
subst 11008 5331 4998 5660 11010
= 11004 5664
refl 11003
law 11013
subst 11012 59 64 7262 11014
subst 11005 11006 10979 11011 11015
spec 10901 1 10907
subst 11002 11003 10979 11016 11017
= 10792 64
refl 10973
law 11020
subst 11019 532 10810 10919 11021
subst 10999 11000 10979 11018 11022
refl 10974
law 11024
subst 10998 10973 10979 11023 11025
subst 10978 10980 10927 10997 11026
refl 10975
law 11028
subst 10977 10974 10927 11027 11029
+ 1 10793
= 10794 11031
+ 10768 10974
refl 11033
law 11034
subst 11032 10768 854 10858 11035
subst 10802 10975 10928 11030 11036
subst 10802 10928 10805 10972 11037
subst 10802 10805 10806 10925 11038
subst 10796 113 17 10801 11039
subst 10786 532 127 10791 11040
mp 10782 10783 11041
intro 11042
mp 10779 968 11043
intro 11044
gen 11045
mp 116 968 11046
intro 11047
dne 11048
mp 10773 968 11049
intro 11050
gen 11051
mp 131 968 11052
intro 11053
dne 11054
intro 11055
intro 11056
gen 11057
gen 11058
gen 11059
gen 11060
mp 158 10767 11061
intro 11062
+ 252 112
+ 11064 1
= 11065 133
imp 11066 89
all 11067
imp 11068 89
+ 569 127
+ 11070 1
= 11071 11064
imp 11072 89
all 11073
imp 11074 89
+ 11064 8
= 11076 133
spec 11073 8 968
+ 11070 18
= 11079 2796
+ 4954 1
= 11079 11081
= 11079 1
+ 112 252
+ 5 11084
+ 1 11085
+ 532 113
+ 4954 2594
= 1 11088
= 11088 1
+ 10810 2796
+ 10812 10732
= 11092 1
+ 1 11084
+ 5 11094
spec 32 11084 5441
+ 252 2796
+ 5 11097
+ 569 10732
+ 17 11099
= 11100 25
= 11099 1
+ 1 11064
+ 5 11070
= 11104 8
spec 5277 112 5278
refl 11103
law 11107
subst 11105 11064 11084 11106 11108
+ 569 8
+ 5 2516
= 11110 11111
+ 576 8
+ 5 2531
= 11113 11114
all 11115
spec 34 252 968
spec 11116 1 11117
spec 11112 112 11118
subst 11102 11103 11094 11109 11119
refl 11098
law 11121
subst 11101 11097 11094 11120 11122
+ 10812 1
+ 17 2516
= 11124 11125
spec 5072 252 5073
spec 11126 2796 11127
subst 11093 11098 11095 11123 11128
subst 11093 11095 11086 11096 11129
+ 10810 113
+ 10812 2594
= 11132 11124
refl 11131
law 11134
subst 11133 113 2796 10368 11135
+ 1 2594
= 11088 11137
refl 11087
law 11139
subst 11138 532 10810 10919 11140
subst 11090 11131 11091 11136 11141
subst 11090 11091 11086 11130 11142
subst 11089 11087 11086 11143 11140
+ 11084 13
+ 127 569
+ 11146 5124
= 11147 1
+ 1 10810
+ 112 11149
+ 5 10812
+ 127 11151
= 11152 1
+ 112 10810
+ 1 11154
+ 127 10812
+ 5 11156
= 11157 8
+ 127 25
= 11159 10718
spec 5583 5 5584
spec 11160 252 11161
refl 11155
law 11163
subst 11158 11154 11085 11162 11164
spec 5593 10810 5594
subst 11153 11155 11086 11165 11166
+ 252 13
+ 112 11168
+ 569 5124
+ 127 11170
= 11171 128
= 11170 1
+ 1 532
+ 5 4954
= 11175 8
refl 11174
law 11177
subst 11176 532 10810 10919 11178
spec 11112 5 11118
subst 11173 11174 11149 11179 11180
refl 11169
law 11182
subst 11172 11168 11149 11181 11183
+ 11146 1
+ 127 2516
= 11185 11186
+ 532 1
= 11188 5580
all 11189
spec 23 112 968
spec 11190 252 11191
spec 11187 13 11192
subst 11148 11169 11150 11184 11193
subst 11148 11150 11086 11167 11194
+ 11084 8
+ 11146 18
= 11197 11185
refl 11196
law 11199
subst 11198 8 13 5383 11200
+ 1 18
= 11079 11202
refl 11076
law 11204
subst 11203 11064 11084 11106 11205
subst 11083 11196 11145 11201 11206
subst 11083 11145 11086 11195 11207
subst 11083 11086 11087 11144 11208
subst 11082 113 17 10801 11209
subst 11080 532 127 10791 11210
mp 11077 11078 11211
intro 11212
mp 11075 968 11213
intro 11214
gen 11215
mp 116 968 11216
intro 11217
dne 11218
mp 11069 968 11219
intro 11220
gen 11221
mp 131 968 11222
intro 11223
dne 11224
intro 11225
intro 11226
gen 11227
gen 11228
gen 11229
gen 11230
mp 145 11063 11231
intro 11232
= 5591 17
spec 9945 8 968
+ 252 18
= 11236 1
= 11236 13
= 1 2442
subst 11239 2594 112 968 2601
refl 112
law 11241
subst 7005 112 2594 11240 11242
+ 1 10732
+ 2442 5
= 1 11245
= 11245 1
+ 2793 5
= 11248 1
+ 5 3902
spec 32 127 5441
+ 17 532
= 11252 25
spec 5348 1 5349
refl 5592
law 11255
subst 11253 128 3902 11254 11256
+ 2793 1
+ 17 2504
= 11258 11259
spec 5072 127 5073
spec 11260 1 11261
subst 11249 5592 11250 11257 11262
subst 11249 11250 11244 11251 11263
= 11245 13
spec 5348 5 5349
refl 5898
law 11267
subst 11265 2594 10732 11266 11268
subst 11247 10741 11244 11264 11269
subst 11246 5898 11244 11270 11268
+ 127 13
+ 252 5124
= 11273 1
+ 5 2442
= 11275 8
refl 11137
law 11277
subst 11276 2594 10732 11266 11278
all 11112
spec 34 127 968
spec 11280 1 11281
spec 5582 5 11282
subst 11274 11137 11244 11279 11283
= 11236 2504
refl 5591
law 11286
subst 11285 8 13 5383 11287
subst 11237 11272 11244 11284 11288
subst 11237 11244 5898 11271 11289
subst 11238 2594 112 11243 11290
subst 11237 113 17 10801 11291
mp 11234 11235 11292
intro 11293
mp 9947 968 11294
intro 11295
gen 11296
mp 116 968 11297
intro 11298
dne 11299
mp 4621 968 11300
intro 11301
gen 11302
mp 116 968 11303
intro 11304
dne 11305
intro 11306
intro 11307
gen 11308
gen 11309
gen 11310
mp 126 11233 11311
intro 11312
= 7787 1
spec 106 0 968
= 7789 1
subst 11316 5 1 968 7793
mp 11314 11315 11317
intro 11318
intro 11319
gen 11320
gen 11321
mp 111 11313 11322
intro 11323
= 7814 193
spec 100 51 968
= 1 6
subst 11327 193 289 7833 10528
subst 7818 289 193 11328 7816
mp 11325 11326 11329
intro 11330
gen 11331
mp 103 11324 11332
intro 11333
spec 95 1 968
spec 3 1 968
mp 3 11335 11336
intro 11337
gen 11338
mp 98 11334 11339
intro 11340
= 7819 1
spec 90 0 968
mp 11342 11343 7823
intro 11344
gen 11345
mp 93 11341 11346
intro 11347
* 69 193
* 5 193
* 17 11350
= 11349 11351
imp 84 11352
all 11353
* 59 0
* 1 0
* 5 11356
= 11355 11357
ind 84
* 69 0
= 11360 1
* 5 0
* 17 0
= 11363 70
= 1 11362
mul0 1
law 11366
refl 11356
law 11368
subst 11365 11356 0 11367 11369
refl 11362
law 11371
subst 11364 0 11356 11370 11372
= 1 11363
mul0 5
law 11375
subst 11374 11362 0 11376 11372
subst 9350 11362 11357 11373 11377
mul0 59
law 11379
subst 11361 0 11357 11378 11380
mp 11358 11359 11381
* 406 6
= 11383 1
+ 82 69
* 406 5
+ 11386 406
= 11387 1
+ 83 69
+ 8510 406
= 11390 1
+ 59 5
* 17 11392
+ 69 17
* 112 11394
= 11395 311
* 17 6
= 1 11397
mulS 5 1
law 11399
refl 11350
law 11401
subst 11398 11350 11392 11400 11402
refl 11393
law 11404
subst 11396 11392 11350 11403 11405
= 1 11395
+ 69 1
* 112 11408
+ 8510 311
= 11409 11410
spec 6033 59 6034
spec 11411 5 11412
subst 11407 11393 11389 11413 11405
subst 11391 11393 11351 11406 11414
= 11387 7567
refl 11385
law 11417
subst 11416 82 83 968 11418
subst 11388 11389 11351 11415 11419
mulS 69 1
law 11421
subst 11384 11385 11351 11420 11422
intro 11423
gen 11424
mp 11354 11382 11425
gen 11426
gen 11427
mp 87 11348 11428
intro 11429
+ 112 17
* 11431 5
= 11432 1
* 1 18
* 5 11431
= 11435 1
+ 1029 64
+ 5807 5831
= 11438 1
+ 70 64
+ 148 5831
+ 148 1
= 11441 11442
spec 66 1 968
spec 65 5 11444
refl 11440
law 11446
subst 11443 64 59 11445 11447
+ 1 5831
= 11438 11449
spec 65 17 11444
refl 11437
law 11452
subst 11450 1029 70 11451 11453
subst 11439 11440 77 11448 11454
* 5 113
+ 5807 59
= 11456 11457
spec 73 17 5220
spec 11458 5 11459
subst 11436 11437 77 11455 11460
* 11431 1
* 1 11431
= 11462 11463
spec 66 18 968
spec 11464 1 11465
subst 11433 11434 77 11461 11466
gen 11467
gen 11468
gen 11469
mp 81 11430 11470
intro 11471
* 17 10552
* 17 193
+ 69 11474
= 11473 11475
imp 72 11476
all 11477
* 5 7819
+ 59 11362
= 11479 11480
ind 72
* 17 7787
= 11483 1
= 69 1
+ 59 0
+ 69 0
= 11487 11408
refl 11486
law 11489
subst 11488 0 11362 11377 11490
= 1 11487
add0 59
law 11493
subst 11492 11486 59 11494 11490
subst 11485 11486 11480 11491 11495
= 11483 70
refl 11479
law 11498
subst 11497 7819 1 7823 11499
subst 11484 59 11480 11496 11500
mp 11481 11482 11501
* 112 10566
= 11503 1
* 17 9
s 18
* 112 11506
= 11507 1
+ 68 17
* 112 18
+ 11510 112
= 11511 1
+ 71 17
+ 406 148
+ 11514 112
= 11515 1
+ 70 17
+ 69 11517
+ 148 112
+ 406 11519
+ 406 1
= 11520 11521
* 112 6
= 1 11523
mulS 17 1
law 11525
refl 11474
law 11527
subst 11524 11474 11517 11526 11528
refl 11518
law 11530
subst 11522 11517 11474 11529 11531
+ 11514 1
+ 406 11442
= 11533 11534
+ 5802 5
+ 11536 1
+ 5802 8
= 11537 11538
all 11539
spec 23 69 968
spec 11540 70 11541
spec 11535 17 11542
subst 11516 11518 11475 11532 11543
= 11511 2796
refl 11509
law 11546
subst 11545 68 71 968 11547
subst 11512 11513 11475 11544 11548
mulS 17 8
law 11550
subst 11508 11509 11475 11549 11551
= 11503 311
addS 5 1
law 11554
refl 11473
law 11556
subst 11553 10552 9 11555 11557
subst 11504 11505 11475 11552 11558
intro 11559
gen 11560
mp 11478 11502 11561
gen 11562
gen 11563
mp 75 11472 11564
intro 11565
= 11350 9376
imp 65 11567
all 11568
= 11356 48
ind 65
= 11362 1
* 0 5
= 1 11573
spec 49 1 968
refl 48
law 11576
subst 11574 48 0 11575 11577
subst 11572 0 48 11578 11367
mp 11570 11571 11579
= 11397 1
= 11394 1
+ 64 5
* 6 17
= 1 11584
spec 62 1 968
spec 61 5 11586
refl 9376
law 11588
subst 11585 9376 11583 11587 11589
= 11394 42
refl 11392
law 11592
subst 11591 59 64 968 11593
subst 11582 11583 9376 11590 11594
subst 11581 11392 9376 11595 11400
intro 11596
gen 11597
mp 11569 11580 11598
gen 11599
mp 67 11566 11600
intro 11601
* 6 193
+ 11350 193
= 11603 11604
imp 61 11605
all 11606
+ 11356 0
= 9500 11608
ind 61
= 9504 1
+ 11362 0
= 1 11612
add0 11356
law 11614
refl 11608
law 11616
subst 11613 11608 11356 11615 11617
subst 9350 11356 11608 11618 11370
subst 11611 0 11608 11619 9508
mp 11609 11610 11620
* 168 6
= 11622 1
+ 8044 168
= 11624 1
+ 60 6
+ 69 5
+ 11627 168
= 11628 1
+ 60 5
s 11630
+ 11627 17
s 11632
= 11633 1
+ 11392 1
s 11635
+ 11394 5
s 11637
= 11638 1
+ 11392 193
+ 11394 6
= 11641 10554
refl 11640
law 11643
subst 11642 11392 11350 11403 11644
= 1 11641
addS 11392 1
law 11647
subst 11646 11640 11636 11648 11644
subst 11639 11640 11604 11645 11649
= 11633 193
+ 11627 1
+ 11408 5
= 11652 11653
+ 502 1
+ 11521 5
= 11655 11656
all 11657
spec 29 59 968
spec 11658 1 11659
spec 11654 5 11660
refl 11631
law 11662
subst 11651 11630 11635 11661 11663
subst 11634 11636 11604 11650 11664
addS 60 5
law 11666
subst 11629 11631 11604 11665 11667
= 11624 10558
subst 11669 58 60 968 9628
subst 11625 11626 11604 11668 11670
mulS 6 1
law 11672
subst 11623 9626 11604 11671 11673
intro 11674
gen 11675
mp 11607 11621 11676
gen 11677
mp 63 11602 11678
intro 11679
* 51 193
= 11681 193
imp 56 11682
all 11683
* 51 0
= 11685 0
ind 56
mul0 51
law 11688
mp 11686 11687 11689
* 51 6
= 11691 1
+ 55 51
+ 218 51
= 11694 1
+ 55 0
s 11696
+ 218 0
s 11698
= 11699 1
s 55
= 219 193
refl 11701
law 11703
subst 11702 55 1 968 11704
= 11699 193
add0 55
law 11707
refl 11697
law 11709
subst 11706 11696 55 11708 11710
subst 11700 11701 193 11705 11711
addS 55 0
law 11713
subst 11695 11697 193 11712 11714
mulS 51 1
law 11716
subst 11692 11693 193 11715 11717
intro 11718
gen 11719
mp 11684 11690 11720
mp 57 11680 11721
intro 11722
= 5166 1
+ 11356 1
+ 11362 5
= 11726 1
= 11726 13
refl 11725
law 11729
subst 11728 11356 0 11367 11730
subst 11727 2 1 11336 11731
mulS 1 0
law 11733
subst 11724 11725 1 11732 11734
gen 11735
mp 54 11723 11736
intro 11737
* 0 193
= 11739 0
imp 49 11740
all 11741
* 0 0
= 11743 0
ind 49
mul0 0
law 11746
mp 11744 11745 11747
* 0 6
= 11749 1
+ 48 0
+ 11573 0
= 11752 1
add0 48
law 11754
subst 11753 48 0 968 11755
mulS 0 1
law 11757
subst 11750 11751 0 11756 11758
intro 11759
gen 11760
mp 11742 11748 11761
mp 50 11738 11762
intro 11763
= 113 25
imp 11765 3899
= 128 8
= 127 5
imp 11767 11768
all 11769
spec 40 17 968
spec 11770 5 11771
spec 11766 1 11772
= 135 1
= 10614 1
spec 14 5 7815
subst 11775 13 8 11776 968
subst 11774 42 8 11777 10650
mp 36 11773 11778
intro 11779
gen 11780
gen 11781
gen 11782
mp 47 11764 11783
intro 11784
+ 17 193
= 11786 10552
imp 11787 37
imp 38 11788
all 11789
= 7787 7819
imp 11791 104
ind 38
subst 11316 7819 1 7823 968
subst 1851 7787 1 11794 10571
intro 11795
mp 11792 11793 11796
= 10609 9
inj 25 8
law 11799
+ 112 6
= 11801 1
subst 11802 10552 9 11555 968
= 1 11801
addS 17 1
law 11805
refl 11786
law 11807
subst 11804 11786 10609 11806 11808
subst 10612 11786 9 11803 11809
mp 11798 11800 11810
mp 36 968 11811
intro 11812
intro 11813
gen 11814
mp 11790 11797 11815
gen 11816
gen 11817
mp 41 11785 11818
intro 11819
+ 112 18
= 11821 1
+ 11431 5
= 11823 1
+ 5124 1
+ 17 112
+ 11826 1
= 11827 5876
spec 5072 17 5073
spec 11828 1 11829
= 11823 13
spec 2797 5 2798
refl 19
law 11833
subst 11831 18 5124 11832 11834
subst 11824 11825 31 11830 11835
= 1 11823
+ 11431 1
= 11838 5875
spec 5900 5 5901
spec 11839 1 11840
subst 11837 19 20 11841 11834
subst 11822 19 31 11836 11842
gen 11843
gen 11844
gen 11845
mp 35 11820 11846
intro 11847
+ 17 13
+ 135 17
= 1 11850
spec 5900 1 5901
spec 5071 5 11852
refl 26
law 11854
subst 11851 26 11849 11853 11855
= 11821 113
refl 20
law 11858
subst 11857 8 13 5383 11859
subst 11822 11849 26 11856 11860
subst 11824 20 26 11861 11841
gen 11862
gen 11863
gen 11864
mp 30 11848 11865
intro 11866
+ 18 193
+ 17 10552
= 11868 11869
imp 21 11870
all 11871
+ 8 0
+ 5 7819
= 11873 11874
ind 21
+ 18 0
= 11877 1
= 18 25
= 1 7787
refl 7819
law 11881
subst 11880 7819 1 7823 11882
refl 8
law 11884
subst 11879 1 7819 11883 11885
add0 8
law 11887
subst 11878 8 11874 11886 11888
mp 11875 11876 11889
+ 11431 6
= 11891 1
s 19
s 11823
= 11894 1
s 20
s 11821
= 11897 1
+ 17 9
+ 112 11506
= 11900 113
= 1 10566
subst 11902 10552 9 11555 10582
refl 11899
law 11904
subst 11901 9 10552 11903 11905
= 1 11900
addS 17 8
law 11908
subst 11907 11899 11896 11909 11905
subst 11898 11899 11869 11906 11910
= 11894 193
refl 11893
law 11913
subst 11912 19 20 968 11914
subst 11895 11896 11869 11911 11915
addS 18 1
law 11917
subst 11892 11893 11869 11916 11918
intro 11919
gen 11920
mp 11872 11890 11921
gen 11922
gen 11923
mp 24 11867 11924
intro 11925
= 10552 7757
imp 14 11927
all 11928
= 7819 2
ind 14
+ 0 5
= 1 11932
refl 2
law 11934
subst 11933 2 1 11336 11935
subst 11314 1 2 11936 7823
mp 11930 11931 11937
= 11506 1
s 13
= 1 7760
spec 11 1 968
spec 10 5 11942
subst 11941 7757 11940 11943 7835
= 11506 193
refl 9
law 11946
subst 11945 8 13 968 11947
subst 11939 11940 7757 11944 11948
subst 10567 9 7757 11949 11555
intro 11950
gen 11951
mp 11929 11938 11952
gen 11953
mp 16 11926 11954
intro 11955
+ 6 193
s 10552
= 11957 11958
imp 10 11959
all 11960
+ 193 0
= 11962 7820
ind 10
+ 6 0
= 11965 1
subst 10503 1 7819 11883 10528
add0 193
law 11968
subst 11966 193 7820 11967 11969
mp 11963 11964 11970
+ 168 6
= 11972 1
s 7
s 7763
= 11975 1
s 9
s 11506
= 11978 193
refl 11977
law 11980
subst 11979 9 10552 11903 11981
= 11975 193
refl 11974
law 11984
subst 11983 7 9 968 11985
subst 11976 11977 11958 11982 11986
addS 6 1
law 11988
subst 11973 11974 11958 11987 11989
intro 11990
gen 11991
mp 11961 11971 11992
gen 11993
mp 12 11956 11994
intro 11995
+ 0 193
= 11997 193
imp 3 11998
all 11999
+ 0 0
= 12001 0
ind 3
add0 0
law 12004
mp 12002 12003 12005
+ 0 6
= 12007 1
s 2
s 11932
= 12010 193
refl 12009
law 12012
subst 12011 2 1 968 12013
addS 0 1
law 12015
subst 12008 12009 193 12014 12016
intro 12017
gen 12018
mp 12000 12006 12019
mp 4 11996 12020"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 1 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Peanlib.Checked.power_total

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace Peanlib.Checked.power_total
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

end Peanlib.Checked.power_total



namespace Peanlib.Checked.norm_pow_one
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
= 24 1
imp 25 9
all 26
imp 27 9
s 5
+ 29 3
v n3
* 23 31
s 32
= 30 33
imp 34 9
all 35
imp 36 9
v n4
* 3 33
+ 39 5
= 38 40
imp 41 9
all 42
imp 43 9
imp 44 9
imp 37 45
imp 46 9
v n6
* 5 48
s 49
+ 50 3
s 23
* 52 31
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 38 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 47 67
imp 28 68
all 69
all 70
s 31
+ 72 3
* 2 5
s 74
= 73 75
imp 76 9
all 77
imp 78 9
* 3 75
+ 80 31
= 13 81
imp 82 9
all 83
imp 84 9
imp 85 9
imp 79 86
imp 87 9
imp 88 9
imp 71 89
imp 90 9
imp 91 9
imp 22 92
imp 93 9
imp 94 9
all 95
imp 96 9
imp 97 9
all 98
imp 99 9
= 3 5
imp 100 101
all 102
all 103"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
s 51
+ 341 1
* 51 5
s 343
= 342 344
imp 345 89
all 346
imp 347 89
* 1 344
+ 349 51
= 17 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 348 355
imp 356 89
= 169 0
imp 358 89
all 359
imp 360 89
v n6
* 5 362
s 363
+ 364 1
s 168
* 366 112
s 367
= 365 368
imp 369 89
all 370
imp 371 89
* 1 368
+ 373 363
= 127 374
imp 375 89
all 376
imp 377 89
imp 378 89
imp 372 379
imp 380 89
imp 292 381
imp 361 382
all 383
all 384
+ 246 1
= 386 344
imp 387 89
all 388
imp 389 89
+ 349 112
= 17 391
imp 392 89
all 393
imp 394 89
imp 395 89
imp 390 396
imp 397 89
imp 398 89
imp 385 399
imp 400 89
imp 401 89
imp 357 402
imp 403 89
imp 404 89
all 405
imp 406 89
imp 407 89
all 408
imp 409 89
= 1 51
imp 410 411
all 412
all 413
+ 51 1
= 415 6
imp 416 89
all 417
imp 418 89
all 419
= 264 17
imp 421 89
all 422
imp 423 89
imp 424 89
imp 263 425
imp 426 89
imp 427 89
all 428
imp 429 89
all 430
all 431
imp 301 292
all 433
all 434
all 435
all 436
imp 292 89
all 438
imp 439 89
all 440
all 441
all 442
s 362
= 169 444
imp 445 89
all 446
imp 447 89
v n7
* 5 449
s 450
+ 451 1
= 452 368
imp 453 89
all 454
imp 455 89
+ 373 450
= 127 457
imp 458 89
all 459
imp 460 89
imp 461 89
imp 456 462
imp 463 89
imp 292 464
imp 448 465
all 466
all 467
s 223
* 469 5
s 470
= 386 471
imp 472 89
all 473
imp 474 89
* 1 471
+ 476 112
= 17 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
imp 484 89
imp 468 485
imp 486 89
imp 487 89
imp 357 488
imp 489 89
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
= 169 449
imp 497 89
all 498
imp 499 89
v n8
* 5 501
s 502
+ 503 1
= 504 368
imp 505 89
all 506
imp 507 89
+ 373 502
= 127 509
imp 510 89
all 511
imp 512 89
imp 513 89
imp 508 514
imp 515 89
imp 292 516
imp 500 517
all 518
all 519
* 226 5
s 521
= 386 522
imp 523 89
all 524
imp 525 89
* 1 522
+ 527 112
= 17 528
imp 529 89
all 530
imp 531 89
imp 532 89
imp 526 533
imp 534 89
imp 535 89
imp 520 536
imp 537 89
imp 538 89
imp 357 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 544 89
all 545
imp 546 89
* 1 112
= 5 548
imp 549 89
imp 547 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 496 555
all 556
all 557
all 558
= 224 522
imp 560 89
all 561
imp 562 89
+ 527 127
= 17 564
imp 565 89
all 566
imp 567 89
imp 568 89
imp 563 569
imp 570 89
imp 571 89
imp 520 572
imp 573 89
imp 574 89
imp 357 575
imp 576 89
imp 577 89
all 578
imp 579 89
imp 580 89
all 581
imp 582 89
imp 547 104
imp 583 584
all 585
all 586
all 587
all 588
= 415 17
imp 590 89
all 591
imp 592 89
= 415 5
imp 594 89
all 595
imp 596 89
= 415 69
imp 598 89
all 599
imp 600 89
imp 597 601
imp 593 602
all 603
all 604
* 112 1
= 606 17
imp 607 89
all 608
imp 609 89
= 606 69
imp 611 89
all 612
imp 613 89
imp 610 614
all 615
all 616
all 617
imp 173 108
all 619
all 620
= 25 69
imp 622 89
all 623
imp 624 89
imp 597 625
all 626
all 627
= 8 112
imp 629 89
all 630
imp 631 89
= 59 17
imp 633 89
all 634
imp 635 89
imp 632 636
imp 597 637
all 638
imp 121 89
imp 639 640
imp 641 89
imp 642 89
imp 597 643
imp 644 89
imp 645 89
all 646
imp 647 89
all 648
all 649
imp 597 197
all 651
* 5 5
* 5 653
s 654
= 58 655
imp 656 89
all 657
imp 658 89
imp 597 659
all 660
* 112 17
* 662 59
* 148 70
= 663 664
all 665
all 666
all 667
all 668
= 415 127
imp 670 89
all 671
imp 672 89
= 8 127
imp 674 89
all 675
imp 676 89
= 59 225
imp 678 89
all 679
imp 680 89
imp 677 681
imp 597 682
all 683
= 25 112
imp 685 89
all 686
imp 687 89
* 168 225
s 689
* 690 5
* 246 225
s 692
* 693 1
s 694
= 691 695
imp 696 89
all 697
imp 698 89
imp 699 89
all 700
imp 701 89
imp 219 702
imp 688 703
imp 684 704
imp 673 705
all 706
all 707
all 708
all 709
s 70
* 5 711
+ 712 1
* 17 713
s 714
s 69
* 716 711
= 715 717
all 718
all 719
all 720
= 59 112
imp 722 89
all 723
imp 724 89
imp 204 725
imp 597 726
all 727
= 7 112
imp 729 89
all 730
imp 731 89
* 6 127
s 733
* 734 1
* 308 17
s 736
= 735 737
imp 738 89
all 739
imp 740 89
imp 732 741
all 742
imp 743 89
all 744
imp 745 89
imp 728 746
imp 593 747
all 748
all 749
s 251
+ 662 5
* 751 752
+ 17 753
* 1 752
+ 755 17
* 756 246
+ 757 5
= 754 758
all 759
all 760
all 761
all 762
* 308 1
= 764 5
imp 765 89
all 766
imp 767 89
+ 225 5
= 769 314
imp 770 89
all 771
imp 772 89
imp 773 89
imp 312 774
imp 775 89
imp 768 776
imp 321 777
all 778
all 779
all 780
all 781
all 782
= 415 112
imp 784 89
all 785
imp 786 89
= 59 127
imp 788 89
all 789
imp 790 89
imp 632 791
imp 597 792
all 793
= 5 314
imp 795 89
all 796
imp 797 89
imp 798 89
imp 312 799
imp 800 89
= 169 225
imp 802 89
all 803
imp 804 89
* 168 362
s 806
= 7 807
imp 808 89
all 809
imp 810 89
* 1 807
+ 812 5
= 449 813
imp 814 89
all 815
imp 816 89
imp 817 89
imp 811 818
imp 819 89
= 112 813
imp 821 89
all 822
imp 823 89
imp 824 89
imp 811 825
imp 826 89
imp 820 827
imp 805 828
all 829
all 830
imp 831 89
imp 801 832
imp 833 89
imp 834 89
all 835
imp 836 89
imp 632 837
imp 794 838
imp 787 839
all 840
all 841
all 842
all 843
imp 292 677
all 845
all 846
all 847
all 848
= 128 5
imp 850 89
all 851
imp 852 89
* 168 127
s 854
= 7 855
imp 856 89
all 857
imp 858 89
* 1 855
+ 860 5
= 112 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 859 866
imp 867 89
imp 820 868
imp 805 869
all 870
all 871
imp 872 89
all 873
imp 874 89
imp 853 875
imp 639 876
imp 597 877
all 878
all 879
all 880
all 881
s 231
= 386 883
imp 884 89
all 885
imp 886 89
* 1 883
+ 888 112
= 17 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 887 894
imp 895 89
= 169 362
imp 897 89
all 898
imp 899 89
* 168 449
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 501 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 292
imp 900 916
all 917
all 918
imp 919 89
imp 896 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
all 928
all 929
all 930
all 931
* 168 501
s 933
= 7 934
imp 935 89
all 936
imp 937 89
v n9
* 1 934
+ 940 5
= 939 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 938 946
imp 947 89
imp 948 820
imp 805 949
all 950
all 951
= 169 112
imp 953 89
all 954
imp 955 89
= 225 861
imp 957 89
all 958
imp 959 89
imp 960 89
imp 859 961
imp 962 89
imp 963 820
imp 956 964
imp 952 965
all 966
all 967
all 968
all 969
all 970
all 971
all 972
imp 900 465
all 974
all 975
imp 896 89
imp 976 977
imp 978 89
imp 979 89
imp 357 980
imp 981 89
imp 982 89
all 983
imp 984 89
imp 985 89
all 986
imp 987 89
* 112 225
s 989
+ 990 1
= 991 471
imp 992 89
all 993
imp 994 89
+ 476 989
= 17 996
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 995 1001
imp 1002 89
imp 1003 89
imp 468 1004
imp 1005 89
imp 1006 89
imp 357 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 988 1015
all 1016
all 1017
all 1018
* 5 225
s 1020
+ 1021 1
= 1022 368
imp 1023 89
all 1024
imp 1025 89
+ 373 1020
= 127 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 1026 1032
imp 1033 89
imp 292 1034
imp 361 1035
all 1036
all 1037
imp 357 89
imp 1038 1039
imp 1040 89
imp 1041 89
imp 357 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
all 1050
= 169 51
imp 1052 89
all 1053
imp 1054 89
imp 1055 1035
all 1056
all 1057
* 341 5
s 1059
= 386 1060
imp 1061 89
all 1062
imp 1063 89
* 1 1060
+ 1065 112
= 17 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 1064 1071
imp 1072 89
imp 1073 89
imp 1058 1074
imp 1075 89
imp 1076 89
imp 357 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
all 1085
imp 1055 382
all 1087
all 1088
= 224 1060
imp 1090 89
all 1091
imp 1092 89
+ 1065 127
= 17 1094
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
imp 1093 1099
imp 1100 89
imp 1101 89
imp 1089 1102
imp 1103 89
imp 1104 89
imp 357 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 1089 1074
imp 1114 89
imp 1115 89
imp 357 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
imp 1055 465
all 1125
all 1126
imp 1127 1102
imp 1128 89
imp 1129 89
imp 357 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
imp 1127 1074
imp 1139 89
imp 1140 89
imp 357 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
all 1147
imp 1148 89
imp 1149 104
imp 1138 1150
imp 1055 517
all 1152
all 1153
imp 1154 1102
imp 1155 89
imp 1156 89
imp 357 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
imp 1154 1074
imp 1166 89
imp 1167 89
imp 357 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 1176 104
imp 1165 1177
all 1178
* 5 939
s 1180
+ 1181 1
= 1182 368
imp 1183 89
all 1184
imp 1185 89
+ 373 1180
= 127 1187
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
imp 1186 1192
imp 1193 89
imp 292 1194
imp 500 1195
all 1196
all 1197
imp 1198 572
imp 1199 89
imp 1200 89
imp 357 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1198 536
imp 1210 89
imp 1211 89
imp 357 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1220 104
imp 1209 1221
all 1222
all 1223
hyp
spec 588 5 1225
spec 1224 51 1226
spec 1179 1 1227
spec 1151 5 1228
mp 1124 1229 1225
spec 1085 5 1225
mp 1113 1230 1231
intro 1232
gen 1233
gen 1234
intro 1235
spec 56 1 1225
* 112 127
s 1238
+ 1239 1
= 1240 1060
imp 1241 89
all 1242
imp 1243 89
+ 1065 1238
= 17 1245
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
imp 1244 1250
imp 1251 89
imp 1252 89
imp 1089 1253
imp 1254 89
imp 1255 89
imp 357 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
imp 410 1264
spec 1018 1 1225
spec 1017 0 1266
spec 1265 51 1267
spec 1050 1 1225
mp 1050 1268 1269
subst 1124 55 1 1237 1270
gen 1271
mp 1086 1236 1272
intro 1273
= 51 350
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
imp 348 1279
imp 1280 89
= 51 285
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 283 1286
imp 1287 89
* 5 127
s 1289
+ 1290 1
= 1291 368
imp 1292 89
all 1293
imp 1294 89
+ 373 1289
= 51 1296
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
imp 1295 1301
imp 1302 89
imp 1288 1303
imp 361 1304
all 1305
all 1306
imp 1281 89
imp 1307 1308
imp 1309 89
imp 1310 89
imp 1281 1311
imp 1312 89
imp 1313 89
all 1314
imp 1315 89
spec 1048 51 1225
* 51 51
s 1318
= 342 1319
imp 1320 89
all 1321
imp 1322 89
* 1 1319
+ 1324 51
= 51 1325
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
imp 1323 1330
imp 1331 89
* 168 51
s 1333
= 7 1334
imp 1335 89
all 1336
imp 1337 89
* 1 1334
+ 1339 5
= 51 1340
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
imp 1338 1345
imp 1346 89
* 5 112
s 1348
+ 1349 1
* 366 51
s 1351
= 1350 1352
imp 1353 89
all 1354
imp 1355 89
* 1 1352
+ 1357 1348
= 51 1358
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
imp 1356 1363
imp 1364 89
imp 1347 1365
imp 361 1366
all 1367
all 1368
imp 1332 89
imp 1369 1370
imp 1371 89
imp 1372 89
imp 1332 1373
imp 1374 89
spec 1314 51 1225
+ 341 0
= 1377 1319
spec 1321 0 1225
= 1377 1
+ 51 51
= 1 1319
= 1319 1
= 1 1381
= 1381 1
+ 51 0
s 1386
= 1387 193
add0 51
law 1389
refl 1387
law 1391
subst 1388 1386 51 1390 1392
addS 51 0
law 1394
subst 1385 1387 341 1393 1395
refl 1381
law 1397
subst 1384 1381 341 1396 1398
= 1319 193
spec 56 51 1225
refl 1319
law 1402
subst 1400 1318 51 1401 1403
subst 1383 341 1381 1399 1404
subst 1382 1319 1381 1405 1403
+ 1381 0
add0 1381
law 1408
+ 1 0
= 1377 1410
refl 1377
law 1412
subst 1411 341 1381 1399 1413
subst 1380 1407 1381 1409 1414
subst 1380 1381 1319 1406 1415
mp 1378 1379 1416
intro 1417
mp 1323 1225 1418
* 0 1319
+ 1420 51
= 51 1421
spec 1327 0 1225
= 1 1421
= 1421 1
+ 0 51
spec 3 51 1225
+ 1 51
= 1421 1428
= 1420 1
* 0 1381
spec 49 1381 1225
= 1420 48
refl 1420
law 1434
subst 1433 1319 1381 1405 1435
subst 1430 1431 0 1432 1436
refl 1421
law 1438
subst 1429 1420 0 1437 1439
subst 1425 1426 51 1427 1440
subst 1424 1421 51 1441 1439
mp 1422 1423 1442
intro 1443
mp 1329 1419 1444
intro 1445
mp 1332 1225 1446
= 169 17
imp 1448 89
all 1449
imp 1450 89
spec 181 5 1225
= 2 17
imp 1453 89
all 1454
imp 1455 89
= 386 0
imp 1457 89
all 1458
imp 1459 89
= 386 5
imp 1461 89
all 1462
imp 1463 89
imp 97 1464
imp 1460 1465
= 224 17
imp 1467 89
all 1468
imp 1469 89
= 224 5
imp 1471 89
all 1472
imp 1473 89
imp 108 1474
imp 1470 1475
all 1476
spec 125 6 1225
spec 1477 0 1478
spec 1466 5 1479
mp 361 1480 1225
spec 97 5 1225
mp 1456 1481 1482
mp 1451 1452 1483
intro 1484
dne 1485
intro 1486
intro 1487
gen 1488
gen 1489
mp 1369 1225 1490
mp 1332 1491 1446
intro 1492
mp 1372 1447 1493
intro 1494
mp 1375 1376 1495
intro 1496
mp 1316 1317 1497
intro 1498
gen 1499
mp 1051 1274 1500
intro 1501
s 449
= 169 1503
imp 1504 89
all 1505
imp 1506 89
imp 1507 517
all 1508
all 1509
* 127 362
s 1511
+ 1512 1
s 226
* 1514 5
s 1515
= 1513 1516
imp 1517 89
all 1518
imp 1519 89
* 1 1516
+ 1521 1511
= 17 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
imp 1520 1527
imp 1528 89
imp 1529 89
imp 1510 1530
imp 1531 89
imp 1532 89
imp 357 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
s 501
= 169 1542
imp 1543 89
all 1544
imp 1545 89
imp 1546 1195
all 1547
all 1548
* 225 449
s 1550
+ 1551 1
s 444
* 1553 5
s 1554
= 1552 1555
imp 1556 89
all 1557
imp 1558 89
* 1 1555
+ 1560 1550
= 17 1561
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
imp 1559 1566
imp 1567 89
imp 1568 89
imp 1549 1569
imp 1570 89
imp 1571 89
imp 357 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
= 7 690
imp 1581 89
all 1582
imp 1583 89
* 1 690
+ 1585 5
= 362 1586
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
imp 1584 1591
imp 1592 89
imp 1593 292
imp 1546 1594
all 1595
all 1596
imp 1597 89
imp 1568 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
all 1604
s 1503
* 1606 5
s 1607
= 386 1608
imp 1609 89
all 1610
imp 1611 89
* 1 1608
+ 1613 112
= 17 1614
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
imp 1612 1619
imp 1620 89
s 939
= 169 1622
imp 1623 89
all 1624
imp 1625 89
imp 820 292
imp 1626 1627
all 1628
all 1629
imp 1630 89
imp 1621 1631
imp 1632 89
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
* 17 127
= 939 908
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
imp 906 1645
imp 1646 89
imp 1647 292
imp 900 1648
all 1649
all 1650
imp 1651 89
imp 896 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
all 1660
all 1661
spec 931 5 1225
spec 1662 1 1663
spec 929 246 1664
spec 1639 1640 1665
v n10
* 5 1667
s 1668
+ 1669 1
= 1670 368
imp 1671 89
all 1672
imp 1673 89
+ 373 1668
= 127 1675
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
imp 1674 1680
imp 1681 89
imp 292 1682
imp 1626 1683
all 1684
all 1685
* 362 501
s 1687
+ 1688 1
= 1689 1608
imp 1690 89
all 1691
imp 1692 89
+ 1613 1687
= 17 1694
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
imp 1693 1699
imp 1700 89
imp 1701 89
imp 1686 1702
imp 1703 89
imp 1704 89
imp 357 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
s 1667
= 169 1714
imp 1715 89
all 1716
imp 1717 89
v n11
* 5 1719
s 1720
+ 1721 1
= 1722 368
imp 1723 89
all 1724
imp 1725 89
+ 373 1720
= 127 1727
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
imp 1726 1732
imp 1733 89
imp 292 1734
imp 1718 1735
all 1736
all 1737
* 449 939
s 1739
+ 1740 1
s 1542
* 1742 5
s 1743
= 1741 1744
imp 1745 89
all 1746
imp 1747 89
* 1 1744
+ 1749 1739
= 17 1750
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
imp 1748 1755
imp 1756 89
imp 1757 89
imp 1738 1758
imp 1759 89
imp 1760 89
imp 357 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
= 112 350
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
imp 348 1774
imp 1775 89
= 225 285
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
imp 283 1781
imp 1782 89
= 225 1675
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
imp 1674 1788
imp 1789 89
imp 1783 1790
imp 1626 1791
all 1792
all 1793
= 112 1694
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
imp 1693 1799
imp 1800 89
imp 1801 89
imp 1794 1802
imp 1803 89
imp 1804 89
imp 1776 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
spec 1767 5 1225
spec 1808 1 1225
* 51 112
s 1813
= 342 1814
imp 1815 89
all 1816
imp 1817 89
* 1 1814
+ 1819 51
= 127 1820
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
imp 1818 1825
imp 1826 89
= 415 444
imp 1828 89
all 1829
imp 1830 89
= 415 1503
imp 1832 89
all 1833
imp 1834 89
* 51 127
s 1836
= 7 1837
imp 1838 89
all 1839
imp 1840 89
* 1 1837
+ 1842 5
= 225 1843
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
imp 1841 1848
imp 1849 89
* 51 17
s 1851
= 7 1852
imp 1853 89
all 1854
imp 1855 89
* 1 1852
+ 1857 5
= 112 1858
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
imp 1856 1863
imp 1864 89
imp 1850 1865
imp 1835 1866
spec 1596 0 1225
spec 1867 51 1868
spec 419 225 1225
mp 1831 1869 1870
mp 1827 1871 1225
mp 357 1225 1872
= 5 449
imp 1874 89
= 169 501
imp 1876 89
all 1877
imp 1878 89
* 366 225
s 1880
= 1182 1881
imp 1882 89
all 1883
imp 1884 89
* 1 1881
+ 1886 1180
= 362 1887
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
imp 1885 1892
imp 1893 89
+ 366 1
= 1895 1542
imp 1896 89
all 1897
imp 1898 89
s 246
+ 1900 1
= 1901 1622
imp 1902 89
all 1903
imp 1904 89
* 1900 362
s 1906
= 7 1907
imp 1908 89
all 1909
imp 1910 89
* 1 1907
+ 1912 5
= 449 1913
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
imp 1911 1918
imp 1919 89
* 1900 127
s 1921
= 7 1922
imp 1923 89
all 1924
imp 1925 89
* 1 1922
+ 1927 5
= 225 1928
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
imp 1926 1933
imp 1934 89
imp 1920 1935
imp 1905 1936
* 1 501
imp 915 1593
imp 1718 1939
all 1940
spec 1941 6 1225
spec 1937 1938 1942
= 1901 6
imp 1944 89
all 1945
imp 1946 89
imp 1464 1947
spec 175 6 1225
spec 1948 449 1949
mp 1879 1950 1225
mp 1899 1943 1951
= 386 939
imp 1953 89
all 1954
imp 1955 89
* 246 362
s 1957
= 7 1958
imp 1959 89
all 1960
imp 1961 89
* 1 1958
+ 1963 5
= 449 1964
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
imp 1962 1969
imp 1970 89
= 1670 1907
imp 1972 89
all 1973
imp 1974 89
+ 1912 1668
= 449 1976
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
imp 1975 1981
imp 1982 89
imp 1971 1983
imp 1956 1984
= 169 1667
imp 1986 89
all 1987
imp 1988 89
* 366 449
s 1990
= 1722 1991
imp 1992 89
all 1993
imp 1994 89
* 1 1991
+ 1996 1720
= 501 1997
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
imp 1995 2002
imp 2003 89
imp 915 2004
imp 1989 2005
all 2006
spec 2007 5 1225
spec 1985 1 2008
mp 1879 2009 1225
all 1941
s 1719
= 169 2012
imp 2013 89
all 2014
imp 2015 89
imp 2016 949
all 2017
all 2018
= 386 1622
imp 2020 89
all 2021
imp 2022 89
imp 333 1971
imp 2023 2024
imp 2019 2025
v n12
s 2027
= 169 2028
imp 2029 89
all 2030
imp 2031 89
* 168 939
s 2033
= 7 2034
imp 2035 89
all 2036
imp 2037 89
* 1 2034
+ 2039 5
= 1667 2040
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
imp 2038 2045
imp 2046 89
imp 2047 915
imp 2032 2048
all 2049
all 2050
imp 1593 915
imp 1718 2052
imp 2051 2053
all 2054
* 168 1667
s 2056
= 7 2057
imp 2058 89
all 2059
imp 2060 89
* 1 2057
+ 2062 5
= 1719 2063
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 2061 2068
imp 2069 89
imp 2070 948
imp 805 2071
all 2072
all 2073
imp 820 948
imp 956 2075
imp 2074 2076
all 2077
all 2078
* 168 1719
s 2080
= 7 2081
imp 2082 89
all 2083
imp 2084 89
* 1 2081
+ 2086 5
= 2027 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 2085 2092
imp 2093 89
= 1667 813
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
imp 811 2099
imp 2100 89
imp 2094 2101
imp 805 2102
all 2103
all 2104
= 501 861
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
imp 859 2110
imp 2111 89
imp 2112 2047
imp 956 2113
imp 2105 2114
all 2115
all 2116
all 2117
* 168 2027
s 2119
= 7 2120
imp 2121 89
all 2122
imp 2123 89
v n13
* 1 2120
+ 2126 5
= 2125 2127
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 2124 2132
imp 2133 89
imp 2134 820
imp 805 2135
all 2136
all 2137
imp 963 2070
imp 956 2139
imp 2138 2140
all 2141
all 2142
all 2143
all 2144
v n14
= 2146 941
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 938 2151
imp 2152 89
imp 2153 820
imp 805 2154
all 2155
all 2156
= 2027 813
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 811 2162
imp 2163 89
imp 963 2164
imp 956 2165
imp 2157 2166
all 2167
all 2168
all 2169
all 2170
all 2171
spec 972 225 1225
spec 2172 127 2173
spec 2145 112 2174
spec 2118 17 2175
spec 2079 1503 2176
spec 2055 5 2177
spec 2026 1 2178
mp 2011 2179 1225
mp 1546 2180 1225
mp 292 2181 1225
mp 1593 2010 2182
mp 1894 1952 2183
intro 2184
= 25 501
imp 2186 89
all 2187
imp 2188 89
= 17 1
imp 2190 89
imp 2191 1464
imp 121 2192
spec 210 5 1225
spec 2193 449 2194
= 386 6
imp 2196 89
all 2197
imp 2198 89
imp 2199 121
spec 620 5 1225
spec 2200 449 2201
mp 1546 2202 1225
mp 2189 2195 2203
mp 1875 2204 1225
mp 1879 2185 2205
mp 1194 1225 2206
intro 2207
* 17 1667
s 2209
+ 2210 1
s 6
* 2212 127
s 2213
= 2211 2214
imp 2215 89
all 2216
imp 2217 89
* 1 2214
+ 2219 2209
= 225 2220
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
imp 2218 2225
imp 2226 89
= 1 17
refl 5
law 2229
subst 2228 5 449 1225 2230
s 1622
* 2232 127
s 2233
= 1670 2234
imp 2235 89
all 2236
imp 2237 89
* 1 2234
+ 2239 1668
= 225 2240
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
imp 2238 2245
imp 2246 89
* 1542 112
s 2248
= 7 2249
imp 2250 89
all 2251
imp 2252 89
* 1 2249
+ 2254 5
= 127 2255
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
imp 2253 2260
imp 2261 89
+ 1503 1
= 2263 2249
imp 2264 89
all 2265
imp 2266 89
+ 2254 449
= 127 2268
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
imp 2267 2273
imp 2274 89
+ 1542 1
* 1622 127
s 2277
= 2276 2278
imp 2279 89
all 2280
imp 2281 89
* 1 2278
+ 2283 501
= 225 2284
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
imp 2282 2289
imp 2290 89
= 7 2278
imp 2292 89
all 2293
imp 2294 89
+ 2283 5
= 225 2296
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 2295 2301
imp 2302 89
= 449 1
imp 2303 2304
imp 2291 2305
* 1714 225
s 2307
= 169 2308
imp 2309 89
all 2310
imp 2311 89
* 1 2308
+ 2313 17
= 362 2314
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
imp 2312 2319
imp 2320 89
= 7 2308
imp 2322 89
all 2323
imp 2324 89
+ 2313 5
= 362 2326
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
imp 2325 2331
imp 2332 89
imp 2333 104
imp 2321 2334
all 2335
= 169 1958
imp 2337 89
all 2338
imp 2339 89
+ 1963 17
= 449 2341
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
imp 2340 2346
imp 2347 89
imp 1971 104
imp 2348 2349
all 2350
all 2351
= 501 314
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 312 2357
imp 2358 89
= 501 326
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 325 2364
imp 2365 89
imp 2366 104
imp 2359 2367
all 2368
all 2369
all 2370
spec 339 112 1225
spec 2371 17 2372
spec 2352 449 2373
spec 2336 362 2374
spec 2306 1 2375
* 1542 225
s 2377
= 2263 2378
imp 2379 89
all 2380
imp 2381 89
* 1 2378
+ 2383 449
= 362 2384
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
imp 2382 2389
imp 2390 89
= 2276 1542
imp 2392 89
all 2393
imp 2394 89
+ 1622 1
= 2396 1622
imp 2397 89
all 2398
imp 2399 89
* 1622 362
s 2401
= 7 2402
imp 2403 89
all 2404
imp 2405 89
* 1 2402
+ 2407 5
= 449 2408
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
imp 2406 2413
imp 2414 89
imp 2415 2303
imp 2400 2416
spec 1941 449 1225
spec 2417 362 2418
spec 92 1503 1225
mp 2395 2419 2420
mp 2391 2421 1225
mp 2275 2376 2422
= 169 734
imp 2424 89
all 2425
imp 2426 89
* 1 734
+ 2428 17
= 225 2429
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
imp 2427 2434
imp 2435 89
subst 2436 5 449 1225 1225
mp 2262 2423 2437
subst 2247 362 1 2438 1225
subst 2227 449 5 2231 2439
mp 1194 1225 2440
intro 2441
mp 1875 2208 2442
intro 2443
dne 2444
intro 2445
intro 2446
gen 2447
gen 2448
mp 1549 1225 2449
mp 1568 2450 1225
intro 2451
mp 1571 1873 2452
intro 2453
mp 1574 1812 2454
intro 2455
mp 1810 1811 2456
intro 2457
intro 2458
mp 1597 1225 1225
intro 2460
intro 2461
mp 1599 1225 2462
intro 2463
dne 2464
mp 1597 2459 2465
intro 2466
mp 1568 1225 1225
intro 2468
intro 2469
mp 1599 1225 2470
intro 2471
dne 2472
mp 1568 2467 2473
intro 2474
mp 1600 2475 1225
mp 1769 1225 2476
intro 2477
gen 2478
mp 1602 1225 2479
intro 2480
dne 2481
mp 1713 1225 2482
intro 2483
gen 2484
mp 1605 1666 2485
intro 2486
dne 2487
intro 2488
mp 896 1225 1225
intro 2490
intro 2491
mp 978 1225 2492
intro 2493
dne 2494
mp 896 2489 2495
intro 2496
mp 976 1225 1225
intro 2498
intro 2499
mp 978 1225 2500
intro 2501
dne 2502
mp 976 2497 2503
intro 2504
mp 979 1225 1225
intro 2506
intro 2507
mp 981 1225 2508
intro 2509
dne 2510
mp 979 2505 2511
intro 2512
mp 357 1225 1225
intro 2514
intro 2515
mp 981 1225 2516
intro 2517
dne 2518
mp 357 2513 2519
intro 2520
mp 982 2521 1225
mp 1580 1225 2522
intro 2523
gen 2524
mp 984 1225 2525
intro 2526
dne 2527
mp 1541 1225 2528
intro 2529
gen 2530
mp 987 1225 2531
intro 2532
dne 2533
intro 2534
gen 2535
gen 2536
gen 2537
mp 1019 1502 2538
intro 2539
* 246 449
s 2541
= 7 2542
imp 2543 89
all 2544
imp 2545 89
* 1 2542
+ 2547 5
= 501 2548
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
imp 2546 2553
imp 2554 89
imp 2555 89
all 2556
imp 948 89
all 2558
imp 2559 89
= 1667 285
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 283 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
all 2570
spec 442 362 1225
spec 2571 225 2572
spec 2560 5 2573
= 169 2542
imp 2575 89
all 2576
imp 2577 89
+ 2547 17
= 501 2579
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
imp 2578 2584
imp 2585 89
* 223 501
s 2587
= 7 2588
imp 2589 89
all 2590
imp 2591 89
* 1 2588
+ 2593 5
= 939 2594
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
imp 2592 2599
imp 2600 89
= 169 693
imp 2602 89
all 2603
imp 2604 89
* 1 693
+ 2606 17
= 362 2607
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
imp 2605 2612
imp 2613 89
= 7 693
imp 2615 89
all 2616
imp 2617 89
+ 2606 5
= 362 2619
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
imp 2618 2624
imp 2625 89
* 223 362
s 2627
= 169 2628
imp 2629 89
all 2630
imp 2631 89
* 1 2628
+ 2633 17
= 449 2634
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
imp 2632 2639
imp 2640 89
= 7 2628
imp 2642 89
all 2643
imp 2644 89
+ 2633 5
= 449 2646
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
imp 2645 2651
imp 2652 89
imp 2653 104
imp 2641 2654
* 226 449
s 2656
= 169 2657
imp 2658 89
all 2659
imp 2660 89
* 1 2657
+ 2662 17
= 501 2663
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
imp 2661 2668
imp 2669 89
= 7 2657
imp 2671 89
all 2672
imp 2673 89
+ 2662 5
= 501 2675
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
imp 2674 2680
imp 2681 89
imp 2682 104
imp 2670 2683
all 2684
* 246 501
s 2686
= 169 2687
imp 2688 89
all 2689
imp 2690 89
* 1 2687
+ 2692 17
= 939 2693
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 2691 2698
imp 2699 89
= 7 2687
imp 2701 89
all 2702
imp 2703 89
+ 2692 5
= 939 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 2704 2710
imp 2711 89
imp 2712 104
imp 2700 2713
all 2714
all 2715
= 1667 314
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
imp 312 2721
imp 2722 89
= 1667 326
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
imp 325 2728
imp 2729 89
imp 2730 104
imp 2723 2731
all 2732
all 2733
all 2734
spec 339 225 1225
spec 2735 127 2736
spec 2716 17 2737
spec 2685 1 2738
spec 2655 5 2739
= 386 127
imp 2741 89
all 2742
imp 2743 89
= 224 225
imp 2745 89
all 2746
imp 2747 89
imp 2601 2653
imp 2748 2749
imp 900 2048
all 2751
spec 2752 17 1225
spec 2750 1 2753
mp 2744 2754 1225
mp 2555 2755 1225
mp 2626 2740 2756
mp 2614 2757 1225
subst 2601 1 5 2758 1225
mp 2586 1225 2759
intro 2760
gen 2761
mp 2557 2574 2762
intro 2763
dne 2764
intro 2765
intro 2766
intro 2767
gen 2768
gen 2769
gen 2770
gen 2771
gen 2772
gen 2773
gen 2774
mp 973 2540 2775
intro 2776
imp 677 636
imp 597 2778
all 2779
+ 225 17
+ 2781 1
= 2782 5
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
imp 2780 2787
imp 2788 89
imp 2789 89
imp 597 2790
imp 2791 89
imp 2792 89
all 2793
+ 362 112
+ 2795 1
= 2796 5
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
imp 639 2801
imp 2802 89
imp 2803 89
imp 597 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
spec 649 113 1225
spec 2809 5 2810
imp 948 292
imp 500 2812
all 2813
all 2814
imp 2815 89
imp 571 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 915 868
imp 900 2825
all 2826
all 2827
imp 2828 89
all 2829
+ 225 1
= 2831 5
imp 2832 89
all 2833
imp 2834 89
= 8 225
imp 2836 89
all 2837
imp 2838 89
imp 2839 636
imp 597 2840
all 2841
+ 362 1
= 2843 5
imp 2844 89
all 2845
imp 2846 89
imp 948 868
imp 500 2848
all 2849
all 2850
imp 2851 89
all 2852
imp 2853 89
imp 2847 2854
imp 2842 2855
imp 597 2856
+ 449 1
= 2858 5
imp 2859 89
all 2860
imp 2861 89
imp 2047 868
imp 805 2863
all 2864
all 2865
imp 2866 89
all 2867
imp 2868 89
imp 2862 2869
imp 639 2870
imp 597 2871
all 2872
+ 501 1
= 2874 5
imp 2875 89
all 2876
imp 2877 89
= 1719 813
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 811 2883
imp 2884 89
imp 2885 868
imp 805 2886
all 2887
all 2888
imp 2889 89
all 2890
imp 2891 89
imp 2878 2892
imp 639 2893
imp 597 2894
all 2895
all 2896
spec 881 127 1225
spec 2897 112 2898
spec 2873 17 2899
spec 2857 1 2900
mp 597 2901 1225
mp 2780 2902 1225
= 2831 2781
imp 2904 89
all 2905
imp 2906 89
= 2843 2795
imp 2908 89
all 2909
imp 2910 89
imp 2800 2847
imp 2911 2912
= 2858 17
imp 2914 89
all 2915
imp 2916 89
imp 108 2862
imp 2917 2918
all 2919
+ 127 5
spec 125 127 1225
spec 2920 2921 2922
spec 2913 1 2923
= 2921 2921
spec 2905 5 1225
refl 2921
law 2927
mp 2925 2926 2928
intro 2929
mp 2907 2924 2930
mp 2786 2931 1225
mp 2835 2903 2932
+ 226 1
* 444 5
s 2935
= 2934 2936
imp 2937 89
all 2938
imp 2939 89
* 1 2936
+ 2941 225
= 17 2942
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
imp 2940 2947
imp 2948 89
imp 2047 292
imp 1879 2950
all 2951
all 2952
imp 2953 89
imp 2949 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
* 226 112
s 2963
= 224 2964
imp 2965 89
all 2966
imp 2967 89
* 1 2964
+ 2969 127
= 5 2970
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
imp 2968 2975
imp 2976 89
= 127 1586
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
imp 1584 2982
imp 2983 89
= 112 1586
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
imp 1584 2989
imp 2990 89
imp 2984 2991
imp 500 2992
all 2993
all 2994
imp 2995 89
imp 2977 2996
imp 2997 89
imp 2998 89
all 2999
imp 2839 725
imp 597 3001
all 3002
= 8 362
imp 3004 89
all 3005
imp 3006 89
imp 3007 791
imp 597 3008
all 3009
* 444 127
s 3011
= 169 3012
imp 3013 89
all 3014
imp 3015 89
* 1 3012
+ 3017 17
= 5 3018
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
imp 3016 3023
imp 3024 89
= 225 813
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
imp 811 3030
imp 3031 89
imp 3032 827
imp 1879 3033
all 3034
all 3035
imp 3036 89
imp 3025 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 632 3042
imp 3010 3043
imp 787 3044
imp 632 681
imp 597 3046
all 3047
= 5 2607
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
imp 2605 3053
imp 3054 89
= 362 908
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 906 3060
imp 3061 89
= 112 908
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 906 3067
imp 3068 89
imp 3062 3069
imp 805 3070
all 3071
all 3072
imp 3073 89
imp 3055 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 677 3079
imp 3048 3080
imp 673 3081
all 3082
spec 843 1 1225
spec 842 5 3084
spec 3083 112 3085
spec 3045 17 3086
mp 593 3087 1225
mp 3003 3088 1225
= 2796 17
imp 3090 89
all 3091
imp 3092 89
= 113 2795
imp 3094 89
all 3095
imp 3096 89
+ 449 127
= 128 3098
imp 3099 89
all 3100
imp 3101 89
+ 3098 1
= 3103 5
imp 3104 89
all 3105
imp 3106 89
imp 3107 853
imp 3102 3108
= 2831 17
imp 3110 89
all 3111
imp 3112 89
imp 108 2835
imp 3113 3114
all 3115
spec 125 17 1225
spec 3116 2781 3117
spec 3109 5 3118
+ 17 225
= 3120 2781
spec 3095 225 1225
+ 1 112
= 113 3123
spec 15 17 1225
spec 3124 225 3125
mp 3121 3122 3126
intro 3127
mp 3097 3119 3128
mp 3093 3129 1225
mp 117 3089 3130
+ 444 1
* 1503 5
s 3133
= 3132 3134
imp 3135 89
all 3136
imp 3137 89
* 1 3134
+ 3139 362
= 17 3140
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
imp 3138 3145
imp 3146 89
= 169 939
imp 3148 89
all 3149
imp 3150 89
imp 2070 292
imp 3151 3152
all 3153
all 3154
imp 3155 89
imp 3147 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
spec 3162 1 1225
imp 948 2991
imp 500 3166
all 3167
all 3168
imp 3169 89
imp 2977 3170
imp 3171 89
spec 2957 17 1225
mp 2977 1225 1225
= 386 501
imp 3175 89
all 3176
imp 3177 89
= 225 1964
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
imp 1962 3183
imp 3184 89
= 127 1964
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
imp 1962 3190
imp 3191 89
imp 3185 3192
imp 3178 3193
= 225 908
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
imp 906 3199
imp 3200 89
imp 3062 3201
imp 3151 3202
all 3203
spec 3204 5 1225
spec 3194 1 3205
mp 500 3206 1225
* 246 939
s 3208
= 7 3209
imp 3210 89
all 3211
imp 3212 89
* 1 3209
+ 3214 5
= 1667 3215
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
imp 3213 3220
imp 3221 89
imp 3222 3185
imp 3178 3223
imp 2070 3062
imp 3151 3225
all 3226
spec 3227 5 1225
spec 3224 1 3228
mp 500 3229 1225
mp 948 3230 1225
mp 2984 3207 3231
intro 3232
intro 3233
gen 3234
gen 3235
mp 3169 3174 3236
intro 3237
mp 3172 3173 3238
intro 3239
mp 2959 3165 3240
intro 3241
intro 3242
mp 2995 1225 1225
intro 3244
intro 3245
mp 2997 1225 3246
intro 3247
dne 3248
mp 2995 3243 3249
intro 3250
intro 3174
intro 3252
mp 2997 1225 3253
intro 3254
dne 3255
mp 2977 3251 3256
intro 3257
mp 2998 3258 1225
mp 3164 1225 3259
intro 3260
gen 3261
mp 3000 3131 3262
intro 3263
dne 3264
mp 2962 1225 3265
intro 3266
gen 3267
mp 2830 2933 3268
intro 3269
dne 3270
intro 3271
mp 2786 1225 1225
intro 3273
intro 3274
mp 2788 1225 3275
intro 3276
dne 3277
mp 2786 3272 3278
intro 3279
mp 2780 1225 1225
intro 3281
intro 3282
mp 2788 1225 3283
intro 3284
dne 3285
mp 2780 3280 3286
intro 3287
mp 2789 1225 1225
intro 3289
intro 3290
mp 2791 1225 3291
intro 3292
dne 3293
mp 2789 3288 3294
intro 3295
mp 597 1225 1225
intro 3297
intro 3298
mp 2791 1225 3299
intro 3300
dne 3301
mp 597 3296 3302
intro 3303
mp 2792 3304 1225
mp 2824 1225 3305
intro 3306
gen 3307
mp 2794 2811 3308
intro 3309
dne 3310
gen 3311
gen 3312
gen 3313
gen 3314
mp 932 2777 3315
intro 3316
= 169 127
imp 3318 89
all 3319
imp 3320 89
imp 915 2991
imp 3321 3322
all 3323
all 3324
imp 3325 89
all 3326
imp 3327 89
imp 632 3328
all 3329
= 25 17
imp 3331 89
all 3332
imp 3333 89
spec 3329 5 1225
spec 92 5 1225
mp 3334 3335 3336
intro 3337
= 169 223
imp 3339 89
all 3340
imp 3341 89
imp 3342 3322
all 3343
all 3344
imp 3345 89
all 3346
imp 3347 89
imp 732 3348
imp 3329 3349
all 3350
imp 361 869
all 3352
all 3353
imp 3354 89
all 3355
imp 3356 89
imp 1456 3357
ind 3329
= 0 285
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
imp 283 3364
imp 3365 89
imp 1593 3366
imp 361 3367
all 3368
all 3369
spec 3355 0 1225
mp 3370 3371 1490
intro 3372
intro 3373
mp 3358 3359 3374
mp 632 1225 1225
= 169 226
imp 3377 89
all 3378
imp 3379 89
imp 948 827
imp 3380 3381
all 3382
all 3383
imp 3384 89
all 3385
imp 3386 89
imp 1971 89
all 3388
imp 915 89
all 3390
imp 3391 89
= 939 285
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
imp 283 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
all 3402
spec 442 225 1225
spec 3403 127 3404
spec 3392 5 3405
imp 2047 3069
imp 448 3407
all 3408
all 3409
imp 3410 89
all 3411
imp 3412 89
* 223 225
s 3414
= 169 3415
imp 3416 89
all 3417
imp 3418 89
* 1 3415
+ 3420 17
= 5 3421
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
imp 3419 3426
imp 3427 89
imp 3201 3069
imp 900 3429
all 3430
all 3431
imp 3432 89
imp 3428 3433
imp 3434 89
imp 3435 89
all 3436
= 415 225
imp 3438 89
all 3439
imp 3440 89
= 59 362
imp 3442 89
all 3443
imp 3444 89
imp 2839 3445
imp 597 3446
all 3447
* 226 362
s 3449
= 169 3450
imp 3451 89
all 3452
imp 3453 89
* 1 3450
+ 3455 17
= 5 3456
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
imp 3454 3461
imp 3462 89
= 362 941
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
imp 938 3468
imp 3469 89
= 112 941
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
imp 938 3475
imp 3476 89
imp 3470 3477
imp 500 3478
all 3479
all 3480
imp 3481 89
imp 3463 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 2839 3487
imp 3448 3488
imp 3441 3489
= 415 362
imp 3491 89
all 3492
imp 3493 89
= 59 449
imp 3495 89
all 3496
imp 3497 89
imp 632 3498
imp 597 3499
all 3500
= 5 2579
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
imp 2578 3506
imp 3507 89
= 449 2040
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
imp 2038 3513
imp 3514 89
= 112 2040
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
imp 2038 3520
imp 3521 89
imp 3515 3522
imp 805 3523
all 3524
all 3525
imp 3526 89
imp 3508 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3007 3532
imp 3501 3533
imp 3494 3534
all 3535
= 501 813
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
imp 811 3541
imp 3542 89
imp 3543 827
imp 805 3544
all 3545
all 3546
imp 3547 89
imp 801 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 632 3553
imp 794 3554
imp 787 3555
all 3556
all 3557
spec 843 5 1225
spec 3558 112 3559
spec 3536 17 3560
spec 3490 1 3561
mp 673 3562 1225
= 8 449
imp 3564 89
all 3565
imp 3566 89
imp 3567 3445
imp 597 3568
spec 3569 1 1225
mp 597 3570 1225
= 128 362
imp 3572 89
all 3573
imp 3574 89
= 25 225
imp 3576 89
all 3577
imp 3578 89
imp 2835 108
imp 3579 3580
spec 125 1 1225
spec 124 112 3582
spec 3581 225 3583
mp 677 3584 1225
mp 3575 3585 1225
mp 3007 3571 3586
intro 3587
intro 3588
gen 3589
mp 684 3563 3590
= 2858 127
imp 3592 89
all 3593
imp 3594 89
imp 2878 108
imp 2189 3596
spec 124 362 3582
spec 3597 112 3598
* 223 449
s 3600
= 7 3601
imp 3602 89
all 3603
imp 3604 89
* 1 3601
+ 3606 5
= 501 3607
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
imp 3605 3612
imp 3613 89
= 8 501
imp 3615 89
all 3616
imp 3617 89
imp 3614 3618
= 8 939
imp 3620 89
all 3621
imp 3622 89
imp 948 3623
all 3624
= 8 1667
imp 3626 89
all 3627
imp 3628 89
imp 2567 3629
all 3630
all 3631
spec 848 362 1225
spec 3632 225 3633
spec 3625 17 3634
spec 3619 1 3635
mp 1971 3636 1225
mp 3567 3599 3637
mp 3595 3638 1225
mp 677 3591 3639
imp 2070 3477
imp 1507 3641
all 3642
all 3643
imp 3644 89
all 3645
imp 3646 89
spec 3645 1 1225
= 5 225
imp 3649 89
= 386 449
imp 3651 89
all 3652
imp 3653 89
= 362 2705
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
imp 2704 3659
imp 3660 89
= 127 2705
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 2704 3666
imp 3667 89
imp 3661 3668
imp 3654 3669
= 225 2040
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
imp 2038 3675
imp 3676 89
imp 3515 3677
imp 1879 3678
all 3679
spec 3680 5 1225
spec 3670 1 3681
mp 900 3682 1225
* 246 1667
s 3684
= 7 3685
imp 3686 89
all 3687
imp 3688 89
* 1 3685
+ 3690 5
= 1719 3691
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
imp 3689 3696
imp 3697 89
imp 3698 3661
imp 3654 3699
imp 2094 3515
imp 1879 3701
all 3702
spec 3703 5 1225
spec 3700 1 3704
mp 900 3705 1225
mp 2047 3706 1225
mp 3201 3683 3707
intro 3708
= 25 362
imp 3710 89
all 3711
imp 3712 89
spec 2193 225 2194
spec 2200 225 2201
mp 448 3715 1225
mp 3713 3714 3716
mp 3650 3717 1225
mp 900 3709 3718
mp 3069 1225 3719
intro 3720
* 6 501
s 3722
= 169 3723
imp 3724 89
all 3725
imp 3726 89
* 1 3723
+ 3728 17
= 127 3729
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
imp 3727 3734
imp 3735 89
subst 2228 5 225 1225 2230
* 444 939
s 3738
= 7 3739
imp 3740 89
all 3741
imp 3742 89
* 1 3739
+ 3744 5
= 1667 3745
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
imp 3743 3750
imp 3751 89
* 1503 501
s 3753
= 7 3754
imp 3755 89
all 3756
imp 3757 89
* 1 3754
+ 3759 5
= 127 3760
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
imp 3758 3765
imp 3766 89
= 224 3739
imp 3768 89
all 3769
imp 3770 89
+ 3744 127
= 1667 3772
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
imp 3771 3777
imp 3778 89
* 1503 1667
s 3780
= 2934 3781
imp 3782 89
all 3783
imp 3784 89
* 1 3781
+ 3786 225
= 1719 3787
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
imp 3785 3792
imp 3793 89
= 7 3781
imp 3795 89
all 3796
imp 3797 89
+ 3786 5
= 1719 3799
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
imp 3798 3804
imp 3805 89
= 127 1
imp 3806 3807
imp 3794 3808
* 1542 1719
s 3810
= 169 3811
imp 3812 89
all 3813
imp 3814 89
* 1 3811
+ 3816 17
= 2027 3817
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
imp 3815 3822
imp 3823 89
= 7 3811
imp 3825 89
all 3826
imp 3827 89
+ 3816 5
= 2027 3829
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
imp 3828 3834
imp 3835 89
imp 3836 104
imp 3824 3837
all 3838
* 246 2027
s 3840
= 169 3841
imp 3842 89
all 3843
imp 3844 89
* 1 3841
+ 3846 17
= 2125 3847
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
imp 3845 3852
imp 3853 89
= 7 3841
imp 3855 89
all 3856
imp 3857 89
+ 3846 5
= 2125 3859
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
imp 3858 3864
imp 3865 89
imp 3866 104
imp 3854 3867
all 3868
all 3869
= 2146 314
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
imp 312 3875
imp 3876 89
= 2146 326
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
imp 325 3882
imp 3883 89
imp 3884 104
imp 3877 3885
all 3886
all 3887
all 3888
spec 339 939 1225
spec 3889 501 3890
spec 3870 225 3891
spec 3839 112 3892
spec 3809 1 3893
mp 3779 3894 1225
mp 3752 3895 1225
subst 3767 112 1 3896 1225
intro 3897
* 6 1667
s 3899
= 169 3900
imp 3901 89
all 3902
imp 3903 89
* 1 3900
+ 3905 17
= 1719 3906
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 3904 3911
imp 3912 89
= 1 362
refl 225
law 3915
subst 3914 225 5 3737 3916
subst 3913 5 225 3917 1225
mp 3752 3898 3918
subst 3736 225 5 3737 3919
mp 3069 1225 3920
intro 3921
mp 3650 3721 3922
intro 3923
dne 3924
intro 3925
intro 3926
gen 3927
gen 3928
mp 3410 3648 3929
intro 3930
intro 3931
mp 3432 1225 1225
intro 3933
intro 3934
mp 3434 1225 3935
intro 3936
dne 3937
mp 3432 3932 3938
intro 3939
mp 3428 1225 1225
intro 3941
intro 3942
mp 3434 1225 3943
intro 3944
dne 3945
mp 3428 3940 3946
intro 3947
mp 3435 3948 1225
mp 3647 1225 3949
intro 3950
gen 3951
mp 3437 3640 3952
intro 3953
dne 3954
mp 3413 1225 3955
intro 3956
gen 3957
mp 3389 3406 3958
intro 3959
dne 3960
mp 3387 1225 3961
intro 3962
gen 3963
mp 3327 3376 3964
intro 3965
dne 3966
intro 3967
= 25 168
imp 3969 89
all 3970
imp 3971 89
imp 186 108
imp 3972 3973
spec 124 193 3582
spec 3974 17 3975
spec 102 1 1225
mp 102 3976 3977
mp 732 3978 1225
mp 632 3968 3979
intro 3980
intro 3981
gen 3982
mp 3351 3375 3983
mp 3330 3338 3984
intro 3985
intro 3986
intro 3987
gen 3988
gen 3989
gen 3990
gen 3991
mp 882 3317 3992
intro 3993
mp 289 1225 1225
intro 3995
intro 3996
mp 291 1225 3997
intro 3998
dne 3999
+ 5 284
= 4001 127
spec 3577 284 1225
* 5 308
+ 17 4004
= 4005 1
= 1 225
refl 127
law 4008
subst 4007 127 285 1225 4009
= 25 42
spec 15 5 1225
spec 4011 284 4012
subst 4006 285 127 4010 4013
mp 4002 4003 4014
intro 4015
mp 3579 1225 4016
intro 4017
gen 4018
mp 288 4000 4019
intro 4020
dne 4021
intro 4022
gen 4023
gen 4024
gen 4025
gen 4026
mp 849 3994 4027
intro 4028
= 7 127
imp 4030 89
all 4031
imp 4032 89
* 6 225
s 4034
* 4035 1
* 3415 17
s 4037
= 4036 4038
imp 4039 89
all 4040
imp 4041 89
imp 4033 4042
all 4043
imp 4044 89
all 4045
imp 204 681
imp 597 4047
all 4048
* 6 362
s 4050
* 4051 1
* 1958 17
s 4053
= 4052 4054
imp 4055 89
all 4056
imp 4057 89
imp 732 4058
all 4059
imp 4060 89
all 4061
imp 4062 89
imp 4049 4063
imp 673 4064
spec 749 17 1225
spec 4065 5 4066
mp 787 4067 1225
mp 794 4068 1225
= 386 3415
imp 4070 89
all 4071
imp 4072 89
+ 3420 112
= 5 4074
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
imp 4073 4079
imp 4080 89
imp 915 3069
imp 900 4082
all 4083
all 4084
imp 4085 89
imp 4081 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
* 308 5
s 4092
* 307 225
+ 4094 17
* 4093 4095
+ 225 4096
= 4097 314
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
imp 312 4102
imp 4103 89
* 3450 112
s 4105
* 3449 449
+ 4107 127
* 4106 4108
+ 449 4109
= 4110 813
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
imp 811 4115
imp 4116 89
imp 820 4117
imp 805 4118
all 4119
all 4120
imp 4121 89
imp 4104 4122
imp 4123 89
s 293
* 278 127
+ 4126 5
* 4125 4127
+ 127 4128
spec 4089 4129 1225
= 25 307
imp 4131 89
all 4132
imp 4133 89
imp 121 2199
spec 175 5 1225
spec 4135 278 4136
= 128 307
imp 4138 89
all 4139
imp 4140 89
= 25 127
imp 4142 89
all 4143
imp 4144 89
= 113 225
imp 4146 89
all 4147
imp 4148 89
imp 2835 121
imp 4149 4150
= 128 17
imp 4152 89
all 4153
imp 4154 89
imp 108 853
imp 4155 4156
all 4157
spec 125 5 1225
spec 4158 112 4159
spec 4151 278 4160
mp 4145 4161 1225
+ 1836 1
= 4163 307
imp 4164 89
all 4165
imp 4166 89
= 128 1836
imp 4168 89
all 4169
imp 4170 89
* 51 225
= 2831 4172
imp 4173 89
all 4174
imp 4175 89
+ 4172 1
= 4177 5
imp 4178 89
all 4179
imp 4180 89
imp 4181 2835
imp 4176 4182
= 2843 17
imp 4184 89
all 4185
imp 4186 89
imp 108 2847
imp 4187 4188
all 4189
spec 125 112 1225
spec 4190 1813 4191
spec 4183 278 4192
= 112 1813
imp 3807 2835
spec 110 112 1225
spec 4195 1813 4196
= 1 1836
spec 56 112 1225
refl 1813
law 4200
subst 4198 1813 112 4199 4201
mp 4194 4197 4202
mp 4171 4193 4203
= 128 127
imp 4205 89
all 4206
imp 4207 89
= 415 246
imp 4209 89
all 4210
imp 4211 89
= 415 223
imp 4213 89
all 4214
imp 4215 89
= 4177 231
imp 4217 89
all 4218
imp 4219 89
imp 2835 4220
imp 4216 4221
= 415 226
imp 4223 89
all 4224
imp 4225 89
+ 1851 1
= 4227 521
imp 4228 89
all 4229
imp 4230 89
imp 108 4231
imp 4226 4232
all 4233
= 4227 148
imp 4235 89
all 4236
imp 4237 89
imp 108 4238
imp 787 4239
all 4240
all 4241
spec 157 51 1225
spec 4242 168 4243
spec 4234 112 4244
spec 4222 112 4245
spec 419 17 1225
mp 4212 4246 4247
spec 92 112 1225
mp 4208 4248 4249
mp 4167 4204 4250
mp 4141 4162 4251
mp 4134 4137 4252
mp 312 1225 4253
* 1 4127
+ 4255 127
* 4256 279
+ 4257 5
= 4129 4258
spec 4099 4256 1225
s 764
* 4261 4095
+ 225 4262
* 1 4095
+ 4264 225
* 4265 308
+ 4266 17
= 4263 4267
* 3415 1
s 4269
* 3414 362
+ 4271 5
* 4270 4272
+ 362 4273
* 1 4272
+ 4275 362
* 4276 3415
+ 4277 5
= 4274 4278
all 4279
* 3450 1
s 4281
* 3449 17
+ 4283 5
* 4282 4284
+ 17 4285
* 1 4284
+ 4287 17
* 4288 3450
+ 4289 5
= 4286 4290
all 4291
all 4292
spec 762 278 1225
spec 4293 127 4294
spec 4280 5 4295
spec 4268 1 4296
mp 4259 4260 4297
intro 4298
mp 4101 4254 4299
intro 4300
mp 4104 1225 4301
* 807 1
= 4303 4109
imp 4304 89
all 4305
imp 4306 89
* 2542 1
= 4308 5
imp 4309 89
all 4310
imp 4311 89
+ 501 5
= 4313 2579
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
imp 2578 4318
imp 4319 89
imp 4312 4320
imp 2586 4321
+ 4271 112
* 4038 4323
= 169 2588
imp 4325 89
all 4326
imp 4327 89
+ 2593 17
= 939 4329
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
imp 4328 4334
imp 4335 89
* 2588 1
= 4337 5
imp 4338 89
all 4339
imp 4340 89
+ 939 5
= 4342 4329
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
imp 4328 4347
imp 4348 89
imp 4341 4349
imp 4336 4350
all 4351
= 169 3209
imp 4353 89
all 4354
imp 4355 89
+ 3214 17
= 1667 4357
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
imp 4356 4362
imp 4363 89
* 3209 1
= 4365 5
imp 4366 89
all 4367
imp 4368 89
+ 1667 5
= 4370 4357
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
imp 4356 4375
imp 4376 89
imp 4369 4377
imp 4364 4378
all 4379
all 4380
= 1719 314
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
imp 312 4386
imp 4387 89
+ 1719 5
= 4389 314
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
imp 312 4394
imp 4395 89
imp 768 4396
imp 4388 4397
all 4398
all 4399
all 4400
spec 782 362 1225
spec 4401 225 4402
spec 4381 5 4403
spec 4352 1 4404
spec 4322 4324 4405
mp 820 4406 1225
= 4303 4106
imp 4408 89
all 4409
imp 4410 89
* 444 449
s 4412
* 4413 127
s 4414
= 4308 4415
imp 4416 89
all 4417
imp 4418 89
* 4415 5
= 4308 4420
imp 4421 89
all 4422
imp 4423 89
imp 4419 4424
= 4337 17
imp 4426 89
all 4427
imp 4428 89
= 4337 69
imp 4430 89
all 4431
imp 4432 89
imp 4429 4433
all 4434
spec 617 4035 1225
spec 4435 4038 4436
spec 4425 4323 4437
= 7 362
imp 4439 89
all 4440
imp 4441 89
* 6 449
s 4443
* 4444 1
= 4445 4415
imp 4446 89
all 4447
imp 4448 89
imp 4442 4449
spec 4450 5 1225
mp 805 4451 1225
mp 4411 4438 4452
mp 4307 4407 4453
intro 4454
intro 4455
gen 4456
gen 4457
mp 4121 4302 4458
intro 4459
mp 4124 4130 4460
intro 4461
mp 4091 1225 4462
intro 4463
gen 4464
mp 4046 4069 4465
intro 4466
dne 4467
intro 4468
intro 4469
intro 4470
gen 4471
gen 4472
gen 4473
gen 4474
mp 844 4029 4475
intro 4476
mp 312 1225 1225
intro 4478
intro 4479
mp 320 1225 4480
intro 4481
dne 4482
mp 312 1225 4483
mp 318 1225 1225
intro 4485
intro 4486
mp 320 1225 4487
intro 4488
dne 4489
+ 362 17
= 4491 4074
imp 4492 89
all 4493
imp 4494 89
= 4269 17
imp 4496 89
all 4497
+ 449 112
+ 3455 127
= 4499 4500
imp 4501 89
all 4502
imp 4503 89
* 8 3415
+ 4505 112
= 4491 4506
spec 4502 8 1225
* 18 3450
+ 4509 127
= 3123 4510
* 5 3415
+ 4512 112
= 1 449
refl 362
law 4515
subst 4514 362 4513 1225 4516
* 17 3450
+ 4518 127
+ 4519 1
= 4520 4510
= 1 112
* 3450 5
= 1 4523
refl 4269
law 4525
subst 4524 4269 17 1225 4526
refl 17
law 4528
subst 4522 17 4269 4527 4529
+ 4519 4523
= 4531 1
* 127 225
* 1 4533
* 1 225
* 5 4533
+ 1020 112
+ 4536 4537
+ 5 4538
+ 4535 4539
+ 4534 4540
+ 1 4541
= 1 4510
= 4510 1
+ 4536 1020
+ 5 4545
+ 4535 4546
+ 4534 4547
+ 1 4548
+ 4549 112
* 225 362
* 5 4551
* 17 4551
* 17 362
+ 4553 4554
+ 17 4555
+ 363 4556
+ 4552 4557
+ 5 4558
+ 4559 127
= 4560 1
+ 4548 112
+ 1 4562
+ 4558 127
+ 5 4564
= 4565 8
= 4564 1
+ 4547 112
+ 4534 4568
+ 4557 127
+ 4552 4570
+ 4552 1
= 4571 4572
= 4570 1
+ 4546 112
+ 4535 4575
+ 4556 127
+ 363 4577
+ 363 1
= 4578 4579
= 4577 1
+ 4545 112
+ 5 4582
+ 4555 127
+ 17 4584
= 4585 25
+ 4555 1
+ 4554 1
+ 4553 4588
= 4587 4589
* 362 449
* 112 4591
+ 4592 5
+ 4593 1
+ 4592 8
= 4594 4595
all 4596
spec 23 4536 1225
spec 4597 1020 4598
spec 4590 112 4599
refl 4583
law 4601
subst 4586 4582 4538 4600 4602
+ 4556 1
+ 17 4587
= 4604 4605
+ 112 8
= 159 4607
all 4608
spec 23 5 1225
spec 4609 4545 4610
spec 4606 112 4611
subst 4581 4583 4539 4603 4612
refl 4576
law 4614
subst 4580 4575 4539 4613 4615
+ 4557 1
+ 363 4604
= 4617 4618
* 17 449
+ 4620 5
+ 4621 1
+ 4620 8
= 4622 4623
all 4624
spec 23 4535 1225
spec 4625 4546 4626
spec 4619 112 4627
subst 4574 4576 4540 4616 4628
refl 4569
law 4630
subst 4573 4568 4540 4629 4631
+ 4558 1
+ 4552 4617
= 4633 4634
* 17 4591
+ 4636 5
+ 4637 1
+ 4636 8
= 4638 4639
all 4640
spec 23 4534 1225
spec 4641 4547 4642
spec 4635 112 4643
subst 4567 4569 4541 4632 4644
refl 4563
law 4646
subst 4566 4562 4541 4645 4647
+ 4559 1
+ 5 4633
= 4649 4650
spec 23 1 1225
spec 22 4548 4652
spec 4651 112 4653
subst 4561 4563 4542 4648 4654
+ 1 127
= 4510 4656
= 4509 1
+ 4533 225
+ 51 4659
* 13 4660
+ 5 17
+ 4551 362
+ 51 4663
* 4662 4664
= 4665 1
+ 4534 4535
+ 1 4667
+ 4668 4546
+ 4552 363
+ 5 4670
+ 4671 4556
= 4672 1
+ 4667 4546
+ 1 4674
+ 4670 4556
+ 5 4676
= 4677 8
+ 4670 1
+ 4552 4579
= 4679 4680
spec 4641 4535 4642
spec 4681 4546 4682
refl 4675
law 4684
subst 4678 4674 4548 4683 4685
+ 4671 1
+ 5 4679
= 4687 4688
spec 22 4667 4652
spec 4689 4546 4690
subst 4673 4675 4549 4686 4691
* 1 4660
* 5 4660
+ 4693 4694
* 5 4664
* 17 4664
+ 4696 4697
= 4698 1
+ 4668 4694
+ 4671 4697
= 4701 4687
= 4697 1
* 5 51
* 5 4659
+ 4704 4705
* 17 51
* 17 4663
+ 4707 4708
= 4709 1
+ 5 4705
+ 17 4708
= 4712 25
+ 4551 1
* 17 4714
+ 4553 70
= 4715 4716
* 112 8
+ 148 606
= 4718 4719
all 4720
spec 74 5 1225
spec 4721 4533 4722
spec 4717 225 4723
refl 4711
law 4725
subst 4713 4705 4545 4724 4726
+ 1 4708
= 4709 4728
spec 53 5 1225
refl 4706
law 4731
subst 4729 4704 5 4730 4732
subst 4710 4711 4546 4727 4733
* 17 415
+ 4707 70
= 4735 4736
spec 4721 51 4722
spec 4737 4659 4738
subst 4703 4706 4546 4734 4739
refl 4700
law 4741
subst 4702 4694 4546 4740 4742
+ 1 4697
= 4698 4744
= 4696 1
* 1 4659
+ 52 4747
* 5 4663
+ 4704 4749
= 4750 1
+ 1 4747
+ 5 4749
= 4753 8
* 5 4714
+ 4552 59
= 4755 4756
spec 74 1 1225
spec 73 4533 4758
spec 4757 225 4759
refl 4752
law 4761
subst 4754 4747 4667 4760 4762
+ 1 4749
= 4750 4764
spec 53 1 1225
refl 4748
law 4767
subst 4765 52 1 4766 4768
subst 4751 4752 4668 4763 4769
* 5 415
+ 4704 59
= 4771 4772
spec 73 51 4758
spec 4773 4659 4774
subst 4746 4748 4668 4770 4775
refl 4695
law 4777
subst 4745 4693 4668 4776 4778
subst 4699 4700 4669 4743 4779
* 4662 1
+ 59 70
= 4781 4782
spec 80 1 1225
spec 79 5 4784
spec 4783 4660 4785
subst 4666 4695 4669 4780 4786
subst 4666 4669 4549 4692 4787
* 13 3415
* 4662 3450
= 4790 4781
= 3450 1
+ 4659 51
+ 4663 51
= 4794 1
+ 51 225
+ 4533 4796
+ 4551 415
+ 51 4714
= 4798 4799
+ 4591 8
+ 4591 1
+ 5 4802
= 4801 4803
all 4804
spec 34 4533 1225
spec 4805 51 4806
spec 4800 225 4807
+ 225 51
+ 4533 4809
+ 362 51
+ 4551 4811
= 4812 4714
+ 1 362
= 2843 4814
spec 15 225 1225
spec 4815 51 4816
refl 4810
law 4818
subst 4813 4809 4796 4817 4819
+ 4663 1
+ 4551 2843
= 4821 4822
+ 4591 5
+ 4824 1
= 4825 4801
all 4826
spec 23 4533 1225
spec 4827 225 4828
spec 4823 51 4829
subst 4795 4810 4797 4820 4830
subst 4795 4797 4660 4808 4831
s 4659
= 1 4794
+ 4659 0
s 4835
+ 4663 0
s 4837
= 4838 193
add0 4659
law 4840
refl 4836
law 4842
subst 4839 4835 4659 4841 4843
addS 4659 0
law 4845
subst 4795 4836 4833 4844 4846
refl 4793
law 4848
subst 4834 4793 4833 4847 4849
= 3450 193
= 3449 1
+ 51 127
* 4853 225
* 4796 362
= 4855 1
+ 225 4533
spec 4815 4533 4816
+ 4172 4533
* 51 362
+ 4860 4551
+ 1 4551
= 4861 4862
spec 56 225 1225
refl 4859
law 4865
subst 4863 4172 225 4864 4866
* 4796 1
* 225 1
+ 55 4869
= 4868 4870
+ 51 5
* 4872 1
+ 55 59
= 4873 4874
all 4875
spec 80 51 1225
spec 4876 127 4877
spec 4871 225 4878
subst 4856 4859 4857 4867 4879
subst 4856 4857 4659 4858 4880
* 1 362
= 3449 4882
= 226 1
+ 127 51
+ 1 225
= 2831 4886
spec 15 127 1225
spec 4887 51 4888
= 1 4809
= 4809 1
+ 127 0
s 4892
+ 225 0
s 4894
= 4895 193
add0 127
law 4897
refl 4893
law 4899
subst 4896 4892 127 4898 4900
addS 127 0
law 4902
subst 4891 4893 223 4901 4903
refl 4885
law 4905
subst 4890 4885 223 4904 4906
subst 4884 4885 4853 4889 4907
refl 3414
law 4909
subst 4883 223 4853 4908 4910
subst 4852 4854 4659 4881 4911
refl 3415
law 4913
subst 4851 3414 4659 4912 4914
subst 4792 4833 4793 4850 4915
subst 4792 4793 4660 4832 4916
refl 4789
law 4918
subst 4791 3415 4660 4917 4919
= 4509 3455
spec 4011 1 4012
refl 4505
law 4923
subst 4921 8 13 4922 4924
subst 4658 4789 4661 4920 4925
subst 4658 4661 4549 4788 4926
refl 4506
law 4928
subst 4657 4505 4549 4927 4929
subst 4544 4550 4542 4655 4930
subst 4543 4506 4542 4931 4929
+ 4539 4668
+ 4554 127
+ 4553 4934
+ 17 4935
+ 4936 4671
= 4937 1
+ 4535 4538
+ 4534 4939
+ 1 4940
+ 5 4941
+ 363 4935
+ 4552 4943
+ 5 4944
+ 17 4945
= 4946 1
+ 5 4940
+ 1 4948
+ 17 4944
+ 5 4950
= 4951 8
= 4950 1
+ 5 4939
+ 4534 4954
+ 17 4943
+ 4552 4956
= 4957 4572
+ 17 4579
+ 363 25
= 4959 4960
+ 5 113
= 4607 4962
all 4963
spec 34 5 1225
spec 4964 4535 4965
spec 4961 4538 4966
refl 4955
law 4968
subst 4958 4954 4540 4967 4969
+ 17 4572
+ 4552 25
= 4971 4972
spec 4964 4534 4965
spec 4973 4939 4974
subst 4953 4955 4541 4970 4975
refl 4949
law 4977
subst 4952 4948 4541 4976 4978
spec 4964 1 4965
spec 32 4940 4980
subst 4947 4949 4542 4979 4981
+ 4538 4668
+ 5 4983
+ 4935 4671
+ 17 4985
= 4986 25
= 4985 1
+ 4535 4537
+ 4534 4989
+ 1 4990
+ 4536 4991
+ 363 4934
+ 4552 4993
+ 5 4994
+ 4553 4995
= 4996 1
+ 4536 4990
+ 1 4998
+ 4553 4994
+ 5 5000
= 5001 8
= 5000 1
+ 4536 4989
+ 4534 5004
+ 4553 4993
+ 4552 5006
= 5007 4572
+ 4553 4579
+ 4553 1
+ 363 5010
= 5009 5011
+ 4592 1
+ 5 5013
= 4595 5014
all 5015
spec 34 4536 1225
spec 5016 4535 5017
spec 5012 4537 5018
refl 5005
law 5020
subst 5008 5004 4939 5019 5021
+ 4553 4572
+ 4552 5010
= 5023 5024
spec 5016 4534 5017
spec 5025 4989 5026
subst 5003 5005 4940 5022 5027
refl 4999
law 5029
subst 5002 4998 4940 5028 5030
+ 4553 8
+ 5 5010
= 5032 5033
spec 5016 1 5017
spec 5034 4990 5035
subst 4997 4999 4941 5031 5036
+ 4537 4668
+ 4536 5038
+ 4934 4671
+ 4553 5040
= 5041 5010
= 5040 1
+ 4535 112
+ 4534 5044
+ 1 5045
+ 1020 5046
+ 363 127
+ 4552 5048
+ 5 5049
+ 4554 5050
= 5051 1
+ 1020 5045
+ 1 5053
+ 4554 5049
+ 5 5055
= 5056 8
= 5055 1
+ 1020 5044
+ 4534 5059
+ 4554 5048
+ 4552 5061
= 5062 4572
+ 4554 4579
+ 363 4588
= 5064 5065
* 112 449
+ 5067 8
+ 5067 1
+ 5 5069
= 5068 5070
all 5071
spec 34 1020 1225
spec 5072 4535 5073
spec 5066 112 5074
refl 5060
law 5076
subst 5063 5059 4989 5075 5077
+ 4554 4572
+ 4552 4588
= 5079 5080
spec 5072 4534 5073
spec 5081 5044 5082
subst 5058 5060 4990 5078 5083
refl 5054
law 5085
subst 5057 5053 4990 5084 5086
+ 4554 8
+ 5 4588
= 5088 5089
spec 5072 1 5073
spec 5090 5045 5091
subst 5052 5054 4991 5087 5092
+ 112 4668
+ 1020 5094
+ 127 4671
+ 4554 5096
= 5097 4588
= 5096 1
+ 112 4667
+ 1 5100
+ 127 4670
+ 5 5102
= 5103 8
= 5102 1
+ 112 4535
+ 4534 5106
+ 127 363
+ 4552 5108
= 5109 4572
= 128 4656
spec 15 112 1225
spec 5111 4535 5112
refl 5107
law 5114
subst 5110 5106 5044 5113 5115
+ 127 4572
+ 4552 128
= 5117 5118
+ 225 8
+ 5 2831
= 5120 5121
all 5122
spec 34 112 1225
spec 5123 4534 5124
spec 5119 4535 5125
subst 5105 5107 5045 5116 5126
refl 5101
law 5128
subst 5104 5100 5045 5127 5129
+ 127 8
+ 5 128
= 5131 5132
spec 5123 1 5124
spec 5133 4667 5134
subst 5099 5101 5046 5130 5135
refl 5095
law 5137
subst 5098 5094 5046 5136 5138
+ 4934 1
+ 4554 128
= 5140 5141
+ 5067 5
+ 5143 1
= 5144 5068
all 5145
spec 23 1020 1225
spec 5146 112 5147
spec 5142 4668 5148
subst 5043 5095 5047 5139 5149
subst 5043 5047 4991 5093 5150
refl 5039
law 5152
subst 5042 5038 4991 5151 5153
+ 4935 1
+ 4553 5140
= 5155 5156
spec 4597 4537 4598
spec 5157 4668 5158
subst 4988 5039 4992 5154 5159
subst 4988 4992 4941 5037 5160
refl 4984
law 5162
subst 4987 4983 4941 5161 5163
+ 4936 1
+ 17 5155
= 5165 5166
spec 4609 4538 4610
spec 5167 4668 5168
subst 4938 4984 4942 5164 5169
subst 4938 4942 4542 4982 5170
+ 4539 4269
+ 4936 4523
= 5173 5165
= 4523 1
* 4660 1
* 4664 5
= 5177 1
* 4659 1
+ 55 5179
* 4663 5
+ 343 5181
= 5182 1
+ 1 5179
+ 5 5181
= 5185 8
= 5181 1
* 4533 1
+ 5188 4869
* 4551 5
* 362 5
+ 5190 5191
= 5192 1
+ 4534 4869
+ 4552 5191
= 5195 4572
* 362 1
= 5197 4882
spec 66 225 1225
spec 5198 1 5199
refl 5194
law 5201
subst 5196 4869 4535 5200 5202
+ 1 5191
= 5192 5204
= 5190 1
* 127 4535
* 225 363
= 5208 1
* 1 127
* 5210 225
* 1020 1
* 5 4869
= 5212 5213
spec 86 1 1225
spec 85 127 5215
spec 5214 225 5216
* 127 1
* 5218 225
* 225 5
* 5220 362
= 5221 4882
= 4869 4535
spec 66 127 1225
spec 5223 1 5224
refl 5219
law 5226
subst 5222 5218 5210 5225 5227
= 1 5221
* 5220 1
* 225 59
= 5230 5231
* 5191 1
* 362 59
= 5233 5234
all 5235
spec 86 127 1225
spec 5236 1 5237
spec 5232 225 5238
subst 5229 5219 5207 5239 5227
subst 5209 5219 5211 5228 5240
subst 5209 5211 4534 5217 5241
* 127 4869
* 225 5191
= 5244 4869
refl 5243
law 5246
subst 5245 4869 4535 5200 5247
* 4551 1
* 225 5197
= 5249 5250
spec 5236 225 5237
spec 5251 1 5252
subst 5206 5243 5207 5248 5253
subst 5206 5207 4534 5242 5254
refl 5189
law 5256
subst 5205 5188 4534 5255 5257
subst 5193 5194 4667 5203 5258
* 4663 1
+ 5249 5197
= 5260 5261
* 4824 1
* 4591 1
+ 5264 59
= 5263 5265
all 5266
spec 80 4533 1225
spec 5267 225 5268
spec 5262 1 5269
subst 5187 5189 4667 5259 5270
refl 5184
law 5272
subst 5186 5179 4667 5271 5273
+ 1 5181
= 5182 5275
refl 5180
law 5277
subst 5276 55 1 1237 5278
subst 5183 5184 4668 5274 5279
* 4664 1
+ 55 5260
= 5281 5282
spec 4876 4659 4877
spec 5283 1 5284
subst 5178 5180 4668 5280 5285
= 4523 64
subst 5287 3415 4660 4917 4526
subst 5175 5176 4668 5286 5288
refl 5172
law 5290
subst 5174 4269 4668 5289 5291
+ 1 4523
= 4531 5293
= 4519 1
= 4519 4656
= 4518 1
= 4518 70
refl 4512
law 5299
subst 5298 3415 4660 4917 5300
subst 5297 4694 4546 4740 5301
refl 4513
law 5303
subst 5296 4512 4546 5302 5304
subst 5295 4575 4539 4613 5305
+ 4513 4269
refl 5307
law 5308
subst 5294 4513 4539 5306 5309
subst 4532 5172 4933 5292 5310
subst 4532 4933 4542 5171 5311
subst 4532 4542 4506 4932 5312
subst 4521 4269 17 4530 5313
subst 4511 4513 362 4517 5314
mp 4507 4508 5315
intro 5316
mp 4504 1225 5317
intro 5318
gen 5319
mp 4498 1225 5320
intro 5321
dne 5322
mp 4495 1225 5323
intro 5324
gen 5325
mp 317 4490 5326
intro 5327
dne 5328
mp 773 4484 5329
intro 5330
intro 5331
intro 5332
gen 5333
gen 5334
gen 5335
gen 5336
gen 5337
mp 783 4477 5338
intro 5339
* 127 112
+ 5341 17
* 883 5342
+ 112 5343
= 5344 1
* 1 1348
* 17 112
* 1 5347
* 112 112
* 17 5349
* 1 5350
+ 17 5347
+ 5 5352
+ 5351 5353
+ 5348 5354
+ 5346 5355
+ 64 5356
* 5 5342
+ 5358 112
* 5359 223
+ 5360 17
= 1 5361
= 5361 1
+ 5351 5352
+ 5348 5364
+ 5346 5365
+ 64 5366
+ 5367 5
* 5 17
* 5 1640
* 5 1238
* 127 127
* 112 5372
* 5 5373
+ 112 1238
+ 5374 5375
+ 5371 5376
+ 5370 5377
+ 5369 5378
+ 5379 17
= 5380 1
+ 5366 5
+ 64 5382
+ 5378 17
+ 5369 5384
+ 5369 1
= 5385 5386
= 5384 1
+ 5365 5
+ 5346 5389
+ 5377 17
+ 5370 5391
+ 5370 1
= 5392 5393
= 5391 1
+ 5364 5
+ 5348 5396
+ 5376 17
+ 5371 5398
+ 5371 1
= 5399 5400
= 5398 1
+ 5352 5
+ 5351 5403
+ 5375 17
+ 5374 5405
+ 5374 1
= 5406 5407
= 5405 1
+ 5 5347
+ 17 5410
+ 112 25
+ 17 113
= 5412 5413
all 5133
spec 34 17 1225
spec 5415 5 5416
spec 5414 5347 5417
+ 5347 5
+ 17 5419
+ 1238 17
+ 112 5421
= 5422 113
+ 1238 1
+ 1 1238
= 5424 5425
spec 15 5347 1225
spec 5426 5 5427
refl 5420
law 5429
subst 5423 5419 5410 5428 5430
+ 5375 1
+ 112 5424
= 5432 5433
+ 2921 1
= 5435 5131
all 5436
spec 23 17 1225
spec 5437 5347 5438
spec 5434 5 5439
subst 5409 5420 5411 5431 5440
subst 5409 5411 5353 5418 5441
refl 5404
law 5443
subst 5408 5403 5353 5442 5444
+ 5376 1
+ 5374 5432
= 5446 5447
* 225 225
* 127 5449
* 17 5450
+ 5451 5
+ 5452 1
+ 5451 8
= 5453 5454
all 5455
spec 23 5351 1225
spec 5456 5352 5457
spec 5448 5 5458
subst 5402 5404 5354 5445 5459
refl 5397
law 5461
subst 5401 5396 5354 5460 5462
+ 5377 1
+ 5371 5446
= 5464 5465
* 17 4533
+ 5467 5
+ 5468 1
+ 5467 8
= 5469 5470
all 5471
spec 23 5348 1225
spec 5472 5364 5473
spec 5466 5 5474
subst 5395 5397 5355 5463 5475
refl 5390
law 5477
subst 5394 5389 5355 5476 5478
+ 5378 1
+ 5370 5464
= 5480 5481
* 17 989
+ 5483 5
+ 5484 1
+ 5483 8
= 5485 5486
all 5487
spec 23 5346 1225
spec 5488 5365 5489
spec 5482 5 5490
subst 5388 5390 5356 5479 5491
refl 5383
law 5493
subst 5387 5382 5356 5492 5494
+ 5379 1
+ 5369 5480
= 5496 5497
+ 5419 1
+ 5347 8
= 5499 5500
all 5501
spec 23 64 1225
spec 5502 5366 5503
spec 5498 5 5504
subst 5381 5383 5357 5495 5505
= 5361 42
= 5360 1
+ 5348 17
+ 64 5509
+ 51 112
* 5510 5511
+ 5371 112
+ 5369 5513
* 5514 4853
= 5515 1
+ 64 5346
+ 5517 5365
+ 5369 5370
+ 5519 1
+ 5369 5393
= 5520 5521
spec 5502 5346 5503
spec 5522 5365 5523
* 64 5511
* 5509 5511
+ 5525 5526
* 5369 4853
* 5513 4853
+ 5528 5529
= 5530 1
+ 5517 5526
+ 5519 5529
= 5533 5520
= 5529 1
+ 5348 5351
+ 5536 5352
+ 5371 5374
+ 5538 1
+ 5371 5407
= 5539 5540
spec 5472 5351 5473
spec 5541 5352 5542
* 5348 5511
* 17 5511
+ 5544 5545
* 5371 4853
* 112 4853
+ 5547 5548
= 5549 1
+ 5536 5545
+ 5538 5548
= 5552 5539
= 5548 1
+ 4707 5347
* 112 51
+ 5556 1238
= 5557 5425
spec 53 17 1225
refl 5555
law 5560
subst 5558 4707 17 5559 5561
* 112 415
+ 5556 606
= 5563 5564
* 127 8
* 127 5
+ 5567 5218
= 5566 5568
all 5569
spec 74 17 1225
spec 5570 51 5571
spec 5565 112 5572
subst 5554 5555 5352 5562 5573
refl 5551
law 5575
subst 5553 5545 5352 5574 5576
+ 1 5548
= 5549 5578
= 5547 1
* 5348 51
* 5348 112
+ 5581 5582
* 5371 51
* 5371 127
+ 5584 5585
= 5586 1
+ 5348 5582
+ 5371 5585
= 5589 5400
= 5585 1
* 5347 112
* 1 5592
* 1238 127
* 5 5594
= 5595 59
* 1238 1
* 112 5218
= 5597 5598
* 5567 1
* 127 59
= 5600 5601
all 5602
spec 86 17 1225
spec 5603 112 5604
spec 5599 112 5605
refl 5593
law 5607
subst 5596 5592 5350 5606 5608
* 5371 1
* 5 5597
= 5610 5611
spec 85 5347 5215
spec 5612 112 5613
subst 5591 5593 5351 5609 5614
refl 5588
law 5616
subst 5590 5582 5351 5615 5617
+ 1 5585
= 5586 5619
spec 53 5348 1225
refl 5583
law 5622
subst 5620 5581 5348 5621 5623
subst 5587 5588 5536 5618 5624
* 5371 415
+ 5584 5610
= 5626 5627
* 5467 8
* 5467 5
* 5467 1
+ 5630 5631
= 5629 5632
all 5633
spec 74 5348 1225
spec 5634 51 5635
spec 5628 112 5636
subst 5580 5583 5536 5625 5637
refl 5546
law 5639
subst 5579 5544 5536 5638 5640
subst 5550 5551 5537 5577 5641
* 5513 1
+ 5610 606
= 5643 5644
* 5468 1
+ 5631 59
= 5646 5647
all 5648
spec 80 5348 1225
spec 5649 17 5650
spec 5645 5511 5651
subst 5535 5546 5537 5642 5652
subst 5535 5537 5365 5543 5653
refl 5532
law 5655
subst 5534 5526 5365 5654 5656
+ 1 5529
= 5530 5658
= 5528 1
* 64 51
* 64 112
+ 5661 5662
* 5369 51
* 5369 127
+ 5664 5665
= 5666 1
+ 64 5662
+ 5369 5665
= 5669 5386
* 5369 1
* 5 70
= 5671 5672
spec 85 5 5215
spec 5673 112 5674
refl 5668
law 5676
subst 5670 5662 5346 5675 5677
+ 1 5665
= 5666 5679
spec 53 64 1225
refl 5663
law 5682
subst 5680 5661 64 5681 5683
subst 5667 5668 5517 5678 5684
* 5369 415
+ 5664 5671
= 5686 5687
* 5347 8
* 5347 5
* 5347 1
+ 5690 5691
= 5689 5692
all 5693
spec 74 64 1225
spec 5694 51 5695
spec 5688 112 5696
subst 5660 5663 5517 5685 5697
refl 5527
law 5699
subst 5659 5525 5517 5698 5700
subst 5531 5532 5518 5657 5701
* 5514 1
+ 5671 5643
= 5703 5704
* 5419 1
+ 5691 59
= 5706 5707
all 5708
spec 80 64 1225
spec 5709 5509 5710
spec 5705 5511 5711
subst 5516 5527 5518 5702 5712
subst 5516 5518 5367 5524 5713
* 5510 246
* 5514 223
= 5716 5703
= 223 1
+ 112 51
spec 5111 51 5112
= 1 4885
= 4885 1
+ 112 0
s 5723
= 4893 193
add0 112
law 5726
refl 5724
law 5728
subst 5725 5723 112 5727 5729
addS 112 0
law 5731
subst 5722 5724 246 5730 5732
refl 5719
law 5734
subst 5721 5719 246 5733 5735
subst 5718 5719 5511 5720 5736
refl 5715
law 5738
subst 5717 246 5511 5737 5739
* 1 223
= 5360 5741
= 5359 1
+ 64 5348
+ 5744 17
+ 5369 5371
+ 5746 1
+ 5369 5400
= 5747 5748
spec 5502 5348 5503
spec 5749 17 5750
= 5359 3123
= 5358 1
* 1 5410
* 5 25
+ 5369 59
= 5755 5756
spec 73 5 4758
spec 5757 5347 5758
= 5358 59
= 5342 1
= 5342 42
= 5218 5210
spec 66 112 1225
spec 5763 17 5764
refl 752
law 5766
subst 5762 662 5347 5765 5767
subst 5761 5419 5410 5428 5768
refl 755
law 5770
subst 5760 752 5410 5769 5771
subst 5753 5754 5744 5759 5772
refl 756
law 5774
subst 5752 755 5744 5773 5775
subst 5743 5745 5510 5751 5776
refl 757
law 5778
subst 5742 756 5510 5777 5779
subst 5508 5715 5512 5740 5780
subst 5508 5512 5367 5714 5781
refl 758
law 5783
subst 5507 757 5367 5782 5784
subst 5363 5368 5357 5506 5785
subst 5362 758 5357 5786 5784
+ 5351 5410
+ 5348 5788
+ 5346 5789
+ 64 5790
+ 17 5791
+ 17 1238
+ 5374 5793
+ 5371 5794
+ 5370 5795
+ 5369 5796
+ 112 5797
= 5798 1
+ 17 5790
+ 64 5800
+ 112 5796
+ 5369 5802
= 5803 5386
= 5802 1
+ 17 5789
+ 5346 5806
+ 112 5795
+ 5370 5808
= 5809 5393
= 5808 1
+ 17 5788
+ 5348 5812
+ 112 5794
+ 5371 5814
= 5815 5400
= 5814 1
+ 5351 5411
+ 112 5793
+ 5374 5819
= 5820 5407
refl 5818
law 5822
subst 5821 5411 5353 5418 5823
+ 112 5407
+ 5374 113
= 5825 5826
spec 5415 5351 5416
spec 5827 5410 5828
subst 5817 5818 5354 5824 5829
refl 5813
law 5831
subst 5816 5812 5354 5830 5832
+ 112 5400
+ 5371 113
= 5834 5835
spec 5415 5348 5416
spec 5836 5788 5837
subst 5811 5813 5355 5833 5838
refl 5807
law 5840
subst 5810 5806 5355 5839 5841
+ 112 5393
+ 5370 113
= 5843 5844
spec 5415 5346 5416
spec 5845 5789 5846
subst 5805 5807 5356 5842 5847
refl 5801
law 5849
subst 5804 5800 5356 5848 5850
+ 112 5386
+ 5369 113
= 5852 5853
spec 5415 64 5416
spec 5854 5790 5855
subst 5799 5801 5357 5851 5856
= 5344 113
= 5343 1
+ 1 548
+ 51 5860
* 5861 5410
+ 5 1289
+ 51 5863
* 5864 5793
= 5865 1
+ 5346 5536
+ 64 5867
+ 5410 5868
+ 5370 5538
+ 5369 5870
+ 5793 5871
= 5872 1
+ 5351 5347
+ 5348 5874
+ 5346 5875
+ 64 5876
+ 5 5877
+ 5374 1238
+ 5371 5879
+ 5370 5880
+ 5369 5881
+ 17 5882
= 5883 1
+ 5 5876
+ 64 5885
+ 17 5881
+ 5369 5887
= 5888 5386
= 5887 1
+ 5 5875
+ 5346 5891
+ 17 5880
+ 5370 5893
= 5894 5393
= 5893 1
+ 5 5874
+ 5348 5897
+ 17 5879
+ 5371 5899
= 5900 5400
+ 17 5407
+ 5374 25
= 5902 5903
spec 4964 5351 4965
spec 5904 5347 5905
refl 5898
law 5907
subst 5901 5897 5788 5906 5908
+ 17 5400
+ 5371 25
= 5910 5911
spec 4964 5348 4965
spec 5912 5874 5913
subst 5896 5898 5789 5909 5914
refl 5892
law 5916
subst 5895 5891 5789 5915 5917
+ 17 5393
+ 5370 25
= 5919 5920
spec 4964 5346 4965
spec 5921 5875 5922
subst 5890 5892 5790 5918 5923
refl 5886
law 5925
subst 5889 5885 5790 5924 5926
+ 17 5386
+ 5369 25
= 5928 5929
spec 4964 64 4965
spec 5930 5876 5931
subst 5884 5886 5791 5927 5932
+ 5347 5868
+ 5 5934
+ 1238 5871
+ 17 5936
= 5937 25
= 5936 1
+ 5347 5867
+ 64 5940
+ 1238 5870
+ 5369 5942
= 5943 5386
= 5942 1
+ 5347 5536
+ 5346 5946
+ 1238 5538
+ 5370 5948
= 5949 5393
= 5948 1
+ 5347 5351
+ 5348 5952
+ 1238 5374
+ 5371 5954
= 5955 5400
spec 5426 5351 5427
refl 5953
law 5958
subst 5956 5952 5874 5957 5959
+ 1238 5400
+ 5371 5424
= 5961 5962
+ 4533 8
+ 4533 1
+ 5 5965
= 5964 5966
all 5967
spec 34 5347 1225
spec 5968 5348 5969
spec 5963 5351 5970
subst 5951 5953 5875 5960 5971
refl 5947
law 5973
subst 5950 5946 5875 5972 5974
+ 1238 5393
+ 5370 5424
= 5976 5977
spec 5968 5346 5969
spec 5978 5536 5979
subst 5945 5947 5876 5975 5980
refl 5941
law 5982
subst 5944 5940 5876 5981 5983
+ 1238 5386
+ 5369 5424
= 5985 5986
spec 5968 64 5969
spec 5987 5867 5988
subst 5939 5941 5877 5984 5989
refl 5935
law 5991
subst 5938 5934 5877 5990 5992
+ 5793 1
+ 17 5424
= 5994 5995
spec 4609 5347 4610
spec 5996 5868 5997
subst 5873 5935 5878 5993 5998
subst 5873 5878 5791 5933 5999
* 51 5410
* 5860 5410
+ 6001 6002
* 51 5793
* 5863 5793
+ 6004 6005
= 6006 1
+ 5410 6002
+ 5793 6005
= 6009 5994
= 6005 1
+ 5346 5351
+ 5744 6012
+ 5370 5374
+ 5746 6014
= 6015 1
+ 5348 6012
+ 64 6017
+ 5371 6014
+ 5369 6019
= 6020 5386
+ 5371 5393
+ 5370 5400
= 6022 6023
+ 5467 1
+ 5 6025
= 5470 6026
all 6027
spec 34 5348 1225
spec 6028 5346 6029
spec 6024 5351 6030
refl 6018
law 6032
subst 6021 6017 5867 6031 6033
spec 5749 6012 5750
subst 6016 6018 5868 6034 6035
* 548 5410
+ 5754 6037
* 5 5793
* 1289 5793
+ 6039 6040
= 6041 1
+ 5744 6037
+ 5746 6040
= 6044 5747
= 6040 1
* 548 5
* 548 5347
+ 6047 6048
* 1289 17
* 1289 1238
+ 6050 6051
= 6052 1
+ 5346 6048
+ 5370 6051
= 6055 5393
= 6051 1
* 112 5347
* 1 6058
* 127 1238
* 5 6060
= 6061 59
= 6060 1
* 662 112
* 5341 127
= 6065 5210
refl 6064
law 6067
subst 6066 662 5347 5765 6068
= 1 6065
* 5341 1
* 127 606
= 6071 6072
all 5232
spec 86 112 1225
spec 6074 17 6075
spec 6073 112 6076
subst 6070 6064 6058 6077 6068
subst 6063 6064 5592 6069 6078
subst 6063 5592 5350 5606 6079
refl 6059
law 6081
subst 6062 6058 5350 6080 6082
* 1289 1
* 5 5218
= 6084 6085
spec 85 112 5215
spec 6086 5347 6087
subst 6057 6059 5351 6083 6088
refl 6054
law 6090
subst 6056 6048 5351 6089 6091
+ 1 6051
= 6052 6093
= 6050 1
* 1 148
* 5 146
= 6097 59
spec 5763 5 5764
refl 6096
law 6100
subst 6098 148 1348 6099 6101
spec 6086 5 6087
subst 6095 6096 5346 6102 6103
refl 6049
law 6105
subst 6094 6047 5346 6104 6106
subst 6053 6054 6012 6092 6107
* 1289 25
+ 6050 6084
= 6109 6110
* 17 225
* 6112 8
* 6112 5
* 6112 1
+ 6114 6115
= 6113 6116
all 6117
spec 74 548 1225
spec 6118 5 6119
spec 6111 5347 6120
subst 6046 6049 6012 6108 6121
refl 6043
law 6123
subst 6045 6037 6012 6122 6124
+ 1 6040
= 6041 6126
refl 6038
law 6128
subst 6127 5754 5744 5759 6129
subst 6042 6043 6013 6125 6130
* 5863 1
+ 59 6084
= 6132 6133
spec 79 548 4784
spec 6134 5410 6135
subst 6011 6038 6013 6131 6136
subst 6011 6013 5868 6036 6137
refl 6008
law 6139
subst 6010 6002 5868 6138 6140
+ 1 6005
= 6006 6142
= 6004 1
* 51 5347
+ 343 6145
* 51 1238
+ 1851 6147
= 6148 1
+ 5 6145
+ 17 6147
= 6151 25
spec 56 5347 1225
refl 6150
law 6154
subst 6152 6145 5347 6153 6155
+ 1 6147
= 6148 6157
spec 56 5 1225
refl 6146
law 6160
subst 6158 343 5 6159 6161
subst 6149 6150 5410 6156 6162
* 51 25
+ 1851 55
= 6164 6165
* 51 8
+ 343 55
= 6167 6168
all 6169
spec 74 51 1225
spec 6170 5 6171
spec 6166 5347 6172
subst 6144 6146 5410 6163 6173
refl 6003
law 6175
subst 6143 6001 5410 6174 6176
subst 6007 6008 5869 6141 6177
* 5864 1
+ 55 6132
= 6179 6180
spec 4876 5860 4877
spec 6181 5410 6182
subst 5866 6003 5869 6178 6183
subst 5866 5869 5791 6000 6184
* 5861 752
* 5864 5342
= 6187 6179
refl 6186
law 6189
subst 6188 752 5410 5769 6190
* 1 5342
= 5343 6192
= 883 1
+ 5860 51
+ 5863 51
= 6196 1
+ 51 548
+ 1 6198
+ 5 415
+ 51 8
= 6200 6201
spec 34 1 1225
spec 33 51 6203
spec 6202 548 6204
+ 548 51
+ 1 6206
+ 1289 51
+ 5 6208
= 6209 8
+ 1289 1
+ 1 1289
= 6211 6212
spec 15 548 1225
spec 6213 51 6214
refl 6207
law 6216
subst 6210 6206 6198 6215 6217
+ 5863 1
+ 5 6211
= 6219 6220
spec 22 548 4652
spec 6221 51 6222
subst 6197 6207 6199 6218 6223
subst 6197 6199 5861 6205 6224
s 5860
= 1 6196
+ 5860 0
s 6228
+ 5863 0
s 6230
= 6231 193
add0 5860
law 6233
refl 6229
law 6235
subst 6232 6228 5860 6234 6236
addS 5860 0
law 6238
subst 6197 6229 6226 6237 6239
refl 6195
law 6241
subst 6227 6195 6226 6240 6242
= 883 193
= 231 1
* 5511 1
* 4853 5
= 6247 1
+ 55 606
+ 343 5567
= 6250 1
+ 1 606
+ 5 5567
= 6253 8
spec 5763 1 5764
refl 6252
law 6256
subst 6254 606 548 6255 6257
+ 1 5567
= 6250 6259
refl 6249
law 6261
subst 6260 55 1 1237 6262
subst 6251 6252 5860 6258 6263
* 4853 1
+ 55 5218
= 6265 6266
spec 4876 112 4877
spec 6267 1 6268
subst 6248 6249 5860 6264 6269
= 231 64
refl 251
law 6272
subst 6271 246 5511 5737 6273
subst 6245 6246 5860 6270 6274
refl 751
law 6276
subst 6244 251 5860 6275 6277
subst 6194 6226 6195 6243 6278
subst 6194 6195 5861 6225 6279
refl 753
law 6281
subst 6193 751 5861 6280 6282
subst 5859 6186 5862 6191 6283
subst 5859 5862 5791 6185 6284
refl 754
law 6286
subst 5858 753 5791 6285 6287
subst 5345 5792 5357 5857 6288
subst 5345 5357 758 5787 6289
gen 6290
gen 6291
gen 6292
gen 6293
mp 763 5340 6294
intro 6295
imp 732 4042
all 6297
imp 6298 89
all 6299
imp 6300 89
imp 204 6301
all 6302
spec 6302 1 1225
spec 92 1 1225
mp 92 6304 6305
intro 6306
imp 263 4042
all 6308
imp 6309 89
all 6310
imp 6311 89
imp 219 6312
imp 6302 6313
all 6314
= 7 0
imp 6316 89
all 6317
imp 6318 89
imp 6319 741
all 6320
imp 6321 89
all 6322
imp 6323 89
imp 97 6324
ind 6302
* 6 112
s 6327
* 6328 1
* 279 0
s 6330
= 6329 6331
imp 6332 89
all 6333
imp 6334 89
imp 6319 6335
all 6336
spec 6322 0 1225
spec 181 1 1225
imp 97 186
imp 361 6340
= 386 17
imp 6342 89
all 6343
imp 6344 89
imp 108 1464
imp 6345 6346
all 6347
spec 125 193 1225
spec 6348 0 6349
spec 6341 1 6350
mp 6319 6351 1225
spec 97 1 1225
mp 97 6352 6353
mp 180 6339 6354
intro 6355
dne 6356
intro 6357
gen 6358
mp 6337 6338 6359
intro 6360
intro 6361
mp 6325 6326 6362
spec 3974 5 3975
mp 102 6364 3977
mp 219 6365 1225
mp 204 1225 6366
= 7 223
imp 6368 89
all 6369
imp 6370 89
* 3450 17
s 6372
= 4052 6373
imp 6374 89
all 6375
imp 6376 89
imp 6371 6377
all 6378
imp 6379 89
all 6380
imp 6381 89
* 693 5
= 6383 4270
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
all 6388
= 113 112
imp 6390 89
all 6391
imp 6392 89
* 807 5
= 6394 4282
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
imp 4033 6401
imp 4208 6402
imp 3448 6403
imp 3441 6404
imp 3007 3498
imp 597 6406
all 6407
* 902 5
s 4308
= 6409 6410
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
imp 219 6417
imp 3579 6418
imp 6408 6419
imp 3494 6420
all 6421
= 415 449
imp 6423 89
all 6424
imp 6425 89
= 59 501
imp 6427 89
all 6428
imp 6429 89
imp 677 6430
imp 597 6431
all 6432
* 934 5
* 2687 1
s 6435
= 6434 6436
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
imp 219 6443
imp 688 6444
imp 6433 6445
imp 6426 6446
all 6447
all 6448
spec 709 112 1225
spec 6449 17 6450
spec 6422 17 6451
spec 6405 5 6452
mp 673 6453 1225
mp 684 6454 1225
spec 92 17 1225
mp 6393 6455 6456
mp 956 6457 1225
= 7 226
imp 6459 89
all 6460
imp 6461 89
* 4413 17
s 6463
= 4445 6464
imp 6465 89
all 6466
imp 6467 89
imp 6462 6468
all 6469
imp 6470 89
all 6471
imp 6472 89
= 7 444
imp 6474 89
all 6475
imp 6476 89
* 3723 1
* 3754 17
s 6479
= 6478 6480
imp 6481 89
all 6482
imp 6483 89
imp 6477 6484
all 6485
imp 6486 89
all 6487
imp 6488 89
* 127 6464
+ 6490 17
* 4413 6491
s 6492
= 4445 6493
imp 6494 89
all 6495
imp 6496 89
imp 6462 6497
all 6498
* 17 4270
+ 6500 1
spec 6487 6501 1225
* 934 1
= 6503 5
imp 6504 89
all 6505
imp 6506 89
s 4523
* 4106 6508
* 112 6508
+ 6510 5
* 3450 6511
s 6512
= 1 6493
* 4413 1
s 6515
* 127 6516
+ 6517 1
* 4413 6518
s 6519
* 4415 6516
= 6520 6521
* 3754 1
s 6523
* 5 6524
+ 6525 1
* 3754 6526
s 6527
* 3754 5
s 6529
* 6530 6524
= 6528 6531
all 6532
spec 720 3450 1225
spec 6533 112 6534
spec 6522 5 6535
refl 6513
law 6537
subst 6514 6513 6509 6536 6538
= 1 127
imp 6540 89
* 4415 6464
= 4445 6542
imp 6543 89
all 6544
imp 6545 89
* 3754 225
s 6547
= 6503 6548
imp 6549 89
all 6550
imp 6551 89
* 6548 5
= 6503 6553
imp 6554 89
all 6555
imp 6556 89
imp 6552 6557
= 4365 17
imp 6559 89
all 6560
imp 6561 89
= 4365 69
imp 6563 89
all 6564
imp 6565 89
imp 6562 6566
all 6567
* 193 362
s 6569
spec 617 6570 1225
spec 6568 4106 6571
spec 6558 6508 6572
= 7 225
imp 6574 89
all 6575
imp 6576 89
= 6478 6548
imp 6578 89
all 6579
imp 6580 89
imp 4442 6581
spec 6582 1 1225
spec 210 1 1225
spec 209 127 6584
spec 620 1 1225
spec 619 127 6586
mp 6462 6587 1225
mp 2839 6585 6588
mp 6541 6589 1225
mp 6577 6583 6590
mp 4449 6573 6591
mp 6546 1225 6592
intro 6593
* 3754 112
s 6595
* 6548 6596
= 6478 6597
imp 6598 89
all 6599
imp 6600 89
= 1 5
refl 1
law 6603
subst 6602 1 127 1225 6604
* 444 501
s 6606
* 6607 1
= 6608 5
imp 6609 89
all 6610
imp 6611 89
* 6508 4106
= 1 6542
* 4415 1
* 1 4415
= 6615 6616
spec 66 4106 1225
spec 6617 6508 6618
refl 6509
law 6620
subst 6614 6509 6613 6619 6621
* 2657 1
= 6623 6464
imp 6624 89
all 6625
imp 6626 89
= 6608 6596
imp 6628 89
all 6629
imp 6630 89
* 6596 5
= 6608 6632
imp 6633 89
all 6634
imp 6635 89
imp 6631 6636
* 1503 939
s 6638
* 6639 1
= 6640 17
imp 6641 89
all 6642
imp 6643 89
= 6640 69
imp 6645 89
all 6646
imp 6647 89
imp 6644 6648
all 6649
spec 617 2628 1225
spec 6650 6508 6651
spec 6637 4106 6652
* 2628 17
= 6654 6508
spec 6625 17 1225
mp 6655 6656 1225
intro 6657
mp 6627 6653 6658
subst 6612 6613 6509 6622 6659
subst 6601 127 1 6605 6660
mp 6546 1225 6661
intro 6662
mp 6541 6594 6663
intro 6664
dne 6665
subst 6507 6509 6513 6539 6666
intro 6667
gen 6668
mp 6499 6502 6669
intro 6670
mp 6489 1225 6671
intro 6672
gen 6673
mp 6386 1225 6674
intro 6675
dne 6676
mp 6473 1225 6677
intro 6678
gen 6679
mp 6389 6458 6680
intro 6681
dne 6682
mp 6382 1225 6683
intro 6684
gen 6685
mp 6300 6367 6686
intro 6687
dne 6688
intro 6689
intro 6690
gen 6691
mp 6315 6363 6692
mp 6303 6307 6693
intro 6694
intro 6695
gen 6696
gen 6697
mp 750 6296 6698
intro 6699
s 148
* 17 6701
+ 6702 5
* 112 6703
s 6704
= 6705 1
* 17 17
* 5 6707
* 1 6708
* 1 17
+ 6710 5369
+ 6709 6711
+ 51 6712
s 662
* 6714 6701
= 1 6715
= 6715 1
+ 51 5369
+ 51 6710
* 6718 6719
+ 51 5347
+ 51 1348
* 6721 6722
= 6723 1
+ 6709 5369
+ 6719 6725
* 5 5350
+ 6727 5347
+ 6722 6728
= 6729 1
+ 6710 6725
+ 51 6731
+ 1348 6728
+ 51 6733
= 6734 415
+ 6727 1
+ 1348 6736
+ 1348 1
+ 6727 6738
= 6737 6739
+ 1640 8
+ 1640 1
+ 5 6742
= 6741 6743
all 6744
spec 34 6710 1225
spec 6745 6709 6746
spec 6740 5369 6747
refl 6732
law 6749
subst 6735 6731 6712 6748 6750
+ 6722 1
+ 51 6738
= 6752 6753
+ 4872 1
= 6755 6201
all 6756
spec 23 51 1225
spec 6757 6710 6758
spec 6754 6725 6759
subst 6730 6732 6713 6751 6760
* 51 6719
* 5369 6719
+ 6762 6763
* 51 6722
* 5347 6722
+ 6765 6766
= 6767 1
+ 6719 6763
+ 6722 6766
= 6770 6752
= 6766 1
+ 5369 6709
+ 5347 1
+ 1 5347
= 6774 6775
spec 15 5369 1225
spec 6776 6709 6777
* 5369 6710
+ 5664 6779
* 5347 51
* 5347 1348
+ 6781 6782
= 6783 1
+ 5369 6779
+ 5347 6782
= 6786 6774
= 6782 1
* 1 6707
* 5 6789
* 5 5349
* 17 6791
= 6792 1
* 64 6707
spec 5673 6707 5674
* 59 6707
* 69 5349
* 1 5349
= 6797 6798
= 70 6710
spec 66 5 1225
spec 6800 1 6801
refl 6796
law 6803
subst 6799 59 64 6802 6804
= 1 6797
* 148 1
* 112 59
= 6807 6808
all 6809
spec 86 5 1225
spec 6810 1 6811
spec 84 6707 6812
subst 6806 6796 6790 6813 6804
subst 6793 6796 6794 6805 6814
subst 6793 6794 6709 6795 6815
* 17 6710
* 5 6817
* 112 1348
* 17 6819
= 6820 70
= 6819 1
* 6710 17
* 1348 1
* 5 606
= 6824 6825
spec 85 17 5215
spec 6826 17 6827
* 70 17
* 148 112
= 6830 548
= 606 548
spec 66 17 1225
spec 6832 1 6833
refl 6829
law 6835
subst 6831 70 6710 6834 6836
= 1 6830
spec 5603 1 5604
spec 6809 17 6839
subst 6838 6829 6817 6840 6836
subst 6822 6829 6823 6837 6841
subst 6822 6823 6789 6828 6842
refl 6818
law 6844
subst 6821 6817 6789 6843 6845
* 17 606
= 5691 6847
spec 6810 17 6811
spec 6848 6710 6849
subst 6788 6818 6790 6846 6850
subst 6788 6790 6709 6816 6851
refl 6785
law 6853
subst 6787 6779 6709 6852 6854
+ 1 6782
= 6783 6856
spec 53 5369 1225
refl 6780
law 6859
subst 6857 5664 5369 6858 6860
subst 6784 6785 6773 6855 6861
* 5347 415
+ 6781 5691
= 6863 6864
* 1238 8
* 1238 5
+ 6867 5597
= 6866 6868
all 6869
spec 74 5369 1225
spec 6870 51 6871
spec 6865 6710 6872
subst 6772 6780 6773 6862 6873
subst 6772 6773 6725 6778 6874
refl 6769
law 6876
subst 6771 6763 6725 6875 6877
+ 1 6766
= 6767 6879
= 6765 1
* 51 6710
+ 1318 6882
* 51 1348
+ 1318 6884
= 6885 1
+ 51 6882
+ 51 6884
= 6888 415
spec 56 6710 1225
refl 6887
law 6891
subst 6889 6882 6710 6890 6892
+ 1 6884
= 6885 6894
refl 6883
law 6896
subst 6895 1318 51 1401 6897
subst 6886 6887 6719 6893 6898
* 51 415
+ 1318 55
= 6900 6901
spec 6170 51 6171
spec 6902 6710 6903
subst 6881 6883 6719 6899 6904
refl 6764
law 6906
subst 6880 6762 6719 6905 6907
subst 6768 6769 6726 6878 6908
* 6721 1
+ 55 5691
= 6910 6911
spec 4876 5369 4877
spec 6912 6719 6913
subst 6724 6764 6726 6909 6914
subst 6724 6726 6713 6761 6915
* 6718 711
* 6721 6701
= 6918 6910
= 6701 1
+ 6710 51
+ 1 1348
= 6738 6922
spec 15 6710 1225
spec 6923 51 6924
s 6710
+ 1348 51
= 1 6927
= 6927 1
+ 6710 0
s 6930
+ 1348 0
s 6932
= 6933 193
add0 6710
law 6935
refl 6931
law 6937
subst 6934 6930 6710 6936 6938
addS 6710 0
law 6940
subst 6929 6931 6926 6939 6941
refl 6921
law 6943
subst 6928 6921 6926 6942 6944
= 6701 193
refl 711
law 6947
subst 6946 70 6710 6834 6948
subst 6920 6926 6921 6945 6949
subst 6920 6921 6719 6925 6950
refl 6917
law 6952
subst 6919 711 6719 6951 6953
* 1 6701
= 6715 6955
= 6714 1
+ 5369 51
spec 6776 51 6777
s 5369
+ 5347 51
= 1 6961
= 6961 1
+ 5369 0
s 6964
+ 5347 0
s 6966
= 6967 193
add0 5369
law 6969
refl 6965
law 6971
subst 6968 6964 5369 6970 6972
addS 5369 0
law 6974
subst 6963 6965 6960 6973 6975
refl 6958
law 6977
subst 6962 6958 6960 6976 6978
= 6714 193
spec 6832 5 6833
refl 716
law 6982
subst 6980 69 5369 6981 6983
subst 6957 6960 6958 6979 6984
subst 6957 6958 6718 6959 6985
refl 717
law 6987
subst 6956 716 6718 6986 6988
subst 6717 6917 6720 6954 6989
subst 6717 6720 6713 6916 6990
subst 6716 717 6713 6991 6988
+ 6712 51
+ 1348 5347
+ 6727 6994
+ 6995 51
= 6996 1
+ 51 6711
+ 6709 6998
+ 6727 415
+ 51 6736
= 7000 7001
* 17 5373
+ 7003 8
+ 7003 1
+ 5 7005
= 7004 7006
all 7007
spec 34 6709 1225
spec 7008 51 7009
spec 7002 6711 7010
+ 6711 51
+ 6709 7012
+ 6994 51
+ 6727 7014
= 7015 6736
= 7014 1
+ 6710 6718
+ 1348 415
= 7019 6753
spec 6745 51 6746
spec 7020 5369 7021
+ 6710 6958
+ 1348 6961
= 7024 6738
refl 7023
law 7026
subst 7025 6958 6718 6959 7027
+ 6994 1
+ 1348 6774
= 7029 7030
+ 1640 5
+ 7032 1
= 7033 6741
all 7034
spec 23 6710 1225
spec 7035 5369 7036
spec 7031 51 7037
subst 7017 7023 7018 7028 7038
subst 7017 7018 6998 7022 7039
refl 7013
law 7041
subst 7016 7012 6998 7040 7042
+ 6995 1
+ 6727 7029
= 7044 7045
+ 7003 5
+ 7047 1
= 7048 7004
all 7049
spec 23 6709 1225
spec 7050 6711 7051
spec 7046 51 7052
subst 6997 7013 6999 7043 7053
subst 6997 6999 6713 7011 7054
s 6712
= 1 6996
+ 6712 0
s 7058
+ 6995 0
s 7060
= 7061 193
add0 6712
law 7063
refl 7059
law 7065
subst 7062 7058 6712 7064 7066
addS 6712 0
law 7068
subst 6997 7059 7056 7067 7069
refl 6993
law 7071
subst 7057 6993 7056 7070 7072
= 6705 193
= 6704 1
* 1 5369
+ 7076 5
+ 1 7077
* 17 7078
* 5 5347
+ 7080 17
+ 5 7081
* 112 7082
= 7083 1
* 17 7077
+ 70 7085
* 112 7081
+ 148 7087
= 7088 1
+ 6710 7085
+ 1348 7087
= 7091 6738
= 7087 1
* 17 7076
+ 7094 69
* 112 7080
+ 7096 662
= 7097 1
+ 6709 69
+ 6727 662
= 7100 6736
refl 7099
law 7102
subst 7101 69 5369 6981 7103
+ 1 662
= 7097 7105
= 7096 1
* 17 5369
* 1 7108
* 5 6058
= 7110 59
= 6058 1
* 5369 17
spec 6848 17 6849
* 69 17
= 6064 548
refl 7115
law 7117
subst 7116 69 5369 6981 7118
= 1 6064
* 662 1
* 112 70
= 7121 7122
spec 5603 5 5604
spec 7123 17 7124
subst 7120 7115 7108 7125 7118
subst 7112 7115 7113 7119 7126
subst 7112 7113 6708 7114 7127
refl 7109
law 7129
subst 7111 7108 6708 7128 7130
* 6710 5369
spec 6826 5369 6827
* 70 5369
* 148 5347
= 7135 5348
refl 7134
law 7137
subst 7136 70 6710 6834 7138
= 1 7135
spec 6809 5369 6839
subst 7140 7134 7094 7141 7138
subst 7107 7134 7132 7139 7142
subst 7107 7132 7109 7133 7143
subst 7107 7109 6709 7131 7144
refl 7095
law 7146
subst 7106 7094 6709 7145 7147
subst 7098 7099 6725 7104 7148
+ 7080 1
* 112 7150
+ 7096 606
= 7151 7152
spec 5570 7076 5571
spec 7153 5 7154
subst 7093 7095 6725 7149 7155
refl 7090
law 7157
subst 7092 7085 6725 7156 7158
+ 1 7087
= 7088 7160
refl 7086
law 7162
subst 7161 70 6710 6834 7163
subst 7089 7090 6731 7159 7164
spec 5570 1 5571
spec 4720 7077 7166
subst 7084 7086 6731 7165 7167
subst 7084 6731 6712 6748 7168
= 6704 606
= 6703 1
+ 7077 1
+ 7081 5
= 7173 1
+ 7076 13
+ 7080 8
+ 5 7150
= 7176 7177
* 17 1238
+ 7179 8
+ 7179 1
+ 5 7181
= 7180 7182
all 7183
spec 34 7076 1225
spec 7184 1 7185
spec 7178 5 7186
+ 7076 8
+ 7080 18
= 7189 7150
refl 7188
law 7191
subst 7190 8 13 4922 7192
+ 7081 1
+ 7080 25
= 7194 7195
+ 7179 5
+ 7197 1
= 7198 7180
all 7199
spec 23 7076 1225
spec 7200 5 7201
spec 7196 1 7202
subst 7174 7188 7175 7193 7203
subst 7174 7175 7078 7187 7204
= 6703 13
= 6702 1
* 5 6719
* 17 6722
= 7209 1
+ 5 7076
spec 4011 7076 4012
* 5 6710
+ 4704 7213
* 17 1348
+ 4707 7215
= 7216 1
+ 5 7213
+ 17 7215
= 7219 25
= 7215 1
* 64 17
spec 5673 17 5674
* 59 17
* 69 112
= 7225 548
refl 7224
law 7227
subst 7226 59 64 6802 7228
= 1 7225
spec 84 17 6812
subst 7230 7224 7213 7231 7228
subst 7221 7224 7222 7229 7232
subst 7221 7222 7076 7223 7233
refl 7218
law 7235
subst 7220 7213 7076 7234 7236
+ 1 7215
= 7216 7238
refl 7214
law 7240
subst 7239 4704 5 4730 7241
subst 7217 7218 7211 7237 7242
spec 4737 6710 4738
subst 7210 7214 7211 7243 7244
subst 7210 7211 7077 7212 7245
= 6702 70
refl 712
law 7248
subst 7247 711 6719 6951 7249
subst 7207 7208 7077 7246 7250
refl 713
law 7252
subst 7206 712 7077 7251 7253
subst 7171 7172 7078 7205 7254
refl 714
law 7256
subst 7170 713 7078 7255 7257
subst 7075 7079 6712 7169 7258
refl 715
law 7260
subst 7074 714 6712 7259 7261
subst 6706 7056 6993 7073 7262
subst 6706 6993 6713 7055 7263
subst 6706 6713 717 6992 7264
gen 7265
gen 7266
gen 7267
mp 721 6700 7268
intro 7269
* 1958 5
* 2628 1
s 7272
= 7271 7273
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
= 58 225
imp 7281 89
all 7282
spec 3447 193 1225
spec 419 1 1225
mp 419 7284 7285
= 113 127
imp 7287 89
all 7288
imp 7289 89
imp 853 186
imp 3321 7291
spec 6348 17 6349
spec 7292 112 7293
+ 193 5
= 7295 17
spec 730 5 1225
+ 6 17
= 7298 1
+ 51 13
+ 168 5
= 1 7301
= 7301 1
+ 51 17
+ 7304 5
= 7305 1
+ 51 18
= 7307 415
refl 6201
law 7309
subst 7308 8 13 4922 7310
+ 7304 1
+ 51 25
= 7312 7313
spec 6757 5 6758
spec 7314 1 7315
subst 7306 6201 7300 7311 7316
= 7301 13
= 168 1
+ 5 51
spec 4011 51 4012
+ 17 51
= 1 7322
= 7322 1
+ 5 0
s 7325
+ 17 0
s 7327
= 7328 193
add0 5
law 7330
refl 7326
law 7332
subst 7329 7325 5 7331 7333
addS 5 0
law 7335
subst 7324 7326 6 7334 7336
refl 7320
law 7338
subst 7323 7320 6 7337 7339
subst 7319 7320 4872 7321 7340
refl 7
law 7342
subst 7318 6 4872 7341 7343
subst 7303 6755 7300 7317 7344
subst 7302 7 7300 7345 7343
+ 415 5
spec 6757 1 6758
spec 6756 5 7348
= 7298 42
= 6 1
spec 15 1 1225
spec 14 51 7352
= 1 7320
= 7320 1
s 1410
= 7326 193
add0 1
law 7358
refl 7356
law 7360
subst 7357 1410 1 7359 7361
addS 1 0
law 7363
subst 7355 7356 193 7362 7364
refl 1428
law 7366
subst 7354 1428 193 7365 7367
subst 7351 1428 415 7353 7368
refl 7295
law 7370
subst 7350 193 415 7369 7371
subst 7299 7347 7300 7349 7372
subst 7299 7300 7 7346 7373
subst 7299 7 17 1225 7374
mp 7296 7297 7375
intro 7376
mp 732 7294 7377
mp 7290 7378 1225
mp 4033 7286 7379
* 3601 5
s 6623
= 7381 7382
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
* 1958 1
* 1957 1957
* 1957 7391
s 7392
= 7390 7393
imp 7394 89
all 7395
= 415 1957
imp 7397 89
all 7398
imp 7399 89
spec 660 689 1225
= 415 231
imp 7402 89
all 7403
imp 7404 89
imp 597 7405
imp 4216 7406
spec 604 168 1225
spec 7407 225 7408
mp 4212 7409 4247
mp 3494 7410 1225
mp 7400 7401 7411
* 226 501
s 7413
* 7414 5
s 6608
= 7415 7416
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
* 223 17
* 223 3600
* 7424 7425
+ 7426 5
* 3601 7427
= 7428 7382
imp 7429 89
all 7430
imp 7431 89
* 246 5
* 246 1957
* 7433 7434
+ 7435 1
spec 7421 7436 1225
* 1958 7436
* 2628 7435
s 7439
= 7438 7440
spec 7430 7435 1225
= 7428 1
* 1958 7435
+ 7444 7390
* 3601 7426
+ 7446 7381
= 7447 1
+ 7444 7393
* 3600 3600
* 3600 7450
s 7451
+ 7446 7452
= 7453 1
* 806 7435
s 7455
+ 7444 7456
* 2541 7426
s 7458
+ 7446 7459
= 7460 1
+ 1958 806
* 7462 7435
s 7463
+ 3601 2541
* 7465 7426
s 7466
* 1 7426
s 7468
= 7467 7469
= 1 2657
= 2657 1
+ 246 168
* 7473 362
s 7474
+ 223 246
* 7476 449
s 7477
= 7478 1
+ 1957 806
s 7480
= 1 7465
+ 3601 1
+ 3600 1
s 7484
= 7483 7485
spec 11 1957 1225
spec 7486 806 7487
refl 7462
law 7489
subst 7482 7462 7481 7488 7490
= 7478 193
* 7476 1
+ 234 251
= 7493 7494
+ 226 5
* 7496 1
* 226 1
+ 7498 59
= 7497 7499
all 7500
spec 80 246 1225
spec 7501 168 7502
spec 7495 362 7503
refl 7475
law 7505
subst 7492 7474 7480 7504 7506
subst 7479 7481 7462 7491 7507
* 1 449
s 7509
= 2657 7510
+ 246 17
s 7512
= 1 7476
addS 246 17
law 7515
refl 7473
law 7517
subst 7514 7473 7513 7516 7518
= 226 193
+ 223 112
= 1 7521
refl 7512
law 7523
subst 7522 7512 127 1225 7524
refl 223
law 7526
subst 7520 127 7512 7525 7527
subst 4884 7513 7473 7519 7528
refl 2628
law 7530
subst 7511 223 7473 7529 7531
subst 7472 7475 7462 7508 7532
subst 7471 2628 7462 7533 7531
refl 7464
law 7535
subst 7470 7462 2628 7534 7536
+ 7444 7455
s 7538
+ 7446 7458
s 7540
= 7541 193
= 1 7466
* 7465 1
* 3601 1
* 2541 1
+ 7545 7546
= 7544 7547
+ 7414 5
* 7549 1
* 7414 1
+ 7551 59
= 7550 7552
all 7553
spec 80 1958 1225
spec 7554 806 7555
spec 7548 7435 7556
refl 7463
law 7558
subst 7543 7463 7538 7557 7559
refl 7539
law 7561
subst 7542 7538 7463 7560 7562
addS 7444 7455
law 7564
subst 7461 7539 7464 7563 7565
subst 7461 7464 7440 7537 7566
+ 7446 193
= 7453 7568
= 1 7458
= 7458 1
* 168 7433
* 362 7434
* 7572 7573
* 449 7425
* 1 7575
= 7576 7451
* 246 7424
= 1 7578
= 7578 1
* 168 5
* 246 7581
* 246 17
* 223 7583
= 7584 234
refl 7582
law 7586
subst 7585 7581 362 1225 7587
+ 7080 1348
+ 5369 7589
+ 5 7590
= 1 7584
= 7584 1
+ 5 5369
* 5511 7594
* 4853 5352
= 7596 1
+ 7594 7589
+ 5352 1
+ 17 6774
= 7599 7600
spec 4609 5369 4610
spec 7601 7589 7602
* 51 7594
* 112 7594
+ 7604 7605
* 51 5352
* 127 5352
+ 7607 7608
= 7609 1
+ 7594 7605
+ 5352 7608
= 7612 7599
= 7608 1
+ 1348 7080
+ 1 1640
= 6742 7616
spec 15 1348 1225
spec 7617 7080 7618
* 112 5369
+ 148 7620
* 127 5347
+ 146 7622
= 7623 1
+ 1348 7620
+ 1640 7622
= 7626 6742
= 7622 1
* 5 662
* 17 5341
= 7630 70
refl 7629
law 7632
subst 7631 662 5347 5765 7633
* 1348 17
* 1640 1
* 17 5218
= 7636 7637
spec 6810 112 6811
spec 7638 17 7639
* 148 17
* 146 112
= 7642 548
refl 7641
law 7644
subst 7643 148 1348 6099 7645
= 1 7642
* 146 1
* 127 70
= 7648 7649
spec 6074 5 6075
spec 7650 17 7651
subst 7647 7641 7620 7652 7645
subst 7628 7641 7635 7646 7653
subst 7628 7635 7629 7640 7654
subst 7628 7629 7080 7634 7655
refl 7625
law 7657
subst 7627 7620 7080 7656 7658
+ 1 7622
= 7623 7660
refl 7621
law 7662
subst 7661 148 1348 6099 7663
subst 7624 7625 7615 7659 7664
* 127 25
+ 146 5218
= 7666 7667
* 225 8
+ 5220 4869
= 7669 7670
all 7671
spec 74 112 1225
spec 7672 5 7673
spec 7668 5369 7674
subst 7614 7621 7615 7665 7675
subst 7614 7615 7589 7619 7676
refl 7611
law 7678
subst 7613 7605 7589 7677 7679
+ 1 7608
= 7609 7681
= 7607 1
* 51 5369
+ 343 7684
+ 1851 6145
= 7686 1
+ 5 7684
+ 17 6145
= 7689 25
spec 56 5369 1225
refl 7688
law 7692
subst 7690 7684 5369 7691 7693
+ 1 6145
= 7686 7695
refl 7685
law 7697
subst 7696 343 5 6159 7698
subst 7687 7688 7594 7694 7699
spec 6166 5369 6172
subst 7683 7685 7594 7700 7701
refl 7606
law 7703
subst 7682 7604 7594 7702 7704
subst 7610 7611 7598 7680 7705
spec 6267 7594 6268
subst 7597 7606 7598 7706 7707
subst 7597 7598 7591 7603 7708
* 5511 7581
* 4853 7583
= 7711 6265
= 7583 1
* 7304 5
* 5511 17
= 7715 1
+ 343 69
+ 1851 662
= 7718 1
+ 5 69
+ 17 662
= 7721 25
refl 7720
law 7723
subst 7722 69 5369 6981 7724
= 7718 7105
refl 7717
law 7727
subst 7726 343 5 6159 7728
subst 7719 7720 7594 7725 7729
= 6246 6249
spec 4876 17 4877
spec 7731 5 7732
subst 7716 7717 7594 7730 7733
= 7583 6710
= 246 1
spec 3124 51 3125
= 1 5719
= 5719 1
= 5724 193
add0 17
law 7741
refl 7328
law 7743
subst 7740 7327 17 7742 7744
addS 17 0
law 7746
subst 7739 7328 168 7745 7747
refl 7322
law 7749
subst 7738 7322 168 7748 7750
subst 7736 7322 7304 7737 7751
refl 7581
law 7753
subst 7735 168 7304 7752 7754
subst 7713 7714 7594 7734 7755
refl 7710
law 7757
subst 7712 7581 7594 7756 7758
* 1 7583
= 7584 7760
subst 7761 246 5511 5737 7587
subst 7593 7710 7595 7759 7762
subst 7593 7595 7591 7709 7763
subst 7592 7582 7591 7764 7587
+ 5 1348
* 7304 7766
+ 17 1640
* 5511 7768
= 7769 1
+ 5369 7080
+ 7766 7771
+ 5347 7179
+ 7768 7773
= 7774 1
+ 1348 7771
+ 5 7776
+ 1640 7773
+ 17 7778
= 7779 25
= 7778 1
+ 5369 7615
+ 1640 7179
+ 5347 7783
= 7784 6774
refl 7782
law 7786
subst 7785 7615 7589 7619 7787
+ 1640 6774
+ 5347 6742
= 7789 7790
+ 989 8
+ 989 1
+ 5 7793
= 7792 7794
all 7795
spec 34 1348 1225
spec 7796 5369 7797
spec 7791 7080 7798
subst 7781 7782 7590 7788 7799
refl 7777
law 7801
subst 7780 7776 7590 7800 7802
+ 7768 1
+ 17 6742
= 7804 7805
spec 4609 1348 4610
spec 7806 7771 7807
subst 7775 7777 7591 7803 7808
* 51 7766
* 17 7766
+ 7810 7811
* 51 7768
* 112 7768
+ 7813 7814
= 7815 1
+ 7766 7811
+ 7768 7814
= 7818 7804
= 7814 1
+ 69 7215
* 112 1640
+ 662 7822
= 7823 1
+ 5369 7215
+ 5347 7822
= 7826 6774
= 7822 1
* 5369 112
spec 6848 112 6849
* 662 127
= 7831 5210
refl 7225
law 7833
subst 7832 69 5369 6981 7834
= 1 7831
spec 7123 112 7124
subst 7836 7225 7215 7837 7834
subst 7828 7225 7829 7835 7838
subst 7828 7829 7080 7830 7839
refl 7825
law 7841
subst 7827 7215 7080 7840 7842
+ 1 7822
= 7823 7844
refl 7821
law 7846
subst 7845 69 5369 6981 7847
subst 7824 7825 7771 7843 7848
* 112 25
+ 662 606
= 7850 7851
spec 5570 5 5571
spec 7852 1348 7853
subst 7820 7821 7771 7849 7854
refl 7817
law 7856
subst 7819 7811 7771 7855 7857
+ 1 7814
= 7815 7859
= 7813 1
+ 343 6884
* 51 1640
+ 1851 7863
= 7864 1
+ 5 6884
+ 17 7863
= 7867 25
spec 56 1348 1225
refl 7866
law 7870
subst 7868 6884 1348 7869 7871
+ 1 7863
= 7864 7873
refl 7862
law 7875
subst 7874 343 5 6159 7876
subst 7865 7866 7766 7872 7877
spec 6166 1348 6172
subst 7861 7862 7766 7878 7879
refl 7812
law 7881
subst 7860 7810 7766 7880 7882
subst 7816 7817 7772 7858 7883
spec 7731 7766 7732
subst 7770 7812 7772 7884 7885
subst 7770 7772 7591 7809 7886
* 7304 7433
* 5511 7424
= 7889 6246
= 7424 1
* 5511 5
* 4853 17
= 7893 1
+ 343 148
+ 1851 146
= 7896 1
+ 5 148
+ 17 146
= 7899 25
refl 7898
law 7901
subst 7900 148 1348 6099 7902
+ 1 146
= 7896 7904
refl 7895
law 7906
subst 7905 343 5 6159 7907
subst 7897 7898 7766 7903 7908
spec 6267 5 6268
subst 7894 7895 7766 7909 7910
= 7424 6710
refl 7433
law 7913
subst 7912 246 5511 5737 7914
subst 7891 7892 7766 7911 7915
refl 7888
law 7917
subst 7890 7433 7766 7916 7918
* 1 7424
= 7578 7920
refl 7572
law 7922
subst 7921 168 7304 7752 7923
subst 7580 7888 7767 7919 7924
subst 7580 7767 7591 7887 7925
subst 7580 7591 7582 7765 7926
subst 7580 7582 1957 7588 7927
subst 7579 7572 1957 7928 7923
* 3600 1
= 7930 7451
= 1 7575
= 7575 1
* 362 246
* 7934 1957
* 449 223
* 7936 3600
* 1 3600
= 7937 7938
* 449 1
= 7940 7509
spec 66 362 1225
spec 7941 246 7942
refl 7935
law 7944
subst 7939 7934 1957 7943 7945
= 1 7937
* 7936 1
* 449 234
= 7948 7949
* 501 5
* 7951 1
* 501 59
= 7952 7953
all 7954
spec 86 362 1225
spec 7955 246 7956
spec 7950 1957 7957
subst 7947 7935 7573 7958 7945
subst 7933 7935 7391 7946 7959
refl 7573
law 7961
subst 7932 7573 7391 7960 7962
refl 7392
law 7964
subst 7931 7391 7573 7963 7965
subst 7577 1957 7572 7929 7966
* 7424 1
* 2541 7968
* 7578 7940
= 7969 7970
* 2587 59
* 501 1
* 231 7973
= 7972 7974
all 7975
* 226 17
* 7977 59
* 521 70
= 7978 7979
all 7980
all 7981
spec 668 168 1225
spec 7982 362 7983
spec 7976 7433 7984
spec 7971 7434 7985
subst 7571 7574 7392 7967 7986
refl 7455
law 7988
subst 7570 7455 7392 7987 7989
refl 7449
law 7991
subst 7569 7392 7455 7990 7992
subst 7454 7457 7440 7567 7993
+ 7446 1
= 7447 7995
refl 7445
law 7997
subst 7996 7390 7393 1225 7998
subst 7448 7449 7440 7994 7999
+ 7426 1
* 3601 8001
+ 7446 7545
= 8002 8003
* 7414 8
+ 7415 7551
= 8005 8006
all 8007
spec 74 1958 1225
spec 8008 7435 8009
spec 8004 1 8010
subst 7443 7445 7440 8000 8011
mp 7441 7442 8012
intro 8013
mp 7432 7437 8014
intro 8015
mp 7423 1225 8016
intro 8017
gen 8018
mp 7396 7412 8019
intro 8020
dne 8021
mp 7389 1225 8022
intro 8023
gen 8024
mp 7283 7380 8025
intro 8026
dne 8027
mp 7280 1225 8028
intro 8029
gen 8030
mp 218 1225 8031
intro 8032
dne 8033
intro 8034
intro 8035
intro 8036
intro 8037
gen 8038
gen 8039
gen 8040
gen 8041
mp 710 7270 8042
intro 8043
* 5341 69
= 8045 1
* 112 83
* 112 69
* 127 8048
= 8049 1
* 112 5672
* 146 148
= 1 8052
spec 7650 70 7651
refl 664
law 8055
subst 8053 664 8051 8054 8056
= 8049 5218
= 8048 1
* 17 148
= 1 8060
= 8060 1
= 8060 70
refl 5672
law 8064
subst 8063 70 6710 6834 8065
subst 8062 7213 7076 7234 8066
subst 8061 5672 7076 8067 8065
* 17 64
= 7620 1
* 1 69
= 7629 59
refl 8071
law 8073
subst 8072 69 5369 6981 8074
* 6710 5
spec 6826 5 6827
* 70 5
= 7641 6710
refl 8078
law 8080
subst 8079 70 6710 6834 8081
= 1 7641
spec 6809 5 6839
subst 8083 8078 8069 8084 8081
subst 8070 8078 8076 8082 8085
subst 8070 8076 8071 8077 8086
subst 8070 8071 7076 8075 8087
= 8048 606
refl 83
law 8090
subst 8089 59 64 6802 8091
subst 8059 8069 7076 8088 8092
subst 8059 7076 5672 8068 8093
refl 8047
law 8095
subst 8058 83 5672 8094 8096
subst 8050 8051 664 8057 8097
spec 6073 59 6076
subst 8046 8047 664 8098 8099
gen 8100
gen 8101
gen 8102
gen 8103
mp 669 8044 8104
intro 8105
spec 651 1 1225
mp 597 8107 1225
* 168 1
* 17 6707
s 8110
= 8109 8111
imp 8112 89
all 8113
imp 8114 89
s 59
* 6 8116
= 8117 655
spec 8113 8116 1225
s 64
* 193 8120
* 1 1
* 1 8122
s 8123
= 8121 8124
subst 2228 5 193 1225 2230
* 6 5
s 8127
* 2212 8128
= 8129 1
+ 8122 8123
+ 8122 8131
+ 8122 8132
+ 1 8133
+ 1 8134
+ 1 8135
+ 51 8136
+ 51 8137
* 193 193
* 193 8139
s 8140
* 6 6
* 6 8142
s 8143
= 1 8144
= 8144 1
+ 8137 51
+ 653 654
+ 653 8148
+ 653 8149
+ 5 8150
+ 5 8151
+ 5 8152
+ 51 8153
+ 8154 51
= 8155 1
+ 8136 51
+ 51 8157
+ 8153 51
+ 51 8159
= 8160 415
= 8159 1
+ 51 8135
+ 1 8163
spec 6202 8135 6204
+ 8135 51
+ 1 8166
+ 8152 51
+ 5 8168
= 8169 8
= 8168 1
+ 51 8134
+ 1 8172
spec 6202 8134 6204
+ 8134 51
+ 1 8175
+ 8151 51
+ 5 8177
= 8178 8
= 8177 1
+ 51 8133
+ 1 8181
spec 6202 8133 6204
+ 8133 51
+ 1 8184
+ 8150 51
+ 5 8186
= 8187 8
= 8186 1
+ 51 8132
+ 8122 8190
+ 653 415
+ 653 1
+ 51 8193
= 8192 8194
+ 6707 8
+ 6707 1
+ 5 8197
= 8196 8198
all 8199
spec 34 8122 1225
spec 8200 51 8201
spec 8195 8132 8202
+ 8132 51
+ 8122 8204
+ 8149 51
+ 653 8206
= 8207 8193
= 8206 1
+ 51 8131
+ 8122 8210
spec 8195 8131 8202
+ 8131 51
+ 8122 8213
+ 8148 51
+ 653 8215
= 8216 8193
= 8215 1
+ 51 8123
+ 8122 8219
spec 8195 8123 8202
+ 8123 51
+ 8122 8222
+ 654 51
+ 653 8224
= 8225 8193
+ 654 1
+ 1 654
= 8227 8228
spec 15 8123 1225
spec 8229 51 8230
refl 8223
law 8232
subst 8226 8222 8219 8231 8233
+ 8148 1
+ 653 8227
= 8235 8236
+ 6707 5
+ 8238 1
= 8239 8196
all 8240
spec 23 8122 1225
spec 8241 8123 8242
spec 8237 51 8243
subst 8218 8223 8220 8234 8244
subst 8218 8220 8210 8221 8245
refl 8214
law 8247
subst 8217 8213 8210 8246 8248
+ 8149 1
+ 653 8235
= 8250 8251
spec 8241 8131 8242
spec 8252 51 8253
subst 8209 8214 8211 8249 8254
subst 8209 8211 8190 8212 8255
refl 8205
law 8257
subst 8208 8204 8190 8256 8258
+ 8150 1
+ 653 8250
= 8260 8261
spec 8241 8132 8242
spec 8262 51 8263
subst 8189 8205 8191 8259 8264
subst 8189 8191 8181 8203 8265
refl 8185
law 8267
subst 8188 8184 8181 8266 8268
+ 8151 1
+ 5 8260
= 8270 8271
spec 22 8133 4652
spec 8272 51 8273
subst 8180 8185 8182 8269 8274
subst 8180 8182 8172 8183 8275
refl 8176
law 8277
subst 8179 8175 8172 8276 8278
+ 8152 1
+ 5 8270
= 8280 8281
spec 22 8134 4652
spec 8282 51 8283
subst 8171 8176 8173 8279 8284
subst 8171 8173 8163 8174 8285
refl 8167
law 8287
subst 8170 8166 8163 8286 8288
+ 8153 1
+ 5 8280
= 8290 8291
spec 22 8135 4652
spec 8292 51 8293
subst 8162 8167 8164 8289 8294
subst 8162 8164 8137 8165 8295
refl 8158
law 8297
subst 8161 8157 8137 8296 8298
+ 8154 1
+ 51 8290
= 8300 8301
spec 6757 8136 6758
spec 8302 51 8303
subst 8156 8158 8138 8299 8304
s 8137
= 1 8155
+ 8137 0
s 8308
+ 8154 0
s 8310
= 8311 193
add0 8137
law 8313
refl 8309
law 8315
subst 8312 8308 8137 8314 8316
addS 8137 0
law 8318
subst 8156 8309 8306 8317 8319
refl 8147
law 8321
subst 8307 8147 8306 8320 8322
= 8144 193
= 8143 1
+ 1 8122
+ 1 8326
+ 51 8327
* 415 8328
+ 5 653
+ 5 8330
+ 51 8331
* 4872 8332
= 8333 1
+ 1 8132
+ 8328 8335
+ 5 8149
+ 8332 8337
= 8338 1
+ 8327 8335
+ 51 8340
+ 8331 8337
+ 51 8342
= 8343 415
= 8342 1
+ 8326 8335
+ 1 8346
+ 8330 8337
+ 5 8348
= 8349 8
= 8348 1
+ 8122 8335
+ 1 8352
+ 653 8337
+ 5 8354
= 8355 8
+ 653 8
+ 5 8193
= 8357 8358
spec 8200 1 8201
spec 8359 8132 8360
refl 8353
law 8362
subst 8356 8352 8134 8361 8363
+ 8330 1
= 8365 8358
spec 22 8122 4652
spec 8366 8335 8367
subst 8351 8353 8135 8364 8368
refl 8347
law 8370
subst 8350 8346 8135 8369 8371
+ 8331 1
+ 5 8365
= 8373 8374
spec 22 8326 4652
spec 8375 8335 8376
subst 8345 8347 8136 8372 8377
refl 8341
law 8379
subst 8344 8340 8136 8378 8380
+ 8332 1
+ 51 8373
= 8382 8383
spec 6757 8327 6758
spec 8384 8335 8385
subst 8339 8341 8137 8381 8386
* 51 8328
* 1 8328
+ 8388 8389
* 51 8332
* 5 8332
+ 8391 8392
= 8393 1
+ 8328 8389
+ 8332 8392
= 8396 8382
= 8392 1
* 1 8327
+ 52 8399
* 5 8331
+ 4704 8401
= 8402 1
+ 1 8399
+ 5 8401
= 8405 8
= 8401 1
* 1 8326
+ 8122 8408
* 5 8330
+ 653 8410
= 8411 8193
* 5 8
+ 653 59
= 8413 8414
spec 73 1 4758
spec 8415 8122 8416
refl 8409
law 8418
subst 8412 8408 8131 8417 8419
spec 8415 8326 8416
subst 8407 8409 8132 8420 8421
refl 8404
law 8423
subst 8406 8399 8132 8422 8424
+ 1 8401
= 8402 8426
refl 8400
law 8428
subst 8427 52 1 4766 8429
subst 8403 8404 8335 8425 8430
spec 4773 8327 4774
subst 8398 8400 8335 8431 8432
refl 8395
law 8434
subst 8397 8389 8335 8433 8435
+ 1 8392
= 8393 8437
= 8391 1
* 51 8327
+ 1318 8440
* 51 8331
+ 1318 8442
= 8443 1
+ 51 8440
+ 51 8442
= 8446 415
= 8442 1
* 51 8326
+ 55 8449
* 51 8330
+ 343 8451
= 8452 1
+ 1 8449
+ 5 8451
= 8455 8
= 8451 1
* 51 8122
+ 55 8458
* 51 653
+ 343 8460
= 8461 1
+ 1 8458
+ 5 8460
= 8464 8
spec 56 8122 1225
refl 8463
law 8467
subst 8465 8458 8122 8466 8468
+ 1 8460
= 8461 8470
refl 8459
law 8472
subst 8471 55 1 1237 8473
subst 8462 8463 8326 8469 8474
spec 6170 1 6171
spec 6169 8122 8476
subst 8457 8459 8326 8475 8477
refl 8454
law 8479
subst 8456 8449 8326 8478 8480
+ 1 8451
= 8452 8482
refl 8450
law 8484
subst 8483 55 1 1237 8485
subst 8453 8454 8327 8481 8486
spec 6169 8326 8476
subst 8448 8450 8327 8487 8488
refl 8445
law 8490
subst 8447 8440 8327 8489 8491
+ 1 8442
= 8443 8493
refl 8441
law 8495
subst 8494 1318 51 1401 8496
subst 8444 8445 8328 8492 8497
spec 6902 8327 6903
subst 8439 8441 8328 8498 8499
refl 8390
law 8501
subst 8438 8388 8328 8500 8502
subst 8394 8395 8336 8436 8503
spec 4876 1 4877
spec 4875 8328 8505
subst 8334 8390 8336 8504 8506
subst 8334 8336 8137 8387 8507
* 415 8139
* 4872 8142
= 8510 4873
= 8142 1
* 415 415
* 4872 4872
= 8514 1
+ 415 8326
spec 6756 8326 7348
* 1 415
+ 6900 8518
* 51 4872
* 5 4872
+ 8520 8521
= 8522 1
+ 415 8518
+ 4872 8521
= 8525 6755
= 8521 1
+ 52 8122
+ 4704 653
+ 1 653
= 8529 8530
refl 8528
law 8532
subst 8531 52 1 4766 8533
spec 4773 1 4774
subst 8527 8528 8326 8534 8535
refl 8524
law 8537
subst 8526 8518 8326 8536 8538
+ 1 8521
= 8522 8540
= 8520 1
+ 1318 343
= 8543 1
+ 51 55
+ 51 343
= 8546 415
refl 8545
law 8548
subst 8547 55 1 1237 8549
+ 1 343
= 8543 8551
refl 6901
law 8553
subst 8552 1318 51 1401 8554
subst 8544 8545 415 8550 8555
spec 6902 1 6903
subst 8542 6901 415 8556 8557
refl 8519
law 8559
subst 8541 6900 415 8558 8560
subst 8523 8524 8516 8539 8561
spec 4875 415 8505
subst 8515 8519 8516 8562 8563
subst 8515 8516 8328 8517 8564
* 415 193
* 4872 6
= 8567 4873
refl 8566
law 8569
subst 8568 193 415 7369 8570
* 1 6
= 8142 8572
refl 8139
law 8574
subst 8573 193 415 7369 8575
subst 8512 8566 8513 8571 8576
subst 8512 8513 8328 8565 8577
refl 8509
law 8579
subst 8511 8139 8328 8578 8580
* 1 8142
= 8143 8582
refl 8140
law 8584
subst 8583 193 415 7369 8585
subst 8325 8509 8329 8581 8586
subst 8325 8329 8137 8508 8587
refl 8141
law 8589
subst 8324 8140 8137 8588 8590
subst 8146 8306 8147 8323 8591
subst 8146 8147 8138 8305 8592
subst 8145 8141 8138 8593 8590
+ 51 415
+ 51 8326
* 8595 8596
+ 51 4872
+ 51 8330
* 8598 8599
= 8600 1
+ 1 8335
+ 51 8602
+ 8596 8603
+ 5 8337
+ 51 8605
+ 8599 8606
= 8607 1
+ 8326 8603
+ 51 8609
+ 8330 8606
+ 51 8611
= 8612 415
= 8611 1
+ 8122 8603
+ 1 8615
+ 653 8606
+ 5 8617
= 8618 8
= 8617 1
+ 8122 8602
+ 51 8621
+ 653 8605
+ 51 8623
= 8624 415
= 8623 1
spec 8359 8335 8360
subst 8626 8353 8135 8364 8627
refl 8622
law 8629
subst 8625 8621 8135 8628 8630
spec 8195 8602 8202
subst 8620 8622 8163 8631 8632
refl 8616
law 8634
subst 8619 8615 8163 8633 8635
spec 8366 8603 8367
subst 8614 8616 8164 8636 8637
subst 8614 8164 8137 8165 8638
refl 8610
law 8640
subst 8613 8609 8137 8639 8641
+ 8599 1
+ 51 8365
= 8643 8644
spec 6757 8326 6758
spec 8645 8603 8646
subst 8608 8610 8138 8642 8647
* 51 8596
* 415 8596
+ 8649 8650
* 51 8599
* 4872 8599
+ 8652 8653
= 8654 1
+ 8596 8650
+ 8599 8653
= 8657 8643
= 8653 1
+ 1 8131
+ 8596 8660
+ 5 8148
+ 8599 8662
= 8663 1
+ 8326 8660
+ 51 8665
+ 8330 8662
+ 51 8667
= 8668 415
= 8667 1
+ 8122 8660
+ 1 8671
+ 653 8662
+ 5 8673
= 8674 8
spec 8359 8131 8360
refl 8672
law 8677
subst 8675 8671 8335 8676 8678
spec 8366 8660 8367
subst 8670 8672 8602 8679 8680
refl 8666
law 8682
subst 8669 8665 8602 8681 8683
spec 8645 8660 8646
subst 8664 8666 8603 8684 8685
* 1 8596
+ 8649 8687
* 5 8599
+ 8652 8689
= 8690 1
+ 8596 8687
+ 8599 8689
= 8693 8643
= 8689 1
+ 52 8408
+ 4704 8410
= 8697 1
+ 1 8408
+ 5 8410
= 8700 8
refl 8699
law 8702
subst 8701 8408 8131 8417 8703
+ 1 8410
= 8697 8705
refl 8696
law 8707
subst 8706 52 1 4766 8708
subst 8698 8699 8660 8704 8709
spec 4773 8326 4774
subst 8695 8696 8660 8710 8711
refl 8692
law 8713
subst 8694 8687 8660 8712 8714
+ 1 8689
= 8690 8716
= 8652 1
+ 1318 8449
+ 1318 8451
= 8720 1
+ 51 8449
+ 51 8451
= 8723 415
refl 8722
law 8725
subst 8724 8449 8326 8478 8726
= 8720 8482
refl 8719
law 8729
subst 8728 1318 51 1401 8730
subst 8721 8722 8596 8727 8731
spec 6902 8326 6903
subst 8718 8719 8596 8732 8733
refl 8688
law 8735
subst 8717 8649 8596 8734 8736
subst 8691 8692 8661 8715 8737
spec 4875 8596 8505
subst 8659 8688 8661 8738 8739
subst 8659 8661 8603 8686 8740
refl 8656
law 8742
subst 8658 8650 8603 8741 8743
+ 1 8653
= 8654 8745
refl 8651
law 8747
subst 8746 8649 8596 8734 8748
subst 8655 8656 8604 8744 8749
* 8598 1
+ 55 4873
= 8751 8752
spec 4876 415 4877
spec 8753 8596 8754
subst 8601 8651 8604 8750 8755
subst 8601 8604 8138 8648 8756
* 193 1
s 8758
* 8595 8759
* 8598 8128
= 8761 8751
= 8128 1
+ 8326 51
+ 8330 51
= 8765 1
+ 51 8122
+ 1 8767
spec 6202 8122 6204
+ 8122 51
+ 1 8770
+ 653 51
+ 5 8772
= 8773 8
= 8193 8530
spec 15 8122 1225
spec 8775 51 8776
refl 8771
law 8778
subst 8774 8770 8767 8777 8779
spec 8366 51 8367
subst 8766 8771 8768 8780 8781
subst 8766 8768 8596 8769 8782
s 8326
= 1 8765
+ 8326 0
s 8786
+ 8330 0
s 8788
= 8789 193
add0 8326
law 8791
refl 8787
law 8793
subst 8790 8786 8326 8792 8794
addS 8326 0
law 8796
subst 8766 8787 8784 8795 8797
refl 8764
law 8799
subst 8785 8764 8784 8798 8800
= 8128 193
= 8127 1
* 415 1
* 4872 5
= 8805 1
+ 55 8122
+ 343 653
= 8808 8530
refl 8807
law 8810
subst 8809 55 1 1237 8811
spec 4875 1 8505
subst 8806 8807 8326 8812 8813
= 8127 64
refl 8758
law 8816
subst 8815 193 415 7369 8817
subst 8803 8804 8326 8814 8818
refl 8759
law 8820
subst 8802 8758 8326 8819 8821
subst 8763 8784 8764 8801 8822
subst 8763 8764 8596 8783 8823
refl 8760
law 8825
subst 8762 8759 8596 8824 8826
* 1 8128
= 8129 8828
s 193
= 2212 1
+ 415 51
+ 4872 51
= 8833 1
+ 51 1428
+ 51 7320
= 8836 415
refl 8835
law 8838
subst 8837 1428 415 7353 8839
spec 6756 51 7348
subst 8834 8835 8595 8840 8841
s 415
= 1 8833
+ 415 0
s 8845
+ 4872 0
s 8847
= 8848 193
add0 415
law 8850
refl 8846
law 8852
subst 8849 8845 415 8851 8853
addS 415 0
law 8855
subst 8834 8846 8843 8854 8856
refl 8832
law 8858
subst 8844 8832 8843 8857 8859
= 2212 193
refl 8830
law 8862
subst 8861 193 415 7369 8863
subst 8831 8843 8832 8860 8864
subst 8831 8832 8595 8842 8865
* 8830 8759
refl 8867
law 8868
subst 8829 8830 8595 8866 8869
subst 8130 8760 8597 8827 8870
subst 8130 8597 8138 8757 8871
subst 8130 8138 8141 8594 8872
subst 8125 193 5 8126 8873
mp 8118 8119 8874
intro 8875
mp 8115 1225 8876
intro 8877
gen 8878
mp 196 8108 8879
intro 8880
dne 8881
intro 8882
gen 8883
mp 661 8106 8884
intro 8885
spec 198 1 1225
= 0 1
imp 8888 89
imp 597 8889
spec 189 0 1225
spec 8890 1 8891
mp 597 8892 1225
subst 6602 1 0 1225 6604
mp 8888 8893 8894
intro 8895
mp 192 8887 8896
intro 8897
gen 8898
mp 652 8886 8899
intro 8900
= 8 246
imp 8902 89
all 8903
imp 8904 89
imp 8905 636
imp 597 8906
all 8907
imp 8908 640
imp 8909 89
imp 8910 89
imp 597 8911
imp 8912 89
imp 8913 89
all 8914
imp 8915 89
imp 648 8916
all 8917
= 8 0
imp 8919 89
all 8920
imp 8921 89
imp 8922 636
imp 597 8923
all 8924
imp 8925 200
imp 8926 89
imp 8927 89
imp 597 8928
imp 8929 89
imp 8930 89
all 8931
imp 8932 89
ind 648
= 59 168
imp 8935 89
all 8936
imp 8937 89
imp 8922 8938
imp 597 8939
all 8940
imp 102 89
imp 8941 8942
imp 8943 89
imp 8944 89
imp 419 8945
imp 8946 89
spec 8931 193 1225
mp 419 1225 7285
= 415 0
imp 8950 89
all 8951
imp 8952 89
spec 181 0 1225
imp 108 597
imp 593 8955
all 8956
spec 125 51 1225
spec 8957 1 8958
spec 8956 0 8959
mp 597 8960 1225
mp 8922 8961 1225
mp 8953 8954 8962
intro 8963
dne 8964
intro 8965
intro 8966
gen 8967
mp 8941 1225 8968
mp 102 8969 3977
intro 8970
mp 8944 8949 8971
intro 8972
mp 8947 8948 8973
intro 8974
mp 8933 8934 8975
= 8 223
imp 8977 89
all 8978
imp 8979 89
imp 8980 636
imp 597 8981
all 8982
imp 853 89
imp 8983 8984
imp 8985 89
imp 8986 89
imp 597 8987
imp 8988 89
imp 8989 89
all 8990
imp 8991 89
* 5 168
= 415 8993
imp 8994 89
all 8995
imp 8996 89
* 17 246
= 59 8998
imp 8999 89
all 9000
imp 9001 89
imp 8905 9002
imp 597 9003
all 9004
= 113 8993
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
imp 9005 9010
imp 9011 89
imp 9012 89
imp 8997 9013
imp 9014 89
spec 8990 8572 1225
= 415 168
imp 9017 89
all 9018
imp 9019 89
spec 604 1 1225
spec 603 6 9021
mp 597 9022 1225
spec 419 5 1225
mp 9020 9023 9024
mp 8997 1225 9025
= 1 168
imp 9027 89
= 70 112
imp 9029 89
all 9030
imp 9031 89
= 70 148
imp 9033 89
all 9034
imp 9035 89
imp 9032 9036
spec 617 1 1225
spec 616 5 9038
spec 9037 168 9039
imp 677 725
imp 597 9041
spec 9042 1 1225
mp 597 9043 1225
spec 619 17 6586
spec 209 168 6584
mp 8905 9046 1225
mp 9028 9047 1225
mp 263 9045 9048
mp 632 9044 9049
mp 636 9040 9050
mp 9002 1225 9051
intro 9052
= 64 8993
spec 9000 5 1225
= 6710 8998
subst 6602 1 168 1225 6604
* 1 246
= 251 9058
spec 66 168 1225
spec 9059 5 9060
subst 9056 168 1 9057 9061
mp 9054 9055 9062
intro 9063
mp 9002 1225 9064
intro 9065
mp 9028 9053 9066
intro 9067
dne 9068
intro 9069
intro 9070
gen 9071
mp 9005 1225 9072
= 8 8993
imp 9074 89
all 9075
imp 9076 89
spec 3116 1 3117
spec 4157 8572 9078
mp 121 9079 1225
spec 627 1 1225
spec 626 6 9081
mp 9020 9082 9024
mp 9077 9080 9083
mp 9009 9073 9084
intro 9085
mp 9012 9026 9086
intro 9087
mp 9015 9016 9088
intro 9089
intro 9090
mp 121 1225 1225
intro 9092
intro 9093
mp 641 1225 9094
intro 9095
dne 9096
mp 121 9091 9097
intro 9098
mp 639 1225 1225
intro 9100
intro 9101
mp 641 1225 9102
intro 9103
dne 9104
mp 639 9099 9105
intro 9106
mp 642 1225 1225
intro 9108
intro 9109
mp 644 1225 9110
intro 9111
dne 9112
mp 642 9107 9113
intro 9114
mp 644 1225 3299
intro 9116
dne 9117
mp 597 9115 9118
intro 9119
mp 645 9120 1225
mp 8992 1225 9121
intro 9122
gen 9123
mp 647 1225 9124
intro 9125
dne 9126
intro 9127
gen 9128
mp 8918 8976 9129
gen 9130
mp 650 8901 9131
intro 9132
+ 4707 1
= 9134 69
imp 9135 89
all 9136
imp 9137 89
= 25 4707
imp 9139 89
all 9140
imp 9141 89
= 113 5556
imp 9143 89
all 9144
imp 9145 89
+ 5556 1
= 9147 5
imp 9148 89
all 9149
imp 9150 89
imp 9151 121
imp 9146 9152
spec 4158 4704 4159
spec 9153 59 9154
= 5 4704
imp 2190 121
spec 110 5 1225
spec 9157 4704 9158
= 1 4707
refl 4704
law 9161
subst 9160 4704 5 4730 9162
mp 9156 9159 9163
mp 9142 9155 9164
= 9147 148
imp 9166 89
all 9167
imp 9168 89
imp 597 9169
imp 6393 9170
= 147 5567
imp 9172 89
all 9173
imp 9174 89
imp 108 9175
imp 4208 9176
all 9177
= 2831 112
imp 9179 89
all 9180
imp 9181 89
* 225 17
+ 9183 1
= 9184 148
imp 9185 89
all 9186
imp 9187 89
imp 108 9188
imp 9182 9189
all 9190
all 9191
spec 157 5 1225
spec 9192 5 9193
spec 9178 51 9194
spec 9171 1 9195
mp 3334 9196 3336
mp 597 9197 1225
mp 9138 9165 9198
intro 9199
gen 9200
gen 9201
mp 628 9133 9202
intro 9203
+ 7322 1
= 9205 7320
imp 9206 89
all 9207
imp 9208 89
= 5435 18
imp 9210 89
all 9211
imp 9212 89
imp 9213 4155
all 9214
spec 166 5 1225
spec 9215 1 9216
spec 164 51 9217
= 169 7320
imp 9219 89
all 9220
imp 9221 89
= 9205 168
imp 9223 89
all 9224
imp 9225 89
+ 5719 1
= 9227 246
imp 9228 89
all 9229
imp 9230 89
= 9227 5
imp 9232 89
all 9233
imp 9234 89
imp 1464 9235
imp 9231 9236
+ 4885 1
= 9238 17
imp 9239 89
all 9240
imp 9241 89
= 9238 5
imp 9243 89
all 9244
imp 9245 89
imp 108 9246
imp 9242 9247
all 9248
spec 125 7320 1225
spec 9249 6 9250
spec 9237 1428 9251
= 7320 6
imp 7324 9235
spec 110 7320 1225
spec 9254 6 9255
refl 6
law 9257
subst 9027 6 4872 7341 9258
subst 7324 4872 6 9259 7321
mp 9253 9256 9260
mp 9226 9252 9261
= 7 7320
imp 9263 89
all 9264
imp 9265 89
= 386 168
imp 9267 89
all 9268
imp 9269 89
imp 186 1464
imp 9270 9271
spec 1477 193 1478
spec 9272 1428 9273
mp 173 9274 1225
= 193 1428
imp 7351 186
spec 110 193 1225
spec 9277 1428 9278
subst 7354 1428 415 7353 7367
subst 7351 415 1428 9280 7369
mp 9276 9279 9281
mp 9266 9275 9282
mp 9222 9262 9283
mp 9209 9218 9284
intro 9285
gen 9286
gen 9287
mp 621 9204 9288
intro 9289
= 5218 662
imp 9291 89
all 9292
imp 9293 89
* 112 64
= 9295 69
spec 9292 64 1225
* 127 5369
= 9298 1
* 606 5
* 5567 17
= 9301 6710
refl 9300
law 9303
subst 9302 606 17 1225 9304
= 1 9301
spec 6074 1 6075
spec 5602 5 9307
subst 9306 9300 9295 9308 9304
subst 9299 9300 69 9305 9309
mp 9296 9297 9310
intro 9311
mp 9294 1225 9312
intro 9313
gen 9314
mp 609 1225 9315
intro 9316
dne 9317
intro 9318
gen 9319
gen 9320
gen 9321
mp 618 9290 9322
intro 9323
+ 1318 1
= 9325 69
imp 9326 89
all 9327
imp 9328 89
= 415 1318
imp 9330 89
all 9331
imp 9332 89
= 9325 5
imp 9334 89
all 9335
imp 9336 89
imp 9337 597
imp 9333 9338
spec 8957 1318 8958
spec 9339 59 9340
= 51 1318
= 51 1
imp 9343 597
spec 110 51 1225
spec 9344 1318 9345
= 1 1318
refl 1318
law 9348
subst 9347 1318 51 1401 9349
mp 9342 9346 9350
mp 9333 9341 9351
= 9325 148
imp 9353 89
all 9354
imp 9355 89
imp 597 9356
imp 787 9357
= 4227 5567
imp 9359 89
all 9360
imp 9361 89
imp 108 9362
imp 673 9363
all 9364
spec 4242 5 4243
spec 9365 51 9366
spec 9358 1 9367
mp 593 9368 1225
mp 597 9369 1225
mp 9329 9352 9370
intro 9371
intro 9372
gen 9373
gen 9374
mp 605 9324 9375
intro 9376
= 224 1516
imp 9378 89
all 9379
imp 9380 89
+ 1521 127
= 17 9382
imp 9383 89
all 9384
imp 9385 89
imp 9386 89
imp 9381 9387
imp 9388 89
imp 9389 89
imp 1510 9390
imp 9391 89
imp 9392 89
imp 357 9393
imp 9394 89
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
= 386 1516
imp 9402 89
all 9403
imp 9404 89
+ 1521 112
= 17 9406
imp 9407 89
all 9408
imp 9409 89
imp 9410 89
imp 9405 9411
imp 9412 89
imp 9413 89
imp 1510 9414
imp 9415 89
imp 9416 89
imp 357 9417
imp 9418 89
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
all 9423
imp 9424 89
imp 9425 104
imp 9401 9426
all 9427
all 9428
imp 587 9429
all 9430
imp 361 465
all 9432
all 9433
= 224 344
imp 9435 89
all 9436
imp 9437 89
+ 349 127
= 17 9439
imp 9440 89
all 9441
imp 9442 89
imp 9443 89
imp 9438 9444
imp 9445 89
imp 9446 89
imp 9434 9447
imp 9448 89
imp 9449 89
imp 357 9450
imp 9451 89
imp 9452 89
all 9453
imp 9454 89
imp 9455 89
all 9456
imp 9457 89
imp 9434 399
imp 9459 89
imp 9460 89
imp 357 9461
imp 9462 89
imp 9463 89
all 9464
imp 9465 89
imp 9466 89
all 9467
imp 9468 89
imp 9469 104
imp 9458 9470
all 9471
all 9472
ind 587
imp 361 517
all 9475
all 9476
imp 9477 399
imp 9478 89
imp 9479 89
imp 357 9480
imp 9481 89
imp 9482 89
all 9483
imp 9484 89
imp 9485 89
all 9486
imp 9487 89
imp 9488 411
spec 413 17 1225
spec 9489 1 9490
mp 9469 9491 1225
subst 6602 1 51 9492 6604
spec 9489 5 9490
mp 9458 9494 1225
subst 2190 51 1 9493 9495
intro 9496
intro 9497
gen 9498
gen 9499
mp 9473 9474 9500
imp 1879 1195
all 9502
all 9503
= 386 2936
imp 9505 89
all 9506
imp 9507 89
+ 2941 112
= 17 9509
imp 9510 89
all 9511
imp 9512 89
imp 9513 89
imp 9508 9514
imp 9515 89
imp 9516 89
imp 9504 9517
imp 9518 89
imp 9519 89
imp 357 9520
imp 9521 89
imp 9522 89
all 9523
imp 9524 89
imp 9525 89
all 9526
imp 9527 89
= 17 5210
imp 9529 89
imp 9528 9530
imp 9531 89
imp 9532 89
all 9533
= 386 1555
imp 9535 89
all 9536
imp 9537 89
+ 1560 112
= 17 9539
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
imp 9538 9544
imp 9545 89
imp 9546 89
imp 1549 9547
imp 9548 89
imp 9549 89
imp 357 9550
imp 9551 89
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
all 9556
imp 9557 89
imp 3151 1683
all 9559
all 9560
= 386 3134
imp 9562 89
all 9563
imp 9564 89
+ 3139 112
= 17 9566
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
imp 9565 9571
imp 9572 89
imp 9573 89
imp 9561 9574
imp 9575 89
imp 9576 89
imp 357 9577
imp 9578 89
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
all 9583
imp 9584 89
= 5 4535
imp 9586 89
imp 9585 9587
imp 9588 89
imp 9589 89
all 9590
imp 9591 89
imp 9558 9592
imp 448 1683
all 9594
all 9595
imp 9596 485
imp 9597 89
imp 9598 89
imp 357 9599
imp 9600 89
imp 9601 89
all 9602
imp 9603 89
imp 9604 89
all 9605
imp 9606 89
imp 500 1735
all 9608
all 9609
imp 9610 536
imp 9611 89
imp 9612 89
imp 357 9613
imp 9614 89
imp 9615 89
all 9616
imp 9617 89
imp 9618 89
all 9619
imp 9620 89
= 5 4882
imp 9622 89
imp 9621 9623
imp 9624 89
imp 9625 89
all 9626
imp 9627 89
imp 9607 9628
all 9629
spec 558 112 1225
spec 9630 17 9631
spec 9593 5 9632
mp 9401 9633 1225
= 17 4535
imp 9635 89
imp 9585 9636
imp 9637 89
imp 9638 89
all 9639
= 224 1555
imp 9641 89
all 9642
imp 9643 89
+ 1560 127
= 17 9645
imp 9646 89
all 9647
imp 9648 89
imp 9649 89
imp 9644 9650
imp 9651 89
imp 9652 89
imp 1549 9653
imp 9654 89
imp 9655 89
imp 357 9656
imp 9657 89
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
all 9662
imp 9663 89
imp 1621 89
imp 1686 9665
imp 9666 89
imp 9667 89
imp 357 9668
imp 9669 89
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
all 9674
imp 9675 89
imp 1989 1735
all 9677
all 9678
* 1542 5
s 9680
= 386 9681
imp 9682 89
all 9683
imp 9684 89
* 1 9681
+ 9686 112
= 17 9687
imp 9688 89
all 9689
imp 9690 89
imp 9691 89
imp 9685 9692
imp 9693 89
imp 9694 89
imp 9679 9695
imp 9696 89
imp 9697 89
imp 357 9698
imp 9699 89
imp 9700 89
all 9701
imp 9702 89
imp 9703 89
all 9704
imp 9705 89
imp 9706 9623
imp 9707 89
imp 9708 89
all 9709
imp 9710 89
imp 9676 9711
imp 448 1735
all 9713
all 9714
imp 9715 485
imp 9716 89
imp 9717 89
imp 357 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
* 5 2027
s 9727
+ 9728 1
= 9729 368
imp 9730 89
all 9731
imp 9732 89
+ 373 9727
= 127 9734
imp 9735 89
all 9736
imp 9737 89
imp 9738 89
imp 9733 9739
imp 9740 89
imp 292 9741
imp 500 9742
all 9743
all 9744
imp 9745 536
imp 9746 89
imp 9747 89
imp 357 9748
imp 9749 89
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
all 9754
imp 9755 89
= 5 7509
imp 9757 89
imp 9756 9758
imp 9759 89
imp 9760 89
all 9761
imp 9762 89
imp 9726 9763
all 9764
spec 558 127 1225
spec 9765 112 9766
spec 9712 5 9767
mp 9664 9768 1225
= 112 17
= 4554 1
mp 9635 1225 1225
intro 9772
intro 9773
mp 9637 1225 9774
intro 9775
dne 9776
subst 4522 17 4535 9777 4529
= 4554 4882
= 224 3134
imp 9780 89
all 9781
imp 9782 89
+ 3139 127
= 17 9784
imp 9785 89
all 9786
imp 9787 89
imp 9788 89
imp 9783 9789
imp 9790 89
imp 9791 89
imp 9561 9792
imp 9793 89
imp 9794 89
imp 357 9795
imp 9796 89
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
= 2934 9681
imp 9804 89
all 9805
imp 9806 89
+ 9686 225
= 17 9808
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
imp 9807 9813
imp 9814 89
imp 9815 89
imp 9679 9816
imp 9817 89
imp 9818 89
imp 357 9819
imp 9820 89
imp 9821 89
all 9822
imp 9823 89
imp 9824 89
all 9825
imp 9826 89
imp 9706 2190
imp 9827 9828
= 169 1719
imp 9830 89
all 9831
imp 9832 89
imp 9833 9742
all 9834
all 9835
* 1622 5
s 9837
= 224 9838
imp 9839 89
all 9840
imp 9841 89
* 1 9838
+ 9843 127
= 17 9844
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
imp 9842 9849
imp 9850 89
imp 9851 89
imp 9836 9852
imp 9853 89
imp 9854 89
imp 357 9855
imp 9856 89
imp 9857 89
all 9858
imp 9859 89
imp 9860 89
all 9861
imp 9862 89
= 386 9838
imp 9864 89
all 9865
imp 9866 89
+ 9843 112
= 17 9868
imp 9869 89
all 9870
imp 9871 89
imp 9872 89
imp 9867 9873
imp 9874 89
imp 9875 89
imp 9836 9876
imp 9877 89
imp 9878 89
imp 357 9879
imp 9880 89
imp 9881 89
all 9882
imp 9883 89
imp 9884 89
all 9885
imp 9886 89
imp 9887 104
imp 9863 9888
all 9889
spec 9890 5 1225
spec 9829 1 9891
= 112 1020
imp 9893 89
imp 9803 9894
mp 9803 1225 1225
intro 9896
intro 9897
mp 9895 1225 9898
intro 9899
dne 9900
mp 9803 9892 9901
mp 9585 1225 1225
intro 9903
intro 9904
mp 9637 1225 9905
intro 9906
dne 9907
mp 9585 9902 9908
refl 1020
law 9910
subst 9779 5 1 9909 9911
subst 9771 4535 17 9778 9912
mp 9893 1225 1225
intro 9914
intro 9915
mp 9895 1225 9916
intro 9917
dne 9918
subst 3807 1020 17 9913 9919
mp 9770 1225 9920
intro 9921
gen 9922
mp 9640 9769 9923
intro 9924
dne 9925
mp 37 1225 9926
intro 9927
gen 9928
mp 9534 9634 9929
intro 9930
dne 9931
intro 9932
intro 9933
gen 9934
gen 9935
intro 9936
gen 9937
mp 9431 9501 9938
gen 9939
mp 589 9377 9940
intro 9941
imp 9534 89
= 112 4535
imp 9944 89
imp 9585 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
s 7977
= 7 9951
imp 9952 89
all 9953
imp 9954 89
* 1 9951
+ 9956 5
= 112 9957
imp 9958 89
all 9959
imp 9960 89
imp 9961 89
imp 9955 9962
imp 9963 89
imp 9964 89
all 9965
imp 1783 89
all 9967
imp 9968 89
all 9969
spec 442 5 1225
spec 9970 1 9971
spec 440 112 9972
= 127 4882
imp 9974 89
imp 9706 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
spec 9978 1 1225
= 127 350
imp 9982 89
all 9983
imp 9984 89
imp 9985 89
imp 348 9986
imp 9987 89
= 362 285
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
imp 283 9993
imp 9994 89
= 362 1187
imp 9996 89
all 9997
imp 9998 89
imp 9999 89
imp 1186 10000
imp 10001 89
imp 9995 10002
imp 1879 10003
all 10004
all 10005
= 169 2936
imp 10007 89
all 10008
imp 10009 89
+ 2941 17
= 127 10011
imp 10012 89
all 10013
imp 10014 89
imp 10015 89
imp 10010 10016
imp 10017 89
imp 10018 89
imp 10006 10019
imp 10020 89
imp 10021 89
imp 9988 10022
imp 10023 89
imp 10024 89
all 10025
imp 10026 89
spec 9583 17 1225
= 342 1852
imp 10029 89
all 10030
imp 10031 89
+ 1857 51
= 112 10033
imp 10034 89
all 10035
imp 10036 89
imp 10037 89
imp 10032 10038
imp 10039 89
* 366 127
s 10041
= 504 10042
imp 10043 89
all 10044
imp 10045 89
* 1 10042
+ 10047 502
= 225 10048
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
imp 10046 10053
imp 10054 89
imp 963 10055
imp 500 10056
all 10057
all 10058
imp 10059 9965
imp 10060 89
imp 10061 89
imp 10040 10062
imp 10063 89
spec 10025 5 1225
mp 10040 1225 1225
= 386 1542
imp 10067 89
all 10068
imp 10069 89
* 1900 225
s 10071
= 1182 10072
imp 10073 89
all 10074
imp 10075 89
* 1 10072
+ 10077 1180
= 362 10078
imp 10079 89
all 10080
imp 10081 89
imp 10082 89
imp 10076 10083
imp 10084 89
imp 2626 10085
imp 10070 10086
* 366 362
s 10088
= 1670 10089
imp 10090 89
all 10091
imp 10092 89
* 1 10089
+ 10094 1668
= 449 10095
imp 10096 89
all 10097
imp 10098 89
imp 10099 89
imp 10093 10100
imp 10101 89
imp 820 10102
imp 1626 10103
all 10104
spec 10105 5 1225
spec 10087 1 10106
= 2858 1503
imp 10108 89
all 10109
imp 10110 89
imp 2878 1464
imp 3178 10112
spec 1477 362 1478
spec 10113 444 10114
mp 500 10115 1225
spec 102 362 1225
mp 10111 10116 10117
mp 1507 10107 10118
mp 963 10119 1225
intro 10120
intro 10121
gen 10122
gen 10123
mp 10059 1225 10124
mp 9964 10125 1225
intro 10126
mp 10061 10066 10127
intro 10128
mp 10064 10065 10129
intro 10130
mp 10027 10028 10131
intro 10132
mp 9585 1225 10133
* 1514 17
s 10135
= 365 10136
imp 10137 89
all 10138
imp 10139 89
* 1 10136
+ 10141 363
= 112 10142
imp 10143 89
all 10144
imp 10145 89
imp 10146 89
imp 10140 10147
imp 10148 89
= 224 10136
imp 10150 89
all 10151
imp 10152 89
+ 10141 127
= 112 10154
imp 10155 89
all 10156
imp 10157 89
imp 10158 89
imp 10153 10159
imp 10160 89
* 1553 112
s 10162
= 2934 10163
imp 10164 89
all 10165
imp 10166 89
* 1 10163
+ 10168 225
= 127 10169
imp 10170 89
all 10171
imp 10172 89
imp 10173 89
imp 10167 10174
imp 10175 89
= 7 10163
imp 10177 89
all 10178
imp 10179 89
+ 10168 5
= 127 10181
imp 10182 89
all 10183
imp 10184 89
imp 10185 89
imp 10180 10186
imp 10187 89
imp 10188 3807
imp 10176 10189
* 1606 127
s 10191
= 169 10192
imp 10193 89
all 10194
imp 10195 89
* 1 10192
+ 10197 17
= 225 10198
imp 10199 89
all 10200
imp 10201 89
imp 10202 89
imp 10196 10203
imp 10204 89
= 7 10192
imp 10206 89
all 10207
imp 10208 89
+ 10197 5
= 225 10210
imp 10211 89
all 10212
imp 10213 89
imp 10214 89
imp 10209 10215
imp 10216 89
imp 10217 104
imp 10205 10218
all 10219
imp 2626 104
imp 2614 10221
all 10222
all 10223
= 449 314
imp 10225 89
all 10226
imp 10227 89
imp 10228 89
imp 312 10229
imp 10230 89
= 449 326
imp 10232 89
all 10233
imp 10234 89
imp 10235 89
imp 325 10236
imp 10237 89
imp 10238 104
imp 10231 10239
all 10240
all 10241
all 10242
spec 339 17 1225
spec 10243 5 10244
spec 10224 223 10245
spec 10220 112 10246
spec 10190 4535 10247
mp 10161 10248 1225
= 2934 226
imp 10250 89
all 10251
imp 10252 89
= 3132 444
imp 10254 89
all 10255
imp 10256 89
* 444 112
s 10258
= 7 10259
imp 10260 89
all 10261
imp 10262 89
* 1 10259
+ 10264 5
= 127 10265
imp 10266 89
all 10267
imp 10268 89
imp 10269 89
imp 10263 10270
imp 10271 89
= 452 10163
imp 10273 89
all 10274
imp 10275 89
+ 10168 450
= 127 10277
imp 10278 89
all 10279
imp 10280 89
imp 10281 89
imp 10276 10282
imp 10283 89
imp 10272 10284
imp 10257 10285
imp 1507 10056
all 10287
spec 10288 127 1225
spec 10286 1 10289
spec 92 223 1225
mp 10253 10290 10291
mp 9964 10292 1225
mp 10149 10249 10293
mp 9944 10134 10294
intro 10295
mp 9947 9981 10296
intro 10297
mp 9980 1225 10298
intro 10299
gen 10300
mp 9966 9973 10301
intro 10302
dne 10303
intro 10304
mp 484 1225 1225
intro 10306
intro 10307
mp 486 1225 10308
intro 10309
dne 10310
mp 484 10305 10311
intro 10312
mp 468 1225 1225
intro 10314
intro 10315
mp 486 1225 10316
intro 10317
dne 10318
mp 468 10313 10319
intro 10320
mp 487 1225 1225
intro 10322
intro 10323
mp 489 1225 10324
intro 10325
dne 10326
mp 487 10321 10327
intro 10328
mp 489 1225 2516
intro 10330
dne 10331
mp 357 10329 10332
intro 10333
mp 490 10334 1225
mp 9950 1225 10335
intro 10336
gen 10337
mp 492 1225 10338
intro 10339
dne 10340
mp 9943 1225 10341
intro 10342
gen 10343
mp 495 1225 10344
intro 10345
dne 10346
intro 10347
gen 10348
gen 10349
gen 10350
mp 559 9942 10351
intro 10352
imp 301 89
all 10354
+ 764 5
= 10356 17
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
imp 325 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
* 193 5
spec 431 10367 1225
spec 10366 17 10368
imp 333 89
all 10370
imp 10371 89
spec 10370 1 1225
= 10356 225
imp 10374 89
all 10375
imp 10376 89
imp 10377 89
imp 325 10378
imp 10379 89
imp 10380 333
* 690 1
+ 10382 5
= 10383 362
imp 10384 89
all 10385
imp 10386 89
imp 10387 89
imp 1584 10388
imp 10389 89
imp 10390 1593
all 10391
= 294 449
imp 10393 89
all 10394
imp 10395 89
imp 10396 89
imp 283 10397
imp 10398 89
= 449 285
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
imp 283 10404
imp 10405 89
imp 10399 10406
all 10407
all 10408
spec 436 112 1225
spec 10409 17 10410
spec 10392 5 10411
spec 10381 1 10412
mp 301 10413 1225
mp 292 10373 10414
intro 10415
mp 10372 1225 10416
intro 10417
gen 10418
mp 10355 10369 10419
intro 10420
dne 10421
gen 10422
gen 10423
gen 10424
mp 443 10353 10425
intro 10426
mp 283 1225 1225
intro 10428
intro 10429
mp 300 1225 10430
intro 10431
dne 10432
mp 283 1225 10433
mp 298 1225 1225
intro 10435
intro 10436
mp 300 1225 10437
intro 10438
dne 10439
spec 316 1 1225
= 225 1
+ 4092 17
= 10443 42
= 764 313
spec 66 279 1225
spec 10445 1 10446
refl 294
law 10448
subst 10444 293 284 10447 10449
= 1 10443
subst 10451 294 127 1225 10449
subst 10442 294 285 10450 10452
mp 286 10441 10453
intro 10454
mp 318 1225 10455
intro 10456
gen 10457
mp 297 10440 10458
intro 10459
dne 10460
mp 289 10434 10461
intro 10462
intro 10463
gen 10464
gen 10465
gen 10466
gen 10467
mp 437 10427 10468
intro 10469
= 264 168
imp 10471 89
all 10472
imp 10473 89
imp 10474 89
imp 263 10475
imp 10476 89
imp 10477 89
all 10478
imp 10479 89
imp 430 10480
all 10481
= 7 168
imp 10483 89
all 10484
imp 10485 89
+ 8109 5
= 10487 0
imp 10488 89
all 10489
imp 10490 89
imp 10491 89
imp 10486 10492
imp 10493 89
imp 10494 89
all 10495
imp 10496 89
ind 430
+ 58 0
= 10499 0
imp 10500 89
all 10501
imp 10502 89
imp 10503 89
imp 419 10504
imp 10505 89
spec 10495 0 1225
* 193 0
+ 10508 0
= 10509 0
spec 10501 0 1225
* 6 0
+ 10512 0
= 10513 1
mul0 193
law 10515
add0 10508
law 10517
subst 10514 10508 0 10516 10518
mp 10510 10511 10519
intro 10520
mp 10503 8949 10521
intro 10522
mp 10506 10507 10523
intro 10524
mp 10497 10498 10525
+ 234 5
= 10527 246
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
imp 6371 10532
imp 10533 89
imp 10534 89
all 10535
imp 10536 89
mp 424 1225 1225
intro 10538
intro 10539
mp 426 1225 10540
intro 10541
dne 10542
+ 7498 5
= 10544 223
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
imp 6462 10549
imp 10550 89
imp 10551 89
all 10552
imp 10553 89
= 6 246
imp 10555 89
= 1895 223
imp 10557 89
all 10558
imp 10559 89
+ 234 168
= 10561 246
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
imp 10560 10566
imp 10567 89
spec 10552 6 1225
imp 7319 89
= 1901 5
imp 10571 89
all 10572
imp 10573 89
imp 10570 10574
imp 1464 10575
spec 210 6 1225
spec 10576 246 10577
mp 3342 10578 1225
mp 10556 10579 1225
mp 10560 1225 10580
+ 251 6
= 10582 168
spec 10563 1 1225
+ 231 168
= 10585 1
s 264
+ 231 17
s 10588
= 10589 193
refl 10587
law 10591
subst 10590 264 17 1225 10592
addS 251 5
law 10594
subst 10586 10587 168 10593 10595
mp 10583 10584 10596
intro 10597
mp 10565 10581 10598
intro 10599
mp 10568 10569 10600
intro 10601
mp 10554 1225 10602
intro 10603
+ 234 0
= 10605 246
imp 10606 89
all 10607
imp 10608 89
imp 10609 89
imp 4216 10610
imp 10611 89
spec 10552 0 1225
spec 419 112 1225
mp 4216 1225 10614
* 246 193
+ 10616 0
= 10617 168
spec 10607 193 1225
* 223 6
+ 10620 0
= 10621 1
+ 251 246
+ 231 223
= 10624 1
+ 64 1
+ 64 168
= 10626 10627
= 1 223
subst 9027 6 246 1225 9258
refl 246
law 10631
subst 10629 246 6 10630 10632
+ 58 6
refl 10634
law 10635
subst 10628 6 246 10633 10636
subst 10625 10582 168 10596 10637
mulS 246 1
law 10639
add0 10616
law 10641
subst 10622 10616 10623 10640 10642
subst 10622 10623 168 10638 10643
mp 10618 10619 10644
intro 10645
mp 10609 10615 10646
intro 10647
mp 10612 10613 10648
intro 10649
mp 10554 1225 10650
intro 10651
mp 10556 10604 10652
intro 10653
dne 10654
mp 10554 1225 10655
intro 10656
gen 10657
mp 423 10543 10658
intro 10659
dne 10660
intro 10661
mp 263 1225 1225
intro 10663
intro 10664
mp 426 1225 10665
intro 10666
dne 10667
mp 263 10662 10668
mp 10537 1225 10669
intro 10670
gen 10671
mp 429 1225 10672
intro 10673
dne 10674
intro 10675
gen 10676
mp 10482 10526 10677
gen 10678
mp 432 10470 10679
intro 10680
imp 97 419
spec 175 0 1225
spec 10682 1 10683
mp 97 10684 6353
gen 10685
mp 420 10681 10686
intro 10687
= 5 51
= 17 51
= 224 1852
imp 10691 89
all 10692
imp 10693 89
+ 1857 127
= 112 10695
imp 10696 89
all 10697
imp 10698 89
imp 10699 89
imp 10694 10700
imp 10701 89
= 112 1
imp 1865 10703
imp 10702 10704
= 169 1814
imp 10706 89
all 10707
imp 10708 89
+ 1819 17
= 127 10710
imp 10711 89
all 10712
imp 10713 89
imp 10714 89
imp 10709 10715
imp 10716 89
= 7 1814
imp 10718 89
all 10719
imp 10720 89
+ 1819 5
= 127 10722
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
imp 10721 10727
imp 10728 89
imp 10729 104
imp 10717 10730
all 10731
= 362 314
imp 10733 89
all 10734
imp 10735 89
imp 10736 89
imp 312 10737
imp 10738 89
= 362 326
imp 10740 89
all 10741
imp 10742 89
imp 10743 89
imp 325 10744
imp 10745 89
imp 10746 104
imp 10739 10747
all 10748
all 10749
all 10750
spec 339 5 1225
spec 10751 1 10752
spec 337 0 10753
spec 10732 17 10754
spec 10705 51 10755
mp 398 10756 1225
mp 357 10757 1225
intro 10758
mp 398 1225 1225
intro 10760
intro 10761
mp 400 1225 10762
intro 10763
dne 10764
mp 398 10759 10765
intro 10766
mp 385 1225 1225
intro 10768
intro 10769
mp 400 1225 10770
intro 10771
dne 10772
mp 385 10767 10773
intro 10774
mp 401 1225 1225
intro 10776
intro 10777
mp 403 1225 10778
intro 10779
dne 10780
mp 401 10775 10781
intro 10782
mp 403 1225 2516
intro 10784
dne 10785
mp 357 10783 10786
intro 10787
mp 404 10788 1225
mp 10690 1225 10789
intro 10790
gen 10791
mp 406 1225 10792
intro 10793
dne 10794
mp 10689 1225 10795
intro 10796
gen 10797
mp 409 1225 10798
intro 10799
dne 10800
intro 10801
gen 10802
gen 10803
mp 414 10688 10804
intro 10805
+ 764 17
= 10807 225
imp 10808 89
all 10809
imp 10810 89
imp 10811 89
imp 312 10812
imp 10813 89
+ 4269 112
= 10815 362
imp 10816 89
all 10817
imp 10818 89
imp 10819 89
imp 4073 10820
imp 10821 89
= 7 3415
imp 10823 89
all 10824
imp 10825 89
+ 4269 5
= 10827 362
imp 10828 89
all 10829
imp 10830 89
imp 10831 89
imp 10826 10832
imp 10833 89
imp 10834 2190
imp 10822 10835
+ 4281 17
= 10837 449
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
imp 3454 10842
imp 10843 89
= 7 3450
imp 10845 89
all 10846
imp 10847 89
+ 4281 5
= 10849 449
imp 10850 89
all 10851
imp 10852 89
imp 10853 89
imp 10848 10854
imp 10855 89
imp 10856 104
imp 10844 10857
all 10858
= 252 501
imp 10860 89
all 10861
imp 10862 89
imp 10863 89
imp 250 10864
imp 10865 89
= 264 501
imp 10867 89
all 10868
imp 10869 89
imp 10870 89
imp 263 10871
imp 10872 89
imp 10873 104
imp 10866 10874
all 10875
all 10876
spec 276 127 1225
spec 10877 278 10878
spec 10859 5 10879
spec 10836 1 10880
+ 3420 5
= 362 10882
imp 10883 89
all 10884
imp 10885 89
imp 10886 89
imp 10826 10887
imp 10888 89
imp 10889 10834
+ 4303 5
= 10891 449
imp 10892 89
all 10893
imp 10894 89
imp 10895 89
imp 811 10896
imp 10897 89
imp 820 10898
all 10899
= 501 285
imp 10901 89
all 10902
imp 10903 89
imp 10904 89
imp 283 10905
imp 10906 89
= 294 501
imp 10908 89
all 10909
imp 10910 89
imp 10911 89
imp 283 10912
imp 10913 89
imp 10907 10914
all 10915
all 10916
spec 305 127 1225
spec 10917 112 10918
spec 10900 17 10919
spec 10890 5 10920
mp 321 10921 1225
mp 10814 10881 10922
spec 10890 1 10920
mp 333 10924 1225
mp 10380 10923 10925
intro 10926
intro 10927
gen 10928
gen 10929
gen 10930
gen 10931
gen 10932
mp 340 10806 10933
intro 10934
mp 291 1225 10430
intro 10936
dne 10937
mp 283 1225 10938
spec 10809 1 1225
= 10443 1
subst 10941 285 127 4010 10450
mp 295 10940 10942
intro 10943
mp 10811 1225 10944
intro 10945
gen 10946
mp 288 4000 10947
intro 10948
dne 10949
mp 298 10939 10950
intro 10951
intro 10952
gen 10953
gen 10954
gen 10955
gen 10956
mp 306 10935 10957
intro 10958
imp 236 89
all 10960
= 232 10588
= 4656 3123
= 127 112
imp 10963 10964
= 4886 13
= 225 5
imp 10966 10967
all 10968
spec 46 112 1225
spec 10969 17 10970
spec 10965 231 10971
+ 7977 127
= 10973 1
= 362 1
+ 7498 112
+ 7977 112
= 10976 10977
imp 632 2190
imp 121 10979
spec 214 5 1225
spec 10980 1 10981
= 386 226
imp 10983 89
all 10984
imp 10985 89
= 224 444
imp 10987 89
all 10988
imp 10989 89
+ 521 112
= 10991 362
+ 7498 127
= 10993 362
imp 10994 204
imp 10992 10995
imp 10990 10996
= 2934 1503
imp 10998 89
all 10999
imp 11000 89
+ 2935 127
= 11002 449
* 444 1
+ 11004 225
= 11005 449
imp 11006 204
imp 11003 11007
imp 11001 11008
all 11009
= 3132 1542
imp 11011 89
all 11012
imp 11013 89
+ 3133 225
= 11015 501
* 1503 1
+ 11017 17
= 11018 501
imp 11019 204
imp 11016 11020
imp 11014 11021
all 11022
all 11023
= 224 1622
imp 11025 89
all 11026
imp 11027 89
+ 9680 112
= 11029 939
* 1542 1
+ 11031 17
= 11032 939
imp 11033 204
imp 11030 11034
imp 11028 11035
all 11036
all 11037
all 11038
= 232 1667
= 235 1667
imp 11041 204
imp 11040 11042
imp 230 11043
all 11044
all 11045
all 11046
all 11047
spec 244 225 1225
spec 11048 127 11049
spec 11039 17 11050
spec 11024 112 11051
spec 11010 1 11052
spec 10997 5 11053
mp 10986 11054 1225
mp 236 11055 1225
mp 233 11056 1225
mp 108 10982 11057
= 2934 444
imp 11059 89
all 11060
imp 11061 89
= 10973 362
= 10976 362
imp 11064 632
imp 11063 11065
imp 11062 11066
= 3132 1503
imp 11068 89
all 11069
imp 11070 89
+ 2935 225
= 11072 449
+ 11004 127
= 11074 449
imp 11075 204
imp 11073 11076
imp 11071 11077
all 11078
= 2263 1542
imp 11080 89
all 11081
imp 11082 89
+ 3133 362
= 11084 501
imp 11085 11020
imp 11083 11086
all 11087
all 11088
spec 11039 112 11050
spec 11089 17 11090
spec 11079 5 11091
spec 11067 1 11092
mp 230 11093 1225
mp 233 11094 1225
mp 236 11095 1225
mp 204 11058 11096
subst 2228 5 1 11097 2230
subst 6602 1 5 11098 6604
refl 10588
law 11100
subst 10978 5 1 11099 11101
= 1 10991
refl 235
law 11104
subst 11103 235 225 1225 11105
subst 10975 235 10588 11102 11106
subst 10974 225 10588 11107 1225
mp 10962 10972 11108
mp 9770 1225 11109
intro 11110
gen 11111
mp 10961 1225 11112
intro 11113
dne 11114
mp 37 1225 11115
intro 11116
gen 11117
mp 255 1225 11118
intro 11119
dne 11120
intro 11121
mp 268 1225 1225
intro 11123
intro 11124
mp 270 1225 11125
intro 11126
dne 11127
mp 268 11122 11128
intro 11129
mp 270 1225 10665
intro 11131
dne 11132
mp 263 11130 11133
intro 11134
mp 271 11135 1225
intro 11136
mp 256 1225 1225
intro 11138
intro 11139
mp 258 1225 11140
intro 11141
dne 11142
mp 256 11137 11143
intro 11144
mp 250 1225 1225
intro 11146
intro 11147
mp 258 1225 11148
intro 11149
dne 11150
mp 250 11145 11151
intro 11152
mp 259 11153 1225
intro 11154
intro 11155
gen 11156
gen 11157
gen 11158
gen 11159
mp 277 10959 11160
intro 11161
s 10973
+ 11163 1
= 11164 10973
imp 11165 89
all 11166
imp 11167 89
spec 181 232 1225
+ 10991 1
= 11170 10973
imp 11171 89
all 11172
imp 11173 89
= 11164 10991
imp 11175 89
all 11176
imp 11177 89
+ 10258 225
s 11179
+ 11180 1
* 444 17
+ 11182 127
= 11181 11183
imp 11184 89
all 11185
imp 11186 89
+ 11183 1
= 11188 5
imp 11189 89
all 11190
imp 11191 89
= 11181 5
imp 11193 89
all 11194
imp 11195 89
imp 11192 11196
imp 11187 11197
* 1503 127
+ 11199 362
s 11200
+ 11201 1
= 11202 17
imp 11203 89
all 11204
imp 11205 89
= 11202 5
imp 11207 89
all 11208
imp 11209 89
imp 108 11210
imp 11206 11211
all 11212
s 232
spec 125 11214 1225
spec 11213 235 11215
spec 11198 232 11216
+ 7977 226
+ 11218 1
= 11219 10991
imp 11220 89
all 11221
imp 11222 89
= 11164 11218
imp 11224 89
all 11225
imp 11226 89
+ 10258 444
= 11181 11228
imp 11229 89
all 11230
imp 11231 89
+ 11228 1
= 11233 5
imp 11234 89
all 11235
imp 11236 89
imp 11237 11196
imp 11232 11238
spec 11213 10624 11215
spec 11239 235 11240
+ 7977 223
+ 11242 1
= 11243 11218
imp 11244 89
all 11245
imp 11246 89
= 11164 11242
imp 11248 89
all 11249
imp 11250 89
+ 10258 226
= 11181 11252
imp 11253 89
all 11254
imp 11255 89
+ 11252 1
= 11257 5
imp 11258 89
all 11259
imp 11260 89
imp 11261 11196
imp 11256 11262
+ 231 246
spec 11213 11264 11215
spec 11263 10624 11265
= 11214 11264
= 11163 1
imp 11268 11196
spec 110 11214 1225
spec 11269 11264 11270
= 1 11242
addS 231 112
law 11273
refl 11264
law 11275
subst 11272 11264 11214 11274 11276
mp 11267 11271 11277
mp 11251 11266 11278
+ 7977 1
= 11280 7977
imp 11281 89
all 11282
imp 11283 89
+ 10258 1
= 11285 10258
imp 11286 89
all 11287
imp 11288 89
= 2934 5
imp 11290 89
all 11291
imp 11292 89
+ 10258 5
= 11257 11294
imp 11295 89
all 11296
imp 11297 89
imp 11293 11298
imp 11289 11299
+ 11199 1
= 11301 11199
imp 11302 89
all 11303
imp 11304 89
+ 11199 17
+ 11306 1
+ 11199 5
= 11307 11308
imp 11309 89
all 11310
imp 11311 89
imp 108 11312
imp 11305 11313
all 11314
+ 2377 1
= 11316 112
imp 11317 89
all 11318
imp 11319 89
+ 2377 17
+ 11321 1
= 11322 135
imp 11323 89
all 11324
imp 11325 89
imp 108 11326
imp 11320 11327
all 11328
all 11329
spec 144 231 1225
spec 11330 231 11331
spec 11315 246 11332
spec 11300 223 11333
spec 92 231 1225
mp 11284 11334 11335
mp 230 11336 1225
mp 11247 11279 11337
mp 11227 11241 11338
+ 521 1
= 11340 10991
imp 11341 89
all 11342
imp 11343 89
= 11219 521
imp 11345 89
all 11346
imp 11347 89
= 11233 11182
imp 11349 89
all 11350
imp 11351 89
+ 11182 1
= 11353 5
imp 11354 89
all 11355
imp 11356 89
imp 11357 11237
imp 11352 11358
+ 11199 1503
+ 11360 1
= 11361 17
imp 11362 89
all 11363
imp 11364 89
= 11361 5
imp 11366 89
all 11367
imp 11368 89
imp 108 11369
imp 11365 11370
all 11371
spec 125 10624 1225
spec 11372 234 11373
spec 11359 235 11374
* 226 168
+ 11376 1
= 11377 521
imp 11378 89
all 11379
imp 11380 89
= 11219 11376
imp 11382 89
all 11383
imp 11384 89
* 444 246
= 11233 11386
imp 11387 89
all 11388
imp 11389 89
+ 11386 1
= 11391 5
imp 11392 89
all 11393
imp 11394 89
imp 11395 11237
imp 11390 11396
spec 11372 10620 11373
spec 11397 234 11398
= 10624 10620
= 11218 1
imp 11401 11237
spec 110 10624 1225
spec 11402 10620 11403
= 1 11376
mulS 223 5
law 11406
refl 10620
law 11408
subst 11405 10620 10624 11407 11409
mp 11400 11404 11410
mp 11385 11399 11411
= 11391 2935
imp 11413 89
all 11414
imp 11415 89
imp 1464 11416
imp 10257 11417
= 2263 1503
imp 11419 89
all 11420
imp 11421 89
* 1503 17
+ 11423 1
= 11424 3133
imp 11425 89
all 11426
imp 11427 89
imp 108 11428
imp 11422 11429
all 11430
= 2276 112
imp 11432 89
all 11433
imp 11434 89
* 1542 17
+ 11436 1
= 11437 148
imp 11438 89
all 11439
imp 11440 89
imp 108 11441
imp 11435 11442
all 11443
all 11444
spec 157 223 1225
spec 11445 223 11446
spec 11431 6 11447
spec 11418 1 11448
mp 10253 11449 10291
mp 186 11450 1225
mp 11381 11412 11451
mp 11348 11375 11452
= 235 235
spec 11342 17 1225
mp 11454 11455 11105
intro 11456
mp 11344 11453 11457
mp 11223 11339 11458
mp 11178 11217 11459
= 235 232
= 10991 1
imp 11462 11192
spec 110 235 1225
spec 11463 232 11464
= 1 10973
refl 232
law 11467
subst 11466 232 225 1225 11468
subst 11462 225 232 11469 1225
mp 11461 11465 11470
mp 11174 11460 11471
mp 11168 11169 11472
intro 11473
imp 204 89
spec 221 1 1225
spec 220 5 11476
mp 11475 11477 1225
mp 186 11474 11478
intro 11479
dne 11480
intro 11481
intro 11482
intro 11483
gen 11484
gen 11485
gen 11486
gen 11487
gen 11488
gen 11489
mp 245 11162 11490
intro 11491
imp 6602 89
spec 209 5 6584
imp 640 632
spec 206 5 1225
spec 11495 1 11496
mp 200 11497 1225
mp 204 11494 11498
spec 9157 1 9158
subst 6602 1 5 1225 6604
mp 104 11500 11501
mp 108 1225 11502
intro 11503
mp 11493 11499 11504
intro 11505
gen 11506
gen 11507
mp 222 11492 11508
intro 11509
spec 1477 1 1478
spec 6347 5 11511
spec 2193 1 2194
mp 108 11513 1225
mp 187 11514 1225
mp 186 11512 11515
mp 204 11516 1225
mp 1451 1452 11517
intro 11518
dne 11519
intro 11520
intro 11521
gen 11522
gen 11523
mp 215 11510 11524
intro 11525
mp 192 8887 1225
= 224 112
imp 11528 89
all 11529
imp 11530 89
spec 11529 1 1225
+ 223 5
= 11533 1
= 1 133
refl 135
law 11536
subst 11535 135 17 1225 11537
subst 4522 17 135 11538 4529
= 11533 128
+ 51 3123
+ 112 193
+ 127 6
= 1 11543
= 11543 1
+ 112 415
+ 127 4872
= 11547 1
+ 51 113
+ 51 2921
= 11550 415
spec 5111 1 5112
refl 11549
law 11553
subst 11551 113 3123 11552 11554
+ 127 415
+ 51 128
= 11556 11557
spec 5123 51 5124
spec 11558 1 11559
subst 11548 11549 11541 11555 11560
= 11543 128
refl 11542
law 11563
subst 11562 193 415 7369 11564
subst 11545 11546 11541 11561 11565
subst 11544 11542 11541 11566 11564
+ 5511 1
+ 4853 5
= 11569 1
+ 4853 1
= 11571 11557
spec 6757 112 6758
spec 11572 1 11573
subst 11570 11549 11541 11555 11574
= 11533 13
refl 386
law 11577
subst 11576 246 5511 5737 11578
subst 11534 11568 11541 11575 11579
subst 11534 11541 11542 11567 11580
subst 11540 193 5 8126 11581
subst 11534 135 17 11539 11582
mp 6342 11532 11583
intro 11584
mp 11531 1225 11585
intro 11586
gen 11587
mp 196 11527 11588
intro 11589
dne 11590
mp 6345 1225 11591
intro 11592
= 112 113
= 1 5723
refl 7327
law 11596
subst 11595 7327 17 7742 11597
subst 11594 0 1 8894 11598
subst 10703 25 5 1225 11599
mp 37 1225 11600
intro 11601
dne 11602
mp 6345 1225 11603
intro 11604
mp 192 11593 11605
intro 11606
dne 11607
mp 6345 1225 11608
intro 11609
gen 11610
mp 107 1225 11611
intro 11612
dne 11613
intro 11614
intro 11615
gen 11616
gen 11617
mp 211 11526 11618
intro 11619
imp 186 89
= 8 168
imp 11622 89
all 11623
imp 11624 89
imp 11621 11625
all 11626
imp 206 11627
all 11628
imp 97 89
imp 11630 8922
all 11631
ind 206
mp 97 1225 6353
intro 11634
dne 11635
intro 11636
gen 11637
mp 11632 11633 11638
= 25 246
imp 11640 89
all 11641
imp 11642 89
spec 175 1 1225
spec 174 17 11644
imp 8984 677
spec 11646 1 1225
= 224 6
imp 11648 89
all 11649
imp 11650 89
imp 853 11651
spec 175 17 1225
spec 11652 1 11653
mp 121 11654 1225
subst 1474 193 5 8126 11655
mp 6345 1225 11656
intro 11657
mp 640 11647 11658
mp 632 11645 11659
subst 8980 193 5 8126 11660
mp 11643 1225 11661
intro 11662
gen 11663
mp 196 11527 11664
intro 11665
dne 11666
mp 11625 1225 11667
intro 11668
spec 97 6 1225
subst 8905 0 1 8894 11670
mp 11625 1225 11671
intro 11672
mp 192 11669 11673
intro 11674
dne 11675
intro 11676
gen 11677
intro 11678
gen 11679
mp 11629 11639 11680
mp 207 11620 11681
intro 11682
= 193 0
imp 11684 89
= 6 193
imp 11686 89
all 11687
imp 11688 89
imp 11685 11689
imp 198 11690
all 11691
= 0 0
imp 11693 89
= 0 193
imp 11695 89
all 11696
imp 11697 89
imp 11694 11698
ind 198
refl 0
law 11701
mp 11693 1225 11702
intro 11703
dne 11704
intro 11705
mp 11699 11700 11706
= 193 193
spec 11687 1 1225
refl 193
law 11710
mp 11708 11709 11711
intro 11712
intro 11713
intro 11714
gen 11715
mp 11692 11707 11716
mp 199 11683 11717
intro 11718
mp 186 11512 1225
spec 110 1 1225
spec 109 5 11721
subst 2228 5 1 1225 2230
mp 6602 11722 11723
mp 204 11720 11724
mp 1451 1452 11725
intro 11726
intro 11727
gen 11728
gen 11729
mp 190 11719 11730
intro 11731
nz 1
law 11733
+ 5 193
= 11735 7325
+ 1 6
= 11737 1410
= 6 0
imp 11738 11739
+ 1 168
= 11741 13
= 168 5
imp 11742 11743
all 11744
spec 46 193 1225
spec 11745 0 11746
spec 11740 5 11747
+ 17 6
= 11749 1
= 1 7327
refl 7325
law 11752
subst 11751 7325 5 7331 11753
subst 7303 5 7325 11754 1225
+ 17 4872
= 11756 1
+ 17 415
= 11758 7313
spec 4964 51 4965
spec 11759 1 11760
subst 11757 6201 7300 7311 11761
= 11749 25
refl 11735
law 11764
subst 11763 193 415 7369 11765
subst 11750 6200 7300 11762 11766
subst 11750 7300 7 7346 11767
subst 11750 7 7325 11755 11768
mp 11736 11748 11769
mp 11684 11734 11770
mp 89 1225 11771
intro 11772
gen 11773
mp 179 1225 11774
intro 11775
dne 11776
intro 11777
gen 11778
mp 182 11732 11779
intro 11780
spec 9268 1 1225
+ 246 5
= 11783 193
= 1 135
refl 25
law 11786
subst 11785 25 5 1225 11787
subst 2228 5 25 11788 2230
= 11783 1
+ 51 42
s 25
s 135
= 1 11793
= 11793 1
+ 42 51
+ 5 112
+ 11797 51
= 11798 1
+ 1 7304
spec 6202 17 6204
+ 1 7322
+ 5 5719
= 11803 8
refl 11802
law 11805
subst 11804 7322 7304 7737 11806
+ 11797 1
= 11808 4962
spec 22 17 4652
spec 11809 51 11810
subst 11799 11802 11800 11807 11811
subst 11799 11800 11791 11801 11812
s 42
= 1 11798
+ 42 0
s 11816
+ 11797 0
s 11818
= 11819 193
add0 42
law 11821
refl 11817
law 11823
subst 11820 11816 42 11822 11824
addS 42 0
law 11826
subst 11799 11817 11814 11825 11827
refl 11796
law 11829
subst 11815 11796 11814 11828 11830
= 11793 193
spec 3124 1 3125
refl 11792
law 11834
subst 11832 25 42 11833 11835
subst 11795 11814 11796 11831 11836
subst 11795 11796 11791 11813 11837
subst 11794 11792 11791 11838 11835
+ 5511 5
= 11840 1
+ 51 135
= 11842 415
refl 7313
law 11844
subst 11843 25 42 11833 11845
= 11568 11549
spec 6757 17 6758
spec 11847 1 11848
subst 11841 7313 11791 11846 11849
= 11783 13
refl 169
law 11852
subst 11851 168 7304 7752 11853
subst 11790 7312 11791 11850 11854
subst 11790 11791 11792 11839 11855
subst 11784 25 5 11789 11856
mp 170 11782 11857
intro 11858
mp 9270 1225 11859
intro 11860
gen 11861
mp 107 1225 11862
intro 11863
dne 11864
intro 11865
gen 11866
gen 11867
mp 176 11781 11868
intro 11869
spec 130 1 1225
+ 113 5
= 11872 18
= 5435 113
= 2921 112
imp 11874 11875
= 2782 8
= 2781 5
imp 11877 11878
all 11879
spec 40 113 1225
spec 11880 17 11881
spec 11876 5 11882
+ 2921 17
= 11884 1
+ 1 11797
+ 133 5
= 1 11887
= 11887 1
+ 17 127
+ 11890 5
= 11891 1
+ 5 3123
spec 32 112 4980
+ 17 2921
= 11895 25
refl 4962
law 11897
subst 11896 113 3123 11552 11898
+ 11890 1
+ 17 128
= 11900 11901
spec 4609 112 4610
spec 11902 1 11903
subst 11892 4962 11893 11899 11904
subst 11892 11893 11886 11894 11905
= 11887 13
spec 5111 5 5112
refl 159
law 11909
subst 11907 135 11797 11908 11910
subst 11889 11808 11886 11906 11911
subst 11888 159 11886 11912 11910
+ 3123 5
+ 5 127
+ 11915 17
= 11916 1
+ 1 135
+ 5 133
= 11919 8
refl 11918
law 11921
subst 11920 135 11797 11908 11922
+ 11915 1
= 11924 5132
spec 22 112 4652
spec 11925 5 11926
subst 11917 11918 11886 11923 11927
= 11884 42
refl 11872
law 11930
subst 11929 113 3123 11552 11931
subst 11885 11914 11886 11928 11932
subst 11885 11886 159 11913 11933
subst 11885 159 18 1225 11934
mp 11873 11883 11935
mp 114 11871 11936
intro 11937
mp 132 1225 11938
intro 11939
gen 11940
mp 162 1225 11941
intro 11942
dne 11943
intro 11944
gen 11945
gen 11946
gen 11947
mp 167 11870 11948
intro 11949
* 225 112
+ 11951 1
= 11952 146
imp 11953 89
all 11954
imp 11955 89
* 362 127
+ 11957 1
= 11958 11951
imp 11959 89
all 11960
imp 11961 89
+ 1348 5218
+ 11951 11963
= 11964 146
spec 11960 11963 1225
+ 1640 64
+ 11957 11967
= 11968 548
= 1 4491
refl 769
law 11971
subst 11970 769 127 1225 11972
subst 4007 127 769 11973 4009
* 4491 5
+ 1640 11975
+ 11957 11976
* 4491 1
= 11977 11978
= 1 2921
refl 113
law 11981
subst 11980 113 17 1225 11982
subst 4522 17 113 11983 4529
= 11977 1
+ 1348 989
+ 4535 11986
+ 64 11987
* 769 113
* 4491 2921
= 1 11990
= 11990 1
+ 5 225
* 11993 3123
+ 17 362
* 11995 11915
= 11996 1
+ 64 1348
+ 4535 989
+ 11998 11999
+ 5369 1640
+ 363 1511
+ 12001 12002
= 12003 1
+ 1348 11999
+ 64 12005
+ 1640 12002
+ 5369 12007
= 12008 5386
+ 1640 4579
+ 363 6742
= 12010 12011
spec 7796 4535 7797
spec 12012 989 12013
refl 12006
law 12015
subst 12009 12005 11987 12014 12016
+ 12001 1
+ 5369 6742
= 12018 12019
spec 5502 1348 5503
spec 12020 11999 12021
subst 12004 12006 11988 12017 12022
* 5 3123
* 225 3123
+ 12024 12025
* 17 11915
* 362 11915
+ 12027 12028
= 12029 1
+ 11998 12025
+ 12001 12028
= 12032 12018
= 12028 1
+ 4869 11951
+ 5191 11957
= 12036 1
+ 4535 11951
+ 363 11957
= 12039 4579
spec 5198 112 5199
refl 12038
law 12042
subst 12040 11951 989 12041 12043
+ 1 11957
= 12036 12045
refl 12035
law 12047
subst 12046 4869 4535 5200 12048
subst 12037 12038 11999 12044 12049
* 362 8
+ 5191 5197
= 12051 12052
* 449 8
* 449 5
+ 12055 7940
= 12054 12056
all 12057
spec 74 225 1225
spec 12058 1 12059
spec 12053 112 12060
subst 12034 12035 11999 12050 12061
refl 12031
law 12063
subst 12033 12025 11999 12062 12064
+ 1 12028
= 12029 12066
= 12027 1
+ 59 1348
+ 69 1640
= 12070 7616
refl 12069
law 12072
subst 12071 59 64 6802 12073
spec 4721 1 4722
spec 72 112 12075
subst 12068 12069 11998 12074 12076
refl 12026
law 12078
subst 12067 12024 11998 12077 12079
subst 12030 12031 12000 12065 12080
* 11995 1
+ 70 5197
= 12082 12083
* 135 1
+ 606 59
= 12085 12086
all 12087
spec 80 5 1225
spec 12088 225 12089
spec 12084 3123 12090
subst 11997 12026 12000 12081 12091
subst 11997 12000 11988 12023 12092
* 11993 113
* 11995 2921
= 12095 12082
refl 12094
law 12097
subst 12096 113 3123 11552 12098
* 1 2921
= 11990 12100
spec 4815 5 4816
refl 11989
law 12103
subst 12101 769 11993 12102 12104
subst 11992 12094 11994 12099 12105
subst 11992 11994 11988 12093 12106
subst 11991 11989 11988 12107 12104
+ 4535 1348
+ 64 12109
+ 989 12110
+ 363 1640
+ 5369 12112
+ 1511 12113
= 12114 1
+ 989 12109
+ 64 12116
+ 1511 12112
+ 5369 12118
= 12119 5386
= 12118 1
+ 989 1348
+ 4535 12122
+ 1511 1640
+ 363 12124
= 12125 4579
+ 1511 1
+ 1 1511
= 12127 12128
spec 15 989 1225
spec 12129 1348 12130
refl 12123
law 12132
subst 12126 12122 11986 12131 12133
+ 1511 4579
+ 363 12127
= 12135 12136
+ 1550 8
+ 1550 1
+ 5 12139
= 12138 12140
all 12141
spec 34 989 1225
spec 12142 4535 12143
spec 12137 1348 12144
subst 12121 12123 11987 12134 12145
refl 12117
law 12147
subst 12120 12116 11987 12146 12148
+ 1511 5386
+ 5369 12127
= 12150 12151
spec 12142 64 12143
spec 12152 12109 12153
subst 12115 12117 11988 12149 12154
* 769 1
+ 1348 12156
+ 989 12157
+ 1511 11976
= 12159 12127
= 11976 1
+ 64 4535
+ 1348 12162
+ 5369 363
+ 1640 12164
= 12165 1
+ 1348 4535
+ 64 12167
+ 1640 363
+ 5369 12169
= 12170 5386
spec 7617 4535 7618
refl 12168
law 12173
subst 12171 12167 12109 12172 12174
+ 1640 5386
= 12176 12019
spec 7796 64 7797
spec 12177 4535 12178
subst 12166 12168 12110 12175 12179
= 11976 6742
= 11975 1
* 11993 1
* 11995 5
= 12184 1
+ 59 4869
+ 69 5191
= 12187 1
+ 64 4869
+ 5369 5191
= 12190 5386
refl 12189
law 12192
subst 12191 4869 4535 5200 12193
= 12187 5204
refl 12186
law 12196
subst 12195 59 64 6802 12197
subst 12188 12189 12162 12194 12198
spec 12084 1 12090
subst 12185 12186 12162 12199 12200
= 11975 64
refl 12156
law 12203
subst 12202 769 11993 12102 12204
subst 12182 12183 12162 12201 12205
refl 12157
law 12207
subst 12181 12156 12162 12206 12208
subst 12161 12163 12110 12180 12209
refl 12158
law 12211
subst 12160 12157 12110 12210 12212
+ 1 11976
= 11977 12214
+ 11951 12157
refl 12216
law 12217
subst 12215 11951 989 12041 12218
subst 11985 12158 12111 12213 12219
subst 11985 12111 11988 12155 12220
subst 11985 11988 11989 12108 12221
subst 11979 113 17 11984 12222
subst 11969 769 127 11974 12223
mp 11965 11966 12224
intro 12225
mp 11962 1225 12226
intro 12227
gen 12228
mp 116 1225 12229
intro 12230
dne 12231
mp 11956 1225 12232
intro 12233
gen 12234
mp 131 1225 12235
intro 12236
dne 12237
intro 12238
intro 12239
gen 12240
gen 12241
gen 12242
gen 12243
mp 158 11950 12244
intro 12245
+ 225 112
+ 12247 1
= 12248 133
imp 12249 89
all 12250
imp 12251 89
+ 362 127
+ 12253 1
= 12254 12247
imp 12255 89
all 12256
imp 12257 89
+ 12247 8
= 12259 133
spec 12256 8 1225
+ 12253 18
= 12262 3123
+ 4491 1
= 12262 12264
= 12262 1
+ 112 225
+ 5 12267
+ 1 12268
+ 769 113
+ 4491 2921
= 1 12271
= 12271 1
+ 11993 3123
+ 11995 11915
= 12275 1
+ 1 12267
+ 5 12277
spec 32 12267 4980
+ 225 3123
+ 5 12280
+ 362 11915
+ 17 12282
= 12283 25
= 12282 1
+ 1 12247
+ 5 12253
= 12287 8
spec 4815 112 4816
refl 12286
law 12290
subst 12288 12247 12267 12289 12291
+ 362 8
+ 5 2843
= 12293 12294
+ 449 8
+ 5 2858
= 12296 12297
all 12298
spec 34 225 1225
spec 12299 1 12300
spec 12295 112 12301
subst 12285 12286 12277 12292 12302
refl 12281
law 12304
subst 12284 12280 12277 12303 12305
+ 11995 1
+ 17 2843
= 12307 12308
spec 4609 225 4610
spec 12309 3123 12310
subst 12276 12281 12278 12306 12311
subst 12276 12278 12269 12279 12312
+ 11993 113
+ 11995 2921
= 12315 12307
refl 12314
law 12317
subst 12316 113 3123 11552 12318
+ 1 2921
= 12271 12320
refl 12270
law 12322
subst 12321 769 11993 12102 12323
subst 12273 12314 12274 12319 12324
subst 12273 12274 12269 12313 12325
subst 12272 12270 12269 12326 12323
+ 12267 13
+ 127 362
+ 12329 4662
= 12330 1
+ 1 11993
+ 112 12332
+ 5 11995
+ 127 12334
= 12335 1
+ 112 11993
+ 1 12337
+ 127 11995
+ 5 12339
= 12340 8
+ 127 25
= 12342 11901
spec 5123 5 5124
spec 12343 225 12344
refl 12338
law 12346
subst 12341 12337 12268 12345 12347
spec 5133 11993 5134
subst 12336 12338 12269 12348 12349
+ 225 13
+ 112 12351
+ 362 4662
+ 127 12353
= 12354 128
= 12353 1
+ 1 769
+ 5 4491
= 12358 8
refl 12357
law 12360
subst 12359 769 11993 12102 12361
spec 12295 5 12301
subst 12356 12357 12332 12362 12363
refl 12352
law 12365
subst 12355 12351 12332 12364 12366
+ 12329 1
+ 127 2843
= 12368 12369
+ 769 1
= 12371 5120
all 12372
spec 23 112 1225
spec 12373 225 12374
spec 12370 13 12375
subst 12331 12352 12333 12367 12376
subst 12331 12333 12269 12350 12377
+ 12267 8
+ 12329 18
= 12380 12368
refl 12379
law 12382
subst 12381 8 13 4922 12383
+ 1 18
= 12262 12385
refl 12259
law 12387
subst 12386 12247 12267 12289 12388
subst 12266 12379 12328 12384 12389
subst 12266 12328 12269 12378 12390
subst 12266 12269 12270 12327 12391
subst 12265 113 17 11984 12392
subst 12263 769 127 11974 12393
mp 12260 12261 12394
intro 12395
mp 12258 1225 12396
intro 12397
gen 12398
mp 116 1225 12399
intro 12400
dne 12401
mp 12252 1225 12402
intro 12403
gen 12404
mp 131 1225 12405
intro 12406
dne 12407
intro 12408
intro 12409
gen 12410
gen 12411
gen 12412
gen 12413
mp 145 12246 12414
intro 12415
= 5131 17
spec 9180 8 1225
+ 225 18
= 12419 1
= 12419 13
= 1 2781
subst 12422 2921 112 1225 2928
refl 112
law 12424
subst 6540 112 2921 12423 12425
+ 1 11915
+ 2781 5
= 1 12428
= 12428 1
+ 3120 5
= 12431 1
+ 5 4656
spec 32 127 4980
+ 17 769
= 12435 25
spec 4887 1 4888
refl 5132
law 12438
subst 12436 128 4656 12437 12439
+ 3120 1
+ 17 2831
= 12441 12442
spec 4609 127 4610
spec 12443 1 12444
subst 12432 5132 12433 12440 12445
subst 12432 12433 12427 12434 12446
= 12428 13
spec 4887 5 4888
refl 5435
law 12450
subst 12448 2921 11915 12449 12451
subst 12430 11924 12427 12447 12452
subst 12429 5435 12427 12453 12451
+ 127 13
+ 225 4662
= 12456 1
+ 5 2781
= 12458 8
refl 12320
law 12460
subst 12459 2921 11915 12449 12461
all 12295
spec 34 127 1225
spec 12463 1 12464
spec 5122 5 12465
subst 12457 12320 12427 12462 12466
= 12419 2831
refl 5131
law 12469
subst 12468 8 13 4922 12470
subst 12420 12455 12427 12467 12471
subst 12420 12427 5435 12454 12472
subst 12421 2921 112 12426 12473
subst 12420 113 17 11984 12474
mp 12417 12418 12475
intro 12476
mp 9182 1225 12477
intro 12478
gen 12479
mp 116 1225 12480
intro 12481
dne 12482
mp 4155 1225 12483
intro 12484
gen 12485
mp 116 1225 12486
intro 12487
dne 12488
intro 12489
intro 12490
gen 12491
gen 12492
gen 12493
mp 126 12416 12494
intro 12495
= 7325 1
spec 106 0 1225
= 7327 1
subst 12499 5 1 1225 7331
mp 12497 12498 12500
intro 12501
intro 12502
gen 12503
gen 12504
mp 111 12496 12505
intro 12506
= 1428 193
spec 100 51 1225
= 1 6
subst 12510 193 415 7369 11711
subst 7355 415 193 12511 7353
mp 12508 12509 12512
intro 12513
gen 12514
mp 103 12507 12515
intro 12516
spec 95 1 1225
spec 3 1 1225
mp 3 12518 12519
intro 12520
gen 12521
mp 98 12517 12522
intro 12523
= 1410 1
spec 90 0 1225
mp 12525 12526 7359
intro 12527
gen 12528
mp 93 12524 12529
intro 12530
* 69 193
* 5 193
* 17 12533
= 12532 12534
imp 84 12535
all 12536
* 59 0
* 1 0
* 5 12539
= 12538 12540
ind 84
* 69 0
= 12543 1
* 5 0
* 17 0
= 12546 70
= 1 12545
mul0 1
law 12549
refl 12539
law 12551
subst 12548 12539 0 12550 12552
refl 12545
law 12554
subst 12547 0 12539 12553 12555
= 1 12546
mul0 5
law 12558
subst 12557 12545 0 12559 12555
subst 8888 12545 12540 12556 12560
mul0 59
law 12562
subst 12544 0 12540 12561 12563
mp 12541 12542 12564
* 662 6
= 12566 1
+ 82 69
* 662 5
+ 12569 662
= 12570 1
+ 83 69
+ 8048 662
= 12573 1
+ 59 5
* 17 12575
+ 69 17
* 112 12577
= 12578 606
* 17 6
= 1 12580
mulS 5 1
law 12582
refl 12533
law 12584
subst 12581 12533 12575 12583 12585
refl 12576
law 12587
subst 12579 12575 12533 12586 12588
= 1 12578
+ 69 1
* 112 12591
+ 8048 606
= 12592 12593
spec 5570 59 5571
spec 12594 5 12595
subst 12590 12576 12572 12596 12588
subst 12574 12576 12534 12589 12597
= 12570 7105
refl 12568
law 12600
subst 12599 82 83 1225 12601
subst 12571 12572 12534 12598 12602
mulS 69 1
law 12604
subst 12567 12568 12534 12603 12605
intro 12606
gen 12607
mp 12537 12565 12608
gen 12609
gen 12610
mp 87 12531 12611
intro 12612
+ 112 17
* 12614 5
= 12615 1
* 1 18
* 5 12614
= 12618 1
+ 6710 64
+ 1348 5369
= 12621 1
+ 70 64
+ 148 5369
+ 148 1
= 12624 12625
spec 66 1 1225
spec 65 5 12627
refl 12623
law 12629
subst 12626 64 59 12628 12630
+ 1 5369
= 12621 12632
spec 65 17 12627
refl 12620
law 12635
subst 12633 6710 70 12634 12636
subst 12622 12623 77 12631 12637
* 5 113
+ 1348 59
= 12639 12640
spec 73 17 4758
spec 12641 5 12642
subst 12619 12620 77 12638 12643
* 12614 1
* 1 12614
= 12645 12646
spec 66 18 1225
spec 12647 1 12648
subst 12616 12617 77 12644 12649
gen 12650
gen 12651
gen 12652
mp 81 12613 12653
intro 12654
* 17 11735
* 17 193
+ 69 12657
= 12656 12658
imp 72 12659
all 12660
* 5 1410
+ 59 12545
= 12662 12663
ind 72
* 17 7325
= 12666 1
= 69 1
+ 59 0
+ 69 0
= 12670 12591
refl 12669
law 12672
subst 12671 0 12545 12560 12673
= 1 12670
add0 59
law 12676
subst 12675 12669 59 12677 12673
subst 12668 12669 12663 12674 12678
= 12666 70
refl 12662
law 12681
subst 12680 1410 1 7359 12682
subst 12667 59 12663 12679 12683
mp 12664 12665 12684
* 112 11749
= 12686 1
* 17 9
s 18
* 112 12689
= 12690 1
+ 68 17
* 112 18
+ 12693 112
= 12694 1
+ 71 17
+ 662 148
+ 12697 112
= 12698 1
+ 70 17
+ 69 12700
+ 148 112
+ 662 12702
+ 662 1
= 12703 12704
* 112 6
= 1 12706
mulS 17 1
law 12708
refl 12657
law 12710
subst 12707 12657 12700 12709 12711
refl 12701
law 12713
subst 12705 12700 12657 12712 12714
+ 12697 1
+ 662 12625
= 12716 12717
+ 5341 5
+ 12719 1
+ 5341 8
= 12720 12721
all 12722
spec 23 69 1225
spec 12723 70 12724
spec 12718 17 12725
subst 12699 12701 12658 12715 12726
= 12694 3123
refl 12692
law 12729
subst 12728 68 71 1225 12730
subst 12695 12696 12658 12727 12731
mulS 17 8
law 12733
subst 12691 12692 12658 12732 12734
= 12686 606
addS 5 1
law 12737
refl 12656
law 12739
subst 12736 11735 9 12738 12740
subst 12687 12688 12658 12735 12741
intro 12742
gen 12743
mp 12661 12685 12744
gen 12745
gen 12746
mp 75 12655 12747
intro 12748
= 12533 10367
imp 65 12750
all 12751
= 12539 48
ind 65
= 12545 1
* 0 5
= 1 12756
spec 49 1 1225
refl 48
law 12759
subst 12757 48 0 12758 12760
subst 12755 0 48 12761 12550
mp 12753 12754 12762
= 12580 1
= 12577 1
+ 64 5
* 6 17
= 1 12767
spec 62 1 1225
spec 61 5 12769
refl 10367
law 12771
subst 12768 10367 12766 12770 12772
= 12577 42
refl 12575
law 12775
subst 12774 59 64 1225 12776
subst 12765 12766 10367 12773 12777
subst 12764 12575 10367 12778 12583
intro 12779
gen 12780
mp 12752 12763 12781
gen 12782
mp 67 12749 12783
intro 12784
* 6 193
+ 12533 193
= 12786 12787
imp 61 12788
all 12789
+ 12539 0
= 10508 12791
ind 61
= 10512 1
+ 12545 0
= 1 12795
add0 12539
law 12797
refl 12791
law 12799
subst 12796 12791 12539 12798 12800
subst 8888 12539 12791 12801 12553
subst 12794 0 12791 12802 10516
mp 12792 12793 12803
* 168 6
= 12805 1
+ 7581 168
= 12807 1
+ 60 6
+ 69 5
+ 12810 168
= 12811 1
+ 60 5
s 12813
+ 12810 17
s 12815
= 12816 1
+ 12575 1
s 12818
+ 12577 5
s 12820
= 12821 1
+ 12575 193
+ 12577 6
= 12824 11737
refl 12823
law 12826
subst 12825 12575 12533 12586 12827
= 1 12824
addS 12575 1
law 12830
subst 12829 12823 12819 12831 12827
subst 12822 12823 12787 12828 12832
= 12816 193
+ 12810 1
+ 12591 5
= 12835 12836
+ 752 1
+ 12704 5
= 12838 12839
all 12840
spec 29 59 1225
spec 12841 1 12842
spec 12837 5 12843
refl 12814
law 12845
subst 12834 12813 12818 12844 12846
subst 12817 12819 12787 12833 12847
addS 60 5
law 12849
subst 12812 12814 12787 12848 12850
= 12807 11741
subst 12852 58 60 1225 10636
subst 12808 12809 12787 12851 12853
mulS 6 1
law 12855
subst 12806 10634 12787 12854 12856
intro 12857
gen 12858
mp 12790 12804 12859
gen 12860
mp 63 12785 12861
intro 12862
* 51 193
= 12864 193
imp 56 12865
all 12866
* 51 0
= 12868 0
ind 56
mul0 51
law 12871
mp 12869 12870 12872
* 51 6
= 12874 1
+ 55 51
+ 343 51
= 12877 1
+ 55 0
s 12879
+ 343 0
s 12881
= 12882 1
s 55
= 344 193
refl 12884
law 12886
subst 12885 55 1 1225 12887
= 12882 193
add0 55
law 12890
refl 12880
law 12892
subst 12889 12879 55 12891 12893
subst 12883 12884 193 12888 12894
addS 55 0
law 12896
subst 12878 12880 193 12895 12897
mulS 51 1
law 12899
subst 12875 12876 193 12898 12900
intro 12901
gen 12902
mp 12867 12873 12903
mp 57 12863 12904
intro 12905
= 4704 1
+ 12539 1
+ 12545 5
= 12909 1
= 12909 13
refl 12908
law 12912
subst 12911 12539 0 12550 12913
subst 12910 2 1 12519 12914
mulS 1 0
law 12916
subst 12907 12908 1 12915 12917
gen 12918
mp 54 12906 12919
intro 12920
* 0 193
= 12922 0
imp 49 12923
all 12924
* 0 0
= 12926 0
ind 49
mul0 0
law 12929
mp 12927 12928 12930
* 0 6
= 12932 1
+ 48 0
+ 12756 0
= 12935 1
add0 48
law 12937
subst 12936 48 0 1225 12938
mulS 0 1
law 12940
subst 12933 12934 0 12939 12941
intro 12942
gen 12943
mp 12925 12931 12944
mp 50 12921 12945
intro 12946
= 113 25
imp 12948 9770
= 128 8
= 127 5
imp 12950 12951
all 12952
spec 40 17 1225
spec 12953 5 12954
spec 12949 1 12955
= 135 1
= 11797 1
spec 14 5 7352
subst 12958 13 8 12959 1225
subst 12957 42 8 12960 11833
mp 36 12956 12961
intro 12962
gen 12963
gen 12964
gen 12965
mp 47 12947 12966
intro 12967
+ 17 193
= 12969 11735
imp 12970 37
imp 38 12971
all 12972
= 7325 1410
imp 12974 104
ind 38
subst 12499 1410 1 7359 1225
subst 2190 7325 1 12977 11754
intro 12978
mp 12975 12976 12979
= 11792 9
inj 25 8
law 12982
+ 112 6
= 12984 1
subst 12985 11735 9 12738 1225
= 1 12984
addS 17 1
law 12988
refl 12969
law 12990
subst 12987 12969 11792 12989 12991
subst 11795 12969 9 12986 12992
mp 12981 12983 12993
mp 36 1225 12994
intro 12995
intro 12996
gen 12997
mp 12973 12980 12998
gen 12999
gen 13000
mp 41 12968 13001
intro 13002
+ 112 18
= 13004 1
+ 12614 5
= 13006 1
+ 4662 1
+ 17 112
+ 13009 1
= 13010 5413
spec 4609 17 4610
spec 13011 1 13012
= 13006 13
spec 3124 5 3125
refl 19
law 13016
subst 13014 18 4662 13015 13017
subst 13007 13008 31 13013 13018
= 1 13006
+ 12614 1
= 13021 5412
spec 5437 5 5438
spec 13022 1 13023
subst 13020 19 20 13024 13017
subst 13005 19 31 13019 13025
gen 13026
gen 13027
gen 13028
mp 35 13003 13029
intro 13030
+ 17 13
+ 135 17
= 1 13033
spec 5437 1 5438
spec 4608 5 13035
refl 26
law 13037
subst 13034 26 13032 13036 13038
= 13004 113
refl 20
law 13041
subst 13040 8 13 4922 13042
subst 13005 13032 26 13039 13043
subst 13007 20 26 13044 13024
gen 13045
gen 13046
gen 13047
mp 30 13031 13048
intro 13049
+ 18 193
+ 17 11735
= 13051 13052
imp 21 13053
all 13054
+ 8 0
+ 5 1410
= 13056 13057
ind 21
+ 18 0
= 13060 1
= 18 25
= 1 7325
refl 1410
law 13064
subst 13063 1410 1 7359 13065
refl 8
law 13067
subst 13062 1 1410 13066 13068
add0 8
law 13070
subst 13061 8 13057 13069 13071
mp 13058 13059 13072
+ 12614 6
= 13074 1
s 19
s 13006
= 13077 1
s 20
s 13004
= 13080 1
+ 17 9
+ 112 12689
= 13083 113
= 1 11749
subst 13085 11735 9 12738 11765
refl 13082
law 13087
subst 13084 9 11735 13086 13088
= 1 13083
addS 17 8
law 13091
subst 13090 13082 13079 13092 13088
subst 13081 13082 13052 13089 13093
= 13077 193
refl 13076
law 13096
subst 13095 19 20 1225 13097
subst 13078 13079 13052 13094 13098
addS 18 1
law 13100
subst 13075 13076 13052 13099 13101
intro 13102
gen 13103
mp 13055 13073 13104
gen 13105
gen 13106
mp 24 13050 13107
intro 13108
= 11735 7295
imp 14 13110
all 13111
= 1410 2
ind 14
+ 0 5
= 1 13115
refl 2
law 13117
subst 13116 2 1 12519 13118
subst 12497 1 2 13119 7359
mp 13113 13114 13120
= 12689 1
s 13
= 1 7298
spec 11 1 1225
spec 10 5 13125
subst 13124 7295 13123 13126 7371
= 12689 193
refl 9
law 13129
subst 13128 8 13 1225 13130
subst 13122 13123 7295 13127 13131
subst 11750 9 7295 13132 12738
intro 13133
gen 13134
mp 13112 13121 13135
gen 13136
mp 16 13109 13137
intro 13138
+ 6 193
s 11735
= 13140 13141
imp 10 13142
all 13143
+ 193 0
= 13145 7356
ind 10
+ 6 0
= 13148 1
subst 11686 1 1410 13066 11711
add0 193
law 13151
subst 13149 193 7356 13150 13152
mp 13146 13147 13153
+ 168 6
= 13155 1
s 7
s 7301
= 13158 1
s 9
s 12689
= 13161 193
refl 13160
law 13163
subst 13162 9 11735 13086 13164
= 13158 193
refl 13157
law 13167
subst 13166 7 9 1225 13168
subst 13159 13160 13141 13165 13169
addS 6 1
law 13171
subst 13156 13157 13141 13170 13172
intro 13173
gen 13174
mp 13144 13154 13175
gen 13176
mp 12 13139 13177
intro 13178
+ 0 193
= 13180 193
imp 3 13181
all 13182
+ 0 0
= 13184 0
ind 3
add0 0
law 13187
mp 13185 13186 13188
+ 0 6
= 13190 1
s 2
s 13115
= 13193 193
refl 13192
law 13195
subst 13194 2 1 1225 13196
addS 0 1
law 13198
subst 13191 13192 193 13197 13199
intro 13200
gen 13201
mp 13183 13189 13202
mp 4 13179 13203"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 2 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ 0)) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = n0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ 0))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + n1)))))))) → (n1 = n0)))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Peanlib.Checked.norm_pow_one

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace Peanlib.Checked.norm_pow_one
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

end Peanlib.Checked.norm_pow_one

namespace Peanlib.Checked.norm_pow_one
open Peanlib.Compare

theorem equivalent :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ 0)) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = n0)))) ↔
    (∀ a0 : Nat, ((a0 ^ 1) = a0)) :=
  (forall_congr' (fun a0 : Nat => (by
    constructor
    · intro source
      exact Iff.rfl.mp (source (a0 ^ 1) ((nPowerIff Peanlib.Checked.power_total.exportedNegative a0 1 (a0 ^ 1)).mpr rfl))
    · intro source g0 hg0
      have eg0 := (nPowerIff Peanlib.Checked.power_total.exportedNegative a0 1 g0).mp hg0
      subst g0
      exact Iff.rfl.mpr source)))

theorem original : (∀ a0 : Nat, ((a0 ^ 1) = a0)) :=
  equivalent.mp exportedNegative

open Lean in
run_cmd do
  for n in [``equivalent, ``original] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms in {n} = {deps}"

end Peanlib.Checked.norm_pow_one


namespace Peanlib.Checked.norm_pow_zero
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
= 24 0
imp 25 9
all 26
imp 27 9
s 5
+ 29 3
v n3
* 23 31
s 32
= 30 33
imp 34 9
all 35
imp 36 9
v n4
* 3 33
+ 39 5
= 38 40
imp 41 9
all 42
imp 43 9
imp 44 9
imp 37 45
imp 46 9
v n6
* 5 48
s 49
+ 50 3
s 23
* 52 31
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 38 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 47 67
imp 28 68
all 69
all 70
s 31
+ 72 3
= 73 7
imp 74 9
all 75
imp 76 9
+ 14 31
= 13 78
imp 79 9
all 80
imp 81 9
imp 82 9
imp 77 83
imp 84 9
imp 85 9
imp 71 86
imp 87 9
imp 88 9
imp 22 89
imp 90 9
imp 91 9
all 92
imp 93 9
imp 94 9
all 95
imp 96 9
= 3 1
imp 97 98
all 99
all 100"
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
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 17
+ 128 1
+ 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 89
all 157
imp 158 89
imp 103 159
all 160
all 161
= 7 5
imp 163 89
all 164
imp 165 89
imp 166 89
all 167
= 1 0
imp 169 89
s 1
= 5 171
imp 172 89
all 173
imp 174 89
imp 170 175
all 176
imp 103 89
= 8 17
imp 179 89
all 180
imp 181 89
imp 178 182
all 183
all 184
imp 99 89
= 155 5
imp 187 89
all 188
imp 189 89
imp 186 190
imp 103 191
all 192
all 193
imp 182 99
imp 103 195
all 196
all 197
= 7 17
imp 199 89
all 200
imp 201 89
imp 178 202
all 203
all 204
s 122
+ 206 1
v n5
s 208
= 207 209
imp 210 89
all 211
imp 212 89
* 206 5
+ 214 107
= 215 208
* 206 1
+ 217 17
= 218 208
imp 219 182
imp 216 220
imp 213 221
all 222
all 223
all 224
all 225
all 226
all 227
s 107
= 155 229
imp 230 89
all 231
imp 232 89
* 229 1
+ 234 17
= 235 122
imp 236 89
all 237
imp 238 89
imp 239 89
imp 233 240
imp 241 89
= 7 229
imp 243 89
all 244
imp 245 89
+ 234 5
= 247 122
imp 248 89
all 249
imp 250 89
imp 251 89
imp 246 252
imp 253 89
imp 254 99
imp 242 255
all 256
all 257
all 258
all 259
* 154 107
s 261
= 7 262
imp 263 89
all 264
imp 265 89
* 1 262
+ 267 5
= 122 268
imp 269 89
all 270
imp 271 89
imp 272 89
imp 266 273
imp 274 89
* 262 1
+ 276 5
= 277 122
imp 278 89
all 279
imp 280 89
imp 281 89
imp 266 282
imp 283 89
imp 275 284
all 285
all 286
all 287
all 288
* 229 122
s 290
= 155 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 17
= 208 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
= 7 291
imp 305 89
all 306
imp 307 89
+ 296 5
= 208 309
imp 310 89
all 311
imp 312 89
imp 313 89
imp 308 314
imp 315 89
imp 316 99
imp 304 317
all 318
all 319
all 320
all 321
all 322
s 51
+ 324 1
* 51 5
s 326
= 325 327
imp 328 89
all 329
imp 330 89
* 1 327
+ 332 51
= 17 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 331 338
imp 339 89
= 155 0
imp 341 89
all 342
imp 343 89
v n6
* 5 345
s 346
+ 347 1
s 154
* 349 107
s 350
= 348 351
imp 352 89
all 353
imp 354 89
* 1 351
+ 356 346
= 122 357
imp 358 89
all 359
imp 360 89
imp 361 89
imp 355 362
imp 363 89
imp 275 364
imp 344 365
all 366
all 367
+ 229 1
= 369 327
imp 370 89
all 371
imp 372 89
+ 332 107
= 17 374
imp 375 89
all 376
imp 377 89
imp 378 89
imp 373 379
imp 380 89
imp 381 89
imp 368 382
imp 383 89
imp 384 89
imp 340 385
imp 386 89
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
= 1 51
imp 393 394
all 395
all 396
v n7
* 5 398
s 399
+ 400 1
= 401 351
imp 402 89
all 403
imp 404 89
+ 356 399
= 122 406
imp 407 89
all 408
imp 409 89
imp 410 89
imp 405 411
imp 412 89
imp 275 413
imp 344 414
all 415
all 416
imp 417 382
imp 418 89
imp 419 89
imp 340 420
imp 421 89
imp 422 89
all 423
imp 424 89
imp 425 89
all 426
imp 427 89
imp 428 394
hyp
spec 396 5 430
spec 429 1 431
mp 393 432 430
intro 433
gen 434
gen 435
intro 436
= 5 51
= 17 51
* 51 17
s 440
= 207 441
imp 442 89
all 443
imp 444 89
* 1 441
+ 446 122
= 107 447
imp 448 89
all 449
imp 450 89
imp 451 89
imp 445 452
imp 453 89
= 7 441
imp 455 89
all 456
imp 457 89
+ 446 5
= 107 459
imp 460 89
all 461
imp 462 89
imp 463 89
imp 458 464
imp 465 89
= 107 1
imp 466 467
imp 454 468
* 51 107
s 470
= 155 471
imp 472 89
all 473
imp 474 89
* 1 471
+ 476 17
= 122 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
= 7 471
imp 485 89
all 486
imp 487 89
+ 476 5
= 122 489
imp 490 89
all 491
imp 492 89
imp 493 89
imp 488 494
imp 495 89
imp 496 99
imp 484 497
all 498
= 345 297
imp 500 89
all 501
imp 502 89
imp 503 89
imp 295 504
imp 505 89
= 345 309
imp 507 89
all 508
imp 509 89
imp 510 89
imp 308 511
imp 512 89
imp 513 99
imp 506 514
all 515
all 516
all 517
spec 322 5 430
spec 518 1 519
spec 320 0 520
spec 499 17 521
spec 469 51 522
mp 381 523 430
mp 340 524 430
intro 525
mp 381 430 430
intro 527
intro 528
mp 383 430 529
intro 530
dne 531
mp 381 526 532
intro 533
mp 368 430 430
intro 535
intro 536
mp 383 430 537
intro 538
dne 539
mp 368 534 540
intro 541
mp 384 430 430
intro 543
intro 544
mp 386 430 545
intro 546
dne 547
mp 384 542 548
intro 549
mp 340 430 430
intro 551
intro 552
mp 386 430 553
intro 554
dne 555
mp 340 550 556
intro 557
mp 387 558 430
mp 439 430 559
intro 560
gen 561
mp 389 430 562
intro 563
dne 564
mp 438 430 565
intro 566
gen 567
mp 392 430 568
intro 569
dne 570
intro 571
gen 572
gen 573
mp 397 437 574
intro 575
* 291 1
+ 577 5
= 578 208
imp 579 89
all 580
imp 581 89
imp 582 89
imp 308 583
imp 584 89
+ 577 17
= 586 208
imp 587 89
all 588
imp 589 89
imp 590 89
imp 295 591
imp 592 89
* 206 208
s 594
= 369 595
imp 596 89
all 597
imp 598 89
* 595 1
+ 600 107
= 601 345
imp 602 89
all 603
imp 604 89
imp 605 89
imp 599 606
imp 607 89
= 7 595
imp 609 89
all 610
imp 611 89
+ 600 5
= 613 345
imp 614 89
all 615
imp 616 89
imp 617 89
imp 612 618
imp 619 89
= 17 1
imp 620 621
imp 608 622
* 209 345
s 624
= 155 625
imp 626 89
all 627
imp 628 89
* 625 1
+ 630 17
= 631 398
imp 632 89
all 633
imp 634 89
imp 635 89
imp 629 636
imp 637 89
= 7 625
imp 639 89
all 640
imp 641 89
+ 630 5
= 643 398
imp 644 89
all 645
imp 646 89
imp 647 89
imp 642 648
imp 649 89
imp 650 99
imp 638 651
all 652
v n8
= 235 654
imp 655 89
all 656
imp 657 89
imp 658 89
imp 233 659
imp 660 89
= 247 654
imp 662 89
all 663
imp 664 89
imp 665 89
imp 246 666
imp 667 89
imp 668 99
imp 661 669
all 670
all 671
spec 259 122 430
spec 672 261 673
spec 653 5 674
spec 623 1 675
* 1 595
+ 677 5
= 345 678
imp 679 89
all 680
imp 681 89
imp 682 89
imp 612 683
imp 684 89
imp 685 620
* 154 345
s 687
= 7 688
imp 689 89
all 690
imp 691 89
* 1 688
+ 693 5
= 398 694
imp 695 89
all 696
imp 697 89
imp 698 89
imp 692 699
imp 700 89
* 688 1
+ 702 5
= 703 398
imp 704 89
all 705
imp 706 89
imp 707 89
imp 692 708
imp 709 89
imp 701 710
all 711
= 654 268
imp 713 89
all 714
imp 715 89
imp 716 89
imp 266 717
imp 718 89
= 277 654
imp 720 89
all 721
imp 722 89
imp 723 89
imp 266 724
imp 725 89
imp 719 726
all 727
all 728
spec 288 122 430
spec 729 107 730
spec 712 17 731
spec 686 5 732
mp 304 733 430
mp 593 676 734
spec 686 1 732
mp 316 736 430
mp 585 735 737
intro 738
intro 739
gen 740
gen 741
gen 742
gen 743
gen 744
mp 323 576 745
intro 746
mp 266 430 430
intro 748
intro 749
mp 274 430 750
intro 751
dne 752
mp 266 430 753
mp 272 430 430
intro 755
intro 756
mp 274 430 757
intro 758
dne 759
spec 588 1 430
* 291 5
+ 762 17
= 763 1
= 1 208
refl 122
law 766
subst 765 122 268 430 767
= 763 42
= 577 296
spec 66 262 430
spec 770 1 771
refl 277
law 773
subst 769 276 267 772 774
subst 764 268 122 768 775
mp 278 761 776
intro 777
mp 590 430 778
intro 779
gen 780
mp 271 760 781
intro 782
dne 783
mp 281 754 784
intro 785
intro 786
gen 787
gen 788
gen 789
gen 790
mp 289 747 791
intro 792
imp 219 89
all 794
= 107 17
+ 214 17
= 215 797
+ 1 122
+ 1 107
= 799 800
= 122 107
imp 801 802
+ 1 208
= 804 13
= 208 5
imp 805 806
all 807
spec 46 107 430
spec 808 17 809
spec 803 214 810
* 209 17
+ 812 122
= 813 1
= 345 1
* 209 1
+ 816 107
+ 812 107
= 817 818
= 1 5
= 1 17
= 8 107
imp 822 89
all 823
imp 824 89
imp 825 621
imp 116 826
spec 197 5 430
spec 827 1 828
= 369 209
imp 830 89
all 831
imp 832 89
s 345
= 207 834
imp 835 89
all 836
imp 837 89
* 209 5
+ 839 107
= 840 345
+ 816 122
= 842 345
imp 843 182
imp 841 844
imp 838 845
+ 209 1
s 398
= 847 848
imp 849 89
all 850
imp 851 89
* 834 5
+ 853 122
= 854 398
* 834 1
+ 856 208
= 857 398
imp 858 182
imp 855 859
imp 852 860
all 861
+ 834 1
s 654
= 863 864
imp 865 89
all 866
imp 867 89
* 848 5
+ 869 208
= 870 654
* 848 1
+ 872 17
= 873 654
imp 874 182
imp 871 875
imp 868 876
all 877
all 878
v n9
s 880
= 207 881
imp 882 89
all 883
imp 884 89
* 864 5
+ 886 107
= 887 880
* 864 1
+ 889 17
= 890 880
imp 891 182
imp 888 892
imp 885 893
all 894
all 895
all 896
v n10
= 215 898
= 218 898
imp 900 182
imp 899 901
imp 213 902
all 903
all 904
all 905
all 906
spec 227 208 430
spec 907 122 908
spec 897 17 909
spec 879 107 910
spec 862 1 911
spec 846 5 912
mp 833 913 430
mp 219 914 430
mp 216 915 430
mp 103 829 916
= 847 834
imp 918 89
all 919
imp 920 89
= 813 345
= 817 345
imp 923 825
imp 922 924
imp 921 925
= 863 848
imp 927 89
all 928
imp 929 89
+ 853 208
= 931 398
+ 856 122
= 933 398
imp 934 182
imp 932 935
imp 930 936
all 937
+ 848 1
= 939 864
imp 940 89
all 941
imp 942 89
+ 869 345
= 944 654
imp 945 875
imp 943 946
all 947
all 948
spec 897 107 909
spec 949 17 950
spec 938 5 951
spec 926 1 952
mp 213 953 430
mp 216 954 430
mp 219 955 430
mp 182 917 956
refl 5
law 958
subst 821 5 1 957 959
refl 1
law 961
subst 820 1 5 960 962
refl 797
law 964
subst 819 5 1 963 965
= 1 840
refl 218
law 968
subst 967 218 208 430 969
subst 815 218 797 966 970
subst 814 208 797 971 430
mp 798 811 972
mp 796 430 973
intro 974
gen 975
mp 795 430 976
intro 977
dne 978
mp 37 430 979
intro 980
gen 981
mp 238 430 982
intro 983
dne 984
intro 985
mp 251 430 430
intro 987
intro 988
mp 253 430 989
intro 990
dne 991
mp 251 986 992
intro 993
mp 246 430 430
intro 995
intro 996
mp 253 430 997
intro 998
dne 999
mp 246 994 1000
intro 1001
mp 254 1002 430
intro 1003
mp 239 430 430
intro 1005
intro 1006
mp 241 430 1007
intro 1008
dne 1009
mp 239 1004 1010
intro 1011
mp 233 430 430
intro 1013
intro 1014
mp 241 430 1015
intro 1016
dne 1017
mp 233 1012 1018
intro 1019
mp 242 1020 430
intro 1021
intro 1022
gen 1023
gen 1024
gen 1025
gen 1026
mp 260 793 1027
intro 1028
s 813
+ 1030 1
= 1031 813
imp 1032 89
all 1033
imp 1034 89
spec 167 215 430
+ 840 1
= 1037 813
imp 1038 89
all 1039
imp 1040 89
= 1031 840
imp 1042 89
all 1043
imp 1044 89
* 834 107
+ 1046 208
s 1047
+ 1048 1
* 834 17
+ 1050 122
= 1049 1051
imp 1052 89
all 1053
imp 1054 89
+ 1051 1
= 1056 5
imp 1057 89
all 1058
imp 1059 89
= 1049 5
imp 1061 89
all 1062
imp 1063 89
imp 1060 1064
imp 1055 1065
* 848 122
+ 1067 345
s 1068
+ 1069 1
= 1070 17
imp 1071 89
all 1072
imp 1073 89
= 1070 5
imp 1075 89
all 1076
imp 1077 89
imp 103 1078
imp 1074 1079
all 1080
s 215
spec 120 1082 430
spec 1081 218 1083
spec 1066 215 1084
+ 812 209
+ 1086 1
= 1087 840
imp 1088 89
all 1089
imp 1090 89
= 1031 1086
imp 1092 89
all 1093
imp 1094 89
+ 1046 834
= 1049 1096
imp 1097 89
all 1098
imp 1099 89
+ 1096 1
= 1101 5
imp 1102 89
all 1103
imp 1104 89
imp 1105 1064
imp 1100 1106
+ 214 206
spec 1081 1108 1083
spec 1107 218 1109
+ 812 206
+ 1111 1
= 1112 1086
imp 1113 89
all 1114
imp 1115 89
= 1031 1111
imp 1117 89
all 1118
imp 1119 89
+ 1046 209
= 1049 1121
imp 1122 89
all 1123
imp 1124 89
+ 1121 1
= 1126 5
imp 1127 89
all 1128
imp 1129 89
imp 1130 1064
imp 1125 1131
+ 214 229
spec 1081 1133 1083
spec 1132 1108 1134
= 1082 1133
= 1030 1
imp 1137 1064
spec 105 1082 430
spec 1138 1133 1139
= 1 1111
addS 214 107
law 1142
refl 1133
law 1144
subst 1141 1133 1082 1143 1145
mp 1136 1140 1146
mp 1120 1135 1147
+ 812 1
= 1149 812
imp 1150 89
all 1151
imp 1152 89
+ 1046 1
= 1154 1046
imp 1155 89
all 1156
imp 1157 89
= 847 5
imp 1159 89
all 1160
imp 1161 89
+ 1046 5
= 1126 1163
imp 1164 89
all 1165
imp 1166 89
imp 1162 1167
imp 1158 1168
+ 1067 1
= 1170 1067
imp 1171 89
all 1172
imp 1173 89
+ 1067 17
+ 1175 1
+ 1067 5
= 1176 1177
imp 1178 89
all 1179
imp 1180 89
imp 103 1181
imp 1174 1182
all 1183
* 864 208
+ 1185 1
= 1186 107
imp 1187 89
all 1188
imp 1189 89
+ 1185 17
+ 1191 1
= 1192 130
imp 1193 89
all 1194
imp 1195 89
imp 103 1196
imp 1190 1197
all 1198
all 1199
spec 139 214 430
spec 1200 214 1201
spec 1184 229 1202
spec 1169 206 1203
spec 92 214 430
mp 1153 1204 1205
mp 213 1206 430
mp 1116 1148 1207
mp 1095 1110 1208
+ 839 1
= 1210 840
imp 1211 89
all 1212
imp 1213 89
= 1087 839
imp 1215 89
all 1216
imp 1217 89
= 1101 1050
imp 1219 89
all 1220
imp 1221 89
+ 1050 1
= 1223 5
imp 1224 89
all 1225
imp 1226 89
imp 1227 1105
imp 1222 1228
+ 1067 848
+ 1230 1
= 1231 17
imp 1232 89
all 1233
imp 1234 89
= 1231 5
imp 1236 89
all 1237
imp 1238 89
imp 103 1239
imp 1235 1240
all 1241
spec 120 1108 430
spec 1242 217 1243
spec 1229 218 1244
* 209 154
+ 1246 1
= 1247 839
imp 1248 89
all 1249
imp 1250 89
= 1087 1246
imp 1252 89
all 1253
imp 1254 89
* 834 229
= 1101 1256
imp 1257 89
all 1258
imp 1259 89
+ 1256 1
= 1261 5
imp 1262 89
all 1263
imp 1264 89
imp 1265 1105
imp 1260 1266
* 206 6
spec 1242 1268 1243
spec 1267 217 1269
= 1108 1268
= 1086 1
imp 1272 1105
spec 105 1108 430
spec 1273 1268 1274
= 1 1246
mulS 206 5
law 1277
refl 1268
law 1279
subst 1276 1268 1108 1278 1280
mp 1271 1275 1281
mp 1255 1270 1282
= 847 209
imp 1284 89
all 1285
imp 1286 89
= 863 834
imp 1288 89
all 1289
imp 1290 89
= 369 5
imp 1292 89
all 1293
imp 1294 89
= 1261 853
imp 1296 89
all 1297
imp 1298 89
imp 1295 1299
imp 1291 1300
= 939 848
imp 1302 89
all 1303
imp 1304 89
* 848 17
+ 1306 1
= 1307 869
imp 1308 89
all 1309
imp 1310 89
imp 103 1311
imp 1305 1312
all 1313
+ 864 1
= 1315 107
imp 1316 89
all 1317
imp 1318 89
* 864 17
+ 1320 1
= 1321 143
imp 1322 89
all 1323
imp 1324 89
imp 103 1325
imp 1319 1326
all 1327
all 1328
spec 152 206 430
spec 1329 206 1330
spec 1314 6 1331
spec 1301 1 1332
spec 92 206 430
mp 1287 1333 1334
mp 190 1335 430
mp 1251 1283 1336
mp 1218 1245 1337
= 218 218
spec 1212 17 430
mp 1339 1340 969
intro 1341
mp 1214 1338 1342
mp 1091 1209 1343
mp 1045 1085 1344
= 218 215
= 840 1
imp 1347 1060
spec 105 218 430
spec 1348 215 1349
= 1 813
refl 215
law 1352
subst 1351 215 208 430 1353
subst 1347 208 215 1354 430
mp 1346 1350 1355
mp 1041 1345 1356
mp 1035 1036 1357
intro 1358
imp 182 89
spec 204 1 430
spec 203 5 1361
mp 1360 1362 430
mp 190 1359 1363
intro 1364
dne 1365
intro 1366
intro 1367
intro 1368
gen 1369
gen 1370
gen 1371
gen 1372
gen 1373
gen 1374
mp 228 1029 1375
intro 1376
imp 820 89
spec 193 1 430
spec 192 5 1379
imp 116 89
imp 1381 825
spec 184 5 430
spec 1382 1 1383
mp 178 1384 430
mp 182 1380 1385
imp 621 116
spec 105 5 430
spec 1387 1 1388
subst 820 1 5 430 962
mp 99 1389 1390
mp 103 430 1391
intro 1392
mp 1378 1386 1393
intro 1394
gen 1395
gen 1396
mp 205 1377 1397
intro 1398
= 155 17
imp 1400 89
all 1401
imp 1402 89
spec 167 5 430
= 369 17
imp 1405 89
all 1406
imp 1407 89
imp 103 1295
imp 1408 1409
= 207 17
imp 1411 89
all 1412
imp 1413 89
= 207 5
imp 1415 89
all 1416
imp 1417 89
imp 103 1418
imp 1414 1419
all 1420
spec 120 6 430
spec 1421 1 1422
spec 1410 5 1423
imp 621 89
imp 1425 1295
imp 116 1426
spec 193 5 430
spec 1427 1 1428
mp 103 1429 430
mp 186 1430 430
mp 190 1424 1431
mp 182 1432 430
mp 1403 1404 1433
intro 1434
dne 1435
intro 1436
intro 1437
gen 1438
gen 1439
mp 198 1399 1440
intro 1441
spec 176 1 430
mp 170 1443 430
= 207 107
imp 1445 89
all 1446
imp 1447 89
spec 1446 1 430
+ 206 5
= 1450 1
= 1 107
= 1 128
refl 130
law 1454
subst 1453 130 17 430 1455
refl 17
law 1457
subst 1452 17 130 1456 1458
= 1450 123
subst 821 5 171 430 959
+ 51 800
+ 107 171
+ 122 6
= 1 1464
= 1464 1
+ 51 1
+ 107 1467
+ 51 5
+ 122 1469
= 1470 1
+ 51 108
+ 122 5
+ 51 1473
= 1474 1467
= 123 799
spec 15 107 430
spec 1476 1 1477
refl 1472
law 1479
subst 1475 108 800 1478 1480
+ 122 1467
+ 51 123
= 1482 1483
+ 208 8
+ 208 1
+ 5 1486
= 1485 1487
all 1488
spec 34 107 430
spec 1489 51 1490
spec 1484 1 1491
subst 1471 1472 1462 1481 1492
= 1464 123
= 6 1
+ 1 51
spec 15 1 430
spec 14 51 1497
+ 5 51
= 1 1499
= 1499 1
+ 1 0
s 1502
+ 5 0
s 1504
= 1505 171
add0 1
law 1507
refl 1503
law 1509
subst 1506 1502 1 1508 1510
addS 1 0
law 1512
subst 1501 1503 171 1511 1513
refl 1496
law 1515
subst 1500 1496 171 1514 1516
subst 1495 1496 1467 1498 1517
refl 1463
law 1519
subst 1494 171 1467 1518 1520
subst 1466 1468 1462 1493 1521
subst 1465 1463 1462 1522 1520
+ 51 107
+ 1524 1
+ 51 122
+ 1526 5
= 1527 1
+ 1526 1
= 1529 1483
+ 1469 1
+ 51 8
= 1531 1532
all 1533
spec 23 51 430
spec 1534 107 1535
spec 1530 1 1536
subst 1528 1472 1462 1481 1537
= 1450 13
= 206 1
+ 107 51
spec 1476 51 1477
+ 122 51
= 1 1543
= 1543 1
+ 107 0
s 1546
+ 122 0
s 1548
= 1549 171
add0 107
law 1551
refl 1547
law 1553
subst 1550 1546 107 1552 1554
addS 107 0
law 1556
subst 1545 1547 229 1555 1557
refl 1541
law 1559
subst 1544 1541 229 1558 1560
subst 1540 1541 1524 1542 1561
refl 369
law 1563
subst 1539 229 1524 1562 1564
subst 1451 1525 1462 1538 1565
subst 1451 1462 1463 1523 1566
subst 1460 171 5 1461 1567
subst 1451 130 17 1459 1568
mp 1405 1449 1569
intro 1570
mp 1448 430 1571
intro 1572
gen 1573
mp 174 1444 1574
intro 1575
dne 1576
mp 1408 430 1577
intro 1578
= 107 108
subst 820 1 0 430 962
= 1 1546
+ 17 0
add0 17
law 1584
refl 1583
law 1586
subst 1582 1583 17 1585 1587
subst 1580 0 1 1581 1588
subst 467 25 5 430 1589
mp 37 430 1590
intro 1591
dne 1592
mp 1408 430 1593
intro 1594
mp 170 1579 1595
intro 1596
dne 1597
mp 1408 430 1598
intro 1599
gen 1600
mp 102 430 1601
intro 1602
dne 1603
intro 1604
intro 1605
gen 1606
gen 1607
mp 194 1442 1608
intro 1609
imp 190 89
= 8 154
imp 1612 89
all 1613
imp 1614 89
imp 1611 1615
all 1616
imp 184 1617
all 1618
imp 97 89
= 8 0
imp 1621 89
all 1622
imp 1623 89
imp 1620 1624
all 1625
ind 184
spec 97 1 430
mp 97 430 1628
intro 1629
dne 1630
intro 1631
gen 1632
mp 1626 1627 1633
= 25 229
imp 1635 89
all 1636
imp 1637 89
= 8 206
imp 1639 89
all 1640
imp 1641 89
spec 161 1 430
spec 160 17 1643
= 123 5
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
= 8 122
imp 1650 89
all 1651
imp 1652 89
imp 1649 1653
spec 1654 1 430
= 207 6
imp 1656 89
all 1657
imp 1658 89
imp 1648 1659
spec 161 17 430
spec 1660 1 1661
mp 116 1662 430
subst 1418 171 5 1461 1663
mp 1408 430 1664
intro 1665
mp 1381 1655 1666
mp 825 1644 1667
subst 1642 171 5 1461 1668
mp 1638 430 1669
intro 1670
gen 1671
mp 174 1444 1672
intro 1673
dne 1674
mp 1615 430 1675
intro 1676
= 8 229
imp 1678 89
all 1679
imp 1680 89
spec 97 6 430
subst 1681 0 1 1581 1682
mp 1615 430 1683
intro 1684
mp 170 1677 1685
intro 1686
dne 1687
intro 1688
gen 1689
intro 1690
gen 1691
mp 1619 1634 1692
mp 185 1610 1693
intro 1694
= 171 0
imp 1696 89
= 6 171
imp 1698 89
all 1699
imp 1700 89
imp 1697 1701
imp 176 1702
all 1703
= 0 0
imp 1705 89
= 0 171
imp 1707 89
all 1708
imp 1709 89
imp 1706 1710
ind 176
refl 0
law 1713
mp 1705 430 1714
intro 1715
dne 1716
intro 1717
mp 1711 1712 1718
= 171 171
spec 1699 1 430
refl 171
law 1722
mp 1720 1721 1723
intro 1724
intro 1725
intro 1726
gen 1727
mp 1704 1719 1728
mp 177 1695 1729
intro 1730
nz 1
law 1732
+ 5 171
= 1734 1504
+ 1 6
= 1736 1502
= 6 0
imp 1737 1738
+ 1 154
= 1740 13
= 154 5
imp 1741 1742
all 1743
spec 46 171 430
spec 1744 0 1745
spec 1739 5 1746
+ 17 6
= 1748 1
+ 154 5
= 1750 1
= 1 1583
add0 5
law 1753
refl 1504
law 1755
subst 1752 1504 5 1754 1756
subst 1751 5 1504 1757 430
+ 51 13
= 1 1750
+ 51 17
+ 1761 5
= 1762 1
+ 51 18
= 1764 1467
= 25 42
spec 15 5 430
spec 1766 1 1767
refl 1532
law 1769
subst 1765 8 13 1768 1770
+ 1761 1
+ 51 25
= 1772 1773
spec 1534 5 1535
spec 1774 1 1775
subst 1763 1532 1759 1771 1776
= 1750 13
= 154 1
spec 1766 51 1767
+ 17 51
= 1 1781
= 1781 1
s 1583
= 1784 171
refl 1505
law 1786
subst 1785 1504 5 1754 1787
addS 5 0
law 1789
subst 1783 1505 6 1788 1790
refl 1499
law 1792
subst 1782 1499 6 1791 1793
subst 1779 1499 1469 1780 1794
refl 7
law 1796
subst 1778 6 1469 1795 1797
subst 1751 1531 1759 1777 1798
subst 1760 7 1759 1799 1797
+ 5 1467
+ 17 1469
= 1802 1
+ 17 1467
= 1804 1773
+ 107 8
+ 5 108
= 1806 1807
all 1808
spec 34 5 430
spec 1809 51 1810
spec 1805 1 1811
subst 1803 1532 1759 1771 1812
= 1748 25
refl 1734
law 1815
subst 1814 171 1467 1518 1816
subst 1749 1801 1759 1813 1817
subst 1749 1759 7 1800 1818
subst 1749 7 1504 1758 1819
mp 1735 1747 1820
mp 1696 1733 1821
mp 89 430 1822
intro 1823
gen 1824
mp 165 430 1825
intro 1826
dne 1827
intro 1828
gen 1829
mp 168 1731 1830
intro 1831
= 369 154
imp 1833 89
all 1834
imp 1835 89
spec 1834 1 430
+ 229 5
= 1838 171
= 1 130
refl 25
law 1841
subst 1840 25 5 430 1842
subst 821 5 25 1843 959
= 1838 1
+ 51 42
s 25
s 130
= 1 1848
= 1848 1
+ 42 51
+ 5 107
+ 1852 51
= 1853 1
+ 1 1761
= 1801 1532
spec 34 1 430
spec 33 51 1857
spec 1856 17 1858
+ 1 1781
+ 5 1541
= 1861 8
= 108 800
spec 15 17 430
spec 1863 51 1864
refl 1860
law 1866
subst 1862 1781 1761 1865 1867
+ 1852 1
= 1869 1807
spec 23 1 430
spec 22 17 1871
spec 1870 51 1872
subst 1854 1860 1855 1868 1873
subst 1854 1855 1846 1859 1874
s 42
= 1 1853
+ 42 0
s 1878
+ 1852 0
s 1880
= 1881 171
add0 42
law 1883
refl 1879
law 1885
subst 1882 1878 42 1884 1886
addS 42 0
law 1888
subst 1854 1879 1876 1887 1889
refl 1851
law 1891
subst 1877 1851 1876 1890 1892
= 1848 171
spec 1863 1 1864
refl 1847
law 1896
subst 1894 25 42 1895 1897
subst 1850 1876 1851 1893 1898
subst 1850 1851 1846 1875 1899
subst 1849 1847 1846 1900 1897
+ 1524 5
= 1902 1
+ 51 130
= 1904 1467
refl 1773
law 1906
subst 1905 25 42 1895 1907
= 1525 1472
spec 1534 17 1535
spec 1909 1 1910
subst 1903 1773 1846 1908 1911
= 1838 13
= 229 1
= 1 1541
= 1541 1
= 1547 171
refl 1784
law 1918
subst 1917 1583 17 1585 1919
addS 17 0
law 1921
subst 1916 1784 154 1920 1922
refl 1781
law 1924
subst 1915 1781 154 1923 1925
subst 1914 1781 1761 1865 1926
refl 155
law 1928
subst 1913 154 1761 1927 1929
subst 1845 1772 1846 1912 1930
subst 1845 1846 1847 1901 1931
subst 1839 25 5 1844 1932
mp 156 1837 1933
intro 1934
mp 1836 430 1935
intro 1936
gen 1937
mp 102 430 1938
intro 1939
dne 1940
intro 1941
gen 1942
gen 1943
mp 162 1832 1944
intro 1945
* 208 107
+ 1947 1
= 1948 141
imp 1949 89
all 1950
imp 1951 89
* 345 122
+ 1953 1
= 1954 1947
imp 1955 89
all 1956
imp 1957 89
* 5 107
* 122 1
+ 1959 1960
+ 1947 1961
= 1962 141
spec 1956 1961 430
* 17 122
+ 1965 64
+ 1953 1966
* 1 107
= 1967 1968
+ 208 5
+ 345 17
= 1 1971
refl 1970
law 1973
subst 1972 1970 122 430 1974
subst 765 122 1970 1975 767
* 1971 5
+ 1965 1977
+ 1953 1978
* 1971 1
= 1979 1980
= 1 1473
refl 108
law 1983
subst 1982 108 17 430 1984
subst 1452 17 108 1985 1458
= 1979 1
* 1 208
* 107 208
+ 1959 1989
+ 1988 1990
+ 64 1991
* 1970 108
* 1971 1473
= 1 1994
= 1994 1
+ 5 208
* 1997 800
+ 17 345
+ 5 122
* 1999 2000
= 2001 1
+ 64 1959
+ 1988 1989
+ 2003 2004
* 5 17
+ 2006 1965
* 122 345
+ 346 2008
+ 2007 2009
= 2010 1
+ 1959 2004
+ 64 2012
+ 1965 2009
+ 2006 2014
+ 2006 1
= 2015 2016
+ 346 1
+ 1965 2018
+ 1965 1
+ 346 2020
= 2019 2021
+ 1989 8
+ 1989 1
+ 5 2024
= 2023 2025
all 2026
spec 34 1959 430
spec 2027 1988 2028
spec 2022 1989 2029
refl 2013
law 2031
subst 2017 2012 1991 2030 2032
+ 2007 1
+ 2006 2020
= 2034 2035
* 17 107
+ 2037 5
+ 2038 1
+ 2037 8
= 2039 2040
all 2041
spec 23 64 430
spec 2042 1959 2043
spec 2036 2004 2044
subst 2011 2013 1992 2033 2045
* 5 800
* 208 800
+ 2047 2048
* 17 2000
* 345 2000
+ 2050 2051
= 2052 1
+ 2003 2048
+ 2007 2051
= 2055 2034
= 2051 1
* 208 1
+ 2058 1947
* 345 5
+ 2060 1953
= 2061 1
+ 1988 1947
+ 346 1953
= 2064 2018
* 345 1
* 1 345
= 2066 2067
spec 66 208 430
spec 2068 107 2069
refl 2063
law 2071
subst 2065 1947 1989 2070 2072
+ 1 1953
= 2061 2074
spec 2068 1 2069
refl 2059
law 2077
subst 2075 2058 1988 2076 2078
subst 2062 2063 2004 2073 2079
* 345 8
+ 2060 2066
= 2081 2082
* 398 8
* 398 5
* 398 1
+ 2085 2086
= 2084 2087
all 2088
spec 74 208 430
spec 2089 1 2090
spec 2083 107 2091
subst 2057 2059 2004 2080 2092
refl 2054
law 2094
subst 2056 2048 2004 2093 2095
+ 1 2051
= 2052 2097
= 2050 1
+ 59 1959
+ 69 1965
+ 1 1965
= 2101 2102
* 1 17
= 70 2104
spec 66 5 430
spec 2105 1 2106
refl 2100
law 2108
subst 2103 59 64 2107 2109
* 107 8
* 107 1
+ 143 2112
= 2111 2113
all 2114
spec 74 5 430
spec 2115 1 2116
spec 72 107 2117
subst 2099 2100 2003 2110 2118
refl 2049
law 2120
subst 2098 2047 2003 2119 2121
subst 2053 2054 2005 2096 2122
* 1999 1
+ 70 2066
= 2124 2125
* 130 1
+ 2112 59
= 2127 2128
all 2129
spec 80 5 430
spec 2130 208 2131
spec 2126 800 2132
subst 2002 2049 2005 2123 2133
subst 2002 2005 1992 2046 2134
* 1997 108
* 1999 1473
= 2137 2124
refl 2136
law 2139
subst 2138 108 800 1478 2140
* 1 1473
= 1994 2142
+ 345 1
+ 1 345
= 2144 2145
spec 15 208 430
spec 2146 5 2147
refl 1993
law 2149
subst 2143 1970 1997 2148 2150
subst 1996 2136 1998 2141 2151
subst 1996 1998 1992 2135 2152
subst 1995 1993 1992 2153 2150
+ 1988 1959
+ 64 2155
+ 1989 2156
+ 346 1965
+ 2006 2158
+ 2008 2159
= 2160 1
+ 1989 2155
+ 64 2162
+ 2008 2158
+ 2006 2164
= 2165 2016
= 2164 1
+ 1989 1959
+ 1988 2168
+ 2008 1965
+ 346 2170
= 2171 2018
+ 2008 1
+ 1 2008
= 2173 2174
spec 15 1989 430
spec 2175 1959 2176
refl 2169
law 2178
subst 2172 2168 1990 2177 2179
+ 2008 2018
+ 346 2173
= 2181 2182
* 208 398
+ 2184 8
+ 2184 1
+ 5 2186
= 2185 2187
all 2188
spec 34 1989 430
spec 2189 1988 2190
spec 2183 1959 2191
subst 2167 2169 1991 2180 2192
refl 2163
law 2194
subst 2166 2162 1991 2193 2195
+ 2008 2016
+ 2006 2173
= 2197 2198
spec 2189 64 2190
spec 2199 2155 2200
subst 2161 2163 1992 2196 2201
* 1970 1
+ 1959 2203
+ 1989 2204
+ 2008 1978
= 2206 2173
= 1978 1
+ 64 1988
+ 1959 2209
+ 2006 346
+ 1965 2211
= 2212 1
+ 1959 1988
+ 64 2214
+ 1965 346
+ 2006 2216
= 2217 2016
= 2020 2102
spec 15 1959 430
spec 2219 1988 2220
refl 2215
law 2222
subst 2218 2214 2155 2221 2223
+ 1965 2016
= 2225 2035
spec 2027 64 2028
spec 2226 1988 2227
subst 2213 2215 2156 2224 2228
= 1978 2020
= 1977 1
* 1997 1
* 1999 5
= 2233 1
+ 59 2058
+ 69 2060
= 2236 1
+ 64 2058
+ 2006 2060
= 2239 2016
refl 2238
law 2241
subst 2240 2058 1988 2076 2242
+ 1 2060
= 2236 2244
refl 2235
law 2246
subst 2245 59 64 2107 2247
subst 2237 2238 2209 2243 2248
spec 2126 1 2132
subst 2234 2235 2209 2249 2250
= 1977 64
refl 2203
law 2253
subst 2252 1970 1997 2148 2254
subst 2231 2232 2209 2251 2255
refl 2204
law 2257
subst 2230 2203 2209 2256 2258
subst 2208 2210 2156 2229 2259
refl 2205
law 2261
subst 2207 2204 2156 2260 2262
+ 1 1978
= 1979 2264
+ 1947 2204
refl 2266
law 2267
subst 2265 1947 1989 2070 2268
subst 1987 2205 2157 2263 2269
subst 1987 2157 1992 2202 2270
subst 1987 1992 1993 2154 2271
subst 1981 108 17 1986 2272
subst 1969 1970 122 1976 2273
mp 1963 1964 2274
intro 2275
mp 1958 430 2276
intro 2277
gen 2278
mp 111 430 2279
intro 2280
dne 2281
mp 1952 430 2282
intro 2283
gen 2284
mp 126 430 2285
intro 2286
dne 2287
intro 2288
intro 2289
gen 2290
gen 2291
gen 2292
gen 2293
mp 153 1946 2294
intro 2295
+ 208 107
+ 2297 1
= 2298 128
imp 2299 89
all 2300
imp 2301 89
+ 345 122
+ 2303 1
= 2304 2297
imp 2305 89
all 2306
imp 2307 89
+ 2297 8
= 2309 128
spec 2306 8 430
+ 2303 18
= 2312 800
+ 1971 1
= 2312 2314
= 2312 1
+ 107 208
+ 5 2317
+ 1 2318
+ 1970 108
+ 1971 1473
= 1 2321
= 2321 1
+ 1997 800
+ 1999 2000
= 2325 1
+ 1 2317
+ 5 2327
spec 1809 1 1810
spec 32 2317 2329
+ 208 800
+ 5 2331
+ 345 2000
+ 17 2333
= 2334 25
= 2333 1
+ 1 2297
+ 5 2303
= 2338 8
spec 2146 107 2147
refl 2337
law 2341
subst 2339 2297 2317 2340 2342
+ 345 8
+ 5 2144
= 2344 2345
+ 398 8
+ 398 1
+ 5 2348
= 2347 2349
all 2350
spec 34 208 430
spec 2351 1 2352
spec 2346 107 2353
subst 2336 2337 2327 2343 2354
refl 2332
law 2356
subst 2335 2331 2327 2355 2357
+ 1999 1
+ 17 2144
= 2359 2360
+ 130 1
= 2362 1806
all 2363
spec 23 5 430
spec 2364 208 2365
spec 2361 800 2366
subst 2326 2332 2328 2358 2367
subst 2326 2328 2319 2330 2368
+ 1997 108
+ 1999 1473
= 2371 2359
refl 2370
law 2373
subst 2372 108 800 1478 2374
+ 1 1473
= 2321 2376
refl 2320
law 2378
subst 2377 1970 1997 2148 2379
subst 2323 2370 2324 2375 2380
subst 2323 2324 2319 2369 2381
subst 2322 2320 2319 2382 2379
+ 2317 13
+ 122 345
+ 5 17
+ 2385 2386
= 2387 1
+ 1 1997
+ 107 2389
+ 5 1999
+ 122 2391
= 2392 1
+ 107 1997
+ 1 2394
+ 122 1999
+ 5 2396
= 2397 8
+ 122 25
+ 17 123
= 2399 2400
spec 1489 5 1490
spec 2401 208 2402
refl 2395
law 2404
subst 2398 2394 2318 2403 2405
+ 122 8
+ 5 123
= 2407 2408
spec 1489 1 1490
spec 2409 1997 2410
subst 2393 2395 2319 2406 2411
+ 208 13
+ 107 2413
+ 345 2386
+ 122 2415
= 2416 123
= 2415 1
+ 1 1970
+ 5 1971
= 2420 8
refl 2419
law 2422
subst 2421 1970 1997 2148 2423
spec 2346 5 2353
subst 2418 2419 2389 2424 2425
refl 2414
law 2427
subst 2417 2413 2389 2426 2428
+ 2385 1
+ 122 2144
= 2430 2431
+ 1970 1
= 2433 1485
all 2434
spec 23 107 430
spec 2435 208 2436
spec 2432 13 2437
subst 2388 2414 2390 2429 2438
subst 2388 2390 2319 2412 2439
+ 2317 8
+ 2385 18
= 2442 2430
refl 2441
law 2444
subst 2443 8 13 1768 2445
+ 1 18
= 2312 2447
refl 2309
law 2449
subst 2448 2297 2317 2340 2450
subst 2316 2441 2384 2446 2451
subst 2316 2384 2319 2440 2452
subst 2316 2319 2320 2383 2453
subst 2315 108 17 1986 2454
subst 2313 1970 122 1976 2455
mp 2310 2311 2456
intro 2457
mp 2308 430 2458
intro 2459
gen 2460
mp 111 430 2461
intro 2462
dne 2463
mp 2302 430 2464
intro 2465
gen 2466
mp 126 430 2467
intro 2468
dne 2469
intro 2470
intro 2471
gen 2472
gen 2473
gen 2474
gen 2475
mp 140 2296 2476
intro 2477
= 123 17
imp 2479 89
all 2480
imp 2481 89
= 1486 107
imp 2483 89
all 2484
imp 2485 89
= 2407 17
spec 2484 8 430
+ 208 18
= 2489 1
= 2489 13
= 1 122
+ 208 17
= 1 2493
refl 1473
law 2495
subst 2494 1473 107 430 2496
refl 107
law 2498
subst 2492 107 1473 2497 2499
+ 1 2000
+ 1473 1
+ 2493 5
= 1 2503
= 2503 1
+ 2000 1
+ 17 208
+ 2507 5
= 2508 1
+ 5 799
spec 32 122 2329
+ 17 1970
= 2512 25
= 1486 804
spec 15 122 430
spec 2514 1 2515
refl 2408
law 2517
subst 2513 123 799 2516 2518
+ 2507 1
+ 17 1486
= 2520 2521
spec 2364 122 2365
spec 2522 1 2523
subst 2509 2408 2510 2519 2524
subst 2509 2510 2501 2511 2525
= 2503 13
spec 2514 5 2515
refl 2502
law 2529
subst 2527 1473 2000 2528 2530
subst 2505 2506 2501 2526 2531
subst 2504 2502 2501 2532 2530
+ 122 13
+ 208 2386
= 2535 1
+ 5 2493
= 2537 8
refl 2376
law 2539
subst 2538 1473 2000 2528 2540
all 2346
spec 34 122 430
spec 2542 1 2543
spec 1488 5 2544
subst 2536 2376 2501 2541 2545
= 2489 1486
refl 2407
law 2548
subst 2547 8 13 1768 2549
subst 2490 2534 2501 2546 2550
subst 2490 2501 2502 2533 2551
subst 2491 1473 107 2500 2552
subst 2490 108 17 1986 2553
mp 2487 2488 2554
intro 2555
mp 2486 430 2556
intro 2557
gen 2558
mp 111 430 2559
intro 2560
dne 2561
mp 2482 430 2562
intro 2563
gen 2564
mp 111 430 2565
intro 2566
dne 2567
intro 2568
intro 2569
gen 2570
gen 2571
gen 2572
mp 121 2478 2573
intro 2574
= 1504 1
spec 101 0 430
= 1583 1
subst 2578 5 1 430 1754
mp 2576 2577 2579
intro 2580
intro 2581
gen 2582
gen 2583
mp 106 2575 2584
intro 2585
spec 95 1 430
spec 3 1 430
mp 3 2587 2588
intro 2589
gen 2590
mp 98 2586 2591
intro 2592
= 1502 1
spec 90 0 430
mp 2594 2595 1508
intro 2596
gen 2597
mp 93 2593 2598
intro 2599
* 69 171
* 5 171
* 17 2602
= 2601 2603
imp 84 2604
all 2605
* 59 0
* 1 0
* 5 2608
= 2607 2609
ind 84
* 69 0
= 2612 1
= 0 1
* 5 0
* 17 0
= 2616 70
= 1 2615
mul0 1
law 2619
refl 2608
law 2621
subst 2618 2608 0 2620 2622
refl 2615
law 2624
subst 2617 0 2608 2623 2625
= 1 2616
mul0 5
law 2628
subst 2627 2615 0 2629 2625
subst 2614 2615 2609 2626 2630
mul0 59
law 2632
subst 2613 0 2609 2631 2633
mp 2610 2611 2634
* 107 17
* 2636 6
= 2637 1
+ 82 69
* 2636 5
+ 2640 2636
= 2641 1
+ 83 69
* 107 69
+ 2644 2636
= 2645 1
+ 59 5
* 17 2647
+ 69 17
* 107 2649
= 2650 2112
* 17 6
= 1 2652
mulS 5 1
law 2654
refl 2602
law 2656
subst 2653 2602 2647 2655 2657
refl 2648
law 2659
subst 2651 2647 2602 2658 2660
= 1 2650
+ 69 1
* 107 2663
+ 2644 2112
= 2664 2665
* 122 8
* 122 5
+ 2668 1960
= 2667 2669
all 2670
spec 74 17 430
spec 2671 59 2672
spec 2666 5 2673
subst 2662 2648 2643 2674 2660
subst 2646 2648 2603 2661 2675
+ 1 2636
= 2641 2677
refl 2639
law 2679
subst 2678 82 83 430 2680
subst 2642 2643 2603 2676 2681
mulS 69 1
law 2683
subst 2638 2639 2603 2682 2684
intro 2685
gen 2686
mp 2606 2635 2687
gen 2688
gen 2689
mp 87 2600 2690
intro 2691
+ 107 17
* 2693 5
= 2694 1
* 1 18
* 5 2693
= 2697 1
+ 2104 64
+ 1959 2006
= 2700 1
+ 70 64
+ 143 2006
+ 143 1
= 2703 2704
spec 66 1 430
spec 65 5 2706
refl 2702
law 2708
subst 2705 64 59 2707 2709
+ 1 2006
= 2700 2711
spec 65 17 2706
refl 2699
law 2714
subst 2712 2104 70 2713 2715
subst 2701 2702 77 2710 2716
* 5 108
+ 1959 59
= 2718 2719
spec 74 1 430
spec 73 17 2721
spec 2720 5 2722
subst 2698 2699 77 2717 2723
* 2693 1
* 1 2693
= 2725 2726
spec 66 18 430
spec 2727 1 2728
subst 2695 2696 77 2724 2729
gen 2730
gen 2731
gen 2732
mp 81 2692 2733
intro 2734
* 17 1734
* 17 171
+ 69 2737
= 2736 2738
imp 72 2739
all 2740
* 5 1502
+ 59 2615
= 2742 2743
ind 72
* 17 1504
= 2746 1
= 69 1
+ 59 0
+ 69 0
= 2750 2663
refl 2749
law 2752
subst 2751 0 2615 2630 2753
= 1 2750
add0 59
law 2756
subst 2755 2749 59 2757 2753
subst 2748 2749 2743 2754 2758
= 2746 70
refl 2742
law 2761
subst 2760 1502 1 1508 2762
subst 2747 59 2743 2759 2763
mp 2744 2745 2764
* 107 1748
= 2766 1
* 17 9
s 18
* 107 2769
= 2770 1
+ 68 17
* 107 18
+ 2773 107
= 2774 1
+ 71 17
+ 2636 143
+ 2777 107
= 2778 1
+ 70 17
+ 69 2780
+ 143 107
+ 2636 2782
+ 2636 1
= 2783 2784
* 107 6
= 1 2786
mulS 17 1
law 2788
refl 2737
law 2790
subst 2787 2737 2780 2789 2791
refl 2781
law 2793
subst 2785 2780 2737 2792 2794
+ 2777 1
+ 2636 2704
= 2796 2797
* 122 107
+ 2799 5
+ 2800 1
+ 2799 8
= 2801 2802
all 2803
spec 23 69 430
spec 2804 70 2805
spec 2798 17 2806
subst 2779 2781 2738 2795 2807
= 2774 800
refl 2772
law 2810
subst 2809 68 71 430 2811
subst 2775 2776 2738 2808 2812
mulS 17 8
law 2814
subst 2771 2772 2738 2813 2815
= 2766 2112
addS 5 1
law 2818
refl 2736
law 2820
subst 2817 1734 9 2819 2821
subst 2767 2768 2738 2816 2822
intro 2823
gen 2824
mp 2741 2765 2825
gen 2826
gen 2827
mp 75 2735 2828
intro 2829
* 171 5
= 2602 2831
imp 65 2832
all 2833
= 2608 48
ind 65
= 2615 1
* 0 5
= 1 2838
spec 49 1 430
refl 48
law 2841
subst 2839 48 0 2840 2842
subst 2837 0 48 2843 2620
mp 2835 2836 2844
= 2652 1
= 2649 1
+ 64 5
* 6 17
= 1 2849
spec 62 1 430
spec 61 5 2851
refl 2831
law 2853
subst 2850 2831 2848 2852 2854
= 2649 42
refl 2647
law 2857
subst 2856 59 64 430 2858
subst 2847 2848 2831 2855 2859
subst 2846 2647 2831 2860 2655
intro 2861
gen 2862
mp 2834 2845 2863
gen 2864
mp 67 2830 2865
intro 2866
* 6 171
+ 2602 171
= 2868 2869
imp 61 2870
all 2871
* 171 0
+ 2608 0
= 2873 2874
ind 61
* 6 0
= 2877 1
+ 2615 0
= 1 2879
add0 2608
law 2881
refl 2874
law 2883
subst 2880 2874 2608 2882 2884
subst 2614 2608 2874 2885 2623
mul0 171
law 2887
subst 2878 0 2874 2886 2888
mp 2875 2876 2889
* 154 6
= 2891 1
+ 58 6
* 154 5
+ 2894 154
= 2895 1
+ 60 6
+ 69 5
+ 2898 154
= 2899 1
+ 60 5
s 2901
+ 2898 17
s 2903
= 2904 1
+ 2647 1
s 2906
+ 2649 5
s 2908
= 2909 1
+ 2647 171
+ 2649 6
= 2912 1736
refl 2911
law 2914
subst 2913 2647 2602 2658 2915
= 1 2912
addS 2647 1
law 2918
subst 2917 2911 2907 2919 2915
subst 2910 2911 2869 2916 2920
= 2904 171
+ 2898 1
+ 2663 5
= 2923 2924
+ 2636 5
+ 2926 1
+ 2784 5
= 2927 2928
all 2929
spec 29 59 430
spec 2930 1 2931
spec 2925 5 2932
refl 2902
law 2934
subst 2922 2901 2906 2933 2935
subst 2905 2907 2869 2921 2936
addS 60 5
law 2938
subst 2900 2902 2869 2937 2939
= 2895 1740
refl 2893
law 2942
subst 2941 58 60 430 2943
subst 2896 2897 2869 2940 2944
mulS 6 1
law 2946
subst 2892 2893 2869 2945 2947
intro 2948
gen 2949
mp 2872 2890 2950
gen 2951
mp 63 2867 2952
intro 2953
* 51 171
= 2955 171
imp 56 2956
all 2957
* 51 0
= 2959 0
ind 56
mul0 51
law 2962
mp 2960 2961 2963
* 51 6
= 2965 1
+ 55 51
+ 326 51
= 2968 1
+ 55 0
s 2970
+ 326 0
s 2972
= 2973 1
s 55
= 327 171
refl 2975
law 2977
subst 2976 55 1 430 2978
= 2973 171
add0 55
law 2981
refl 2971
law 2983
subst 2980 2970 55 2982 2984
subst 2974 2975 171 2979 2985
addS 55 0
law 2987
subst 2969 2971 171 2986 2988
mulS 51 1
law 2990
subst 2966 2967 171 2989 2991
intro 2992
gen 2993
mp 2958 2964 2994
mp 57 2954 2995
intro 2996
* 5 51
= 2998 1
+ 2608 1
+ 2615 5
= 3001 1
= 3001 13
refl 3000
law 3004
subst 3003 2608 0 2620 3005
subst 3002 2 1 2588 3006
mulS 1 0
law 3008
subst 2999 3000 1 3007 3009
gen 3010
mp 54 2997 3011
intro 3012
* 0 171
= 3014 0
imp 49 3015
all 3016
* 0 0
= 3018 0
ind 49
mul0 0
law 3021
mp 3019 3020 3022
* 0 6
= 3024 1
+ 48 0
+ 2838 0
= 3027 1
add0 48
law 3029
subst 3028 48 0 430 3030
mulS 0 1
law 3032
subst 3025 3026 0 3031 3033
intro 3034
gen 3035
mp 3017 3023 3036
mp 50 3013 3037
intro 3038
= 108 25
imp 3040 796
= 123 8
= 122 5
imp 3042 3043
all 3044
spec 40 17 430
spec 3045 5 3046
spec 3041 1 3047
= 130 1
= 1852 1
spec 14 5 1497
subst 3050 13 8 3051 430
subst 3049 42 8 3052 1895
mp 36 3048 3053
intro 3054
gen 3055
gen 3056
gen 3057
mp 47 3039 3058
intro 3059
+ 17 171
= 3061 1734
imp 3062 37
imp 38 3063
all 3064
= 1504 1502
imp 3066 99
ind 38
subst 2578 1502 1 1508 430
subst 621 1504 1 3069 1757
intro 3070
mp 3067 3068 3071
= 1847 9
inj 25 8
law 3074
+ 107 6
= 3076 1
subst 3077 1734 9 2819 430
= 1 3076
addS 17 1
law 3080
refl 3061
law 3082
subst 3079 3061 1847 3081 3083
subst 1850 3061 9 3078 3084
mp 3073 3075 3085
mp 36 430 3086
intro 3087
intro 3088
gen 3089
mp 3065 3072 3090
gen 3091
gen 3092
mp 41 3060 3093
intro 3094
+ 107 18
= 3096 1
+ 2693 5
= 3098 1
+ 2386 1
+ 17 107
+ 3101 1
+ 17 108
= 3102 3103
spec 2364 17 2365
spec 3104 1 3105
= 3098 13
spec 1863 5 1864
refl 19
law 3109
subst 3107 18 2386 3108 3110
subst 3099 3100 31 3106 3111
= 1 3098
+ 2693 1
+ 107 25
= 3114 3115
= 2502 2407
all 3117
spec 23 17 430
spec 3118 5 3119
spec 3116 1 3120
subst 3113 19 20 3121 3110
subst 3097 19 31 3112 3122
gen 3123
gen 3124
gen 3125
mp 35 3095 3126
intro 3127
+ 17 13
+ 130 17
= 1 3130
spec 3118 1 3119
spec 2363 5 3132
refl 26
law 3134
subst 3131 26 3129 3133 3135
= 3096 108
refl 20
law 3138
subst 3137 8 13 1768 3139
subst 3097 3129 26 3136 3140
subst 3099 20 26 3141 3121
gen 3142
gen 3143
gen 3144
mp 30 3128 3145
intro 3146
+ 18 171
+ 17 1734
= 3148 3149
imp 21 3150
all 3151
+ 8 0
+ 5 1502
= 3153 3154
ind 21
+ 18 0
= 3157 1
= 18 25
= 1 1504
refl 1502
law 3161
subst 3160 1502 1 1508 3162
refl 8
law 3164
subst 3159 1 1502 3163 3165
add0 8
law 3167
subst 3158 8 3154 3166 3168
mp 3155 3156 3169
+ 2693 6
= 3171 1
s 19
s 3098
= 3174 1
s 20
s 3096
= 3177 1
+ 17 9
+ 107 2769
= 3180 108
= 1 1748
subst 3182 1734 9 2819 1816
refl 3179
law 3184
subst 3181 9 1734 3183 3185
= 1 3180
addS 17 8
law 3188
subst 3187 3179 3176 3189 3185
subst 3178 3179 3149 3186 3190
= 3174 171
refl 3173
law 3193
subst 3192 19 20 430 3194
subst 3175 3176 3149 3191 3195
addS 18 1
law 3197
subst 3172 3173 3149 3196 3198
intro 3199
gen 3200
mp 3152 3170 3201
gen 3202
gen 3203
mp 24 3147 3204
intro 3205
+ 171 5
= 1734 3207
imp 14 3208
all 3209
= 1502 2
ind 14
+ 0 5
= 1 3213
refl 2
law 3215
subst 3214 2 1 2588 3216
subst 2576 1 2 3217 1508
mp 3211 3212 3218
= 2769 1
s 13
+ 6 17
= 1 3222
spec 11 1 430
spec 10 5 3224
refl 3207
law 3226
subst 3223 3207 3221 3225 3227
= 2769 171
refl 9
law 3230
subst 3229 8 13 430 3231
subst 3220 3221 3207 3228 3232
subst 1749 9 3207 3233 2819
intro 3234
gen 3235
mp 3210 3219 3236
gen 3237
mp 16 3206 3238
intro 3239
+ 6 171
s 1734
= 3241 3242
imp 10 3243
all 3244
+ 171 0
= 3246 1503
ind 10
+ 6 0
= 3249 1
subst 1698 1 1502 3163 1723
add0 171
law 3252
subst 3250 171 1503 3251 3253
mp 3247 3248 3254
+ 154 6
= 3256 1
s 7
s 1750
= 3259 1
s 9
s 2769
= 3262 171
refl 3261
law 3264
subst 3263 9 1734 3183 3265
= 3259 171
refl 3258
law 3268
subst 3267 7 9 430 3269
subst 3260 3261 3242 3266 3270
addS 6 1
law 3272
subst 3257 3258 3242 3271 3273
intro 3274
gen 3275
mp 3245 3255 3276
gen 3277
mp 12 3240 3278
intro 3279
+ 0 171
= 3281 171
imp 3 3282
all 3283
+ 0 0
= 3285 0
ind 3
add0 0
law 3288
mp 3286 3287 3289
+ 0 6
= 3291 1
s 2
s 3213
= 3294 171
refl 3293
law 3296
subst 3295 2 1 430 3297
addS 0 1
law 3299
subst 3292 3293 171 3298 3300
intro 3301
gen 3302
mp 3284 3290 3303
mp 4 3280 3304"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 12 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = 0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = 0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + n1)))))))) → (n1 = (Nat.succ 0))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Peanlib.Checked.norm_pow_zero

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace Peanlib.Checked.norm_pow_zero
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

end Peanlib.Checked.norm_pow_zero

namespace Peanlib.Checked.norm_pow_zero
open Peanlib.Compare

theorem equivalent :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = 0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))))) ↔
    (∀ a0 : Nat, ((a0 ^ 0) = 1)) :=
  (forall_congr' (fun a0 : Nat => (by
    constructor
    · intro source
      exact Iff.rfl.mp (source (a0 ^ 0) ((nPowerIff Peanlib.Checked.power_total.exportedNegative a0 0 (a0 ^ 0)).mpr rfl))
    · intro source g0 hg0
      have eg0 := (nPowerIff Peanlib.Checked.power_total.exportedNegative a0 0 g0).mp hg0
      subst g0
      exact Iff.rfl.mpr source)))

theorem original : (∀ a0 : Nat, ((a0 ^ 0) = 1)) :=
  equivalent.mp exportedNegative

open Lean in
run_cmd do
  for n in [``equivalent, ``original] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms in {n} = {deps}"

end Peanlib.Checked.norm_pow_zero


namespace Peanlib.Checked.norm_one_pow
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
* 5 1
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
s 32
+ 72 3
s 39
* 74 5
s 75
= 73 76
imp 77 9
all 78
imp 79 9
* 3 76
+ 81 32
= 13 82
imp 83 9
all 84
imp 85 9
imp 86 9
imp 80 87
imp 88 9
imp 89 9
imp 71 90
imp 91 9
imp 92 9
imp 22 93
imp 94 9
imp 95 9
all 96
imp 97 9
imp 98 9
all 99
imp 100 9
= 3 1
imp 101 102
all 103
all 104"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
s 51
+ 341 1
* 51 5
s 343
= 342 344
imp 345 89
all 346
imp 347 89
* 1 344
+ 349 51
= 17 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 348 355
imp 356 89
= 169 0
imp 358 89
all 359
imp 360 89
v n6
* 5 362
s 363
+ 364 1
s 168
* 366 112
s 367
= 365 368
imp 369 89
all 370
imp 371 89
* 1 368
+ 373 363
= 127 374
imp 375 89
all 376
imp 377 89
imp 378 89
imp 372 379
imp 380 89
imp 292 381
imp 361 382
all 383
all 384
+ 246 1
= 386 344
imp 387 89
all 388
imp 389 89
+ 349 112
= 17 391
imp 392 89
all 393
imp 394 89
imp 395 89
imp 390 396
imp 397 89
imp 398 89
imp 385 399
imp 400 89
imp 401 89
imp 357 402
imp 403 89
imp 404 89
all 405
imp 406 89
imp 407 89
all 408
imp 409 89
= 1 51
imp 410 411
all 412
all 413
+ 51 1
= 415 6
imp 416 89
all 417
imp 418 89
all 419
= 264 17
imp 421 89
all 422
imp 423 89
imp 424 89
imp 263 425
imp 426 89
imp 427 89
all 428
imp 429 89
all 430
all 431
imp 301 292
all 433
all 434
all 435
all 436
imp 292 89
all 438
imp 439 89
all 440
all 441
all 442
s 362
= 169 444
imp 445 89
all 446
imp 447 89
v n7
* 5 449
s 450
+ 451 1
= 452 368
imp 453 89
all 454
imp 455 89
+ 373 450
= 127 457
imp 458 89
all 459
imp 460 89
imp 461 89
imp 456 462
imp 463 89
imp 292 464
imp 448 465
all 466
all 467
s 223
* 469 5
s 470
= 386 471
imp 472 89
all 473
imp 474 89
* 1 471
+ 476 112
= 17 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
imp 484 89
imp 468 485
imp 486 89
imp 487 89
imp 357 488
imp 489 89
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
= 169 449
imp 497 89
all 498
imp 499 89
v n8
* 5 501
s 502
+ 503 1
= 504 368
imp 505 89
all 506
imp 507 89
+ 373 502
= 127 509
imp 510 89
all 511
imp 512 89
imp 513 89
imp 508 514
imp 515 89
imp 292 516
imp 500 517
all 518
all 519
* 226 5
s 521
= 386 522
imp 523 89
all 524
imp 525 89
* 1 522
+ 527 112
= 17 528
imp 529 89
all 530
imp 531 89
imp 532 89
imp 526 533
imp 534 89
imp 535 89
imp 520 536
imp 537 89
imp 538 89
imp 357 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 544 89
all 545
imp 546 89
* 1 112
= 5 548
imp 549 89
imp 547 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 496 555
all 556
all 557
all 558
= 224 522
imp 560 89
all 561
imp 562 89
+ 527 127
= 17 564
imp 565 89
all 566
imp 567 89
imp 568 89
imp 563 569
imp 570 89
imp 571 89
imp 520 572
imp 573 89
imp 574 89
imp 357 575
imp 576 89
imp 577 89
all 578
imp 579 89
imp 580 89
all 581
imp 582 89
imp 547 104
imp 583 584
all 585
all 586
all 587
all 588
* 5 225
s 590
+ 591 1
= 592 368
imp 593 89
all 594
imp 595 89
+ 373 590
= 127 597
imp 598 89
all 599
imp 600 89
imp 601 89
imp 596 602
imp 603 89
imp 292 604
imp 361 605
all 606
all 607
imp 357 89
imp 608 609
imp 610 89
imp 611 89
imp 357 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 617 89
all 618
imp 619 89
all 620
= 415 17
imp 622 89
all 623
imp 624 89
= 415 5
imp 626 89
all 627
imp 628 89
= 415 69
imp 630 89
all 631
imp 632 89
imp 629 633
imp 625 634
all 635
all 636
* 112 1
= 638 17
imp 639 89
all 640
imp 641 89
= 638 69
imp 643 89
all 644
imp 645 89
imp 642 646
all 647
all 648
all 649
imp 173 108
all 651
all 652
= 25 69
imp 654 89
all 655
imp 656 89
imp 629 657
all 658
all 659
= 8 112
imp 661 89
all 662
imp 663 89
= 59 17
imp 665 89
all 666
imp 667 89
imp 664 668
imp 629 669
all 670
imp 121 89
imp 671 672
imp 673 89
imp 674 89
imp 629 675
imp 676 89
imp 677 89
all 678
imp 679 89
all 680
all 681
imp 629 197
all 683
* 5 5
* 5 685
s 686
= 58 687
imp 688 89
all 689
imp 690 89
imp 629 691
all 692
* 112 17
* 694 59
* 148 70
= 695 696
all 697
all 698
all 699
all 700
= 415 127
imp 702 89
all 703
imp 704 89
= 8 127
imp 706 89
all 707
imp 708 89
= 59 225
imp 710 89
all 711
imp 712 89
imp 709 713
imp 629 714
all 715
= 25 112
imp 717 89
all 718
imp 719 89
* 168 225
s 721
* 722 5
* 246 225
s 724
* 725 1
s 726
= 723 727
imp 728 89
all 729
imp 730 89
imp 731 89
all 732
imp 733 89
imp 219 734
imp 720 735
imp 716 736
imp 705 737
all 738
all 739
all 740
all 741
s 70
* 5 743
+ 744 1
* 17 745
s 746
s 69
* 748 743
= 747 749
all 750
all 751
all 752
= 59 112
imp 754 89
all 755
imp 756 89
imp 204 757
imp 629 758
all 759
= 7 112
imp 761 89
all 762
imp 763 89
* 6 127
s 765
* 766 1
* 308 17
s 768
= 767 769
imp 770 89
all 771
imp 772 89
imp 764 773
all 774
imp 775 89
all 776
imp 777 89
imp 760 778
imp 625 779
all 780
all 781
s 251
+ 694 5
* 783 784
+ 17 785
* 1 784
+ 787 17
* 788 246
+ 789 5
= 786 790
all 791
all 792
all 793
all 794
* 308 1
= 796 5
imp 797 89
all 798
imp 799 89
+ 225 5
= 801 314
imp 802 89
all 803
imp 804 89
imp 805 89
imp 312 806
imp 807 89
imp 800 808
imp 321 809
all 810
all 811
all 812
all 813
all 814
= 415 112
imp 816 89
all 817
imp 818 89
= 59 127
imp 820 89
all 821
imp 822 89
imp 664 823
imp 629 824
all 825
= 5 314
imp 827 89
all 828
imp 829 89
imp 830 89
imp 312 831
imp 832 89
= 169 225
imp 834 89
all 835
imp 836 89
* 168 362
s 838
= 7 839
imp 840 89
all 841
imp 842 89
* 1 839
+ 844 5
= 449 845
imp 846 89
all 847
imp 848 89
imp 849 89
imp 843 850
imp 851 89
= 112 845
imp 853 89
all 854
imp 855 89
imp 856 89
imp 843 857
imp 858 89
imp 852 859
imp 837 860
all 861
all 862
imp 863 89
imp 833 864
imp 865 89
imp 866 89
all 867
imp 868 89
imp 664 869
imp 826 870
imp 819 871
all 872
all 873
all 874
all 875
imp 292 709
all 877
all 878
all 879
all 880
= 128 5
imp 882 89
all 883
imp 884 89
* 168 127
s 886
= 7 887
imp 888 89
all 889
imp 890 89
* 1 887
+ 892 5
= 112 893
imp 894 89
all 895
imp 896 89
imp 897 89
imp 891 898
imp 899 89
imp 852 900
imp 837 901
all 902
all 903
imp 904 89
all 905
imp 906 89
imp 885 907
imp 671 908
imp 629 909
all 910
all 911
all 912
all 913
s 231
= 386 915
imp 916 89
all 917
imp 918 89
* 1 915
+ 920 112
= 17 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 919 926
imp 927 89
= 169 362
imp 929 89
all 930
imp 931 89
* 168 449
s 933
= 7 934
imp 935 89
all 936
imp 937 89
* 1 934
+ 939 5
= 501 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 938 945
imp 946 89
imp 947 292
imp 932 948
all 949
all 950
imp 951 89
imp 928 952
imp 953 89
imp 954 89
all 955
imp 956 89
imp 957 89
all 958
imp 959 89
all 960
all 961
all 962
all 963
* 168 501
s 965
= 7 966
imp 967 89
all 968
imp 969 89
v n9
* 1 966
+ 972 5
= 971 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 970 978
imp 979 89
imp 980 852
imp 837 981
all 982
all 983
= 169 112
imp 985 89
all 986
imp 987 89
= 225 893
imp 989 89
all 990
imp 991 89
imp 992 89
imp 891 993
imp 994 89
imp 995 852
imp 988 996
imp 984 997
all 998
all 999
all 1000
all 1001
all 1002
all 1003
all 1004
imp 932 465
all 1006
all 1007
imp 928 89
imp 1008 1009
imp 1010 89
imp 1011 89
imp 357 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
* 112 225
s 1021
+ 1022 1
= 1023 471
imp 1024 89
all 1025
imp 1026 89
+ 476 1021
= 17 1028
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 1027 1033
imp 1034 89
imp 1035 89
imp 468 1036
imp 1037 89
imp 1038 89
imp 357 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1020 1047
all 1048
all 1049
all 1050
* 5 51
s 1052
+ 1053 1
= 1054 368
imp 1055 89
all 1056
imp 1057 89
+ 373 1052
= 127 1059
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
imp 1058 1064
imp 1065 89
imp 292 1066
imp 837 1067
all 1068
all 1069
* 246 5
s 1071
= 342 1072
imp 1073 89
all 1074
imp 1075 89
* 1 1072
+ 1077 51
= 17 1078
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
imp 1076 1083
imp 1084 89
imp 1085 89
imp 1070 1086
imp 1087 89
imp 1088 89
imp 357 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
all 1097
imp 932 1067
all 1099
all 1100
= 342 915
imp 1102 89
all 1103
imp 1104 89
+ 920 51
= 17 1106
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
imp 1105 1111
imp 1112 89
imp 1113 89
imp 1101 1114
imp 1115 89
imp 1116 89
imp 357 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 1101 1009
imp 1126 89
imp 1127 89
imp 357 1128
imp 1129 89
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
imp 500 1067
all 1137
all 1138
imp 1139 572
imp 1140 89
imp 1141 89
imp 357 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
imp 1139 536
imp 1151 89
imp 1152 89
imp 357 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 1161 104
imp 1150 1162
= 169 501
imp 1164 89
all 1165
imp 1166 89
imp 1167 1067
all 1168
all 1169
* 444 5
s 1171
= 224 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 127
= 17 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
imp 1185 89
imp 1170 1186
imp 1187 89
imp 1188 89
imp 357 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
= 386 1172
imp 1198 89
all 1199
imp 1200 89
+ 1177 112
= 17 1202
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
imp 1201 1207
imp 1208 89
imp 1209 89
imp 1170 1210
imp 1211 89
imp 1212 89
imp 357 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 1221 104
imp 1197 1222
all 1223
all 1163
all 1225
hyp
spec 588 51 1227
spec 1226 5 1228
spec 1224 1 1229
spec 1163 51 1230
mp 1136 1231 1227
spec 1097 5 1227
mp 1125 1232 1233
intro 1234
gen 1235
gen 1236
intro 1237
= 169 226
imp 1239 89
all 1240
imp 1241 89
imp 1242 1067
all 1243
all 1244
s 246
* 1246 5
s 1247
= 342 1248
imp 1249 89
all 1250
imp 1251 89
* 1 1248
+ 1253 51
= 17 1254
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
imp 1252 1259
imp 1260 89
imp 1261 89
imp 1245 1262
imp 1263 89
imp 1264 89
imp 357 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
imp 1097 1273
all 1274
imp 361 1067
all 1276
all 1277
imp 1278 609
imp 1279 89
imp 1280 89
imp 357 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
ind 1097
spec 620 51 1227
mp 1289 1290 1291
imp 448 1067
all 1293
all 1294
imp 1295 485
imp 1296 89
imp 1297 89
imp 357 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
* 51 51
spec 56 51 1227
* 112 51
s 1309
+ 1310 1
= 1311 471
imp 1312 89
all 1313
imp 1314 89
+ 476 1309
= 17 1316
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
imp 1315 1321
imp 1322 89
imp 1323 89
imp 1295 1324
imp 1325 89
imp 1326 89
imp 357 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 1136 1335
all 1336
spec 1050 51 1227
spec 1337 1 1338
spec 1336 51 1339
mp 1097 1340 1227
subst 1306 1307 51 1308 1341
intro 1342
gen 1343
mp 1275 1292 1344
mp 1098 1238 1345
intro 1346
s 449
= 169 1348
imp 1349 89
all 1350
imp 1351 89
imp 1352 517
all 1353
all 1354
* 127 362
s 1356
+ 1357 1
s 226
* 1359 5
s 1360
= 1358 1361
imp 1362 89
all 1363
imp 1364 89
* 1 1361
+ 1366 1356
= 17 1367
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
imp 1365 1372
imp 1373 89
imp 1374 89
imp 1355 1375
imp 1376 89
imp 1377 89
imp 357 1378
imp 1379 89
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
s 501
= 169 1387
imp 1388 89
all 1389
imp 1390 89
* 5 971
s 1392
+ 1393 1
= 1394 368
imp 1395 89
all 1396
imp 1397 89
+ 373 1392
= 127 1399
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
imp 1398 1404
imp 1405 89
imp 292 1406
imp 1391 1407
all 1408
all 1409
* 225 449
s 1411
+ 1412 1
s 444
* 1414 5
s 1415
= 1413 1416
imp 1417 89
all 1418
imp 1419 89
* 1 1416
+ 1421 1411
= 17 1422
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
imp 1420 1427
imp 1428 89
imp 1429 89
imp 1410 1430
imp 1431 89
imp 1432 89
imp 357 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
= 7 722
imp 1442 89
all 1443
imp 1444 89
* 1 722
+ 1446 5
= 362 1447
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
imp 1445 1452
imp 1453 89
imp 1454 292
imp 1391 1455
all 1456
all 1457
imp 1458 89
imp 1429 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
all 1465
s 1348
* 1467 5
s 1468
= 386 1469
imp 1470 89
all 1471
imp 1472 89
* 1 1469
+ 1474 112
= 17 1475
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
imp 1473 1480
imp 1481 89
s 971
= 169 1483
imp 1484 89
all 1485
imp 1486 89
imp 852 292
imp 1487 1488
all 1489
all 1490
imp 1491 89
imp 1482 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
* 17 127
= 971 940
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
imp 938 1506
imp 1507 89
imp 1508 292
imp 932 1509
all 1510
all 1511
imp 1512 89
imp 928 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
all 1521
all 1522
spec 963 5 1227
spec 1523 1 1524
spec 961 246 1525
spec 1500 1501 1526
v n10
* 5 1528
s 1529
+ 1530 1
= 1531 368
imp 1532 89
all 1533
imp 1534 89
+ 373 1529
= 127 1536
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
imp 1535 1541
imp 1542 89
imp 292 1543
imp 1487 1544
all 1545
all 1546
* 362 501
s 1548
+ 1549 1
= 1550 1469
imp 1551 89
all 1552
imp 1553 89
+ 1474 1548
= 17 1555
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
imp 1554 1560
imp 1561 89
imp 1562 89
imp 1547 1563
imp 1564 89
imp 1565 89
imp 357 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
s 1528
= 169 1575
imp 1576 89
all 1577
imp 1578 89
v n11
* 5 1580
s 1581
+ 1582 1
= 1583 368
imp 1584 89
all 1585
imp 1586 89
+ 373 1581
= 127 1588
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
imp 1587 1593
imp 1594 89
imp 292 1595
imp 1579 1596
all 1597
all 1598
* 449 971
s 1600
+ 1601 1
s 1387
* 1603 5
s 1604
= 1602 1605
imp 1606 89
all 1607
imp 1608 89
* 1 1605
+ 1610 1600
= 17 1611
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
imp 1609 1616
imp 1617 89
imp 1618 89
imp 1599 1619
imp 1620 89
imp 1621 89
imp 357 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
= 112 350
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
imp 348 1635
imp 1636 89
= 225 285
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
imp 283 1642
imp 1643 89
= 225 1536
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
imp 1535 1649
imp 1650 89
imp 1644 1651
imp 1487 1652
all 1653
all 1654
= 112 1555
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
imp 1554 1660
imp 1661 89
imp 1662 89
imp 1655 1663
imp 1664 89
imp 1665 89
imp 1637 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
spec 1628 5 1227
spec 1669 1 1227
* 51 112
s 1674
= 342 1675
imp 1676 89
all 1677
imp 1678 89
* 1 1675
+ 1680 51
= 127 1681
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
imp 1679 1686
imp 1687 89
= 415 444
imp 1689 89
all 1690
imp 1691 89
= 415 1348
imp 1693 89
all 1694
imp 1695 89
* 51 127
s 1697
= 7 1698
imp 1699 89
all 1700
imp 1701 89
* 1 1698
+ 1703 5
= 225 1704
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
imp 1702 1709
imp 1710 89
* 51 17
s 1712
= 7 1713
imp 1714 89
all 1715
imp 1716 89
* 1 1713
+ 1718 5
= 112 1719
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
imp 1717 1724
imp 1725 89
imp 1711 1726
imp 1696 1727
spec 1457 0 1227
spec 1728 51 1729
spec 419 225 1227
mp 1692 1730 1731
mp 1688 1732 1227
mp 357 1227 1733
= 5 449
imp 1735 89
* 366 225
s 1737
= 1394 1738
imp 1739 89
all 1740
imp 1741 89
* 1 1738
+ 1743 1392
= 362 1744
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
imp 1742 1749
imp 1750 89
+ 366 1
= 1752 1387
imp 1753 89
all 1754
imp 1755 89
+ 1246 1
= 1757 1483
imp 1758 89
all 1759
imp 1760 89
* 1246 362
s 1762
= 7 1763
imp 1764 89
all 1765
imp 1766 89
* 1 1763
+ 1768 5
= 449 1769
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
imp 1767 1774
imp 1775 89
* 1246 127
s 1777
= 7 1778
imp 1779 89
all 1780
imp 1781 89
* 1 1778
+ 1783 5
= 225 1784
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
imp 1782 1789
imp 1790 89
imp 1776 1791
imp 1761 1792
* 1 501
imp 947 1454
imp 1579 1795
all 1796
spec 1797 6 1227
spec 1793 1794 1798
= 386 5
imp 1800 89
all 1801
imp 1802 89
= 1757 6
imp 1804 89
all 1805
imp 1806 89
imp 1803 1807
spec 175 6 1227
spec 1808 449 1809
mp 1167 1810 1227
mp 1756 1799 1811
= 386 971
imp 1813 89
all 1814
imp 1815 89
* 246 362
s 1817
= 7 1818
imp 1819 89
all 1820
imp 1821 89
* 1 1818
+ 1823 5
= 449 1824
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
imp 1822 1829
imp 1830 89
= 1531 1763
imp 1832 89
all 1833
imp 1834 89
+ 1768 1529
= 449 1836
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
imp 1835 1841
imp 1842 89
imp 1831 1843
imp 1816 1844
= 169 1528
imp 1846 89
all 1847
imp 1848 89
* 366 449
s 1850
= 1583 1851
imp 1852 89
all 1853
imp 1854 89
* 1 1851
+ 1856 1581
= 501 1857
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
imp 1855 1862
imp 1863 89
imp 947 1864
imp 1849 1865
all 1866
spec 1867 5 1227
spec 1845 1 1868
mp 1167 1869 1227
all 1797
s 1580
= 169 1872
imp 1873 89
all 1874
imp 1875 89
imp 1876 981
all 1877
all 1878
= 386 1483
imp 1880 89
all 1881
imp 1882 89
imp 333 1831
imp 1883 1884
imp 1879 1885
v n12
s 1887
= 169 1888
imp 1889 89
all 1890
imp 1891 89
* 168 971
s 1893
= 7 1894
imp 1895 89
all 1896
imp 1897 89
* 1 1894
+ 1899 5
= 1528 1900
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
imp 1898 1905
imp 1906 89
imp 1907 947
imp 1892 1908
all 1909
all 1910
imp 1454 947
imp 1579 1912
imp 1911 1913
all 1914
* 168 1528
s 1916
= 7 1917
imp 1918 89
all 1919
imp 1920 89
* 1 1917
+ 1922 5
= 1580 1923
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
imp 1921 1928
imp 1929 89
imp 1930 980
imp 837 1931
all 1932
all 1933
imp 852 980
imp 988 1935
imp 1934 1936
all 1937
all 1938
* 168 1580
s 1940
= 7 1941
imp 1942 89
all 1943
imp 1944 89
* 1 1941
+ 1946 5
= 1887 1947
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
imp 1945 1952
imp 1953 89
= 1528 845
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
imp 843 1959
imp 1960 89
imp 1954 1961
imp 837 1962
all 1963
all 1964
= 501 893
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
imp 891 1970
imp 1971 89
imp 1972 1907
imp 988 1973
imp 1965 1974
all 1975
all 1976
all 1977
* 168 1887
s 1979
= 7 1980
imp 1981 89
all 1982
imp 1983 89
v n13
* 1 1980
+ 1986 5
= 1985 1987
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
imp 1984 1992
imp 1993 89
imp 1994 852
imp 837 1995
all 1996
all 1997
imp 995 1930
imp 988 1999
imp 1998 2000
all 2001
all 2002
all 2003
all 2004
v n14
= 2006 973
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 970 2011
imp 2012 89
imp 2013 852
imp 837 2014
all 2015
all 2016
= 1887 845
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
imp 843 2022
imp 2023 89
imp 995 2024
imp 988 2025
imp 2017 2026
all 2027
all 2028
all 2029
all 2030
all 2031
spec 1004 225 1227
spec 2032 127 2033
spec 2005 112 2034
spec 1978 17 2035
spec 1939 1348 2036
spec 1915 5 2037
spec 1886 1 2038
mp 1871 2039 1227
mp 1391 2040 1227
mp 292 2041 1227
mp 1454 1870 2042
mp 1751 1812 2043
intro 2044
= 25 501
imp 2046 89
all 2047
imp 2048 89
= 17 1
imp 2050 89
imp 2051 1803
imp 121 2052
spec 210 5 1227
spec 2053 449 2054
= 386 6
imp 2056 89
all 2057
imp 2058 89
imp 2059 121
spec 652 5 1227
spec 2060 449 2061
mp 1391 2062 1227
mp 2049 2055 2063
mp 1736 2064 1227
mp 1167 2045 2065
mp 1406 1227 2066
intro 2067
* 17 1528
s 2069
+ 2070 1
s 6
* 2072 127
s 2073
= 2071 2074
imp 2075 89
all 2076
imp 2077 89
* 1 2074
+ 2079 2069
= 225 2080
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
imp 2078 2085
imp 2086 89
= 1 17
refl 5
law 2089
subst 2088 5 449 1227 2090
s 1483
* 2092 127
s 2093
= 1531 2094
imp 2095 89
all 2096
imp 2097 89
* 1 2094
+ 2099 1529
= 225 2100
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
imp 2098 2105
imp 2106 89
* 1387 112
s 2108
= 7 2109
imp 2110 89
all 2111
imp 2112 89
* 1 2109
+ 2114 5
= 127 2115
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
imp 2113 2120
imp 2121 89
+ 1348 1
= 2123 2109
imp 2124 89
all 2125
imp 2126 89
+ 2114 449
= 127 2128
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
imp 2127 2133
imp 2134 89
+ 1387 1
* 1483 127
s 2137
= 2136 2138
imp 2139 89
all 2140
imp 2141 89
* 1 2138
+ 2143 501
= 225 2144
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
imp 2142 2149
imp 2150 89
= 7 2138
imp 2152 89
all 2153
imp 2154 89
+ 2143 5
= 225 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 2155 2161
imp 2162 89
= 449 1
imp 2163 2164
imp 2151 2165
* 1575 225
s 2167
= 169 2168
imp 2169 89
all 2170
imp 2171 89
* 1 2168
+ 2173 17
= 362 2174
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
imp 2172 2179
imp 2180 89
= 7 2168
imp 2182 89
all 2183
imp 2184 89
+ 2173 5
= 362 2186
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
imp 2185 2191
imp 2192 89
imp 2193 104
imp 2181 2194
all 2195
= 169 1818
imp 2197 89
all 2198
imp 2199 89
+ 1823 17
= 449 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
imp 2200 2206
imp 2207 89
imp 1831 104
imp 2208 2209
all 2210
all 2211
= 501 314
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 312 2217
imp 2218 89
= 501 326
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 325 2224
imp 2225 89
imp 2226 104
imp 2219 2227
all 2228
all 2229
all 2230
spec 339 112 1227
spec 2231 17 2232
spec 2212 449 2233
spec 2196 362 2234
spec 2166 1 2235
* 1387 225
s 2237
= 2123 2238
imp 2239 89
all 2240
imp 2241 89
* 1 2238
+ 2243 449
= 362 2244
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
imp 2242 2249
imp 2250 89
= 2136 1387
imp 2252 89
all 2253
imp 2254 89
+ 1483 1
= 2256 1483
imp 2257 89
all 2258
imp 2259 89
* 1483 362
s 2261
= 7 2262
imp 2263 89
all 2264
imp 2265 89
* 1 2262
+ 2267 5
= 449 2268
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
imp 2266 2273
imp 2274 89
imp 2275 2163
imp 2260 2276
spec 1797 449 1227
spec 2277 362 2278
spec 92 1348 1227
mp 2255 2279 2280
mp 2251 2281 1227
mp 2135 2236 2282
= 169 766
imp 2284 89
all 2285
imp 2286 89
* 1 766
+ 2288 17
= 225 2289
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
imp 2287 2294
imp 2295 89
subst 2296 5 449 1227 1227
mp 2122 2283 2297
subst 2107 362 1 2298 1227
subst 2087 449 5 2091 2299
mp 1406 1227 2300
intro 2301
mp 1736 2068 2302
intro 2303
dne 2304
intro 2305
intro 2306
gen 2307
gen 2308
mp 1410 1227 2309
mp 1429 2310 1227
intro 2311
mp 1432 1734 2312
intro 2313
mp 1435 1673 2314
intro 2315
mp 1671 1672 2316
intro 2317
intro 2318
mp 1458 1227 1227
intro 2320
intro 2321
mp 1460 1227 2322
intro 2323
dne 2324
mp 1458 2319 2325
intro 2326
mp 1429 1227 1227
intro 2328
intro 2329
mp 1460 1227 2330
intro 2331
dne 2332
mp 1429 2327 2333
intro 2334
mp 1461 2335 1227
mp 1630 1227 2336
intro 2337
gen 2338
mp 1463 1227 2339
intro 2340
dne 2341
mp 1574 1227 2342
intro 2343
gen 2344
mp 1466 1527 2345
intro 2346
dne 2347
intro 2348
mp 928 1227 1227
intro 2350
intro 2351
mp 1010 1227 2352
intro 2353
dne 2354
mp 928 2349 2355
intro 2356
mp 1008 1227 1227
intro 2358
intro 2359
mp 1010 1227 2360
intro 2361
dne 2362
mp 1008 2357 2363
intro 2364
mp 1011 1227 1227
intro 2366
intro 2367
mp 1013 1227 2368
intro 2369
dne 2370
mp 1011 2365 2371
intro 2372
mp 357 1227 1227
intro 2374
intro 2375
mp 1013 1227 2376
intro 2377
dne 2378
mp 357 2373 2379
intro 2380
mp 1014 2381 1227
mp 1441 1227 2382
intro 2383
gen 2384
mp 1016 1227 2385
intro 2386
dne 2387
mp 1386 1227 2388
intro 2389
gen 2390
mp 1019 1227 2391
intro 2392
dne 2393
intro 2394
gen 2395
gen 2396
gen 2397
mp 1051 1347 2398
intro 2399
* 246 449
s 2401
= 7 2402
imp 2403 89
all 2404
imp 2405 89
* 1 2402
+ 2407 5
= 501 2408
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
imp 2406 2413
imp 2414 89
imp 2415 89
all 2416
imp 980 89
all 2418
imp 2419 89
= 1528 285
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
imp 283 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
all 2430
spec 442 362 1227
spec 2431 225 2432
spec 2420 5 2433
= 169 2402
imp 2435 89
all 2436
imp 2437 89
+ 2407 17
= 501 2439
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
imp 2438 2444
imp 2445 89
* 223 501
s 2447
= 7 2448
imp 2449 89
all 2450
imp 2451 89
* 1 2448
+ 2453 5
= 971 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
imp 2452 2459
imp 2460 89
= 169 725
imp 2462 89
all 2463
imp 2464 89
* 1 725
+ 2466 17
= 362 2467
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
imp 2465 2472
imp 2473 89
= 7 725
imp 2475 89
all 2476
imp 2477 89
+ 2466 5
= 362 2479
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
imp 2478 2484
imp 2485 89
* 223 362
s 2487
= 169 2488
imp 2489 89
all 2490
imp 2491 89
* 1 2488
+ 2493 17
= 449 2494
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
imp 2492 2499
imp 2500 89
= 7 2488
imp 2502 89
all 2503
imp 2504 89
+ 2493 5
= 449 2506
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
imp 2505 2511
imp 2512 89
imp 2513 104
imp 2501 2514
* 226 449
s 2516
= 169 2517
imp 2518 89
all 2519
imp 2520 89
* 1 2517
+ 2522 17
= 501 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 2521 2528
imp 2529 89
= 7 2517
imp 2531 89
all 2532
imp 2533 89
+ 2522 5
= 501 2535
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
imp 2534 2540
imp 2541 89
imp 2542 104
imp 2530 2543
all 2544
* 246 501
s 2546
= 169 2547
imp 2548 89
all 2549
imp 2550 89
* 1 2547
+ 2552 17
= 971 2553
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
imp 2551 2558
imp 2559 89
= 7 2547
imp 2561 89
all 2562
imp 2563 89
+ 2552 5
= 971 2565
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
imp 2564 2570
imp 2571 89
imp 2572 104
imp 2560 2573
all 2574
all 2575
= 1528 314
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
imp 312 2581
imp 2582 89
= 1528 326
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
imp 325 2588
imp 2589 89
imp 2590 104
imp 2583 2591
all 2592
all 2593
all 2594
spec 339 225 1227
spec 2595 127 2596
spec 2576 17 2597
spec 2545 1 2598
spec 2515 5 2599
= 386 127
imp 2601 89
all 2602
imp 2603 89
= 224 225
imp 2605 89
all 2606
imp 2607 89
imp 2461 2513
imp 2608 2609
imp 932 1908
all 2611
spec 2612 17 1227
spec 2610 1 2613
mp 2604 2614 1227
mp 2415 2615 1227
mp 2486 2600 2616
mp 2474 2617 1227
subst 2461 1 5 2618 1227
mp 2446 1227 2619
intro 2620
gen 2621
mp 2417 2434 2622
intro 2623
dne 2624
intro 2625
intro 2626
intro 2627
gen 2628
gen 2629
gen 2630
gen 2631
gen 2632
gen 2633
gen 2634
mp 1005 2400 2635
intro 2636
imp 709 668
imp 629 2638
all 2639
+ 225 17
+ 2641 1
= 2642 5
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 2640 2647
imp 2648 89
imp 2649 89
imp 629 2650
imp 2651 89
imp 2652 89
all 2653
+ 362 112
+ 2655 1
= 2656 5
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
imp 671 2661
imp 2662 89
imp 2663 89
imp 629 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
spec 681 113 1227
spec 2669 5 2670
imp 980 292
imp 500 2672
all 2673
all 2674
imp 2675 89
imp 571 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 947 900
imp 932 2685
all 2686
all 2687
imp 2688 89
all 2689
+ 225 1
= 2691 5
imp 2692 89
all 2693
imp 2694 89
= 8 225
imp 2696 89
all 2697
imp 2698 89
imp 2699 668
imp 629 2700
all 2701
+ 362 1
= 2703 5
imp 2704 89
all 2705
imp 2706 89
imp 980 900
imp 500 2708
all 2709
all 2710
imp 2711 89
all 2712
imp 2713 89
imp 2707 2714
imp 2702 2715
imp 629 2716
+ 449 1
= 2718 5
imp 2719 89
all 2720
imp 2721 89
imp 1907 900
imp 837 2723
all 2724
all 2725
imp 2726 89
all 2727
imp 2728 89
imp 2722 2729
imp 671 2730
imp 629 2731
all 2732
+ 501 1
= 2734 5
imp 2735 89
all 2736
imp 2737 89
= 1580 845
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
imp 843 2743
imp 2744 89
imp 2745 900
imp 837 2746
all 2747
all 2748
imp 2749 89
all 2750
imp 2751 89
imp 2738 2752
imp 671 2753
imp 629 2754
all 2755
all 2756
spec 913 127 1227
spec 2757 112 2758
spec 2733 17 2759
spec 2717 1 2760
mp 629 2761 1227
mp 2640 2762 1227
= 2691 2641
imp 2764 89
all 2765
imp 2766 89
= 2703 2655
imp 2768 89
all 2769
imp 2770 89
imp 2660 2707
imp 2771 2772
= 2718 17
imp 2774 89
all 2775
imp 2776 89
imp 108 2722
imp 2777 2778
all 2779
+ 127 5
spec 125 127 1227
spec 2780 2781 2782
spec 2773 1 2783
= 2781 2781
spec 2765 5 1227
refl 2781
law 2787
mp 2785 2786 2788
intro 2789
mp 2767 2784 2790
mp 2646 2791 1227
mp 2695 2763 2792
+ 226 1
= 2794 1172
imp 2795 89
all 2796
imp 2797 89
+ 1177 225
= 17 2799
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
imp 2798 2804
imp 2805 89
imp 1907 292
imp 1167 2807
all 2808
all 2809
imp 2810 89
imp 2806 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
* 226 112
s 2820
= 224 2821
imp 2822 89
all 2823
imp 2824 89
* 1 2821
+ 2826 127
= 5 2827
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
imp 2825 2832
imp 2833 89
= 127 1447
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
imp 1445 2839
imp 2840 89
= 112 1447
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
imp 1445 2846
imp 2847 89
imp 2841 2848
imp 500 2849
all 2850
all 2851
imp 2852 89
imp 2834 2853
imp 2854 89
imp 2855 89
all 2856
imp 2699 757
imp 629 2858
all 2859
= 8 362
imp 2861 89
all 2862
imp 2863 89
imp 2864 823
imp 629 2865
all 2866
* 444 127
s 2868
= 169 2869
imp 2870 89
all 2871
imp 2872 89
* 1 2869
+ 2874 17
= 5 2875
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
imp 2873 2880
imp 2881 89
= 225 845
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 843 2887
imp 2888 89
imp 2889 859
imp 1167 2890
all 2891
all 2892
imp 2893 89
imp 2882 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 664 2899
imp 2867 2900
imp 819 2901
imp 664 713
imp 629 2903
all 2904
= 5 2467
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
imp 2465 2910
imp 2911 89
= 362 940
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
imp 938 2917
imp 2918 89
= 112 940
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
imp 938 2924
imp 2925 89
imp 2919 2926
imp 837 2927
all 2928
all 2929
imp 2930 89
imp 2912 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 709 2936
imp 2905 2937
imp 705 2938
all 2939
spec 875 1 1227
spec 874 5 2941
spec 2940 112 2942
spec 2902 17 2943
mp 625 2944 1227
mp 2860 2945 1227
= 2656 17
imp 2947 89
all 2948
imp 2949 89
= 113 2655
imp 2951 89
all 2952
imp 2953 89
+ 449 127
= 128 2955
imp 2956 89
all 2957
imp 2958 89
+ 2955 1
= 2960 5
imp 2961 89
all 2962
imp 2963 89
imp 2964 885
imp 2959 2965
= 2691 17
imp 2967 89
all 2968
imp 2969 89
imp 108 2695
imp 2970 2971
all 2972
spec 125 17 1227
spec 2973 2641 2974
spec 2966 5 2975
+ 17 225
= 2977 2641
spec 2952 225 1227
+ 1 112
= 113 2980
spec 15 17 1227
spec 2981 225 2982
mp 2978 2979 2983
intro 2984
mp 2954 2976 2985
mp 2950 2986 1227
mp 117 2946 2987
+ 444 1
* 1348 5
s 2990
= 2989 2991
imp 2992 89
all 2993
imp 2994 89
* 1 2991
+ 2996 362
= 17 2997
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
imp 2995 3002
imp 3003 89
= 169 971
imp 3005 89
all 3006
imp 3007 89
imp 1930 292
imp 3008 3009
all 3010
all 3011
imp 3012 89
imp 3004 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
spec 3019 1 1227
imp 980 2848
imp 500 3023
all 3024
all 3025
imp 3026 89
imp 2834 3027
imp 3028 89
spec 2814 17 1227
mp 2834 1227 1227
= 386 501
imp 3032 89
all 3033
imp 3034 89
= 225 1824
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
imp 1822 3040
imp 3041 89
= 127 1824
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
imp 1822 3047
imp 3048 89
imp 3042 3049
imp 3035 3050
= 225 940
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
imp 938 3056
imp 3057 89
imp 2919 3058
imp 3008 3059
all 3060
spec 3061 5 1227
spec 3051 1 3062
mp 500 3063 1227
* 246 971
s 3065
= 7 3066
imp 3067 89
all 3068
imp 3069 89
* 1 3066
+ 3071 5
= 1528 3072
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
imp 3070 3077
imp 3078 89
imp 3079 3042
imp 3035 3080
imp 1930 2919
imp 3008 3082
all 3083
spec 3084 5 1227
spec 3081 1 3085
mp 500 3086 1227
mp 980 3087 1227
mp 2841 3064 3088
intro 3089
intro 3090
gen 3091
gen 3092
mp 3026 3031 3093
intro 3094
mp 3029 3030 3095
intro 3096
mp 2816 3022 3097
intro 3098
intro 3099
mp 2852 1227 1227
intro 3101
intro 3102
mp 2854 1227 3103
intro 3104
dne 3105
mp 2852 3100 3106
intro 3107
intro 3031
intro 3109
mp 2854 1227 3110
intro 3111
dne 3112
mp 2834 3108 3113
intro 3114
mp 2855 3115 1227
mp 3021 1227 3116
intro 3117
gen 3118
mp 2857 2988 3119
intro 3120
dne 3121
mp 2819 1227 3122
intro 3123
gen 3124
mp 2690 2793 3125
intro 3126
dne 3127
intro 3128
mp 2646 1227 1227
intro 3130
intro 3131
mp 2648 1227 3132
intro 3133
dne 3134
mp 2646 3129 3135
intro 3136
mp 2640 1227 1227
intro 3138
intro 3139
mp 2648 1227 3140
intro 3141
dne 3142
mp 2640 3137 3143
intro 3144
mp 2649 1227 1227
intro 3146
intro 3147
mp 2651 1227 3148
intro 3149
dne 3150
mp 2649 3145 3151
intro 3152
mp 629 1227 1227
intro 3154
intro 3155
mp 2651 1227 3156
intro 3157
dne 3158
mp 629 3153 3159
intro 3160
mp 2652 3161 1227
mp 2684 1227 3162
intro 3163
gen 3164
mp 2654 2671 3165
intro 3166
dne 3167
gen 3168
gen 3169
gen 3170
gen 3171
mp 964 2637 3172
intro 3173
= 169 127
imp 3175 89
all 3176
imp 3177 89
imp 947 2848
imp 3178 3179
all 3180
all 3181
imp 3182 89
all 3183
imp 3184 89
imp 664 3185
all 3186
= 25 17
imp 3188 89
all 3189
imp 3190 89
spec 3186 5 1227
spec 92 5 1227
mp 3191 3192 3193
intro 3194
= 169 223
imp 3196 89
all 3197
imp 3198 89
imp 3199 3179
all 3200
all 3201
imp 3202 89
all 3203
imp 3204 89
imp 764 3205
imp 3186 3206
all 3207
= 2 17
imp 3209 89
all 3210
imp 3211 89
imp 361 901
all 3213
all 3214
imp 3215 89
all 3216
imp 3217 89
imp 3212 3218
ind 3186
= 0 285
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
imp 283 3225
imp 3226 89
imp 1454 3227
imp 361 3228
all 3229
all 3230
spec 3216 0 1227
= 169 17
imp 3233 89
all 3234
imp 3235 89
spec 181 5 1227
= 386 0
imp 3238 89
all 3239
imp 3240 89
imp 97 1803
imp 3241 3242
= 224 17
imp 3244 89
all 3245
imp 3246 89
= 224 5
imp 3248 89
all 3249
imp 3250 89
imp 108 3251
imp 3247 3252
all 3253
spec 125 6 1227
spec 3254 0 3255
spec 3243 5 3256
mp 361 3257 1227
spec 97 5 1227
mp 3212 3258 3259
mp 3236 3237 3260
intro 3261
dne 3262
intro 3263
intro 3264
gen 3265
gen 3266
mp 3231 3232 3267
intro 3268
intro 3269
mp 3219 3220 3270
mp 664 1227 1227
imp 980 859
imp 1242 3273
all 3274
all 3275
imp 3276 89
all 3277
imp 3278 89
imp 1831 89
all 3280
imp 947 89
all 3282
imp 3283 89
= 971 285
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
imp 283 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
all 3294
spec 442 225 1227
spec 3295 127 3296
spec 3284 5 3297
imp 1907 2926
imp 448 3299
all 3300
all 3301
imp 3302 89
all 3303
imp 3304 89
* 223 225
s 3306
= 169 3307
imp 3308 89
all 3309
imp 3310 89
* 1 3307
+ 3312 17
= 5 3313
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
imp 3311 3318
imp 3319 89
imp 3058 2926
imp 932 3321
all 3322
all 3323
imp 3324 89
imp 3320 3325
imp 3326 89
imp 3327 89
all 3328
= 415 225
imp 3330 89
all 3331
imp 3332 89
= 59 362
imp 3334 89
all 3335
imp 3336 89
imp 2699 3337
imp 629 3338
all 3339
* 226 362
s 3341
= 169 3342
imp 3343 89
all 3344
imp 3345 89
* 1 3342
+ 3347 17
= 5 3348
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
imp 3346 3353
imp 3354 89
= 362 973
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
imp 970 3360
imp 3361 89
= 112 973
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
imp 970 3367
imp 3368 89
imp 3362 3369
imp 500 3370
all 3371
all 3372
imp 3373 89
imp 3355 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 2699 3379
imp 3340 3380
imp 3333 3381
= 415 362
imp 3383 89
all 3384
imp 3385 89
= 59 449
imp 3387 89
all 3388
imp 3389 89
imp 664 3390
imp 629 3391
all 3392
= 5 2439
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
imp 2438 3398
imp 3399 89
= 449 1900
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
imp 1898 3405
imp 3406 89
= 112 1900
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 1898 3412
imp 3413 89
imp 3407 3414
imp 837 3415
all 3416
all 3417
imp 3418 89
imp 3400 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 2864 3424
imp 3393 3425
imp 3386 3426
all 3427
= 501 845
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
imp 843 3433
imp 3434 89
imp 3435 859
imp 837 3436
all 3437
all 3438
imp 3439 89
imp 833 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 664 3445
imp 826 3446
imp 819 3447
all 3448
all 3449
spec 875 5 1227
spec 3450 112 3451
spec 3428 17 3452
spec 3382 1 3453
mp 705 3454 1227
= 8 449
imp 3456 89
all 3457
imp 3458 89
imp 3459 3337
imp 629 3460
spec 3461 1 1227
mp 629 3462 1227
= 128 362
imp 3464 89
all 3465
imp 3466 89
= 25 225
imp 3468 89
all 3469
imp 3470 89
imp 2695 108
imp 3471 3472
spec 125 1 1227
spec 124 112 3474
spec 3473 225 3475
mp 709 3476 1227
mp 3467 3477 1227
mp 2864 3463 3478
intro 3479
intro 3480
gen 3481
mp 716 3455 3482
= 2718 127
imp 3484 89
all 3485
imp 3486 89
imp 2738 108
imp 2049 3488
spec 124 362 3474
spec 3489 112 3490
* 223 449
s 3492
= 7 3493
imp 3494 89
all 3495
imp 3496 89
* 1 3493
+ 3498 5
= 501 3499
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
imp 3497 3504
imp 3505 89
= 8 501
imp 3507 89
all 3508
imp 3509 89
imp 3506 3510
= 8 971
imp 3512 89
all 3513
imp 3514 89
imp 980 3515
all 3516
= 8 1528
imp 3518 89
all 3519
imp 3520 89
imp 2427 3521
all 3522
all 3523
spec 880 362 1227
spec 3524 225 3525
spec 3517 17 3526
spec 3511 1 3527
mp 1831 3528 1227
mp 3459 3491 3529
mp 3487 3530 1227
mp 709 3483 3531
imp 1930 3369
imp 1352 3533
all 3534
all 3535
imp 3536 89
all 3537
imp 3538 89
spec 3537 1 1227
= 5 225
imp 3541 89
= 386 449
imp 3543 89
all 3544
imp 3545 89
= 362 2565
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
imp 2564 3551
imp 3552 89
= 127 2565
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
imp 2564 3558
imp 3559 89
imp 3553 3560
imp 3546 3561
= 225 1900
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
imp 1898 3567
imp 3568 89
imp 3407 3569
imp 1167 3570
all 3571
spec 3572 5 1227
spec 3562 1 3573
mp 932 3574 1227
* 246 1528
s 3576
= 7 3577
imp 3578 89
all 3579
imp 3580 89
* 1 3577
+ 3582 5
= 1580 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 3581 3588
imp 3589 89
imp 3590 3553
imp 3546 3591
imp 1954 3407
imp 1167 3593
all 3594
spec 3595 5 1227
spec 3592 1 3596
mp 932 3597 1227
mp 1907 3598 1227
mp 3058 3575 3599
intro 3600
= 25 362
imp 3602 89
all 3603
imp 3604 89
spec 2053 225 2054
spec 2060 225 2061
mp 448 3607 1227
mp 3605 3606 3608
mp 3542 3609 1227
mp 932 3601 3610
mp 2926 1227 3611
intro 3612
* 6 501
s 3614
= 169 3615
imp 3616 89
all 3617
imp 3618 89
* 1 3615
+ 3620 17
= 127 3621
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
imp 3619 3626
imp 3627 89
subst 2088 5 225 1227 2090
* 444 971
s 3630
= 7 3631
imp 3632 89
all 3633
imp 3634 89
* 1 3631
+ 3636 5
= 1528 3637
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 3635 3642
imp 3643 89
* 1348 501
s 3645
= 7 3646
imp 3647 89
all 3648
imp 3649 89
* 1 3646
+ 3651 5
= 127 3652
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
imp 3650 3657
imp 3658 89
= 224 3631
imp 3660 89
all 3661
imp 3662 89
+ 3636 127
= 1528 3664
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
imp 3663 3669
imp 3670 89
* 1348 1528
s 3672
= 2794 3673
imp 3674 89
all 3675
imp 3676 89
* 1 3673
+ 3678 225
= 1580 3679
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
imp 3677 3684
imp 3685 89
= 7 3673
imp 3687 89
all 3688
imp 3689 89
+ 3678 5
= 1580 3691
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
imp 3690 3696
imp 3697 89
= 127 1
imp 3698 3699
imp 3686 3700
* 1387 1580
s 3702
= 169 3703
imp 3704 89
all 3705
imp 3706 89
* 1 3703
+ 3708 17
= 1887 3709
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
imp 3707 3714
imp 3715 89
= 7 3703
imp 3717 89
all 3718
imp 3719 89
+ 3708 5
= 1887 3721
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
imp 3720 3726
imp 3727 89
imp 3728 104
imp 3716 3729
all 3730
* 246 1887
s 3732
= 169 3733
imp 3734 89
all 3735
imp 3736 89
* 1 3733
+ 3738 17
= 1985 3739
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
imp 3737 3744
imp 3745 89
= 7 3733
imp 3747 89
all 3748
imp 3749 89
+ 3738 5
= 1985 3751
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
imp 3750 3756
imp 3757 89
imp 3758 104
imp 3746 3759
all 3760
all 3761
= 2006 314
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
imp 312 3767
imp 3768 89
= 2006 326
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
imp 325 3774
imp 3775 89
imp 3776 104
imp 3769 3777
all 3778
all 3779
all 3780
spec 339 971 1227
spec 3781 501 3782
spec 3762 225 3783
spec 3731 112 3784
spec 3701 1 3785
mp 3671 3786 1227
mp 3644 3787 1227
subst 3659 112 1 3788 1227
intro 3789
* 6 1528
s 3791
= 169 3792
imp 3793 89
all 3794
imp 3795 89
* 1 3792
+ 3797 17
= 1580 3798
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
imp 3796 3803
imp 3804 89
= 1 362
refl 225
law 3807
subst 3806 225 5 3629 3808
subst 3805 5 225 3809 1227
mp 3644 3790 3810
subst 3628 225 5 3629 3811
mp 2926 1227 3812
intro 3813
mp 3542 3613 3814
intro 3815
dne 3816
intro 3817
intro 3818
gen 3819
gen 3820
mp 3302 3540 3821
intro 3822
intro 3823
mp 3324 1227 1227
intro 3825
intro 3826
mp 3326 1227 3827
intro 3828
dne 3829
mp 3324 3824 3830
intro 3831
mp 3320 1227 1227
intro 3833
intro 3834
mp 3326 1227 3835
intro 3836
dne 3837
mp 3320 3832 3838
intro 3839
mp 3327 3840 1227
mp 3539 1227 3841
intro 3842
gen 3843
mp 3329 3532 3844
intro 3845
dne 3846
mp 3305 1227 3847
intro 3848
gen 3849
mp 3281 3298 3850
intro 3851
dne 3852
mp 3279 1227 3853
intro 3854
gen 3855
mp 3184 3272 3856
intro 3857
dne 3858
intro 3859
= 25 168
imp 3861 89
all 3862
imp 3863 89
imp 186 108
imp 3864 3865
spec 124 193 3474
spec 3866 17 3867
spec 102 1 1227
mp 102 3868 3869
mp 764 3870 1227
mp 664 3860 3871
intro 3872
intro 3873
gen 3874
mp 3208 3271 3875
mp 3187 3195 3876
intro 3877
intro 3878
intro 3879
gen 3880
gen 3881
gen 3882
gen 3883
mp 914 3174 3884
intro 3885
mp 289 1227 1227
intro 3887
intro 3888
mp 291 1227 3889
intro 3890
dne 3891
+ 5 284
= 3893 127
spec 3469 284 1227
* 5 308
+ 17 3896
= 3897 1
= 1 225
refl 127
law 3900
subst 3899 127 285 1227 3901
= 25 42
spec 15 5 1227
spec 3903 284 3904
subst 3898 285 127 3902 3905
mp 3894 3895 3906
intro 3907
mp 3471 1227 3908
intro 3909
gen 3910
mp 288 3892 3911
intro 3912
dne 3913
intro 3914
gen 3915
gen 3916
gen 3917
gen 3918
mp 881 3886 3919
intro 3920
= 7 127
imp 3922 89
all 3923
imp 3924 89
* 6 225
s 3926
* 3927 1
* 3307 17
s 3929
= 3928 3930
imp 3931 89
all 3932
imp 3933 89
imp 3925 3934
all 3935
imp 3936 89
all 3937
imp 204 713
imp 629 3939
all 3940
* 6 362
s 3942
* 3943 1
* 1818 17
s 3945
= 3944 3946
imp 3947 89
all 3948
imp 3949 89
imp 764 3950
all 3951
imp 3952 89
all 3953
imp 3954 89
imp 3941 3955
imp 705 3956
spec 781 17 1227
spec 3957 5 3958
mp 819 3959 1227
mp 826 3960 1227
= 386 3307
imp 3962 89
all 3963
imp 3964 89
+ 3312 112
= 5 3966
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
imp 3965 3971
imp 3972 89
imp 947 2926
imp 932 3974
all 3975
all 3976
imp 3977 89
imp 3973 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
* 308 5
s 3984
* 307 225
+ 3986 17
* 3985 3987
+ 225 3988
= 3989 314
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
imp 312 3994
imp 3995 89
* 3342 112
s 3997
* 3341 449
+ 3999 127
* 3998 4000
+ 449 4001
= 4002 845
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
imp 843 4007
imp 4008 89
imp 852 4009
imp 837 4010
all 4011
all 4012
imp 4013 89
imp 3996 4014
imp 4015 89
s 293
* 278 127
+ 4018 5
* 4017 4019
+ 127 4020
spec 3981 4021 1227
= 25 307
imp 4023 89
all 4024
imp 4025 89
imp 121 2059
spec 175 5 1227
spec 4027 278 4028
= 128 307
imp 4030 89
all 4031
imp 4032 89
= 25 127
imp 4034 89
all 4035
imp 4036 89
= 113 225
imp 4038 89
all 4039
imp 4040 89
imp 2695 121
imp 4041 4042
= 128 17
imp 4044 89
all 4045
imp 4046 89
imp 108 885
imp 4047 4048
all 4049
spec 125 5 1227
spec 4050 112 4051
spec 4043 278 4052
mp 4037 4053 1227
+ 1697 1
= 4055 307
imp 4056 89
all 4057
imp 4058 89
= 128 1697
imp 4060 89
all 4061
imp 4062 89
* 51 225
= 2691 4064
imp 4065 89
all 4066
imp 4067 89
+ 4064 1
= 4069 5
imp 4070 89
all 4071
imp 4072 89
imp 4073 2695
imp 4068 4074
= 2703 17
imp 4076 89
all 4077
imp 4078 89
imp 108 2707
imp 4079 4080
all 4081
spec 125 112 1227
spec 4082 1674 4083
spec 4075 278 4084
= 112 1674
imp 3699 2695
spec 110 112 1227
spec 4087 1674 4088
= 1 1697
spec 56 112 1227
refl 1674
law 4092
subst 4090 1674 112 4091 4093
mp 4086 4089 4094
mp 4063 4085 4095
= 128 127
imp 4097 89
all 4098
imp 4099 89
= 415 246
imp 4101 89
all 4102
imp 4103 89
= 415 223
imp 4105 89
all 4106
imp 4107 89
= 4069 231
imp 4109 89
all 4110
imp 4111 89
imp 2695 4112
imp 4108 4113
= 415 226
imp 4115 89
all 4116
imp 4117 89
+ 1712 1
= 4119 521
imp 4120 89
all 4121
imp 4122 89
imp 108 4123
imp 4118 4124
all 4125
= 4119 148
imp 4127 89
all 4128
imp 4129 89
imp 108 4130
imp 819 4131
all 4132
all 4133
spec 157 51 1227
spec 4134 168 4135
spec 4126 112 4136
spec 4114 112 4137
spec 419 17 1227
mp 4104 4138 4139
spec 92 112 1227
mp 4100 4140 4141
mp 4059 4096 4142
mp 4033 4054 4143
mp 4026 4029 4144
mp 312 1227 4145
* 1 4019
+ 4147 127
* 4148 279
+ 4149 5
= 4021 4150
spec 3991 4148 1227
s 796
* 4153 3987
+ 225 4154
* 1 3987
+ 4156 225
* 4157 308
+ 4158 17
= 4155 4159
* 3307 1
s 4161
* 3306 362
+ 4163 5
* 4162 4164
+ 362 4165
* 1 4164
+ 4167 362
* 4168 3307
+ 4169 5
= 4166 4170
all 4171
* 3342 1
s 4173
* 3341 17
+ 4175 5
* 4174 4176
+ 17 4177
* 1 4176
+ 4179 17
* 4180 3342
+ 4181 5
= 4178 4182
all 4183
all 4184
spec 794 278 1227
spec 4185 127 4186
spec 4172 5 4187
spec 4160 1 4188
mp 4151 4152 4189
intro 4190
mp 3993 4146 4191
intro 4192
mp 3996 1227 4193
* 839 1
= 4195 4001
imp 4196 89
all 4197
imp 4198 89
* 2402 1
= 4200 5
imp 4201 89
all 4202
imp 4203 89
+ 501 5
= 4205 2439
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
imp 2438 4210
imp 4211 89
imp 4204 4212
imp 2446 4213
+ 4163 112
* 3930 4215
= 169 2448
imp 4217 89
all 4218
imp 4219 89
+ 2453 17
= 971 4221
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
imp 4220 4226
imp 4227 89
* 2448 1
= 4229 5
imp 4230 89
all 4231
imp 4232 89
+ 971 5
= 4234 4221
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
imp 4220 4239
imp 4240 89
imp 4233 4241
imp 4228 4242
all 4243
= 169 3066
imp 4245 89
all 4246
imp 4247 89
+ 3071 17
= 1528 4249
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
imp 4248 4254
imp 4255 89
* 3066 1
= 4257 5
imp 4258 89
all 4259
imp 4260 89
+ 1528 5
= 4262 4249
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
imp 4248 4267
imp 4268 89
imp 4261 4269
imp 4256 4270
all 4271
all 4272
= 1580 314
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
imp 312 4278
imp 4279 89
+ 1580 5
= 4281 314
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
imp 312 4286
imp 4287 89
imp 800 4288
imp 4280 4289
all 4290
all 4291
all 4292
spec 814 362 1227
spec 4293 225 4294
spec 4273 5 4295
spec 4244 1 4296
spec 4214 4216 4297
mp 852 4298 1227
= 4195 3998
imp 4300 89
all 4301
imp 4302 89
* 444 449
s 4304
* 4305 127
s 4306
= 4200 4307
imp 4308 89
all 4309
imp 4310 89
* 4307 5
= 4200 4312
imp 4313 89
all 4314
imp 4315 89
imp 4311 4316
= 4229 17
imp 4318 89
all 4319
imp 4320 89
= 4229 69
imp 4322 89
all 4323
imp 4324 89
imp 4321 4325
all 4326
spec 649 3927 1227
spec 4327 3930 4328
spec 4317 4215 4329
= 7 362
imp 4331 89
all 4332
imp 4333 89
* 6 449
s 4335
* 4336 1
= 4337 4307
imp 4338 89
all 4339
imp 4340 89
imp 4334 4341
spec 4342 5 1227
mp 837 4343 1227
mp 4303 4330 4344
mp 4199 4299 4345
intro 4346
intro 4347
gen 4348
gen 4349
mp 4013 4194 4350
intro 4351
mp 4016 4022 4352
intro 4353
mp 3983 1227 4354
intro 4355
gen 4356
mp 3938 3961 4357
intro 4358
dne 4359
intro 4360
intro 4361
intro 4362
gen 4363
gen 4364
gen 4365
gen 4366
mp 876 3921 4367
intro 4368
mp 312 1227 1227
intro 4370
intro 4371
mp 320 1227 4372
intro 4373
dne 4374
mp 312 1227 4375
mp 318 1227 1227
intro 4377
intro 4378
mp 320 1227 4379
intro 4380
dne 4381
+ 362 17
= 4383 3966
imp 4384 89
all 4385
imp 4386 89
= 4161 17
imp 4388 89
all 4389
+ 449 112
+ 3347 127
= 4391 4392
imp 4393 89
all 4394
imp 4395 89
* 8 3307
+ 4397 112
= 4383 4398
spec 4394 8 1227
* 18 3342
+ 4401 127
= 2980 4402
* 5 3307
+ 4404 112
= 1 449
refl 362
law 4407
subst 4406 362 4405 1227 4408
* 17 3342
+ 4410 127
+ 4411 1
= 4412 4402
= 1 112
* 3342 5
= 1 4415
refl 4161
law 4417
subst 4416 4161 17 1227 4418
refl 17
law 4420
subst 4414 17 4161 4419 4421
+ 4411 4415
= 4423 1
* 127 225
* 1 4425
* 1 225
* 5 4425
+ 590 112
+ 4428 4429
+ 5 4430
+ 4427 4431
+ 4426 4432
+ 1 4433
= 1 4402
= 4402 1
+ 4428 590
+ 5 4437
+ 4427 4438
+ 4426 4439
+ 1 4440
+ 4441 112
* 225 362
* 5 4443
* 17 4443
* 17 362
+ 4445 4446
+ 17 4447
+ 363 4448
+ 4444 4449
+ 5 4450
+ 4451 127
= 4452 1
+ 4440 112
+ 1 4454
+ 4450 127
+ 5 4456
= 4457 8
= 4456 1
+ 4439 112
+ 4426 4460
+ 4449 127
+ 4444 4462
+ 4444 1
= 4463 4464
= 4462 1
+ 4438 112
+ 4427 4467
+ 4448 127
+ 363 4469
+ 363 1
= 4470 4471
= 4469 1
+ 4437 112
+ 5 4474
+ 4447 127
+ 17 4476
= 4477 25
+ 4447 1
+ 4446 1
+ 4445 4480
= 4479 4481
* 362 449
* 112 4483
+ 4484 5
+ 4485 1
+ 4484 8
= 4486 4487
all 4488
spec 23 4428 1227
spec 4489 590 4490
spec 4482 112 4491
refl 4475
law 4493
subst 4478 4474 4430 4492 4494
+ 4448 1
+ 17 4479
= 4496 4497
+ 112 8
= 159 4499
all 4500
spec 23 5 1227
spec 4501 4437 4502
spec 4498 112 4503
subst 4473 4475 4431 4495 4504
refl 4468
law 4506
subst 4472 4467 4431 4505 4507
+ 4449 1
+ 363 4496
= 4509 4510
* 17 449
+ 4512 5
+ 4513 1
+ 4512 8
= 4514 4515
all 4516
spec 23 4427 1227
spec 4517 4438 4518
spec 4511 112 4519
subst 4466 4468 4432 4508 4520
refl 4461
law 4522
subst 4465 4460 4432 4521 4523
+ 4450 1
+ 4444 4509
= 4525 4526
* 17 4483
+ 4528 5
+ 4529 1
+ 4528 8
= 4530 4531
all 4532
spec 23 4426 1227
spec 4533 4439 4534
spec 4527 112 4535
subst 4459 4461 4433 4524 4536
refl 4455
law 4538
subst 4458 4454 4433 4537 4539
+ 4451 1
+ 5 4525
= 4541 4542
spec 23 1 1227
spec 22 4440 4544
spec 4543 112 4545
subst 4453 4455 4434 4540 4546
+ 1 127
= 4402 4548
= 4401 1
+ 4425 225
+ 51 4551
* 13 4552
+ 5 17
+ 4443 362
+ 51 4555
* 4554 4556
= 4557 1
+ 4426 4427
+ 1 4559
+ 4560 4438
+ 4444 363
+ 5 4562
+ 4563 4448
= 4564 1
+ 4559 4438
+ 1 4566
+ 4562 4448
+ 5 4568
= 4569 8
+ 4562 1
+ 4444 4471
= 4571 4572
spec 4533 4427 4534
spec 4573 4438 4574
refl 4567
law 4576
subst 4570 4566 4440 4575 4577
+ 4563 1
+ 5 4571
= 4579 4580
spec 22 4559 4544
spec 4581 4438 4582
subst 4565 4567 4441 4578 4583
* 1 4552
* 5 4552
+ 4585 4586
* 5 4556
* 17 4556
+ 4588 4589
= 4590 1
+ 4560 4586
+ 4563 4589
= 4593 4579
= 4589 1
* 5 4551
+ 1052 4596
* 17 51
* 17 4555
+ 4598 4599
= 4600 1
+ 5 4596
+ 17 4599
= 4603 25
+ 4443 1
* 17 4605
+ 4445 70
= 4606 4607
* 112 8
+ 148 638
= 4609 4610
all 4611
spec 74 5 1227
spec 4612 4425 4613
spec 4608 225 4614
refl 4602
law 4616
subst 4604 4596 4437 4615 4617
+ 1 4599
= 4600 4619
spec 53 5 1227
refl 4597
law 4622
subst 4620 1052 5 4621 4623
subst 4601 4602 4438 4618 4624
* 17 415
+ 4598 70
= 4626 4627
spec 4612 51 4613
spec 4628 4551 4629
subst 4595 4597 4438 4625 4630
refl 4592
law 4632
subst 4594 4586 4438 4631 4633
+ 1 4589
= 4590 4635
= 4588 1
* 1 4551
+ 52 4638
* 5 4555
+ 1052 4640
= 4641 1
+ 1 4638
+ 5 4640
= 4644 8
* 5 4605
+ 4444 59
= 4646 4647
spec 74 1 1227
spec 73 4425 4649
spec 4648 225 4650
refl 4643
law 4652
subst 4645 4638 4559 4651 4653
+ 1 4640
= 4641 4655
spec 53 1 1227
refl 4639
law 4658
subst 4656 52 1 4657 4659
subst 4642 4643 4560 4654 4660
* 5 415
+ 1052 59
= 4662 4663
spec 73 51 4649
spec 4664 4551 4665
subst 4637 4639 4560 4661 4666
refl 4587
law 4668
subst 4636 4585 4560 4667 4669
subst 4591 4592 4561 4634 4670
* 4554 1
+ 59 70
= 4672 4673
spec 80 1 1227
spec 79 5 4675
spec 4674 4552 4676
subst 4558 4587 4561 4671 4677
subst 4558 4561 4441 4584 4678
* 13 3307
* 4554 3342
= 4681 4672
= 3342 1
+ 4551 51
+ 4555 51
= 4685 1
+ 51 225
+ 4425 4687
+ 4443 415
+ 51 4605
= 4689 4690
+ 4483 8
+ 4483 1
+ 5 4693
= 4692 4694
all 4695
spec 34 4425 1227
spec 4696 51 4697
spec 4691 225 4698
+ 225 51
+ 4425 4700
+ 362 51
+ 4443 4702
= 4703 4605
+ 1 362
= 2703 4705
spec 15 225 1227
spec 4706 51 4707
refl 4701
law 4709
subst 4704 4700 4687 4708 4710
+ 4555 1
+ 4443 2703
= 4712 4713
+ 4483 5
+ 4715 1
= 4716 4692
all 4717
spec 23 4425 1227
spec 4718 225 4719
spec 4714 51 4720
subst 4686 4701 4688 4711 4721
subst 4686 4688 4552 4699 4722
s 4551
= 1 4685
+ 4551 0
s 4726
+ 4555 0
s 4728
= 4729 193
add0 4551
law 4731
refl 4727
law 4733
subst 4730 4726 4551 4732 4734
addS 4551 0
law 4736
subst 4686 4727 4724 4735 4737
refl 4684
law 4739
subst 4725 4684 4724 4738 4740
= 3342 193
= 3341 1
+ 51 127
* 4744 225
* 4687 362
= 4746 1
+ 225 4425
spec 4706 4425 4707
+ 4064 4425
* 51 362
+ 4751 4443
+ 1 4443
= 4752 4753
spec 56 225 1227
refl 4750
law 4756
subst 4754 4064 225 4755 4757
* 4687 1
* 225 1
+ 55 4760
= 4759 4761
+ 51 5
* 4763 1
+ 55 59
= 4764 4765
all 4766
spec 80 51 1227
spec 4767 127 4768
spec 4762 225 4769
subst 4747 4750 4748 4758 4770
subst 4747 4748 4551 4749 4771
* 1 362
= 3341 4773
= 226 1
+ 127 51
+ 1 225
= 2691 4777
spec 15 127 1227
spec 4778 51 4779
= 1 4700
= 4700 1
+ 127 0
s 4783
+ 225 0
s 4785
= 4786 193
add0 127
law 4788
refl 4784
law 4790
subst 4787 4783 127 4789 4791
addS 127 0
law 4793
subst 4782 4784 223 4792 4794
refl 4776
law 4796
subst 4781 4776 223 4795 4797
subst 4775 4776 4744 4780 4798
refl 3306
law 4800
subst 4774 223 4744 4799 4801
subst 4743 4745 4551 4772 4802
refl 3307
law 4804
subst 4742 3306 4551 4803 4805
subst 4683 4724 4684 4741 4806
subst 4683 4684 4552 4723 4807
refl 4680
law 4809
subst 4682 3307 4552 4808 4810
= 4401 3347
spec 3903 1 3904
refl 4397
law 4814
subst 4812 8 13 4813 4815
subst 4550 4680 4553 4811 4816
subst 4550 4553 4441 4679 4817
refl 4398
law 4819
subst 4549 4397 4441 4818 4820
subst 4436 4442 4434 4547 4821
subst 4435 4398 4434 4822 4820
+ 4431 4560
+ 4446 127
+ 4445 4825
+ 17 4826
+ 4827 4563
= 4828 1
+ 4427 4430
+ 4426 4830
+ 1 4831
+ 5 4832
+ 363 4826
+ 4444 4834
+ 5 4835
+ 17 4836
= 4837 1
+ 5 4831
+ 1 4839
+ 17 4835
+ 5 4841
= 4842 8
= 4841 1
+ 5 4830
+ 4426 4845
+ 17 4834
+ 4444 4847
= 4848 4464
+ 17 4471
+ 363 25
= 4850 4851
+ 5 113
= 4499 4853
all 4854
spec 34 5 1227
spec 4855 4427 4856
spec 4852 4430 4857
refl 4846
law 4859
subst 4849 4845 4432 4858 4860
+ 17 4464
+ 4444 25
= 4862 4863
spec 4855 4426 4856
spec 4864 4830 4865
subst 4844 4846 4433 4861 4866
refl 4840
law 4868
subst 4843 4839 4433 4867 4869
spec 4855 1 4856
spec 32 4831 4871
subst 4838 4840 4434 4870 4872
+ 4430 4560
+ 5 4874
+ 4826 4563
+ 17 4876
= 4877 25
= 4876 1
+ 4427 4429
+ 4426 4880
+ 1 4881
+ 4428 4882
+ 363 4825
+ 4444 4884
+ 5 4885
+ 4445 4886
= 4887 1
+ 4428 4881
+ 1 4889
+ 4445 4885
+ 5 4891
= 4892 8
= 4891 1
+ 4428 4880
+ 4426 4895
+ 4445 4884
+ 4444 4897
= 4898 4464
+ 4445 4471
+ 4445 1
+ 363 4901
= 4900 4902
+ 4484 1
+ 5 4904
= 4487 4905
all 4906
spec 34 4428 1227
spec 4907 4427 4908
spec 4903 4429 4909
refl 4896
law 4911
subst 4899 4895 4830 4910 4912
+ 4445 4464
+ 4444 4901
= 4914 4915
spec 4907 4426 4908
spec 4916 4880 4917
subst 4894 4896 4831 4913 4918
refl 4890
law 4920
subst 4893 4889 4831 4919 4921
+ 4445 8
+ 5 4901
= 4923 4924
spec 4907 1 4908
spec 4925 4881 4926
subst 4888 4890 4832 4922 4927
+ 4429 4560
+ 4428 4929
+ 4825 4563
+ 4445 4931
= 4932 4901
= 4931 1
+ 4427 112
+ 4426 4935
+ 1 4936
+ 590 4937
+ 363 127
+ 4444 4939
+ 5 4940
+ 4446 4941
= 4942 1
+ 590 4936
+ 1 4944
+ 4446 4940
+ 5 4946
= 4947 8
= 4946 1
+ 590 4935
+ 4426 4950
+ 4446 4939
+ 4444 4952
= 4953 4464
+ 4446 4471
+ 363 4480
= 4955 4956
* 112 449
+ 4958 8
+ 4958 1
+ 5 4960
= 4959 4961
all 4962
spec 34 590 1227
spec 4963 4427 4964
spec 4957 112 4965
refl 4951
law 4967
subst 4954 4950 4880 4966 4968
+ 4446 4464
+ 4444 4480
= 4970 4971
spec 4963 4426 4964
spec 4972 4935 4973
subst 4949 4951 4881 4969 4974
refl 4945
law 4976
subst 4948 4944 4881 4975 4977
+ 4446 8
+ 5 4480
= 4979 4980
spec 4963 1 4964
spec 4981 4936 4982
subst 4943 4945 4882 4978 4983
+ 112 4560
+ 590 4985
+ 127 4563
+ 4446 4987
= 4988 4480
= 4987 1
+ 112 4559
+ 1 4991
+ 127 4562
+ 5 4993
= 4994 8
= 4993 1
+ 112 4427
+ 4426 4997
+ 127 363
+ 4444 4999
= 5000 4464
= 128 4548
spec 15 112 1227
spec 5002 4427 5003
refl 4998
law 5005
subst 5001 4997 4935 5004 5006
+ 127 4464
+ 4444 128
= 5008 5009
+ 225 8
+ 5 2691
= 5011 5012
all 5013
spec 34 112 1227
spec 5014 4426 5015
spec 5010 4427 5016
subst 4996 4998 4936 5007 5017
refl 4992
law 5019
subst 4995 4991 4936 5018 5020
+ 127 8
+ 5 128
= 5022 5023
spec 5014 1 5015
spec 5024 4559 5025
subst 4990 4992 4937 5021 5026
refl 4986
law 5028
subst 4989 4985 4937 5027 5029
+ 4825 1
+ 4446 128
= 5031 5032
+ 4958 5
+ 5034 1
= 5035 4959
all 5036
spec 23 590 1227
spec 5037 112 5038
spec 5033 4560 5039
subst 4934 4986 4938 5030 5040
subst 4934 4938 4882 4984 5041
refl 4930
law 5043
subst 4933 4929 4882 5042 5044
+ 4826 1
+ 4445 5031
= 5046 5047
spec 4489 4429 4490
spec 5048 4560 5049
subst 4879 4930 4883 5045 5050
subst 4879 4883 4832 4928 5051
refl 4875
law 5053
subst 4878 4874 4832 5052 5054
+ 4827 1
+ 17 5046
= 5056 5057
spec 4501 4430 4502
spec 5058 4560 5059
subst 4829 4875 4833 5055 5060
subst 4829 4833 4434 4873 5061
+ 4431 4161
+ 4827 4415
= 5064 5056
= 4415 1
* 4552 1
* 4556 5
= 5068 1
* 4551 1
+ 55 5070
* 4555 5
+ 343 5072
= 5073 1
+ 1 5070
+ 5 5072
= 5076 8
= 5072 1
* 4425 1
+ 5079 4760
* 4443 5
* 362 5
+ 5081 5082
= 5083 1
+ 4426 4760
+ 4444 5082
= 5086 4464
* 362 1
= 5088 4773
spec 66 225 1227
spec 5089 1 5090
refl 5085
law 5092
subst 5087 4760 4427 5091 5093
+ 1 5082
= 5083 5095
= 5081 1
* 127 4427
* 225 363
= 5099 1
* 1 127
* 5101 225
* 590 1
* 5 4760
= 5103 5104
spec 86 1 1227
spec 85 127 5106
spec 5105 225 5107
* 127 1
* 5109 225
* 225 5
* 5111 362
= 5112 4773
= 4760 4427
spec 66 127 1227
spec 5114 1 5115
refl 5110
law 5117
subst 5113 5109 5101 5116 5118
= 1 5112
* 5111 1
* 225 59
= 5121 5122
* 5082 1
* 362 59
= 5124 5125
all 5126
spec 86 127 1227
spec 5127 1 5128
spec 5123 225 5129
subst 5120 5110 5098 5130 5118
subst 5100 5110 5102 5119 5131
subst 5100 5102 4426 5108 5132
* 127 4760
* 225 5082
= 5135 4760
refl 5134
law 5137
subst 5136 4760 4427 5091 5138
* 4443 1
* 225 5088
= 5140 5141
spec 5127 225 5128
spec 5142 1 5143
subst 5097 5134 5098 5139 5144
subst 5097 5098 4426 5133 5145
refl 5080
law 5147
subst 5096 5079 4426 5146 5148
subst 5084 5085 4559 5094 5149
* 4555 1
+ 5140 5088
= 5151 5152
* 4715 1
* 4483 1
+ 5155 59
= 5154 5156
all 5157
spec 80 4425 1227
spec 5158 225 5159
spec 5153 1 5160
subst 5078 5080 4559 5150 5161
refl 5075
law 5163
subst 5077 5070 4559 5162 5164
+ 1 5072
= 5073 5166
spec 56 1 1227
refl 5071
law 5169
subst 5167 55 1 5168 5170
subst 5074 5075 4560 5165 5171
* 4556 1
+ 55 5151
= 5173 5174
spec 4767 4551 4768
spec 5175 1 5176
subst 5069 5071 4560 5172 5177
= 4415 64
subst 5179 3307 4552 4808 4418
subst 5066 5067 4560 5178 5180
refl 5063
law 5182
subst 5065 4161 4560 5181 5183
+ 1 4415
= 4423 5185
= 4411 1
= 4411 4548
= 4410 1
= 4410 70
refl 4404
law 5191
subst 5190 3307 4552 4808 5192
subst 5189 4586 4438 4631 5193
refl 4405
law 5195
subst 5188 4404 4438 5194 5196
subst 5187 4467 4431 4505 5197
+ 4405 4161
refl 5199
law 5200
subst 5186 4405 4431 5198 5201
subst 4424 5063 4824 5184 5202
subst 4424 4824 4434 5062 5203
subst 4424 4434 4398 4823 5204
subst 4413 4161 17 4422 5205
subst 4403 4405 362 4409 5206
mp 4399 4400 5207
intro 5208
mp 4396 1227 5209
intro 5210
gen 5211
mp 4390 1227 5212
intro 5213
dne 5214
mp 4387 1227 5215
intro 5216
gen 5217
mp 317 4382 5218
intro 5219
dne 5220
mp 805 4376 5221
intro 5222
intro 5223
intro 5224
gen 5225
gen 5226
gen 5227
gen 5228
gen 5229
mp 815 4369 5230
intro 5231
* 127 112
+ 5233 17
* 915 5234
+ 112 5235
= 5236 1
* 5 112
* 1 5238
* 17 112
* 1 5240
* 112 112
* 17 5242
* 1 5243
+ 17 5240
+ 5 5245
+ 5244 5246
+ 5241 5247
+ 5239 5248
+ 64 5249
* 5 5234
+ 5251 112
* 5252 223
+ 5253 17
= 1 5254
= 5254 1
+ 5244 5245
+ 5241 5257
+ 5239 5258
+ 64 5259
+ 5260 5
* 5 17
* 5 1501
* 112 127
* 5 5264
* 127 127
* 112 5266
* 5 5267
+ 112 5264
+ 5268 5269
+ 5265 5270
+ 5263 5271
+ 5262 5272
+ 5273 17
= 5274 1
+ 5259 5
+ 64 5276
+ 5272 17
+ 5262 5278
+ 5262 1
= 5279 5280
= 5278 1
+ 5258 5
+ 5239 5283
+ 5271 17
+ 5263 5285
+ 5263 1
= 5286 5287
= 5285 1
+ 5257 5
+ 5241 5290
+ 5270 17
+ 5265 5292
+ 5265 1
= 5293 5294
= 5292 1
+ 5245 5
+ 5244 5297
+ 5269 17
+ 5268 5299
+ 5268 1
= 5300 5301
= 5299 1
+ 5 5240
+ 17 5304
+ 112 25
+ 17 113
= 5306 5307
all 5024
spec 34 17 1227
spec 5309 5 5310
spec 5308 5240 5311
+ 5240 5
+ 17 5313
+ 5264 17
+ 112 5315
= 5316 113
+ 5264 1
+ 1 5264
= 5318 5319
spec 15 5240 1227
spec 5320 5 5321
refl 5314
law 5323
subst 5317 5313 5304 5322 5324
+ 5269 1
+ 112 5318
= 5326 5327
+ 2781 1
= 5329 5022
all 5330
spec 23 17 1227
spec 5331 5240 5332
spec 5328 5 5333
subst 5303 5314 5305 5325 5334
subst 5303 5305 5246 5312 5335
refl 5298
law 5337
subst 5302 5297 5246 5336 5338
+ 5270 1
+ 5268 5326
= 5340 5341
* 225 225
* 127 5343
* 17 5344
+ 5345 5
+ 5346 1
+ 5345 8
= 5347 5348
all 5349
spec 23 5244 1227
spec 5350 5245 5351
spec 5342 5 5352
subst 5296 5298 5247 5339 5353
refl 5291
law 5355
subst 5295 5290 5247 5354 5356
+ 5271 1
+ 5265 5340
= 5358 5359
* 17 4425
+ 5361 5
+ 5362 1
+ 5361 8
= 5363 5364
all 5365
spec 23 5241 1227
spec 5366 5257 5367
spec 5360 5 5368
subst 5289 5291 5248 5357 5369
refl 5284
law 5371
subst 5288 5283 5248 5370 5372
+ 5272 1
+ 5263 5358
= 5374 5375
* 17 1021
+ 5377 5
+ 5378 1
+ 5377 8
= 5379 5380
all 5381
spec 23 5239 1227
spec 5382 5258 5383
spec 5376 5 5384
subst 5282 5284 5249 5373 5385
refl 5277
law 5387
subst 5281 5276 5249 5386 5388
+ 5273 1
+ 5262 5374
= 5390 5391
+ 5313 1
+ 5240 8
= 5393 5394
all 5395
spec 23 64 1227
spec 5396 5259 5397
spec 5392 5 5398
subst 5275 5277 5250 5389 5399
= 5254 42
= 5253 1
+ 5241 17
+ 64 5403
+ 51 112
* 5404 5405
+ 5265 112
+ 5262 5407
* 5408 4744
= 5409 1
+ 64 5239
+ 5411 5258
+ 5262 5263
+ 5413 1
+ 5262 5287
= 5414 5415
spec 5396 5239 5397
spec 5416 5258 5417
* 64 5405
* 5403 5405
+ 5419 5420
* 5262 4744
* 5407 4744
+ 5422 5423
= 5424 1
+ 5411 5420
+ 5413 5423
= 5427 5414
= 5423 1
+ 5241 5244
+ 5430 5245
+ 5265 5268
+ 5432 1
+ 5265 5301
= 5433 5434
spec 5366 5244 5367
spec 5435 5245 5436
* 5241 5405
* 17 5405
+ 5438 5439
* 5265 4744
* 112 4744
+ 5441 5442
= 5443 1
+ 5430 5439
+ 5432 5442
= 5446 5433
= 5442 1
+ 4598 5240
+ 1309 5264
= 5450 5319
spec 53 17 1227
refl 5449
law 5453
subst 5451 4598 17 5452 5454
* 112 415
+ 1309 638
= 5456 5457
* 127 8
* 127 5
+ 5460 5109
= 5459 5461
all 5462
spec 74 17 1227
spec 5463 51 5464
spec 5458 112 5465
subst 5448 5449 5245 5455 5466
refl 5445
law 5468
subst 5447 5439 5245 5467 5469
+ 1 5442
= 5443 5471
= 5441 1
* 5241 51
* 5241 112
+ 5474 5475
* 5265 51
* 5265 127
+ 5477 5478
= 5479 1
+ 5241 5475
+ 5265 5478
= 5482 5294
= 5478 1
* 5240 112
* 1 5485
* 5264 127
* 5 5487
= 5488 59
* 5264 1
* 112 5109
= 5490 5491
* 5460 1
* 127 59
= 5493 5494
all 5495
spec 86 17 1227
spec 5496 112 5497
spec 5492 112 5498
refl 5486
law 5500
subst 5489 5485 5243 5499 5501
* 5265 1
* 5 5490
= 5503 5504
spec 85 5240 5106
spec 5505 112 5506
subst 5484 5486 5244 5502 5507
refl 5481
law 5509
subst 5483 5475 5244 5508 5510
+ 1 5478
= 5479 5512
spec 53 5241 1227
refl 5476
law 5515
subst 5513 5474 5241 5514 5516
subst 5480 5481 5430 5511 5517
* 5265 415
+ 5477 5503
= 5519 5520
* 5361 8
* 5361 5
* 5361 1
+ 5523 5524
= 5522 5525
all 5526
spec 74 5241 1227
spec 5527 51 5528
spec 5521 112 5529
subst 5473 5476 5430 5518 5530
refl 5440
law 5532
subst 5472 5438 5430 5531 5533
subst 5444 5445 5431 5470 5534
* 5407 1
+ 5503 638
= 5536 5537
* 5362 1
+ 5524 59
= 5539 5540
all 5541
spec 80 5241 1227
spec 5542 17 5543
spec 5538 5405 5544
subst 5429 5440 5431 5535 5545
subst 5429 5431 5258 5437 5546
refl 5426
law 5548
subst 5428 5420 5258 5547 5549
+ 1 5423
= 5424 5551
= 5422 1
* 64 51
* 64 112
+ 5554 5555
* 5262 51
* 5262 127
+ 5557 5558
= 5559 1
+ 64 5555
+ 5262 5558
= 5562 5280
* 5262 1
* 5 70
= 5564 5565
spec 85 5 5106
spec 5566 112 5567
refl 5561
law 5569
subst 5563 5555 5239 5568 5570
+ 1 5558
= 5559 5572
spec 53 64 1227
refl 5556
law 5575
subst 5573 5554 64 5574 5576
subst 5560 5561 5411 5571 5577
* 5262 415
+ 5557 5564
= 5579 5580
* 5240 8
* 5240 5
* 5240 1
+ 5583 5584
= 5582 5585
all 5586
spec 74 64 1227
spec 5587 51 5588
spec 5581 112 5589
subst 5553 5556 5411 5578 5590
refl 5421
law 5592
subst 5552 5419 5411 5591 5593
subst 5425 5426 5412 5550 5594
* 5408 1
+ 5564 5536
= 5596 5597
* 5313 1
+ 5584 59
= 5599 5600
all 5601
spec 80 64 1227
spec 5602 5403 5603
spec 5598 5405 5604
subst 5410 5421 5412 5595 5605
subst 5410 5412 5260 5418 5606
* 5404 246
* 5408 223
= 5609 5596
= 223 1
+ 112 51
spec 5002 51 5003
= 1 4776
= 4776 1
+ 112 0
s 5616
= 4784 193
add0 112
law 5619
refl 5617
law 5621
subst 5618 5616 112 5620 5622
addS 112 0
law 5624
subst 5615 5617 246 5623 5625
refl 5612
law 5627
subst 5614 5612 246 5626 5628
subst 5611 5612 5405 5613 5629
refl 5608
law 5631
subst 5610 246 5405 5630 5632
* 1 223
= 5253 5634
= 5252 1
+ 64 5241
+ 5637 17
+ 5262 5265
+ 5639 1
+ 5262 5294
= 5640 5641
spec 5396 5241 5397
spec 5642 17 5643
= 5252 2980
= 5251 1
* 1 5304
* 5 25
+ 5262 59
= 5648 5649
spec 73 5 4649
spec 5650 5240 5651
= 5251 59
= 5234 1
= 5234 42
= 5109 5101
spec 66 112 1227
spec 5656 17 5657
refl 784
law 5659
subst 5655 694 5240 5658 5660
subst 5654 5313 5304 5322 5661
refl 787
law 5663
subst 5653 784 5304 5662 5664
subst 5646 5647 5637 5652 5665
refl 788
law 5667
subst 5645 787 5637 5666 5668
subst 5636 5638 5404 5644 5669
refl 789
law 5671
subst 5635 788 5404 5670 5672
subst 5402 5608 5406 5633 5673
subst 5402 5406 5260 5607 5674
refl 790
law 5676
subst 5401 789 5260 5675 5677
subst 5256 5261 5250 5400 5678
subst 5255 790 5250 5679 5677
+ 5244 5304
+ 5241 5681
+ 5239 5682
+ 64 5683
+ 17 5684
+ 17 5264
+ 5268 5686
+ 5265 5687
+ 5263 5688
+ 5262 5689
+ 112 5690
= 5691 1
+ 17 5683
+ 64 5693
+ 112 5689
+ 5262 5695
= 5696 5280
= 5695 1
+ 17 5682
+ 5239 5699
+ 112 5688
+ 5263 5701
= 5702 5287
= 5701 1
+ 17 5681
+ 5241 5705
+ 112 5687
+ 5265 5707
= 5708 5294
= 5707 1
+ 5244 5305
+ 112 5686
+ 5268 5712
= 5713 5301
refl 5711
law 5715
subst 5714 5305 5246 5312 5716
+ 112 5301
+ 5268 113
= 5718 5719
spec 5309 5244 5310
spec 5720 5304 5721
subst 5710 5711 5247 5717 5722
refl 5706
law 5724
subst 5709 5705 5247 5723 5725
+ 112 5294
+ 5265 113
= 5727 5728
spec 5309 5241 5310
spec 5729 5681 5730
subst 5704 5706 5248 5726 5731
refl 5700
law 5733
subst 5703 5699 5248 5732 5734
+ 112 5287
+ 5263 113
= 5736 5737
spec 5309 5239 5310
spec 5738 5682 5739
subst 5698 5700 5249 5735 5740
refl 5694
law 5742
subst 5697 5693 5249 5741 5743
+ 112 5280
+ 5262 113
= 5745 5746
spec 5309 64 5310
spec 5747 5683 5748
subst 5692 5694 5250 5744 5749
= 5236 113
= 5235 1
+ 1 548
+ 51 5753
* 5754 5304
* 5 127
+ 5 5756
+ 51 5757
* 5758 5686
= 5759 1
+ 5239 5430
+ 64 5761
+ 5304 5762
+ 5263 5432
+ 5262 5764
+ 5686 5765
= 5766 1
+ 5244 5240
+ 5241 5768
+ 5239 5769
+ 64 5770
+ 5 5771
+ 5268 5264
+ 5265 5773
+ 5263 5774
+ 5262 5775
+ 17 5776
= 5777 1
+ 5 5770
+ 64 5779
+ 17 5775
+ 5262 5781
= 5782 5280
= 5781 1
+ 5 5769
+ 5239 5785
+ 17 5774
+ 5263 5787
= 5788 5287
= 5787 1
+ 5 5768
+ 5241 5791
+ 17 5773
+ 5265 5793
= 5794 5294
+ 17 5301
+ 5268 25
= 5796 5797
spec 4855 5244 4856
spec 5798 5240 5799
refl 5792
law 5801
subst 5795 5791 5681 5800 5802
+ 17 5294
+ 5265 25
= 5804 5805
spec 4855 5241 4856
spec 5806 5768 5807
subst 5790 5792 5682 5803 5808
refl 5786
law 5810
subst 5789 5785 5682 5809 5811
+ 17 5287
+ 5263 25
= 5813 5814
spec 4855 5239 4856
spec 5815 5769 5816
subst 5784 5786 5683 5812 5817
refl 5780
law 5819
subst 5783 5779 5683 5818 5820
+ 17 5280
+ 5262 25
= 5822 5823
spec 4855 64 4856
spec 5824 5770 5825
subst 5778 5780 5684 5821 5826
+ 5240 5762
+ 5 5828
+ 5264 5765
+ 17 5830
= 5831 25
= 5830 1
+ 5240 5761
+ 64 5834
+ 5264 5764
+ 5262 5836
= 5837 5280
= 5836 1
+ 5240 5430
+ 5239 5840
+ 5264 5432
+ 5263 5842
= 5843 5287
= 5842 1
+ 5240 5244
+ 5241 5846
+ 5264 5268
+ 5265 5848
= 5849 5294
spec 5320 5244 5321
refl 5847
law 5852
subst 5850 5846 5768 5851 5853
+ 5264 5294
+ 5265 5318
= 5855 5856
+ 4425 8
+ 4425 1
+ 5 5859
= 5858 5860
all 5861
spec 34 5240 1227
spec 5862 5241 5863
spec 5857 5244 5864
subst 5845 5847 5769 5854 5865
refl 5841
law 5867
subst 5844 5840 5769 5866 5868
+ 5264 5287
+ 5263 5318
= 5870 5871
spec 5862 5239 5863
spec 5872 5430 5873
subst 5839 5841 5770 5869 5874
refl 5835
law 5876
subst 5838 5834 5770 5875 5877
+ 5264 5280
+ 5262 5318
= 5879 5880
spec 5862 64 5863
spec 5881 5761 5882
subst 5833 5835 5771 5878 5883
refl 5829
law 5885
subst 5832 5828 5771 5884 5886
+ 5686 1
+ 17 5318
= 5888 5889
spec 4501 5240 4502
spec 5890 5762 5891
subst 5767 5829 5772 5887 5892
subst 5767 5772 5684 5827 5893
* 51 5304
* 5753 5304
+ 5895 5896
* 51 5686
* 5757 5686
+ 5898 5899
= 5900 1
+ 5304 5896
+ 5686 5899
= 5903 5888
= 5899 1
+ 5239 5244
+ 5637 5906
+ 5263 5268
+ 5639 5908
= 5909 1
+ 5241 5906
+ 64 5911
+ 5265 5908
+ 5262 5913
= 5914 5280
+ 5265 5287
+ 5263 5294
= 5916 5917
+ 5361 1
+ 5 5919
= 5364 5920
all 5921
spec 34 5241 1227
spec 5922 5239 5923
spec 5918 5244 5924
refl 5912
law 5926
subst 5915 5911 5761 5925 5927
spec 5642 5906 5643
subst 5910 5912 5762 5928 5929
* 548 5304
+ 5647 5931
* 5 5686
* 5756 5686
+ 5933 5934
= 5935 1
+ 5637 5931
+ 5639 5934
= 5938 5640
= 5934 1
* 548 5
* 548 5240
+ 5941 5942
* 5756 17
* 5756 5264
+ 5944 5945
= 5946 1
+ 5239 5942
+ 5263 5945
= 5949 5287
= 5945 1
* 112 5240
* 1 5952
* 127 5264
* 5 5954
= 5955 59
= 5954 1
* 694 112
* 5233 127
= 5959 5101
refl 5958
law 5961
subst 5960 694 5240 5658 5962
= 1 5959
* 5233 1
* 127 638
= 5965 5966
all 5123
spec 86 112 1227
spec 5968 17 5969
spec 5967 112 5970
subst 5964 5958 5952 5971 5962
subst 5957 5958 5485 5963 5972
subst 5957 5485 5243 5499 5973
refl 5953
law 5975
subst 5956 5952 5243 5974 5976
* 5756 1
* 5 5109
= 5978 5979
spec 85 112 5106
spec 5980 5240 5981
subst 5951 5953 5244 5977 5982
refl 5948
law 5984
subst 5950 5942 5244 5983 5985
+ 1 5945
= 5946 5987
= 5944 1
* 1 148
* 5 146
= 5991 59
spec 5656 5 5657
refl 5990
law 5994
subst 5992 148 5238 5993 5995
spec 5980 5 5981
subst 5989 5990 5239 5996 5997
refl 5943
law 5999
subst 5988 5941 5239 5998 6000
subst 5947 5948 5906 5986 6001
* 5756 25
+ 5944 5978
= 6003 6004
* 17 225
* 6006 8
* 6006 5
* 6006 1
+ 6008 6009
= 6007 6010
all 6011
spec 74 548 1227
spec 6012 5 6013
spec 6005 5240 6014
subst 5940 5943 5906 6002 6015
refl 5937
law 6017
subst 5939 5931 5906 6016 6018
+ 1 5934
= 5935 6020
refl 5932
law 6022
subst 6021 5647 5637 5652 6023
subst 5936 5937 5907 6019 6024
* 5757 1
+ 59 5978
= 6026 6027
spec 79 548 4675
spec 6028 5304 6029
subst 5905 5932 5907 6025 6030
subst 5905 5907 5762 5930 6031
refl 5902
law 6033
subst 5904 5896 5762 6032 6034
+ 1 5899
= 5900 6036
= 5898 1
* 51 5240
+ 343 6039
* 51 5264
+ 1712 6041
= 6042 1
+ 5 6039
+ 17 6041
= 6045 25
spec 56 5240 1227
refl 6044
law 6048
subst 6046 6039 5240 6047 6049
+ 1 6041
= 6042 6051
spec 56 5 1227
refl 6040
law 6054
subst 6052 343 5 6053 6055
subst 6043 6044 5304 6050 6056
* 51 25
+ 1712 55
= 6058 6059
* 51 8
+ 343 55
= 6061 6062
all 6063
spec 74 51 1227
spec 6064 5 6065
spec 6060 5240 6066
subst 6038 6040 5304 6057 6067
refl 5897
law 6069
subst 6037 5895 5304 6068 6070
subst 5901 5902 5763 6035 6071
* 5758 1
+ 55 6026
= 6073 6074
spec 4767 5753 4768
spec 6075 5304 6076
subst 5760 5897 5763 6072 6077
subst 5760 5763 5684 5894 6078
* 5754 784
* 5758 5234
= 6081 6073
refl 6080
law 6083
subst 6082 784 5304 5662 6084
* 1 5234
= 5235 6086
= 915 1
+ 5753 51
+ 5757 51
= 6090 1
+ 51 548
+ 1 6092
+ 5 415
+ 51 8
= 6094 6095
spec 34 1 1227
spec 33 51 6097
spec 6096 548 6098
+ 548 51
+ 1 6100
+ 5756 51
+ 5 6102
= 6103 8
+ 5756 1
+ 1 5756
= 6105 6106
spec 15 548 1227
spec 6107 51 6108
refl 6101
law 6110
subst 6104 6100 6092 6109 6111
+ 5757 1
+ 5 6105
= 6113 6114
spec 22 548 4544
spec 6115 51 6116
subst 6091 6101 6093 6112 6117
subst 6091 6093 5754 6099 6118
s 5753
= 1 6090
+ 5753 0
s 6122
+ 5757 0
s 6124
= 6125 193
add0 5753
law 6127
refl 6123
law 6129
subst 6126 6122 5753 6128 6130
addS 5753 0
law 6132
subst 6091 6123 6120 6131 6133
refl 6089
law 6135
subst 6121 6089 6120 6134 6136
= 915 193
= 231 1
* 5405 1
* 4744 5
= 6141 1
+ 55 638
+ 343 5460
= 6144 1
+ 1 638
+ 5 5460
= 6147 8
spec 5656 1 5657
refl 6146
law 6150
subst 6148 638 548 6149 6151
+ 1 5460
= 6144 6153
refl 6143
law 6155
subst 6154 55 1 5168 6156
subst 6145 6146 5753 6152 6157
* 4744 1
+ 55 5109
= 6159 6160
spec 4767 112 4768
spec 6161 1 6162
subst 6142 6143 5753 6158 6163
= 231 64
refl 251
law 6166
subst 6165 246 5405 5630 6167
subst 6139 6140 5753 6164 6168
refl 783
law 6170
subst 6138 251 5753 6169 6171
subst 6088 6120 6089 6137 6172
subst 6088 6089 5754 6119 6173
refl 785
law 6175
subst 6087 783 5754 6174 6176
subst 5752 6080 5755 6085 6177
subst 5752 5755 5684 6079 6178
refl 786
law 6180
subst 5751 785 5684 6179 6181
subst 5237 5685 5250 5750 6182
subst 5237 5250 790 5680 6183
gen 6184
gen 6185
gen 6186
gen 6187
mp 795 5232 6188
intro 6189
imp 764 3934
all 6191
imp 6192 89
all 6193
imp 6194 89
imp 204 6195
all 6196
spec 6196 1 1227
spec 92 1 1227
mp 92 6198 6199
intro 6200
imp 263 3934
all 6202
imp 6203 89
all 6204
imp 6205 89
imp 219 6206
imp 6196 6207
all 6208
= 7 0
imp 6210 89
all 6211
imp 6212 89
imp 6213 773
all 6214
imp 6215 89
all 6216
imp 6217 89
imp 97 6218
ind 6196
* 6 112
s 6221
* 6222 1
* 279 0
s 6224
= 6223 6225
imp 6226 89
all 6227
imp 6228 89
imp 6213 6229
all 6230
spec 6216 0 1227
spec 181 1 1227
imp 97 186
imp 361 6234
= 386 17
imp 6236 89
all 6237
imp 6238 89
imp 108 1803
imp 6239 6240
all 6241
spec 125 193 1227
spec 6242 0 6243
spec 6235 1 6244
mp 6213 6245 1227
spec 97 1 1227
mp 97 6246 6247
mp 180 6233 6248
intro 6249
dne 6250
intro 6251
gen 6252
mp 6231 6232 6253
intro 6254
intro 6255
mp 6219 6220 6256
spec 3866 5 3867
mp 102 6258 3869
mp 219 6259 1227
mp 204 1227 6260
= 7 223
imp 6262 89
all 6263
imp 6264 89
* 3342 17
s 6266
= 3944 6267
imp 6268 89
all 6269
imp 6270 89
imp 6265 6271
all 6272
imp 6273 89
all 6274
imp 6275 89
* 725 5
= 6277 4162
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
all 6282
= 113 112
imp 6284 89
all 6285
imp 6286 89
* 839 5
= 6288 4174
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 3925 6295
imp 4100 6296
imp 3340 6297
imp 3333 6298
imp 2864 3390
imp 629 6300
all 6301
* 934 5
s 4200
= 6303 6304
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 219 6311
imp 3471 6312
imp 6302 6313
imp 3386 6314
all 6315
= 415 449
imp 6317 89
all 6318
imp 6319 89
= 59 501
imp 6321 89
all 6322
imp 6323 89
imp 709 6324
imp 629 6325
all 6326
* 966 5
* 2547 1
s 6329
= 6328 6330
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
imp 219 6337
imp 720 6338
imp 6327 6339
imp 6320 6340
all 6341
all 6342
spec 741 112 1227
spec 6343 17 6344
spec 6316 17 6345
spec 6299 5 6346
mp 705 6347 1227
mp 716 6348 1227
spec 92 17 1227
mp 6287 6349 6350
mp 988 6351 1227
= 7 226
imp 6353 89
all 6354
imp 6355 89
* 4305 17
s 6357
= 4337 6358
imp 6359 89
all 6360
imp 6361 89
imp 6356 6362
all 6363
imp 6364 89
all 6365
imp 6366 89
= 7 444
imp 6368 89
all 6369
imp 6370 89
* 3615 1
* 3646 17
s 6373
= 6372 6374
imp 6375 89
all 6376
imp 6377 89
imp 6371 6378
all 6379
imp 6380 89
all 6381
imp 6382 89
* 127 6358
+ 6384 17
* 4305 6385
s 6386
= 4337 6387
imp 6388 89
all 6389
imp 6390 89
imp 6356 6391
all 6392
* 17 4162
+ 6394 1
spec 6381 6395 1227
* 966 1
= 6397 5
imp 6398 89
all 6399
imp 6400 89
s 4415
* 3998 6402
* 112 6402
+ 6404 5
* 3342 6405
s 6406
= 1 6387
* 4305 1
s 6409
* 127 6410
+ 6411 1
* 4305 6412
s 6413
* 4307 6410
= 6414 6415
* 3646 1
s 6417
* 5 6418
+ 6419 1
* 3646 6420
s 6421
* 3646 5
s 6423
* 6424 6418
= 6422 6425
all 6426
spec 752 3342 1227
spec 6427 112 6428
spec 6416 5 6429
refl 6407
law 6431
subst 6408 6407 6403 6430 6432
= 1 127
imp 6434 89
* 4307 6358
= 4337 6436
imp 6437 89
all 6438
imp 6439 89
* 3646 225
s 6441
= 6397 6442
imp 6443 89
all 6444
imp 6445 89
* 6442 5
= 6397 6447
imp 6448 89
all 6449
imp 6450 89
imp 6446 6451
= 4257 17
imp 6453 89
all 6454
imp 6455 89
= 4257 69
imp 6457 89
all 6458
imp 6459 89
imp 6456 6460
all 6461
* 193 362
s 6463
spec 649 6464 1227
spec 6462 3998 6465
spec 6452 6402 6466
= 7 225
imp 6468 89
all 6469
imp 6470 89
= 6372 6442
imp 6472 89
all 6473
imp 6474 89
imp 4334 6475
spec 6476 1 1227
spec 210 1 1227
spec 209 127 6478
spec 652 1 1227
spec 651 127 6480
mp 6356 6481 1227
mp 2699 6479 6482
mp 6435 6483 1227
mp 6471 6477 6484
mp 4341 6467 6485
mp 6440 1227 6486
intro 6487
* 3646 112
s 6489
* 6442 6490
= 6372 6491
imp 6492 89
all 6493
imp 6494 89
= 1 5
refl 1
law 6497
subst 6496 1 127 1227 6498
* 444 501
s 6500
* 6501 1
= 6502 5
imp 6503 89
all 6504
imp 6505 89
* 6402 3998
= 1 6436
* 4307 1
* 1 4307
= 6509 6510
spec 66 3998 1227
spec 6511 6402 6512
refl 6403
law 6514
subst 6508 6403 6507 6513 6515
* 2517 1
= 6517 6358
imp 6518 89
all 6519
imp 6520 89
= 6502 6490
imp 6522 89
all 6523
imp 6524 89
* 6490 5
= 6502 6526
imp 6527 89
all 6528
imp 6529 89
imp 6525 6530
* 1348 971
s 6532
* 6533 1
= 6534 17
imp 6535 89
all 6536
imp 6537 89
= 6534 69
imp 6539 89
all 6540
imp 6541 89
imp 6538 6542
all 6543
spec 649 2488 1227
spec 6544 6402 6545
spec 6531 3998 6546
* 2488 17
= 6548 6402
spec 6519 17 1227
mp 6549 6550 1227
intro 6551
mp 6521 6547 6552
subst 6506 6507 6403 6516 6553
subst 6495 127 1 6499 6554
mp 6440 1227 6555
intro 6556
mp 6435 6488 6557
intro 6558
dne 6559
subst 6401 6403 6407 6433 6560
intro 6561
gen 6562
mp 6393 6396 6563
intro 6564
mp 6383 1227 6565
intro 6566
gen 6567
mp 6280 1227 6568
intro 6569
dne 6570
mp 6367 1227 6571
intro 6572
gen 6573
mp 6283 6352 6574
intro 6575
dne 6576
mp 6276 1227 6577
intro 6578
gen 6579
mp 6194 6261 6580
intro 6581
dne 6582
intro 6583
intro 6584
gen 6585
mp 6209 6257 6586
mp 6197 6201 6587
intro 6588
intro 6589
gen 6590
gen 6591
mp 782 6190 6592
intro 6593
s 148
* 17 6595
+ 6596 5
* 112 6597
s 6598
= 6599 1
* 17 17
* 5 6601
* 1 6602
* 1 17
+ 6604 5262
+ 6603 6605
+ 51 6606
s 694
* 6608 6595
= 1 6609
= 6609 1
+ 51 5262
+ 51 6604
* 6612 6613
+ 51 5240
+ 51 5238
* 6615 6616
= 6617 1
+ 6603 5262
+ 6613 6619
* 5 5243
+ 6621 5240
+ 6616 6622
= 6623 1
+ 6604 6619
+ 51 6625
+ 5238 6622
+ 51 6627
= 6628 415
+ 6621 1
+ 5238 6630
+ 5238 1
+ 6621 6632
= 6631 6633
+ 1501 8
+ 1501 1
+ 5 6636
= 6635 6637
all 6638
spec 34 6604 1227
spec 6639 6603 6640
spec 6634 5262 6641
refl 6626
law 6643
subst 6629 6625 6606 6642 6644
+ 6616 1
+ 51 6632
= 6646 6647
+ 4763 1
= 6649 6095
all 6650
spec 23 51 1227
spec 6651 6604 6652
spec 6648 6619 6653
subst 6624 6626 6607 6645 6654
* 51 6613
* 5262 6613
+ 6656 6657
* 51 6616
* 5240 6616
+ 6659 6660
= 6661 1
+ 6613 6657
+ 6616 6660
= 6664 6646
= 6660 1
+ 5262 6603
+ 5240 1
+ 1 5240
= 6668 6669
spec 15 5262 1227
spec 6670 6603 6671
* 5262 6604
+ 5557 6673
* 5240 51
* 5240 5238
+ 6675 6676
= 6677 1
+ 5262 6673
+ 5240 6676
= 6680 6668
= 6676 1
* 1 6601
* 5 6683
* 5 5242
* 17 6685
= 6686 1
* 64 6601
spec 5566 6601 5567
* 59 6601
* 69 5242
* 1 5242
= 6691 6692
= 70 6604
spec 66 5 1227
spec 6694 1 6695
refl 6690
law 6697
subst 6693 59 64 6696 6698
= 1 6691
* 148 1
* 112 59
= 6701 6702
all 6703
spec 86 5 1227
spec 6704 1 6705
spec 84 6601 6706
subst 6700 6690 6684 6707 6698
subst 6687 6690 6688 6699 6708
subst 6687 6688 6603 6689 6709
* 17 6604
* 5 6711
* 112 5238
* 17 6713
= 6714 70
= 6713 1
* 6604 17
* 5238 1
* 5 638
= 6718 6719
spec 85 17 5106
spec 6720 17 6721
* 70 17
* 148 112
= 6724 548
= 638 548
spec 66 17 1227
spec 6726 1 6727
refl 6723
law 6729
subst 6725 70 6604 6728 6730
= 1 6724
spec 5496 1 5497
spec 6703 17 6733
subst 6732 6723 6711 6734 6730
subst 6716 6723 6717 6731 6735
subst 6716 6717 6683 6722 6736
refl 6712
law 6738
subst 6715 6711 6683 6737 6739
* 17 638
= 5584 6741
spec 6704 17 6705
spec 6742 6604 6743
subst 6682 6712 6684 6740 6744
subst 6682 6684 6603 6710 6745
refl 6679
law 6747
subst 6681 6673 6603 6746 6748
+ 1 6676
= 6677 6750
spec 53 5262 1227
refl 6674
law 6753
subst 6751 5557 5262 6752 6754
subst 6678 6679 6667 6749 6755
* 5240 415
+ 6675 5584
= 6757 6758
* 5264 8
* 5264 5
+ 6761 5490
= 6760 6762
all 6763
spec 74 5262 1227
spec 6764 51 6765
spec 6759 6604 6766
subst 6666 6674 6667 6756 6767
subst 6666 6667 6619 6672 6768
refl 6663
law 6770
subst 6665 6657 6619 6769 6771
+ 1 6660
= 6661 6773
= 6659 1
* 51 6604
+ 1307 6776
* 51 5238
+ 1307 6778
= 6779 1
+ 51 6776
+ 51 6778
= 6782 415
spec 56 6604 1227
refl 6781
law 6785
subst 6783 6776 6604 6784 6786
+ 1 6778
= 6779 6788
refl 6777
law 6790
subst 6789 1307 51 1308 6791
subst 6780 6781 6613 6787 6792
* 51 415
+ 1307 55
= 6794 6795
spec 6064 51 6065
spec 6796 6604 6797
subst 6775 6777 6613 6793 6798
refl 6658
law 6800
subst 6774 6656 6613 6799 6801
subst 6662 6663 6620 6772 6802
* 6615 1
+ 55 5584
= 6804 6805
spec 4767 5262 4768
spec 6806 6613 6807
subst 6618 6658 6620 6803 6808
subst 6618 6620 6607 6655 6809
* 6612 743
* 6615 6595
= 6812 6804
= 6595 1
+ 6604 51
+ 1 5238
= 6632 6816
spec 15 6604 1227
spec 6817 51 6818
s 6604
+ 5238 51
= 1 6821
= 6821 1
+ 6604 0
s 6824
+ 5238 0
s 6826
= 6827 193
add0 6604
law 6829
refl 6825
law 6831
subst 6828 6824 6604 6830 6832
addS 6604 0
law 6834
subst 6823 6825 6820 6833 6835
refl 6815
law 6837
subst 6822 6815 6820 6836 6838
= 6595 193
refl 743
law 6841
subst 6840 70 6604 6728 6842
subst 6814 6820 6815 6839 6843
subst 6814 6815 6613 6819 6844
refl 6811
law 6846
subst 6813 743 6613 6845 6847
* 1 6595
= 6609 6849
= 6608 1
+ 5262 51
spec 6670 51 6671
s 5262
+ 5240 51
= 1 6855
= 6855 1
+ 5262 0
s 6858
+ 5240 0
s 6860
= 6861 193
add0 5262
law 6863
refl 6859
law 6865
subst 6862 6858 5262 6864 6866
addS 5262 0
law 6868
subst 6857 6859 6854 6867 6869
refl 6852
law 6871
subst 6856 6852 6854 6870 6872
= 6608 193
spec 6726 5 6727
refl 748
law 6876
subst 6874 69 5262 6875 6877
subst 6851 6854 6852 6873 6878
subst 6851 6852 6612 6853 6879
refl 749
law 6881
subst 6850 748 6612 6880 6882
subst 6611 6811 6614 6848 6883
subst 6611 6614 6607 6810 6884
subst 6610 749 6607 6885 6882
+ 6606 51
+ 5238 5240
+ 6621 6888
+ 6889 51
= 6890 1
+ 51 6605
+ 6603 6892
+ 6621 415
+ 51 6630
= 6894 6895
* 17 5267
+ 6897 8
+ 6897 1
+ 5 6899
= 6898 6900
all 6901
spec 34 6603 1227
spec 6902 51 6903
spec 6896 6605 6904
+ 6605 51
+ 6603 6906
+ 6888 51
+ 6621 6908
= 6909 6630
= 6908 1
+ 6604 6612
+ 5238 415
= 6913 6647
spec 6639 51 6640
spec 6914 5262 6915
+ 6604 6852
+ 5238 6855
= 6918 6632
refl 6917
law 6920
subst 6919 6852 6612 6853 6921
+ 6888 1
+ 5238 6668
= 6923 6924
+ 1501 5
+ 6926 1
= 6927 6635
all 6928
spec 23 6604 1227
spec 6929 5262 6930
spec 6925 51 6931
subst 6911 6917 6912 6922 6932
subst 6911 6912 6892 6916 6933
refl 6907
law 6935
subst 6910 6906 6892 6934 6936
+ 6889 1
+ 6621 6923
= 6938 6939
+ 6897 5
+ 6941 1
= 6942 6898
all 6943
spec 23 6603 1227
spec 6944 6605 6945
spec 6940 51 6946
subst 6891 6907 6893 6937 6947
subst 6891 6893 6607 6905 6948
s 6606
= 1 6890
+ 6606 0
s 6952
+ 6889 0
s 6954
= 6955 193
add0 6606
law 6957
refl 6953
law 6959
subst 6956 6952 6606 6958 6960
addS 6606 0
law 6962
subst 6891 6953 6950 6961 6963
refl 6887
law 6965
subst 6951 6887 6950 6964 6966
= 6599 193
= 6598 1
* 1 5262
+ 6970 5
+ 1 6971
* 17 6972
* 5 5240
+ 6974 17
+ 5 6975
* 112 6976
= 6977 1
* 17 6971
+ 70 6979
* 112 6975
+ 148 6981
= 6982 1
+ 6604 6979
+ 5238 6981
= 6985 6632
= 6981 1
* 17 6970
+ 6988 69
* 112 6974
+ 6990 694
= 6991 1
+ 6603 69
+ 6621 694
= 6994 6630
refl 6993
law 6996
subst 6995 69 5262 6875 6997
+ 1 694
= 6991 6999
= 6990 1
* 17 5262
* 1 7002
* 5 5952
= 7004 59
= 5952 1
* 5262 17
spec 6742 17 6743
* 69 17
= 5958 548
refl 7009
law 7011
subst 7010 69 5262 6875 7012
= 1 5958
* 694 1
* 112 70
= 7015 7016
spec 5496 5 5497
spec 7017 17 7018
subst 7014 7009 7002 7019 7012
subst 7006 7009 7007 7013 7020
subst 7006 7007 6602 7008 7021
refl 7003
law 7023
subst 7005 7002 6602 7022 7024
* 6604 5262
spec 6720 5262 6721
* 70 5262
* 148 5240
= 7029 5241
refl 7028
law 7031
subst 7030 70 6604 6728 7032
= 1 7029
spec 6703 5262 6733
subst 7034 7028 6988 7035 7032
subst 7001 7028 7026 7033 7036
subst 7001 7026 7003 7027 7037
subst 7001 7003 6603 7025 7038
refl 6989
law 7040
subst 7000 6988 6603 7039 7041
subst 6992 6993 6619 6998 7042
+ 6974 1
* 112 7044
+ 6990 638
= 7045 7046
spec 5463 6970 5464
spec 7047 5 7048
subst 6987 6989 6619 7043 7049
refl 6984
law 7051
subst 6986 6979 6619 7050 7052
+ 1 6981
= 6982 7054
refl 6980
law 7056
subst 7055 70 6604 6728 7057
subst 6983 6984 6625 7053 7058
spec 5463 1 5464
spec 4611 6971 7060
subst 6978 6980 6625 7059 7061
subst 6978 6625 6606 6642 7062
= 6598 638
= 6597 1
+ 6971 1
+ 6975 5
= 7067 1
+ 6970 13
+ 6974 8
+ 5 7044
= 7070 7071
* 17 5264
+ 7073 8
+ 7073 1
+ 5 7075
= 7074 7076
all 7077
spec 34 6970 1227
spec 7078 1 7079
spec 7072 5 7080
+ 6970 8
+ 6974 18
= 7083 7044
refl 7082
law 7085
subst 7084 8 13 4813 7086
+ 6975 1
+ 6974 25
= 7088 7089
+ 7073 5
+ 7091 1
= 7092 7074
all 7093
spec 23 6970 1227
spec 7094 5 7095
spec 7090 1 7096
subst 7068 7082 7069 7087 7097
subst 7068 7069 6972 7081 7098
= 6597 13
= 6596 1
* 5 6613
* 17 6616
= 7103 1
+ 5 6970
spec 3903 6970 3904
* 5 6604
+ 1052 7107
* 17 5238
+ 4598 7109
= 7110 1
+ 5 7107
+ 17 7109
= 7113 25
= 7109 1
* 64 17
spec 5566 17 5567
* 59 17
* 69 112
= 7119 548
refl 7118
law 7121
subst 7120 59 64 6696 7122
= 1 7119
spec 84 17 6706
subst 7124 7118 7107 7125 7122
subst 7115 7118 7116 7123 7126
subst 7115 7116 6970 7117 7127
refl 7112
law 7129
subst 7114 7107 6970 7128 7130
+ 1 7109
= 7110 7132
refl 7108
law 7134
subst 7133 1052 5 4621 7135
subst 7111 7112 7105 7131 7136
spec 4628 6604 4629
subst 7104 7108 7105 7137 7138
subst 7104 7105 6971 7106 7139
= 6596 70
refl 744
law 7142
subst 7141 743 6613 6845 7143
subst 7101 7102 6971 7140 7144
refl 745
law 7146
subst 7100 744 6971 7145 7147
subst 7065 7066 6972 7099 7148
refl 746
law 7150
subst 7064 745 6972 7149 7151
subst 6969 6973 6606 7063 7152
refl 747
law 7154
subst 6968 746 6606 7153 7155
subst 6600 6950 6887 6967 7156
subst 6600 6887 6607 6949 7157
subst 6600 6607 749 6886 7158
gen 7159
gen 7160
gen 7161
mp 753 6594 7162
intro 7163
* 1818 5
* 2488 1
s 7166
= 7165 7167
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
= 58 225
imp 7175 89
all 7176
spec 3339 193 1227
spec 419 1 1227
mp 419 7178 7179
= 113 127
imp 7181 89
all 7182
imp 7183 89
imp 885 186
imp 3178 7185
spec 6242 17 6243
spec 7186 112 7187
+ 193 5
= 7189 17
spec 762 5 1227
+ 6 17
= 7192 1
+ 51 13
+ 168 5
= 1 7195
= 7195 1
+ 51 17
+ 7198 5
= 7199 1
+ 51 18
= 7201 415
refl 6095
law 7203
subst 7202 8 13 4813 7204
+ 7198 1
+ 51 25
= 7206 7207
spec 6651 5 6652
spec 7208 1 7209
subst 7200 6095 7194 7205 7210
= 7195 13
= 168 1
+ 5 51
spec 3903 51 3904
+ 17 51
= 1 7216
= 7216 1
+ 5 0
s 7219
+ 17 0
s 7221
= 7222 193
add0 5
law 7224
refl 7220
law 7226
subst 7223 7219 5 7225 7227
addS 5 0
law 7229
subst 7218 7220 6 7228 7230
refl 7214
law 7232
subst 7217 7214 6 7231 7233
subst 7213 7214 4763 7215 7234
refl 7
law 7236
subst 7212 6 4763 7235 7237
subst 7197 6649 7194 7211 7238
subst 7196 7 7194 7239 7237
+ 415 5
spec 6651 1 6652
spec 6650 5 7242
= 7192 42
= 6 1
+ 1 51
spec 15 1 1227
spec 14 51 7247
= 1 7214
= 7214 1
+ 1 0
s 7251
= 7220 193
add0 1
law 7254
refl 7252
law 7256
subst 7253 7251 1 7255 7257
addS 1 0
law 7259
subst 7250 7252 193 7258 7260
refl 7246
law 7262
subst 7249 7246 193 7261 7263
subst 7245 7246 415 7248 7264
refl 7189
law 7266
subst 7244 193 415 7265 7267
subst 7193 7241 7194 7243 7268
subst 7193 7194 7 7240 7269
subst 7193 7 17 1227 7270
mp 7190 7191 7271
intro 7272
mp 764 7188 7273
mp 7184 7274 1227
mp 3925 7180 7275
* 3493 5
s 6517
= 7277 7278
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
all 7283
imp 7284 89
* 1818 1
* 1817 1817
* 1817 7287
s 7288
= 7286 7289
imp 7290 89
all 7291
= 415 1817
imp 7293 89
all 7294
imp 7295 89
spec 692 721 1227
= 415 231
imp 7298 89
all 7299
imp 7300 89
imp 629 7301
imp 4108 7302
spec 636 168 1227
spec 7303 225 7304
mp 4104 7305 4139
mp 3386 7306 1227
mp 7296 7297 7307
* 226 501
s 7309
* 7310 5
s 6502
= 7311 7312
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
* 223 17
* 223 3492
* 7320 7321
+ 7322 5
* 3493 7323
= 7324 7278
imp 7325 89
all 7326
imp 7327 89
* 246 1817
* 1071 7329
+ 7330 1
spec 7317 7331 1227
* 1818 7331
* 2488 7330
s 7334
= 7333 7335
spec 7326 7330 1227
= 7324 1
* 1818 7330
+ 7339 7286
* 3493 7322
+ 7341 7277
= 7342 1
+ 7339 7289
* 3492 3492
* 3492 7345
s 7346
+ 7341 7347
= 7348 1
* 838 7330
s 7350
+ 7339 7351
* 2401 7322
s 7353
+ 7341 7354
= 7355 1
+ 1818 838
* 7357 7330
s 7358
+ 3493 2401
* 7360 7322
s 7361
* 1 7322
s 7363
= 7362 7364
= 1 2517
= 2517 1
+ 246 168
* 7368 362
s 7369
+ 223 246
* 7371 449
s 7372
= 7373 1
+ 1817 838
s 7375
= 1 7360
+ 3493 1
+ 3492 1
s 7379
= 7378 7380
spec 11 1817 1227
spec 7381 838 7382
refl 7357
law 7384
subst 7377 7357 7376 7383 7385
= 7373 193
* 7371 1
+ 234 251
= 7388 7389
+ 226 5
* 7391 1
* 226 1
+ 7393 59
= 7392 7394
all 7395
spec 80 246 1227
spec 7396 168 7397
spec 7390 362 7398
refl 7370
law 7400
subst 7387 7369 7375 7399 7401
subst 7374 7376 7357 7386 7402
* 1 449
s 7404
= 2517 7405
+ 246 17
s 7407
= 1 7371
addS 246 17
law 7410
refl 7368
law 7412
subst 7409 7368 7408 7411 7413
= 226 193
+ 223 112
= 1 7416
refl 7407
law 7418
subst 7417 7407 127 1227 7419
refl 223
law 7421
subst 7415 127 7407 7420 7422
subst 4775 7408 7368 7414 7423
refl 2488
law 7425
subst 7406 223 7368 7424 7426
subst 7367 7370 7357 7403 7427
subst 7366 2488 7357 7428 7426
refl 7359
law 7430
subst 7365 7357 2488 7429 7431
+ 7339 7350
s 7433
+ 7341 7353
s 7435
= 7436 193
= 1 7361
* 7360 1
* 3493 1
* 2401 1
+ 7440 7441
= 7439 7442
+ 7310 5
* 7444 1
* 7310 1
+ 7446 59
= 7445 7447
all 7448
spec 80 1818 1227
spec 7449 838 7450
spec 7443 7330 7451
refl 7358
law 7453
subst 7438 7358 7433 7452 7454
refl 7434
law 7456
subst 7437 7433 7358 7455 7457
addS 7339 7350
law 7459
subst 7356 7434 7359 7458 7460
subst 7356 7359 7335 7432 7461
+ 7341 193
= 7348 7463
= 1 7353
= 7353 1
* 168 1071
* 362 7329
* 7467 7468
* 449 7321
* 1 7470
= 7471 7346
* 246 7320
= 1 7473
= 7473 1
* 168 5
* 246 7476
* 246 17
* 223 7478
= 7479 234
refl 7477
law 7481
subst 7480 7476 362 1227 7482
+ 6974 5238
+ 5262 7484
+ 5 7485
= 1 7479
= 7479 1
+ 5 5262
* 5405 7489
* 4744 5245
= 7491 1
+ 7489 7484
+ 5245 1
+ 17 6668
= 7494 7495
spec 4501 5262 4502
spec 7496 7484 7497
* 51 7489
* 112 7489
+ 7499 7500
* 51 5245
* 127 5245
+ 7502 7503
= 7504 1
+ 7489 7500
+ 5245 7503
= 7507 7494
= 7503 1
+ 5238 6974
+ 1 1501
= 6636 7511
spec 15 5238 1227
spec 7512 6974 7513
* 112 5262
+ 148 7515
* 127 5240
+ 146 7517
= 7518 1
+ 5238 7515
+ 1501 7517
= 7521 6636
= 7517 1
* 5 694
* 17 5233
= 7525 70
refl 7524
law 7527
subst 7526 694 5240 5658 7528
* 5238 17
* 1501 1
* 17 5109
= 7531 7532
spec 6704 112 6705
spec 7533 17 7534
* 148 17
* 146 112
= 7537 548
refl 7536
law 7539
subst 7538 148 5238 5993 7540
= 1 7537
* 146 1
* 127 70
= 7543 7544
spec 5968 5 5969
spec 7545 17 7546
subst 7542 7536 7515 7547 7540
subst 7523 7536 7530 7541 7548
subst 7523 7530 7524 7535 7549
subst 7523 7524 6974 7529 7550
refl 7520
law 7552
subst 7522 7515 6974 7551 7553
+ 1 7517
= 7518 7555
refl 7516
law 7557
subst 7556 148 5238 5993 7558
subst 7519 7520 7510 7554 7559
* 127 25
+ 146 5109
= 7561 7562
* 225 8
+ 5111 4760
= 7564 7565
all 7566
spec 74 112 1227
spec 7567 5 7568
spec 7563 5262 7569
subst 7509 7516 7510 7560 7570
subst 7509 7510 7484 7514 7571
refl 7506
law 7573
subst 7508 7500 7484 7572 7574
+ 1 7503
= 7504 7576
= 7502 1
* 51 5262
+ 343 7579
+ 1712 6039
= 7581 1
+ 5 7579
+ 17 6039
= 7584 25
spec 56 5262 1227
refl 7583
law 7587
subst 7585 7579 5262 7586 7588
+ 1 6039
= 7581 7590
refl 7580
law 7592
subst 7591 343 5 6053 7593
subst 7582 7583 7489 7589 7594
spec 6060 5262 6066
subst 7578 7580 7489 7595 7596
refl 7501
law 7598
subst 7577 7499 7489 7597 7599
subst 7505 7506 7493 7575 7600
spec 6161 7489 6162
subst 7492 7501 7493 7601 7602
subst 7492 7493 7486 7498 7603
* 5405 7476
* 4744 7478
= 7606 6159
= 7478 1
* 7198 5
* 5405 17
= 7610 1
+ 343 69
+ 1712 694
= 7613 1
+ 5 69
+ 17 694
= 7616 25
refl 7615
law 7618
subst 7617 69 5262 6875 7619
= 7613 6999
refl 7612
law 7622
subst 7621 343 5 6053 7623
subst 7614 7615 7489 7620 7624
= 6140 6143
spec 4767 17 4768
spec 7626 5 7627
subst 7611 7612 7489 7625 7628
= 7478 6604
= 246 1
spec 2981 51 2982
= 1 5612
= 5612 1
= 5617 193
add0 17
law 7636
refl 7222
law 7638
subst 7635 7221 17 7637 7639
addS 17 0
law 7641
subst 7634 7222 168 7640 7642
refl 7216
law 7644
subst 7633 7216 168 7643 7645
subst 7631 7216 7198 7632 7646
refl 7476
law 7648
subst 7630 168 7198 7647 7649
subst 7608 7609 7489 7629 7650
refl 7605
law 7652
subst 7607 7476 7489 7651 7653
* 1 7478
= 7479 7655
subst 7656 246 5405 5630 7482
subst 7488 7605 7490 7654 7657
subst 7488 7490 7486 7604 7658
subst 7487 7477 7486 7659 7482
+ 5 5238
* 7198 7661
+ 17 1501
* 5405 7663
= 7664 1
+ 5262 6974
+ 7661 7666
+ 5240 7073
+ 7663 7668
= 7669 1
+ 5238 7666
+ 5 7671
+ 1501 7668
+ 17 7673
= 7674 25
= 7673 1
+ 5262 7510
+ 1501 7073
+ 5240 7678
= 7679 6668
refl 7677
law 7681
subst 7680 7510 7484 7514 7682
+ 1501 6668
+ 5240 6636
= 7684 7685
+ 1021 8
+ 1021 1
+ 5 7688
= 7687 7689
all 7690
spec 34 5238 1227
spec 7691 5262 7692
spec 7686 6974 7693
subst 7676 7677 7485 7683 7694
refl 7672
law 7696
subst 7675 7671 7485 7695 7697
+ 7663 1
+ 17 6636
= 7699 7700
spec 4501 5238 4502
spec 7701 7666 7702
subst 7670 7672 7486 7698 7703
* 51 7661
* 17 7661
+ 7705 7706
* 51 7663
* 112 7663
+ 7708 7709
= 7710 1
+ 7661 7706
+ 7663 7709
= 7713 7699
= 7709 1
+ 69 7109
* 112 1501
+ 694 7717
= 7718 1
+ 5262 7109
+ 5240 7717
= 7721 6668
= 7717 1
* 5262 112
spec 6742 112 6743
* 694 127
= 7726 5101
refl 7119
law 7728
subst 7727 69 5262 6875 7729
= 1 7726
spec 7017 112 7018
subst 7731 7119 7109 7732 7729
subst 7723 7119 7724 7730 7733
subst 7723 7724 6974 7725 7734
refl 7720
law 7736
subst 7722 7109 6974 7735 7737
+ 1 7717
= 7718 7739
refl 7716
law 7741
subst 7740 69 5262 6875 7742
subst 7719 7720 7666 7738 7743
* 112 25
+ 694 638
= 7745 7746
spec 5463 5 5464
spec 7747 5238 7748
subst 7715 7716 7666 7744 7749
refl 7712
law 7751
subst 7714 7706 7666 7750 7752
+ 1 7709
= 7710 7754
= 7708 1
+ 343 6778
* 51 1501
+ 1712 7758
= 7759 1
+ 5 6778
+ 17 7758
= 7762 25
spec 56 5238 1227
refl 7761
law 7765
subst 7763 6778 5238 7764 7766
+ 1 7758
= 7759 7768
refl 7757
law 7770
subst 7769 343 5 6053 7771
subst 7760 7761 7661 7767 7772
spec 6060 5238 6066
subst 7756 7757 7661 7773 7774
refl 7707
law 7776
subst 7755 7705 7661 7775 7777
subst 7711 7712 7667 7753 7778
spec 7626 7661 7627
subst 7665 7707 7667 7779 7780
subst 7665 7667 7486 7704 7781
* 7198 1071
* 5405 7320
= 7784 6140
= 7320 1
* 5405 5
* 4744 17
= 7788 1
+ 343 148
+ 1712 146
= 7791 1
+ 5 148
+ 17 146
= 7794 25
refl 7793
law 7796
subst 7795 148 5238 5993 7797
+ 1 146
= 7791 7799
refl 7790
law 7801
subst 7800 343 5 6053 7802
subst 7792 7793 7661 7798 7803
spec 6161 5 6162
subst 7789 7790 7661 7804 7805
= 7320 6604
refl 1071
law 7808
subst 7807 246 5405 5630 7809
subst 7786 7787 7661 7806 7810
refl 7783
law 7812
subst 7785 1071 7661 7811 7813
* 1 7320
= 7473 7815
refl 7467
law 7817
subst 7816 168 7198 7647 7818
subst 7475 7783 7662 7814 7819
subst 7475 7662 7486 7782 7820
subst 7475 7486 7477 7660 7821
subst 7475 7477 1817 7483 7822
subst 7474 7467 1817 7823 7818
* 3492 1
= 7825 7346
= 1 7470
= 7470 1
* 362 246
* 7829 1817
* 449 223
* 7831 3492
* 1 3492
= 7832 7833
* 449 1
= 7835 7404
spec 66 362 1227
spec 7836 246 7837
refl 7830
law 7839
subst 7834 7829 1817 7838 7840
= 1 7832
* 7831 1
* 449 234
= 7843 7844
* 501 5
* 7846 1
* 501 59
= 7847 7848
all 7849
spec 86 362 1227
spec 7850 246 7851
spec 7845 1817 7852
subst 7842 7830 7468 7853 7840
subst 7828 7830 7287 7841 7854
refl 7468
law 7856
subst 7827 7468 7287 7855 7857
refl 7288
law 7859
subst 7826 7287 7468 7858 7860
subst 7472 1817 7467 7824 7861
* 7320 1
* 2401 7863
* 7473 7835
= 7864 7865
* 2447 59
* 501 1
* 231 7868
= 7867 7869
all 7870
* 226 17
* 7872 59
* 521 70
= 7873 7874
all 7875
all 7876
spec 700 168 1227
spec 7877 362 7878
spec 7871 1071 7879
spec 7866 7329 7880
subst 7466 7469 7288 7862 7881
refl 7350
law 7883
subst 7465 7350 7288 7882 7884
refl 7344
law 7886
subst 7464 7288 7350 7885 7887
subst 7349 7352 7335 7462 7888
+ 7341 1
= 7342 7890
refl 7340
law 7892
subst 7891 7286 7289 1227 7893
subst 7343 7344 7335 7889 7894
+ 7322 1
* 3493 7896
+ 7341 7440
= 7897 7898
* 7310 8
+ 7311 7446
= 7900 7901
all 7902
spec 74 1818 1227
spec 7903 7330 7904
spec 7899 1 7905
subst 7338 7340 7335 7895 7906
mp 7336 7337 7907
intro 7908
mp 7328 7332 7909
intro 7910
mp 7319 1227 7911
intro 7912
gen 7913
mp 7292 7308 7914
intro 7915
dne 7916
mp 7285 1227 7917
intro 7918
gen 7919
mp 7177 7276 7920
intro 7921
dne 7922
mp 7174 1227 7923
intro 7924
gen 7925
mp 218 1227 7926
intro 7927
dne 7928
intro 7929
intro 7930
intro 7931
intro 7932
gen 7933
gen 7934
gen 7935
gen 7936
mp 742 7164 7937
intro 7938
* 5233 69
= 7940 1
* 112 83
* 112 69
* 127 7943
= 7944 1
* 112 5565
* 146 148
= 1 7947
spec 7545 70 7546
refl 696
law 7950
subst 7948 696 7946 7949 7951
= 7944 5109
= 7943 1
* 17 148
= 1 7955
= 7955 1
= 7955 70
refl 5565
law 7959
subst 7958 70 6604 6728 7960
subst 7957 7107 6970 7128 7961
subst 7956 5565 6970 7962 7960
* 17 64
= 7515 1
* 1 69
= 7524 59
refl 7966
law 7968
subst 7967 69 5262 6875 7969
* 6604 5
spec 6720 5 6721
* 70 5
= 7536 6604
refl 7973
law 7975
subst 7974 70 6604 6728 7976
= 1 7536
spec 6703 5 6733
subst 7978 7973 7964 7979 7976
subst 7965 7973 7971 7977 7980
subst 7965 7971 7966 7972 7981
subst 7965 7966 6970 7970 7982
= 7943 638
refl 83
law 7985
subst 7984 59 64 6696 7986
subst 7954 7964 6970 7983 7987
subst 7954 6970 5565 7963 7988
refl 7942
law 7990
subst 7953 83 5565 7989 7991
subst 7945 7946 696 7952 7992
spec 5967 59 5970
subst 7941 7942 696 7993 7994
gen 7995
gen 7996
gen 7997
gen 7998
mp 701 7939 7999
intro 8000
spec 683 1 1227
mp 629 8002 1227
* 168 1
* 17 6601
s 8005
= 8004 8006
imp 8007 89
all 8008
imp 8009 89
s 59
* 6 8011
= 8012 687
spec 8008 8011 1227
s 64
* 193 8015
* 1 1
* 1 8017
s 8018
= 8016 8019
subst 2088 5 193 1227 2090
* 6 5
s 8022
* 2072 8023
= 8024 1
+ 8017 8018
+ 8017 8026
+ 8017 8027
+ 1 8028
+ 1 8029
+ 1 8030
+ 51 8031
+ 51 8032
* 193 193
* 193 8034
s 8035
* 6 6
* 6 8037
s 8038
= 1 8039
= 8039 1
+ 8032 51
+ 685 686
+ 685 8043
+ 685 8044
+ 5 8045
+ 5 8046
+ 5 8047
+ 51 8048
+ 8049 51
= 8050 1
+ 8031 51
+ 51 8052
+ 8048 51
+ 51 8054
= 8055 415
= 8054 1
+ 51 8030
+ 1 8058
spec 6096 8030 6098
+ 8030 51
+ 1 8061
+ 8047 51
+ 5 8063
= 8064 8
= 8063 1
+ 51 8029
+ 1 8067
spec 6096 8029 6098
+ 8029 51
+ 1 8070
+ 8046 51
+ 5 8072
= 8073 8
= 8072 1
+ 51 8028
+ 1 8076
spec 6096 8028 6098
+ 8028 51
+ 1 8079
+ 8045 51
+ 5 8081
= 8082 8
= 8081 1
+ 51 8027
+ 8017 8085
+ 685 415
+ 685 1
+ 51 8088
= 8087 8089
+ 6601 8
+ 6601 1
+ 5 8092
= 8091 8093
all 8094
spec 34 8017 1227
spec 8095 51 8096
spec 8090 8027 8097
+ 8027 51
+ 8017 8099
+ 8044 51
+ 685 8101
= 8102 8088
= 8101 1
+ 51 8026
+ 8017 8105
spec 8090 8026 8097
+ 8026 51
+ 8017 8108
+ 8043 51
+ 685 8110
= 8111 8088
= 8110 1
+ 51 8018
+ 8017 8114
spec 8090 8018 8097
+ 8018 51
+ 8017 8117
+ 686 51
+ 685 8119
= 8120 8088
+ 686 1
+ 1 686
= 8122 8123
spec 15 8018 1227
spec 8124 51 8125
refl 8118
law 8127
subst 8121 8117 8114 8126 8128
+ 8043 1
+ 685 8122
= 8130 8131
+ 6601 5
+ 8133 1
= 8134 8091
all 8135
spec 23 8017 1227
spec 8136 8018 8137
spec 8132 51 8138
subst 8113 8118 8115 8129 8139
subst 8113 8115 8105 8116 8140
refl 8109
law 8142
subst 8112 8108 8105 8141 8143
+ 8044 1
+ 685 8130
= 8145 8146
spec 8136 8026 8137
spec 8147 51 8148
subst 8104 8109 8106 8144 8149
subst 8104 8106 8085 8107 8150
refl 8100
law 8152
subst 8103 8099 8085 8151 8153
+ 8045 1
+ 685 8145
= 8155 8156
spec 8136 8027 8137
spec 8157 51 8158
subst 8084 8100 8086 8154 8159
subst 8084 8086 8076 8098 8160
refl 8080
law 8162
subst 8083 8079 8076 8161 8163
+ 8046 1
+ 5 8155
= 8165 8166
spec 22 8028 4544
spec 8167 51 8168
subst 8075 8080 8077 8164 8169
subst 8075 8077 8067 8078 8170
refl 8071
law 8172
subst 8074 8070 8067 8171 8173
+ 8047 1
+ 5 8165
= 8175 8176
spec 22 8029 4544
spec 8177 51 8178
subst 8066 8071 8068 8174 8179
subst 8066 8068 8058 8069 8180
refl 8062
law 8182
subst 8065 8061 8058 8181 8183
+ 8048 1
+ 5 8175
= 8185 8186
spec 22 8030 4544
spec 8187 51 8188
subst 8057 8062 8059 8184 8189
subst 8057 8059 8032 8060 8190
refl 8053
law 8192
subst 8056 8052 8032 8191 8193
+ 8049 1
+ 51 8185
= 8195 8196
spec 6651 8031 6652
spec 8197 51 8198
subst 8051 8053 8033 8194 8199
s 8032
= 1 8050
+ 8032 0
s 8203
+ 8049 0
s 8205
= 8206 193
add0 8032
law 8208
refl 8204
law 8210
subst 8207 8203 8032 8209 8211
addS 8032 0
law 8213
subst 8051 8204 8201 8212 8214
refl 8042
law 8216
subst 8202 8042 8201 8215 8217
= 8039 193
= 8038 1
+ 1 8017
+ 1 8221
+ 51 8222
* 415 8223
+ 5 685
+ 5 8225
+ 51 8226
* 4763 8227
= 8228 1
+ 1 8027
+ 8223 8230
+ 5 8044
+ 8227 8232
= 8233 1
+ 8222 8230
+ 51 8235
+ 8226 8232
+ 51 8237
= 8238 415
= 8237 1
+ 8221 8230
+ 1 8241
+ 8225 8232
+ 5 8243
= 8244 8
= 8243 1
+ 8017 8230
+ 1 8247
+ 685 8232
+ 5 8249
= 8250 8
+ 685 8
+ 5 8088
= 8252 8253
spec 8095 1 8096
spec 8254 8027 8255
refl 8248
law 8257
subst 8251 8247 8029 8256 8258
+ 8225 1
= 8260 8253
spec 22 8017 4544
spec 8261 8230 8262
subst 8246 8248 8030 8259 8263
refl 8242
law 8265
subst 8245 8241 8030 8264 8266
+ 8226 1
+ 5 8260
= 8268 8269
spec 22 8221 4544
spec 8270 8230 8271
subst 8240 8242 8031 8267 8272
refl 8236
law 8274
subst 8239 8235 8031 8273 8275
+ 8227 1
+ 51 8268
= 8277 8278
spec 6651 8222 6652
spec 8279 8230 8280
subst 8234 8236 8032 8276 8281
* 51 8223
* 1 8223
+ 8283 8284
* 51 8227
* 5 8227
+ 8286 8287
= 8288 1
+ 8223 8284
+ 8227 8287
= 8291 8277
= 8287 1
* 1 8222
+ 52 8294
* 5 8226
+ 1052 8296
= 8297 1
+ 1 8294
+ 5 8296
= 8300 8
= 8296 1
* 1 8221
+ 8017 8303
* 5 8225
+ 685 8305
= 8306 8088
* 5 8
+ 685 59
= 8308 8309
spec 73 1 4649
spec 8310 8017 8311
refl 8304
law 8313
subst 8307 8303 8026 8312 8314
spec 8310 8221 8311
subst 8302 8304 8027 8315 8316
refl 8299
law 8318
subst 8301 8294 8027 8317 8319
+ 1 8296
= 8297 8321
refl 8295
law 8323
subst 8322 52 1 4657 8324
subst 8298 8299 8230 8320 8325
spec 4664 8222 4665
subst 8293 8295 8230 8326 8327
refl 8290
law 8329
subst 8292 8284 8230 8328 8330
+ 1 8287
= 8288 8332
= 8286 1
* 51 8222
+ 1307 8335
* 51 8226
+ 1307 8337
= 8338 1
+ 51 8335
+ 51 8337
= 8341 415
= 8337 1
* 51 8221
+ 55 8344
* 51 8225
+ 343 8346
= 8347 1
+ 1 8344
+ 5 8346
= 8350 8
= 8346 1
* 51 8017
+ 55 8353
* 51 685
+ 343 8355
= 8356 1
+ 1 8353
+ 5 8355
= 8359 8
spec 56 8017 1227
refl 8358
law 8362
subst 8360 8353 8017 8361 8363
+ 1 8355
= 8356 8365
refl 8354
law 8367
subst 8366 55 1 5168 8368
subst 8357 8358 8221 8364 8369
spec 6064 1 6065
spec 6063 8017 8371
subst 8352 8354 8221 8370 8372
refl 8349
law 8374
subst 8351 8344 8221 8373 8375
+ 1 8346
= 8347 8377
refl 8345
law 8379
subst 8378 55 1 5168 8380
subst 8348 8349 8222 8376 8381
spec 6063 8221 8371
subst 8343 8345 8222 8382 8383
refl 8340
law 8385
subst 8342 8335 8222 8384 8386
+ 1 8337
= 8338 8388
refl 8336
law 8390
subst 8389 1307 51 1308 8391
subst 8339 8340 8223 8387 8392
spec 6796 8222 6797
subst 8334 8336 8223 8393 8394
refl 8285
law 8396
subst 8333 8283 8223 8395 8397
subst 8289 8290 8231 8331 8398
spec 4767 1 4768
spec 4766 8223 8400
subst 8229 8285 8231 8399 8401
subst 8229 8231 8032 8282 8402
* 415 8034
* 4763 8037
= 8405 4764
= 8037 1
* 415 415
* 4763 4763
= 8409 1
+ 415 8221
spec 6650 8221 7242
* 1 415
+ 6794 8413
* 51 4763
* 5 4763
+ 8415 8416
= 8417 1
+ 415 8413
+ 4763 8416
= 8420 6649
= 8416 1
+ 52 8017
+ 1052 685
+ 1 685
= 8424 8425
refl 8423
law 8427
subst 8426 52 1 4657 8428
spec 4664 1 4665
subst 8422 8423 8221 8429 8430
refl 8419
law 8432
subst 8421 8413 8221 8431 8433
+ 1 8416
= 8417 8435
= 8415 1
+ 1307 343
= 8438 1
+ 51 55
+ 51 343
= 8441 415
refl 8440
law 8443
subst 8442 55 1 5168 8444
+ 1 343
= 8438 8446
refl 6795
law 8448
subst 8447 1307 51 1308 8449
subst 8439 8440 415 8445 8450
spec 6796 1 6797
subst 8437 6795 415 8451 8452
refl 8414
law 8454
subst 8436 6794 415 8453 8455
subst 8418 8419 8411 8434 8456
spec 4766 415 8400
subst 8410 8414 8411 8457 8458
subst 8410 8411 8223 8412 8459
* 415 193
* 4763 6
= 8462 4764
refl 8461
law 8464
subst 8463 193 415 7265 8465
* 1 6
= 8037 8467
refl 8034
law 8469
subst 8468 193 415 7265 8470
subst 8407 8461 8408 8466 8471
subst 8407 8408 8223 8460 8472
refl 8404
law 8474
subst 8406 8034 8223 8473 8475
* 1 8037
= 8038 8477
refl 8035
law 8479
subst 8478 193 415 7265 8480
subst 8220 8404 8224 8476 8481
subst 8220 8224 8032 8403 8482
refl 8036
law 8484
subst 8219 8035 8032 8483 8485
subst 8041 8201 8042 8218 8486
subst 8041 8042 8033 8200 8487
subst 8040 8036 8033 8488 8485
+ 51 415
+ 51 8221
* 8490 8491
+ 51 4763
+ 51 8225
* 8493 8494
= 8495 1
+ 1 8230
+ 51 8497
+ 8491 8498
+ 5 8232
+ 51 8500
+ 8494 8501
= 8502 1
+ 8221 8498
+ 51 8504
+ 8225 8501
+ 51 8506
= 8507 415
= 8506 1
+ 8017 8498
+ 1 8510
+ 685 8501
+ 5 8512
= 8513 8
= 8512 1
+ 8017 8497
+ 51 8516
+ 685 8500
+ 51 8518
= 8519 415
= 8518 1
spec 8254 8230 8255
subst 8521 8248 8030 8259 8522
refl 8517
law 8524
subst 8520 8516 8030 8523 8525
spec 8090 8497 8097
subst 8515 8517 8058 8526 8527
refl 8511
law 8529
subst 8514 8510 8058 8528 8530
spec 8261 8498 8262
subst 8509 8511 8059 8531 8532
subst 8509 8059 8032 8060 8533
refl 8505
law 8535
subst 8508 8504 8032 8534 8536
+ 8494 1
+ 51 8260
= 8538 8539
spec 6651 8221 6652
spec 8540 8498 8541
subst 8503 8505 8033 8537 8542
* 51 8491
* 415 8491
+ 8544 8545
* 51 8494
* 4763 8494
+ 8547 8548
= 8549 1
+ 8491 8545
+ 8494 8548
= 8552 8538
= 8548 1
+ 1 8026
+ 8491 8555
+ 5 8043
+ 8494 8557
= 8558 1
+ 8221 8555
+ 51 8560
+ 8225 8557
+ 51 8562
= 8563 415
= 8562 1
+ 8017 8555
+ 1 8566
+ 685 8557
+ 5 8568
= 8569 8
spec 8254 8026 8255
refl 8567
law 8572
subst 8570 8566 8230 8571 8573
spec 8261 8555 8262
subst 8565 8567 8497 8574 8575
refl 8561
law 8577
subst 8564 8560 8497 8576 8578
spec 8540 8555 8541
subst 8559 8561 8498 8579 8580
* 1 8491
+ 8544 8582
* 5 8494
+ 8547 8584
= 8585 1
+ 8491 8582
+ 8494 8584
= 8588 8538
= 8584 1
+ 52 8303
+ 1052 8305
= 8592 1
+ 1 8303
+ 5 8305
= 8595 8
refl 8594
law 8597
subst 8596 8303 8026 8312 8598
+ 1 8305
= 8592 8600
refl 8591
law 8602
subst 8601 52 1 4657 8603
subst 8593 8594 8555 8599 8604
spec 4664 8221 4665
subst 8590 8591 8555 8605 8606
refl 8587
law 8608
subst 8589 8582 8555 8607 8609
+ 1 8584
= 8585 8611
= 8547 1
+ 1307 8344
+ 1307 8346
= 8615 1
+ 51 8344
+ 51 8346
= 8618 415
refl 8617
law 8620
subst 8619 8344 8221 8373 8621
= 8615 8377
refl 8614
law 8624
subst 8623 1307 51 1308 8625
subst 8616 8617 8491 8622 8626
spec 6796 8221 6797
subst 8613 8614 8491 8627 8628
refl 8583
law 8630
subst 8612 8544 8491 8629 8631
subst 8586 8587 8556 8610 8632
spec 4766 8491 8400
subst 8554 8583 8556 8633 8634
subst 8554 8556 8498 8581 8635
refl 8551
law 8637
subst 8553 8545 8498 8636 8638
+ 1 8548
= 8549 8640
refl 8546
law 8642
subst 8641 8544 8491 8629 8643
subst 8550 8551 8499 8639 8644
* 8493 1
+ 55 4764
= 8646 8647
spec 4767 415 4768
spec 8648 8491 8649
subst 8496 8546 8499 8645 8650
subst 8496 8499 8033 8543 8651
* 193 1
s 8653
* 8490 8654
* 8493 8023
= 8656 8646
= 8023 1
+ 8221 51
+ 8225 51
= 8660 1
+ 51 8017
+ 1 8662
spec 6096 8017 6098
+ 8017 51
+ 1 8665
+ 685 51
+ 5 8667
= 8668 8
= 8088 8425
spec 15 8017 1227
spec 8670 51 8671
refl 8666
law 8673
subst 8669 8665 8662 8672 8674
spec 8261 51 8262
subst 8661 8666 8663 8675 8676
subst 8661 8663 8491 8664 8677
s 8221
= 1 8660
+ 8221 0
s 8681
+ 8225 0
s 8683
= 8684 193
add0 8221
law 8686
refl 8682
law 8688
subst 8685 8681 8221 8687 8689
addS 8221 0
law 8691
subst 8661 8682 8679 8690 8692
refl 8659
law 8694
subst 8680 8659 8679 8693 8695
= 8023 193
= 8022 1
* 415 1
* 4763 5
= 8700 1
+ 55 8017
+ 343 685
= 8703 8425
refl 8702
law 8705
subst 8704 55 1 5168 8706
spec 4766 1 8400
subst 8701 8702 8221 8707 8708
= 8022 64
refl 8653
law 8711
subst 8710 193 415 7265 8712
subst 8698 8699 8221 8709 8713
refl 8654
law 8715
subst 8697 8653 8221 8714 8716
subst 8658 8679 8659 8696 8717
subst 8658 8659 8491 8678 8718
refl 8655
law 8720
subst 8657 8654 8491 8719 8721
* 1 8023
= 8024 8723
s 193
= 2072 1
+ 415 51
+ 4763 51
= 8728 1
+ 51 7246
+ 51 7214
= 8731 415
refl 8730
law 8733
subst 8732 7246 415 7248 8734
spec 6650 51 7242
subst 8729 8730 8490 8735 8736
s 415
= 1 8728
+ 415 0
s 8740
+ 4763 0
s 8742
= 8743 193
add0 415
law 8745
refl 8741
law 8747
subst 8744 8740 415 8746 8748
addS 415 0
law 8750
subst 8729 8741 8738 8749 8751
refl 8727
law 8753
subst 8739 8727 8738 8752 8754
= 2072 193
refl 8725
law 8757
subst 8756 193 415 7265 8758
subst 8726 8738 8727 8755 8759
subst 8726 8727 8490 8737 8760
* 8725 8654
refl 8762
law 8763
subst 8724 8725 8490 8761 8764
subst 8025 8655 8492 8722 8765
subst 8025 8492 8033 8652 8766
subst 8025 8033 8036 8489 8767
subst 8020 193 5 8021 8768
mp 8013 8014 8769
intro 8770
mp 8010 1227 8771
intro 8772
gen 8773
mp 196 8003 8774
intro 8775
dne 8776
intro 8777
gen 8778
mp 693 8001 8779
intro 8780
spec 198 1 1227
= 0 1
imp 8783 89
imp 629 8784
spec 189 0 1227
spec 8785 1 8786
mp 629 8787 1227
subst 6496 1 0 1227 6498
mp 8783 8788 8789
intro 8790
mp 192 8782 8791
intro 8792
gen 8793
mp 684 8781 8794
intro 8795
= 8 246
imp 8797 89
all 8798
imp 8799 89
imp 8800 668
imp 629 8801
all 8802
imp 8803 672
imp 8804 89
imp 8805 89
imp 629 8806
imp 8807 89
imp 8808 89
all 8809
imp 8810 89
imp 680 8811
all 8812
= 8 0
imp 8814 89
all 8815
imp 8816 89
imp 8817 668
imp 629 8818
all 8819
imp 8820 200
imp 8821 89
imp 8822 89
imp 629 8823
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
ind 680
= 59 168
imp 8830 89
all 8831
imp 8832 89
imp 8817 8833
imp 629 8834
all 8835
imp 102 89
imp 8836 8837
imp 8838 89
imp 8839 89
imp 419 8840
imp 8841 89
spec 8826 193 1227
mp 419 1227 7179
= 415 0
imp 8845 89
all 8846
imp 8847 89
spec 181 0 1227
imp 108 629
imp 625 8850
all 8851
spec 125 51 1227
spec 8852 1 8853
spec 8851 0 8854
mp 629 8855 1227
mp 8817 8856 1227
mp 8848 8849 8857
intro 8858
dne 8859
intro 8860
intro 8861
gen 8862
mp 8836 1227 8863
mp 102 8864 3869
intro 8865
mp 8839 8844 8866
intro 8867
mp 8842 8843 8868
intro 8869
mp 8828 8829 8870
= 8 223
imp 8872 89
all 8873
imp 8874 89
imp 8875 668
imp 629 8876
all 8877
imp 885 89
imp 8878 8879
imp 8880 89
imp 8881 89
imp 629 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
* 5 168
= 415 8888
imp 8889 89
all 8890
imp 8891 89
* 17 246
= 59 8893
imp 8894 89
all 8895
imp 8896 89
imp 8800 8897
imp 629 8898
all 8899
= 113 8888
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
imp 8900 8905
imp 8906 89
imp 8907 89
imp 8892 8908
imp 8909 89
spec 8885 8467 1227
= 415 168
imp 8912 89
all 8913
imp 8914 89
spec 636 1 1227
spec 635 6 8916
mp 629 8917 1227
spec 419 5 1227
mp 8915 8918 8919
mp 8892 1227 8920
= 1 168
imp 8922 89
= 70 112
imp 8924 89
all 8925
imp 8926 89
= 70 148
imp 8928 89
all 8929
imp 8930 89
imp 8927 8931
spec 649 1 1227
spec 648 5 8933
spec 8932 168 8934
imp 709 757
imp 629 8936
spec 8937 1 1227
mp 629 8938 1227
spec 651 17 6480
spec 209 168 6478
mp 8800 8941 1227
mp 8923 8942 1227
mp 263 8940 8943
mp 664 8939 8944
mp 668 8935 8945
mp 8897 1227 8946
intro 8947
= 64 8888
spec 8895 5 1227
= 6604 8893
subst 6496 1 168 1227 6498
* 1 246
= 251 8953
spec 66 168 1227
spec 8954 5 8955
subst 8951 168 1 8952 8956
mp 8949 8950 8957
intro 8958
mp 8897 1227 8959
intro 8960
mp 8923 8948 8961
intro 8962
dne 8963
intro 8964
intro 8965
gen 8966
mp 8900 1227 8967
= 8 8888
imp 8969 89
all 8970
imp 8971 89
spec 2973 1 2974
spec 4049 8467 8973
mp 121 8974 1227
spec 659 1 1227
spec 658 6 8976
mp 8915 8977 8919
mp 8972 8975 8978
mp 8904 8968 8979
intro 8980
mp 8907 8921 8981
intro 8982
mp 8910 8911 8983
intro 8984
intro 8985
mp 121 1227 1227
intro 8987
intro 8988
mp 673 1227 8989
intro 8990
dne 8991
mp 121 8986 8992
intro 8993
mp 671 1227 1227
intro 8995
intro 8996
mp 673 1227 8997
intro 8998
dne 8999
mp 671 8994 9000
intro 9001
mp 674 1227 1227
intro 9003
intro 9004
mp 676 1227 9005
intro 9006
dne 9007
mp 674 9002 9008
intro 9009
mp 676 1227 3156
intro 9011
dne 9012
mp 629 9010 9013
intro 9014
mp 677 9015 1227
mp 8887 1227 9016
intro 9017
gen 9018
mp 679 1227 9019
intro 9020
dne 9021
intro 9022
gen 9023
mp 8813 8871 9024
gen 9025
mp 682 8796 9026
intro 9027
+ 4598 1
= 9029 69
imp 9030 89
all 9031
imp 9032 89
= 25 4598
imp 9034 89
all 9035
imp 9036 89
= 113 1309
imp 9038 89
all 9039
imp 9040 89
+ 1309 1
= 9042 5
imp 9043 89
all 9044
imp 9045 89
imp 9046 121
imp 9041 9047
spec 4050 1052 4051
spec 9048 59 9049
= 5 1052
imp 2050 121
spec 110 5 1227
spec 9052 1052 9053
= 1 4598
refl 1052
law 9056
subst 9055 1052 5 4621 9057
mp 9051 9054 9058
mp 9037 9050 9059
= 9042 148
imp 9061 89
all 9062
imp 9063 89
imp 629 9064
imp 6287 9065
= 147 5460
imp 9067 89
all 9068
imp 9069 89
imp 108 9070
imp 4100 9071
all 9072
= 2691 112
imp 9074 89
all 9075
imp 9076 89
* 225 17
+ 9078 1
= 9079 148
imp 9080 89
all 9081
imp 9082 89
imp 108 9083
imp 9077 9084
all 9085
all 9086
spec 157 5 1227
spec 9087 5 9088
spec 9073 51 9089
spec 9066 1 9090
mp 3191 9091 3193
mp 629 9092 1227
mp 9033 9060 9093
intro 9094
gen 9095
gen 9096
mp 660 9028 9097
intro 9098
+ 7216 1
= 9100 7214
imp 9101 89
all 9102
imp 9103 89
= 5329 18
imp 9105 89
all 9106
imp 9107 89
imp 9108 4047
all 9109
spec 166 5 1227
spec 9110 1 9111
spec 164 51 9112
= 169 7214
imp 9114 89
all 9115
imp 9116 89
= 9100 168
imp 9118 89
all 9119
imp 9120 89
+ 5612 1
= 9122 246
imp 9123 89
all 9124
imp 9125 89
= 9122 5
imp 9127 89
all 9128
imp 9129 89
imp 1803 9130
imp 9126 9131
+ 4776 1
= 9133 17
imp 9134 89
all 9135
imp 9136 89
= 9133 5
imp 9138 89
all 9139
imp 9140 89
imp 108 9141
imp 9137 9142
all 9143
spec 125 7214 1227
spec 9144 6 9145
spec 9132 7246 9146
= 7214 6
imp 7218 9130
spec 110 7214 1227
spec 9149 6 9150
refl 6
law 9152
subst 8922 6 4763 7235 9153
subst 7218 4763 6 9154 7215
mp 9148 9151 9155
mp 9121 9147 9156
= 7 7214
imp 9158 89
all 9159
imp 9160 89
= 386 168
imp 9162 89
all 9163
imp 9164 89
imp 186 1803
imp 9165 9166
spec 3254 193 3255
spec 9167 7246 9168
mp 173 9169 1227
= 193 7246
imp 7245 186
spec 110 193 1227
spec 9172 7246 9173
subst 7249 7246 415 7248 7263
subst 7245 415 7246 9175 7265
mp 9171 9174 9176
mp 9161 9170 9177
mp 9117 9157 9178
mp 9104 9113 9179
intro 9180
gen 9181
gen 9182
mp 653 9099 9183
intro 9184
= 5109 694
imp 9186 89
all 9187
imp 9188 89
* 112 64
= 9190 69
spec 9187 64 1227
* 127 5262
= 9193 1
* 638 5
* 5460 17
= 9196 6604
refl 9195
law 9198
subst 9197 638 17 1227 9199
= 1 9196
spec 5968 1 5969
spec 5495 5 9202
subst 9201 9195 9190 9203 9199
subst 9194 9195 69 9200 9204
mp 9191 9192 9205
intro 9206
mp 9189 1227 9207
intro 9208
gen 9209
mp 641 1227 9210
intro 9211
dne 9212
intro 9213
gen 9214
gen 9215
gen 9216
mp 650 9185 9217
intro 9218
+ 1307 1
= 9220 69
imp 9221 89
all 9222
imp 9223 89
= 415 1307
imp 9225 89
all 9226
imp 9227 89
= 9220 5
imp 9229 89
all 9230
imp 9231 89
imp 9232 629
imp 9228 9233
spec 8852 1307 8853
spec 9234 59 9235
= 51 1307
= 51 1
imp 9238 629
spec 110 51 1227
spec 9239 1307 9240
= 1 1307
refl 1307
law 9243
subst 9242 1307 51 1308 9244
mp 9237 9241 9245
mp 9228 9236 9246
= 9220 148
imp 9248 89
all 9249
imp 9250 89
imp 629 9251
imp 819 9252
= 4119 5460
imp 9254 89
all 9255
imp 9256 89
imp 108 9257
imp 705 9258
all 9259
spec 4134 5 4135
spec 9260 51 9261
spec 9253 1 9262
mp 625 9263 1227
mp 629 9264 1227
mp 9224 9247 9265
intro 9266
intro 9267
gen 9268
gen 9269
mp 637 9219 9270
intro 9271
= 51 350
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
imp 348 9277
imp 9278 89
= 51 285
imp 9280 89
all 9281
imp 9282 89
imp 9283 89
imp 283 9284
imp 9285 89
s 5756
+ 9287 1
= 9288 368
imp 9289 89
all 9290
imp 9291 89
+ 373 5756
= 51 9293
imp 9294 89
all 9295
imp 9296 89
imp 9297 89
imp 9292 9298
imp 9299 89
imp 9286 9300
imp 361 9301
all 9302
all 9303
imp 9279 89
imp 9304 9305
imp 9306 89
imp 9307 89
imp 9279 9308
imp 9309 89
imp 9310 89
all 9311
imp 9312 89
spec 618 51 1227
s 1307
= 342 9315
imp 9316 89
all 9317
imp 9318 89
* 1 9315
+ 9320 51
= 51 9321
imp 9322 89
all 9323
imp 9324 89
imp 9325 89
imp 9319 9326
imp 9327 89
* 168 51
s 9329
= 7 9330
imp 9331 89
all 9332
imp 9333 89
* 1 9330
+ 9335 5
= 51 9336
imp 9337 89
all 9338
imp 9339 89
imp 9340 89
imp 9334 9341
imp 9342 89
s 5238
+ 9344 1
* 366 51
s 9346
= 9345 9347
imp 9348 89
all 9349
imp 9350 89
* 1 9347
+ 9352 5238
= 51 9353
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
imp 9351 9358
imp 9359 89
imp 9343 9360
imp 361 9361
all 9362
all 9363
imp 9328 89
imp 9364 9365
imp 9366 89
imp 9367 89
imp 9328 9368
imp 9369 89
spec 9311 51 1227
+ 341 0
= 9372 9315
spec 9317 0 1227
= 9372 1
+ 51 51
= 1 9315
= 9315 1
= 1 9376
= 9376 1
+ 51 0
s 9381
= 9382 193
add0 51
law 9384
refl 9382
law 9386
subst 9383 9381 51 9385 9387
addS 51 0
law 9389
subst 9380 9382 341 9388 9390
refl 9376
law 9392
subst 9379 9376 341 9391 9393
= 9315 193
refl 9315
law 9396
subst 9395 1307 51 1308 9397
subst 9378 341 9376 9394 9398
subst 9377 9315 9376 9399 9397
+ 9376 0
add0 9376
law 9402
= 9372 7251
refl 9372
law 9405
subst 9404 341 9376 9394 9406
subst 9375 9401 9376 9403 9407
subst 9375 9376 9315 9400 9408
mp 9373 9374 9409
intro 9410
mp 9319 1227 9411
* 0 9315
+ 9413 51
= 51 9414
spec 9323 0 1227
= 1 9414
= 9414 1
+ 0 51
spec 3 51 1227
= 9414 7246
= 9413 1
* 0 9376
spec 49 9376 1227
= 9413 48
refl 9413
law 9426
subst 9425 9315 9376 9399 9427
subst 9422 9423 0 9424 9428
refl 9414
law 9430
subst 9421 9413 0 9429 9431
subst 9418 9419 51 9420 9432
subst 9417 9414 51 9433 9431
mp 9415 9416 9434
intro 9435
mp 9325 9412 9436
intro 9437
mp 9328 1227 9438
mp 9364 1227 3267
mp 9328 9440 9438
intro 9441
mp 9367 9439 9442
intro 9443
mp 9370 9371 9444
intro 9445
mp 9313 9314 9446
intro 9447
gen 9448
mp 621 9272 9449
intro 9450
= 224 1361
imp 9452 89
all 9453
imp 9454 89
+ 1366 127
= 17 9456
imp 9457 89
all 9458
imp 9459 89
imp 9460 89
imp 9455 9461
imp 9462 89
imp 9463 89
imp 1355 9464
imp 9465 89
imp 9466 89
imp 357 9467
imp 9468 89
imp 9469 89
all 9470
imp 9471 89
imp 9472 89
all 9473
imp 9474 89
= 386 1361
imp 9476 89
all 9477
imp 9478 89
+ 1366 112
= 17 9480
imp 9481 89
all 9482
imp 9483 89
imp 9484 89
imp 9479 9485
imp 9486 89
imp 9487 89
imp 1355 9488
imp 9489 89
imp 9490 89
imp 357 9491
imp 9492 89
imp 9493 89
all 9494
imp 9495 89
imp 9496 89
all 9497
imp 9498 89
imp 9499 104
imp 9475 9500
all 9501
all 9502
imp 587 9503
all 9504
imp 361 465
all 9506
all 9507
= 224 344
imp 9509 89
all 9510
imp 9511 89
+ 349 127
= 17 9513
imp 9514 89
all 9515
imp 9516 89
imp 9517 89
imp 9512 9518
imp 9519 89
imp 9520 89
imp 9508 9521
imp 9522 89
imp 9523 89
imp 357 9524
imp 9525 89
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
all 9530
imp 9531 89
imp 9508 399
imp 9533 89
imp 9534 89
imp 357 9535
imp 9536 89
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
all 9541
imp 9542 89
imp 9543 104
imp 9532 9544
all 9545
all 9546
ind 587
imp 361 517
all 9549
all 9550
imp 9551 399
imp 9552 89
imp 9553 89
imp 357 9554
imp 9555 89
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
imp 9562 411
spec 413 17 1227
spec 9563 1 9564
mp 9543 9565 1227
subst 6496 1 51 9566 6498
spec 9563 5 9564
mp 9532 9568 1227
subst 2050 51 1 9567 9569
intro 9570
intro 9571
gen 9572
gen 9573
mp 9547 9548 9574
imp 1167 1407
all 9576
all 9577
imp 9578 1210
imp 9579 89
imp 9580 89
imp 357 9581
imp 9582 89
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
all 9587
imp 9588 89
= 17 5101
imp 9590 89
imp 9589 9591
imp 9592 89
imp 9593 89
all 9594
= 386 1416
imp 9596 89
all 9597
imp 9598 89
+ 1421 112
= 17 9600
imp 9601 89
all 9602
imp 9603 89
imp 9604 89
imp 9599 9605
imp 9606 89
imp 9607 89
imp 1410 9608
imp 9609 89
imp 9610 89
imp 357 9611
imp 9612 89
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
all 9617
imp 9618 89
imp 3008 1544
all 9620
all 9621
= 386 2991
imp 9623 89
all 9624
imp 9625 89
+ 2996 112
= 17 9627
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
imp 9626 9632
imp 9633 89
imp 9634 89
imp 9622 9635
imp 9636 89
imp 9637 89
imp 357 9638
imp 9639 89
imp 9640 89
all 9641
imp 9642 89
imp 9643 89
all 9644
imp 9645 89
= 5 4427
imp 9647 89
imp 9646 9648
imp 9649 89
imp 9650 89
all 9651
imp 9652 89
imp 9619 9653
imp 448 1544
all 9655
all 9656
imp 9657 485
imp 9658 89
imp 9659 89
imp 357 9660
imp 9661 89
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
all 9666
imp 9667 89
imp 500 1596
all 9669
all 9670
imp 9671 536
imp 9672 89
imp 9673 89
imp 357 9674
imp 9675 89
imp 9676 89
all 9677
imp 9678 89
imp 9679 89
all 9680
imp 9681 89
= 5 4773
imp 9683 89
imp 9682 9684
imp 9685 89
imp 9686 89
all 9687
imp 9688 89
imp 9668 9689
all 9690
spec 558 112 1227
spec 9691 17 9692
spec 9654 5 9693
mp 9475 9694 1227
= 17 4427
imp 9696 89
imp 9646 9697
imp 9698 89
imp 9699 89
all 9700
= 224 1416
imp 9702 89
all 9703
imp 9704 89
+ 1421 127
= 17 9706
imp 9707 89
all 9708
imp 9709 89
imp 9710 89
imp 9705 9711
imp 9712 89
imp 9713 89
imp 1410 9714
imp 9715 89
imp 9716 89
imp 357 9717
imp 9718 89
imp 9719 89
all 9720
imp 9721 89
imp 9722 89
all 9723
imp 9724 89
imp 1482 89
imp 1547 9726
imp 9727 89
imp 9728 89
imp 357 9729
imp 9730 89
imp 9731 89
all 9732
imp 9733 89
imp 9734 89
all 9735
imp 9736 89
imp 1849 1596
all 9738
all 9739
* 1387 5
s 9741
= 386 9742
imp 9743 89
all 9744
imp 9745 89
* 1 9742
+ 9747 112
= 17 9748
imp 9749 89
all 9750
imp 9751 89
imp 9752 89
imp 9746 9753
imp 9754 89
imp 9755 89
imp 9740 9756
imp 9757 89
imp 9758 89
imp 357 9759
imp 9760 89
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
all 9765
imp 9766 89
imp 9767 9684
imp 9768 89
imp 9769 89
all 9770
imp 9771 89
imp 9737 9772
imp 448 1596
all 9774
all 9775
imp 9776 485
imp 9777 89
imp 9778 89
imp 357 9779
imp 9780 89
imp 9781 89
all 9782
imp 9783 89
imp 9784 89
all 9785
imp 9786 89
* 5 1887
s 9788
+ 9789 1
= 9790 368
imp 9791 89
all 9792
imp 9793 89
+ 373 9788
= 127 9795
imp 9796 89
all 9797
imp 9798 89
imp 9799 89
imp 9794 9800
imp 9801 89
imp 292 9802
imp 500 9803
all 9804
all 9805
imp 9806 536
imp 9807 89
imp 9808 89
imp 357 9809
imp 9810 89
imp 9811 89
all 9812
imp 9813 89
imp 9814 89
all 9815
imp 9816 89
= 5 7404
imp 9818 89
imp 9817 9819
imp 9820 89
imp 9821 89
all 9822
imp 9823 89
imp 9787 9824
all 9825
spec 558 127 1227
spec 9826 112 9827
spec 9773 5 9828
mp 9725 9829 1227
= 112 17
= 4446 1
mp 9696 1227 1227
intro 9833
intro 9834
mp 9698 1227 9835
intro 9836
dne 9837
subst 4414 17 4427 9838 4421
= 4446 4773
= 224 2991
imp 9841 89
all 9842
imp 9843 89
+ 2996 127
= 17 9845
imp 9846 89
all 9847
imp 9848 89
imp 9849 89
imp 9844 9850
imp 9851 89
imp 9852 89
imp 9622 9853
imp 9854 89
imp 9855 89
imp 357 9856
imp 9857 89
imp 9858 89
all 9859
imp 9860 89
imp 9861 89
all 9862
imp 9863 89
= 2794 9742
imp 9865 89
all 9866
imp 9867 89
+ 9747 225
= 17 9869
imp 9870 89
all 9871
imp 9872 89
imp 9873 89
imp 9868 9874
imp 9875 89
imp 9876 89
imp 9740 9877
imp 9878 89
imp 9879 89
imp 357 9880
imp 9881 89
imp 9882 89
all 9883
imp 9884 89
imp 9885 89
all 9886
imp 9887 89
imp 9767 2050
imp 9888 9889
= 169 1580
imp 9891 89
all 9892
imp 9893 89
imp 9894 9803
all 9895
all 9896
* 1483 5
s 9898
= 224 9899
imp 9900 89
all 9901
imp 9902 89
* 1 9899
+ 9904 127
= 17 9905
imp 9906 89
all 9907
imp 9908 89
imp 9909 89
imp 9903 9910
imp 9911 89
imp 9912 89
imp 9897 9913
imp 9914 89
imp 9915 89
imp 357 9916
imp 9917 89
imp 9918 89
all 9919
imp 9920 89
imp 9921 89
all 9922
imp 9923 89
= 386 9899
imp 9925 89
all 9926
imp 9927 89
+ 9904 112
= 17 9929
imp 9930 89
all 9931
imp 9932 89
imp 9933 89
imp 9928 9934
imp 9935 89
imp 9936 89
imp 9897 9937
imp 9938 89
imp 9939 89
imp 357 9940
imp 9941 89
imp 9942 89
all 9943
imp 9944 89
imp 9945 89
all 9946
imp 9947 89
imp 9948 104
imp 9924 9949
all 9950
spec 9951 5 1227
spec 9890 1 9952
= 112 590
imp 9954 89
imp 9864 9955
mp 9864 1227 1227
intro 9957
intro 9958
mp 9956 1227 9959
intro 9960
dne 9961
mp 9864 9953 9962
mp 9646 1227 1227
intro 9964
intro 9965
mp 9698 1227 9966
intro 9967
dne 9968
mp 9646 9963 9969
refl 590
law 9971
subst 9840 5 1 9970 9972
subst 9832 4427 17 9839 9973
mp 9954 1227 1227
intro 9975
intro 9976
mp 9956 1227 9977
intro 9978
dne 9979
subst 3699 590 17 9974 9980
mp 9831 1227 9981
intro 9982
gen 9983
mp 9701 9830 9984
intro 9985
dne 9986
mp 37 1227 9987
intro 9988
gen 9989
mp 9595 9695 9990
intro 9991
dne 9992
intro 9993
intro 9994
gen 9995
gen 9996
intro 9997
gen 9998
mp 9505 9575 9999
gen 10000
mp 589 9451 10001
intro 10002
imp 9595 89
= 112 4427
imp 10005 89
imp 9646 10006
imp 10007 89
imp 10008 89
all 10009
imp 10010 89
s 7872
= 7 10012
imp 10013 89
all 10014
imp 10015 89
* 1 10012
+ 10017 5
= 112 10018
imp 10019 89
all 10020
imp 10021 89
imp 10022 89
imp 10016 10023
imp 10024 89
imp 10025 89
all 10026
imp 1644 89
all 10028
imp 10029 89
all 10030
spec 442 5 1227
spec 10031 1 10032
spec 440 112 10033
= 127 4773
imp 10035 89
imp 9767 10036
imp 10037 89
imp 10038 89
all 10039
imp 10040 89
spec 10039 1 1227
= 127 350
imp 10043 89
all 10044
imp 10045 89
imp 10046 89
imp 348 10047
imp 10048 89
= 362 285
imp 10050 89
all 10051
imp 10052 89
imp 10053 89
imp 283 10054
imp 10055 89
= 362 1399
imp 10057 89
all 10058
imp 10059 89
imp 10060 89
imp 1398 10061
imp 10062 89
imp 10056 10063
imp 1167 10064
all 10065
all 10066
= 169 1172
imp 10068 89
all 10069
imp 10070 89
+ 1177 17
= 127 10072
imp 10073 89
all 10074
imp 10075 89
imp 10076 89
imp 10071 10077
imp 10078 89
imp 10079 89
imp 10067 10080
imp 10081 89
imp 10082 89
imp 10049 10083
imp 10084 89
imp 10085 89
all 10086
imp 10087 89
spec 9644 17 1227
= 342 1713
imp 10090 89
all 10091
imp 10092 89
+ 1718 51
= 112 10094
imp 10095 89
all 10096
imp 10097 89
imp 10098 89
imp 10093 10099
imp 10100 89
* 366 127
s 10102
= 504 10103
imp 10104 89
all 10105
imp 10106 89
* 1 10103
+ 10108 502
= 225 10109
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
imp 10107 10114
imp 10115 89
imp 995 10116
imp 500 10117
all 10118
all 10119
imp 10120 10026
imp 10121 89
imp 10122 89
imp 10101 10123
imp 10124 89
spec 10086 5 1227
mp 10101 1227 1227
= 386 1387
imp 10128 89
all 10129
imp 10130 89
* 1246 225
s 10132
= 1394 10133
imp 10134 89
all 10135
imp 10136 89
* 1 10133
+ 10138 1392
= 362 10139
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
imp 10137 10144
imp 10145 89
imp 2486 10146
imp 10131 10147
* 366 362
s 10149
= 1531 10150
imp 10151 89
all 10152
imp 10153 89
* 1 10150
+ 10155 1529
= 449 10156
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
imp 10154 10161
imp 10162 89
imp 852 10163
imp 1487 10164
all 10165
spec 10166 5 1227
spec 10148 1 10167
= 2718 1348
imp 10169 89
all 10170
imp 10171 89
imp 2738 1803
imp 3035 10173
spec 3254 362 3255
spec 10174 444 10175
mp 500 10176 1227
spec 102 362 1227
mp 10172 10177 10178
mp 1352 10168 10179
mp 995 10180 1227
intro 10181
intro 10182
gen 10183
gen 10184
mp 10120 1227 10185
mp 10025 10186 1227
intro 10187
mp 10122 10127 10188
intro 10189
mp 10125 10126 10190
intro 10191
mp 10088 10089 10192
intro 10193
mp 9646 1227 10194
* 1359 17
s 10196
= 365 10197
imp 10198 89
all 10199
imp 10200 89
* 1 10197
+ 10202 363
= 112 10203
imp 10204 89
all 10205
imp 10206 89
imp 10207 89
imp 10201 10208
imp 10209 89
= 224 10197
imp 10211 89
all 10212
imp 10213 89
+ 10202 127
= 112 10215
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
imp 10214 10220
imp 10221 89
* 1414 112
s 10223
= 2794 10224
imp 10225 89
all 10226
imp 10227 89
* 1 10224
+ 10229 225
= 127 10230
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
imp 10228 10235
imp 10236 89
= 7 10224
imp 10238 89
all 10239
imp 10240 89
+ 10229 5
= 127 10242
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
imp 10241 10247
imp 10248 89
imp 10249 3699
imp 10237 10250
* 1467 127
s 10252
= 169 10253
imp 10254 89
all 10255
imp 10256 89
* 1 10253
+ 10258 17
= 225 10259
imp 10260 89
all 10261
imp 10262 89
imp 10263 89
imp 10257 10264
imp 10265 89
= 7 10253
imp 10267 89
all 10268
imp 10269 89
+ 10258 5
= 225 10271
imp 10272 89
all 10273
imp 10274 89
imp 10275 89
imp 10270 10276
imp 10277 89
imp 10278 104
imp 10266 10279
all 10280
imp 2486 104
imp 2474 10282
all 10283
all 10284
= 449 314
imp 10286 89
all 10287
imp 10288 89
imp 10289 89
imp 312 10290
imp 10291 89
= 449 326
imp 10293 89
all 10294
imp 10295 89
imp 10296 89
imp 325 10297
imp 10298 89
imp 10299 104
imp 10292 10300
all 10301
all 10302
all 10303
spec 339 17 1227
spec 10304 5 10305
spec 10285 223 10306
spec 10281 112 10307
spec 10251 4427 10308
mp 10222 10309 1227
= 2794 226
imp 10311 89
all 10312
imp 10313 89
= 2989 444
imp 10315 89
all 10316
imp 10317 89
* 444 112
s 10319
= 7 10320
imp 10321 89
all 10322
imp 10323 89
* 1 10320
+ 10325 5
= 127 10326
imp 10327 89
all 10328
imp 10329 89
imp 10330 89
imp 10324 10331
imp 10332 89
= 452 10224
imp 10334 89
all 10335
imp 10336 89
+ 10229 450
= 127 10338
imp 10339 89
all 10340
imp 10341 89
imp 10342 89
imp 10337 10343
imp 10344 89
imp 10333 10345
imp 10318 10346
imp 1352 10117
all 10348
spec 10349 127 1227
spec 10347 1 10350
spec 92 223 1227
mp 10314 10351 10352
mp 10025 10353 1227
mp 10210 10310 10354
mp 10005 10195 10355
intro 10356
mp 10008 10042 10357
intro 10358
mp 10041 1227 10359
intro 10360
gen 10361
mp 10027 10034 10362
intro 10363
dne 10364
intro 10365
mp 484 1227 1227
intro 10367
intro 10368
mp 486 1227 10369
intro 10370
dne 10371
mp 484 10366 10372
intro 10373
mp 468 1227 1227
intro 10375
intro 10376
mp 486 1227 10377
intro 10378
dne 10379
mp 468 10374 10380
intro 10381
mp 487 1227 1227
intro 10383
intro 10384
mp 489 1227 10385
intro 10386
dne 10387
mp 487 10382 10388
intro 10389
mp 489 1227 2376
intro 10391
dne 10392
mp 357 10390 10393
intro 10394
mp 490 10395 1227
mp 10011 1227 10396
intro 10397
gen 10398
mp 492 1227 10399
intro 10400
dne 10401
mp 10004 1227 10402
intro 10403
gen 10404
mp 495 1227 10405
intro 10406
dne 10407
intro 10408
gen 10409
gen 10410
gen 10411
mp 559 10003 10412
intro 10413
imp 301 89
all 10415
+ 796 5
= 10417 17
imp 10418 89
all 10419
imp 10420 89
imp 10421 89
imp 325 10422
imp 10423 89
imp 10424 89
all 10425
imp 10426 89
* 193 5
spec 431 10428 1227
spec 10427 17 10429
imp 333 89
all 10431
imp 10432 89
spec 10431 1 1227
= 10417 225
imp 10435 89
all 10436
imp 10437 89
imp 10438 89
imp 325 10439
imp 10440 89
imp 10441 333
* 722 1
+ 10443 5
= 10444 362
imp 10445 89
all 10446
imp 10447 89
imp 10448 89
imp 1445 10449
imp 10450 89
imp 10451 1454
all 10452
= 294 449
imp 10454 89
all 10455
imp 10456 89
imp 10457 89
imp 283 10458
imp 10459 89
= 449 285
imp 10461 89
all 10462
imp 10463 89
imp 10464 89
imp 283 10465
imp 10466 89
imp 10460 10467
all 10468
all 10469
spec 436 112 1227
spec 10470 17 10471
spec 10453 5 10472
spec 10442 1 10473
mp 301 10474 1227
mp 292 10434 10475
intro 10476
mp 10433 1227 10477
intro 10478
gen 10479
mp 10416 10430 10480
intro 10481
dne 10482
gen 10483
gen 10484
gen 10485
mp 443 10414 10486
intro 10487
mp 283 1227 1227
intro 10489
intro 10490
mp 300 1227 10491
intro 10492
dne 10493
mp 283 1227 10494
mp 298 1227 1227
intro 10496
intro 10497
mp 300 1227 10498
intro 10499
dne 10500
spec 316 1 1227
= 225 1
+ 3984 17
= 10504 42
= 796 313
spec 66 279 1227
spec 10506 1 10507
refl 294
law 10509
subst 10505 293 284 10508 10510
= 1 10504
subst 10512 294 127 1227 10510
subst 10503 294 285 10511 10513
mp 286 10502 10514
intro 10515
mp 318 1227 10516
intro 10517
gen 10518
mp 297 10501 10519
intro 10520
dne 10521
mp 289 10495 10522
intro 10523
intro 10524
gen 10525
gen 10526
gen 10527
gen 10528
mp 437 10488 10529
intro 10530
= 264 168
imp 10532 89
all 10533
imp 10534 89
imp 10535 89
imp 263 10536
imp 10537 89
imp 10538 89
all 10539
imp 10540 89
imp 430 10541
all 10542
= 7 168
imp 10544 89
all 10545
imp 10546 89
+ 8004 5
= 10548 0
imp 10549 89
all 10550
imp 10551 89
imp 10552 89
imp 10547 10553
imp 10554 89
imp 10555 89
all 10556
imp 10557 89
ind 430
+ 58 0
= 10560 0
imp 10561 89
all 10562
imp 10563 89
imp 10564 89
imp 419 10565
imp 10566 89
spec 10556 0 1227
* 193 0
+ 10569 0
= 10570 0
spec 10562 0 1227
* 6 0
+ 10573 0
= 10574 1
mul0 193
law 10576
add0 10569
law 10578
subst 10575 10569 0 10577 10579
mp 10571 10572 10580
intro 10581
mp 10564 8844 10582
intro 10583
mp 10567 10568 10584
intro 10585
mp 10558 10559 10586
+ 234 5
= 10588 246
imp 10589 89
all 10590
imp 10591 89
imp 10592 89
imp 6265 10593
imp 10594 89
imp 10595 89
all 10596
imp 10597 89
mp 424 1227 1227
intro 10599
intro 10600
mp 426 1227 10601
intro 10602
dne 10603
+ 7393 5
= 10605 223
imp 10606 89
all 10607
imp 10608 89
imp 10609 89
imp 6356 10610
imp 10611 89
imp 10612 89
all 10613
imp 10614 89
= 6 246
imp 10616 89
= 1752 223
imp 10618 89
all 10619
imp 10620 89
+ 234 168
= 10622 246
imp 10623 89
all 10624
imp 10625 89
imp 10626 89
imp 10621 10627
imp 10628 89
spec 10613 6 1227
imp 7213 89
= 1757 5
imp 10632 89
all 10633
imp 10634 89
imp 10631 10635
imp 1803 10636
spec 210 6 1227
spec 10637 246 10638
mp 3199 10639 1227
mp 10617 10640 1227
mp 10621 1227 10641
+ 251 6
= 10643 168
spec 10624 1 1227
+ 231 168
= 10646 1
s 264
+ 231 17
s 10649
= 10650 193
refl 10648
law 10652
subst 10651 264 17 1227 10653
addS 251 5
law 10655
subst 10647 10648 168 10654 10656
mp 10644 10645 10657
intro 10658
mp 10626 10642 10659
intro 10660
mp 10629 10630 10661
intro 10662
mp 10615 1227 10663
intro 10664
+ 234 0
= 10666 246
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
imp 4108 10671
imp 10672 89
spec 10613 0 1227
spec 419 112 1227
mp 4108 1227 10675
* 246 193
+ 10677 0
= 10678 168
spec 10668 193 1227
* 223 6
+ 10681 0
= 10682 1
+ 251 246
+ 231 223
= 10685 1
+ 64 1
+ 64 168
= 10687 10688
= 1 223
subst 8922 6 246 1227 9153
refl 246
law 10692
subst 10690 246 6 10691 10693
+ 58 6
refl 10695
law 10696
subst 10689 6 246 10694 10697
subst 10686 10643 168 10657 10698
mulS 246 1
law 10700
add0 10677
law 10702
subst 10683 10677 10684 10701 10703
subst 10683 10684 168 10699 10704
mp 10679 10680 10705
intro 10706
mp 10670 10676 10707
intro 10708
mp 10673 10674 10709
intro 10710
mp 10615 1227 10711
intro 10712
mp 10617 10665 10713
intro 10714
dne 10715
mp 10615 1227 10716
intro 10717
gen 10718
mp 423 10604 10719
intro 10720
dne 10721
intro 10722
mp 263 1227 1227
intro 10724
intro 10725
mp 426 1227 10726
intro 10727
dne 10728
mp 263 10723 10729
mp 10598 1227 10730
intro 10731
gen 10732
mp 429 1227 10733
intro 10734
dne 10735
intro 10736
gen 10737
mp 10543 10587 10738
gen 10739
mp 432 10531 10740
intro 10741
imp 97 419
spec 175 0 1227
spec 10743 1 10744
mp 97 10745 6247
gen 10746
mp 420 10742 10747
intro 10748
= 5 51
= 17 51
= 224 1713
imp 10752 89
all 10753
imp 10754 89
+ 1718 127
= 112 10756
imp 10757 89
all 10758
imp 10759 89
imp 10760 89
imp 10755 10761
imp 10762 89
= 112 1
imp 1726 10764
imp 10763 10765
= 169 1675
imp 10767 89
all 10768
imp 10769 89
+ 1680 17
= 127 10771
imp 10772 89
all 10773
imp 10774 89
imp 10775 89
imp 10770 10776
imp 10777 89
= 7 1675
imp 10779 89
all 10780
imp 10781 89
+ 1680 5
= 127 10783
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
imp 10782 10788
imp 10789 89
imp 10790 104
imp 10778 10791
all 10792
= 362 314
imp 10794 89
all 10795
imp 10796 89
imp 10797 89
imp 312 10798
imp 10799 89
= 362 326
imp 10801 89
all 10802
imp 10803 89
imp 10804 89
imp 325 10805
imp 10806 89
imp 10807 104
imp 10800 10808
all 10809
all 10810
all 10811
spec 339 5 1227
spec 10812 1 10813
spec 337 0 10814
spec 10793 17 10815
spec 10766 51 10816
mp 398 10817 1227
mp 357 10818 1227
intro 10819
mp 398 1227 1227
intro 10821
intro 10822
mp 400 1227 10823
intro 10824
dne 10825
mp 398 10820 10826
intro 10827
mp 385 1227 1227
intro 10829
intro 10830
mp 400 1227 10831
intro 10832
dne 10833
mp 385 10828 10834
intro 10835
mp 401 1227 1227
intro 10837
intro 10838
mp 403 1227 10839
intro 10840
dne 10841
mp 401 10836 10842
intro 10843
mp 403 1227 2376
intro 10845
dne 10846
mp 357 10844 10847
intro 10848
mp 404 10849 1227
mp 10751 1227 10850
intro 10851
gen 10852
mp 406 1227 10853
intro 10854
dne 10855
mp 10750 1227 10856
intro 10857
gen 10858
mp 409 1227 10859
intro 10860
dne 10861
intro 10862
gen 10863
gen 10864
mp 414 10749 10865
intro 10866
+ 796 17
= 10868 225
imp 10869 89
all 10870
imp 10871 89
imp 10872 89
imp 312 10873
imp 10874 89
+ 4161 112
= 10876 362
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
imp 3965 10881
imp 10882 89
= 7 3307
imp 10884 89
all 10885
imp 10886 89
+ 4161 5
= 10888 362
imp 10889 89
all 10890
imp 10891 89
imp 10892 89
imp 10887 10893
imp 10894 89
imp 10895 2050
imp 10883 10896
+ 4173 17
= 10898 449
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
imp 3346 10903
imp 10904 89
= 7 3342
imp 10906 89
all 10907
imp 10908 89
+ 4173 5
= 10910 449
imp 10911 89
all 10912
imp 10913 89
imp 10914 89
imp 10909 10915
imp 10916 89
imp 10917 104
imp 10905 10918
all 10919
= 252 501
imp 10921 89
all 10922
imp 10923 89
imp 10924 89
imp 250 10925
imp 10926 89
= 264 501
imp 10928 89
all 10929
imp 10930 89
imp 10931 89
imp 263 10932
imp 10933 89
imp 10934 104
imp 10927 10935
all 10936
all 10937
spec 276 127 1227
spec 10938 278 10939
spec 10920 5 10940
spec 10897 1 10941
+ 3312 5
= 362 10943
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
imp 10887 10948
imp 10949 89
imp 10950 10895
+ 4195 5
= 10952 449
imp 10953 89
all 10954
imp 10955 89
imp 10956 89
imp 843 10957
imp 10958 89
imp 852 10959
all 10960
= 501 285
imp 10962 89
all 10963
imp 10964 89
imp 10965 89
imp 283 10966
imp 10967 89
= 294 501
imp 10969 89
all 10970
imp 10971 89
imp 10972 89
imp 283 10973
imp 10974 89
imp 10968 10975
all 10976
all 10977
spec 305 127 1227
spec 10978 112 10979
spec 10961 17 10980
spec 10951 5 10981
mp 321 10982 1227
mp 10875 10942 10983
spec 10951 1 10981
mp 333 10985 1227
mp 10441 10984 10986
intro 10987
intro 10988
gen 10989
gen 10990
gen 10991
gen 10992
gen 10993
mp 340 10867 10994
intro 10995
mp 291 1227 10491
intro 10997
dne 10998
mp 283 1227 10999
spec 10870 1 1227
= 10504 1
subst 11002 285 127 3902 10511
mp 295 11001 11003
intro 11004
mp 10872 1227 11005
intro 11006
gen 11007
mp 288 3892 11008
intro 11009
dne 11010
mp 298 11000 11011
intro 11012
intro 11013
gen 11014
gen 11015
gen 11016
gen 11017
mp 306 10996 11018
intro 11019
imp 236 89
all 11021
= 232 10649
= 4548 2980
= 127 112
imp 11024 11025
= 4777 13
= 225 5
imp 11027 11028
all 11029
spec 46 112 1227
spec 11030 17 11031
spec 11026 231 11032
+ 7872 127
= 11034 1
= 362 1
+ 7393 112
+ 7872 112
= 11037 11038
imp 664 2050
imp 121 11040
spec 214 5 1227
spec 11041 1 11042
= 386 226
imp 11044 89
all 11045
imp 11046 89
= 224 444
imp 11048 89
all 11049
imp 11050 89
+ 521 112
= 11052 362
+ 7393 127
= 11054 362
imp 11055 204
imp 11053 11056
imp 11051 11057
= 2794 1348
imp 11059 89
all 11060
imp 11061 89
+ 1171 127
= 11063 449
* 444 1
+ 11065 225
= 11066 449
imp 11067 204
imp 11064 11068
imp 11062 11069
all 11070
= 2989 1387
imp 11072 89
all 11073
imp 11074 89
+ 2990 225
= 11076 501
* 1348 1
+ 11078 17
= 11079 501
imp 11080 204
imp 11077 11081
imp 11075 11082
all 11083
all 11084
= 224 1483
imp 11086 89
all 11087
imp 11088 89
+ 9741 112
= 11090 971
* 1387 1
+ 11092 17
= 11093 971
imp 11094 204
imp 11091 11095
imp 11089 11096
all 11097
all 11098
all 11099
= 232 1528
= 235 1528
imp 11102 204
imp 11101 11103
imp 230 11104
all 11105
all 11106
all 11107
all 11108
spec 244 225 1227
spec 11109 127 11110
spec 11100 17 11111
spec 11085 112 11112
spec 11071 1 11113
spec 11058 5 11114
mp 11047 11115 1227
mp 236 11116 1227
mp 233 11117 1227
mp 108 11043 11118
= 2794 444
imp 11120 89
all 11121
imp 11122 89
= 11034 362
= 11037 362
imp 11125 664
imp 11124 11126
imp 11123 11127
= 2989 1348
imp 11129 89
all 11130
imp 11131 89
+ 1171 225
= 11133 449
+ 11065 127
= 11135 449
imp 11136 204
imp 11134 11137
imp 11132 11138
all 11139
= 2123 1387
imp 11141 89
all 11142
imp 11143 89
+ 2990 362
= 11145 501
imp 11146 11081
imp 11144 11147
all 11148
all 11149
spec 11100 112 11111
spec 11150 17 11151
spec 11140 5 11152
spec 11128 1 11153
mp 230 11154 1227
mp 233 11155 1227
mp 236 11156 1227
mp 204 11119 11157
subst 2088 5 1 11158 2090
subst 6496 1 5 11159 6498
refl 10649
law 11161
subst 11039 5 1 11160 11162
= 1 11052
refl 235
law 11165
subst 11164 235 225 1227 11166
subst 11036 235 10649 11163 11167
subst 11035 225 10649 11168 1227
mp 11023 11033 11169
mp 9831 1227 11170
intro 11171
gen 11172
mp 11022 1227 11173
intro 11174
dne 11175
mp 37 1227 11176
intro 11177
gen 11178
mp 255 1227 11179
intro 11180
dne 11181
intro 11182
mp 268 1227 1227
intro 11184
intro 11185
mp 270 1227 11186
intro 11187
dne 11188
mp 268 11183 11189
intro 11190
mp 270 1227 10726
intro 11192
dne 11193
mp 263 11191 11194
intro 11195
mp 271 11196 1227
intro 11197
mp 256 1227 1227
intro 11199
intro 11200
mp 258 1227 11201
intro 11202
dne 11203
mp 256 11198 11204
intro 11205
mp 250 1227 1227
intro 11207
intro 11208
mp 258 1227 11209
intro 11210
dne 11211
mp 250 11206 11212
intro 11213
mp 259 11214 1227
intro 11215
intro 11216
gen 11217
gen 11218
gen 11219
gen 11220
mp 277 11020 11221
intro 11222
s 11034
+ 11224 1
= 11225 11034
imp 11226 89
all 11227
imp 11228 89
spec 181 232 1227
+ 11052 1
= 11231 11034
imp 11232 89
all 11233
imp 11234 89
= 11225 11052
imp 11236 89
all 11237
imp 11238 89
+ 10319 225
s 11240
+ 11241 1
* 444 17
+ 11243 127
= 11242 11244
imp 11245 89
all 11246
imp 11247 89
+ 11244 1
= 11249 5
imp 11250 89
all 11251
imp 11252 89
= 11242 5
imp 11254 89
all 11255
imp 11256 89
imp 11253 11257
imp 11248 11258
* 1348 127
+ 11260 362
s 11261
+ 11262 1
= 11263 17
imp 11264 89
all 11265
imp 11266 89
= 11263 5
imp 11268 89
all 11269
imp 11270 89
imp 108 11271
imp 11267 11272
all 11273
s 232
spec 125 11275 1227
spec 11274 235 11276
spec 11259 232 11277
+ 7872 226
+ 11279 1
= 11280 11052
imp 11281 89
all 11282
imp 11283 89
= 11225 11279
imp 11285 89
all 11286
imp 11287 89
+ 10319 444
= 11242 11289
imp 11290 89
all 11291
imp 11292 89
+ 11289 1
= 11294 5
imp 11295 89
all 11296
imp 11297 89
imp 11298 11257
imp 11293 11299
spec 11274 10685 11276
spec 11300 235 11301
+ 7872 223
+ 11303 1
= 11304 11279
imp 11305 89
all 11306
imp 11307 89
= 11225 11303
imp 11309 89
all 11310
imp 11311 89
+ 10319 226
= 11242 11313
imp 11314 89
all 11315
imp 11316 89
+ 11313 1
= 11318 5
imp 11319 89
all 11320
imp 11321 89
imp 11322 11257
imp 11317 11323
+ 231 246
spec 11274 11325 11276
spec 11324 10685 11326
= 11275 11325
= 11224 1
imp 11329 11257
spec 110 11275 1227
spec 11330 11325 11331
= 1 11303
addS 231 112
law 11334
refl 11325
law 11336
subst 11333 11325 11275 11335 11337
mp 11328 11332 11338
mp 11312 11327 11339
+ 7872 1
= 11341 7872
imp 11342 89
all 11343
imp 11344 89
+ 10319 1
= 11346 10319
imp 11347 89
all 11348
imp 11349 89
= 2794 5
imp 11351 89
all 11352
imp 11353 89
+ 10319 5
= 11318 11355
imp 11356 89
all 11357
imp 11358 89
imp 11354 11359
imp 11350 11360
+ 11260 1
= 11362 11260
imp 11363 89
all 11364
imp 11365 89
+ 11260 17
+ 11367 1
+ 11260 5
= 11368 11369
imp 11370 89
all 11371
imp 11372 89
imp 108 11373
imp 11366 11374
all 11375
+ 2237 1
= 11377 112
imp 11378 89
all 11379
imp 11380 89
+ 2237 17
+ 11382 1
= 11383 135
imp 11384 89
all 11385
imp 11386 89
imp 108 11387
imp 11381 11388
all 11389
all 11390
spec 144 231 1227
spec 11391 231 11392
spec 11376 246 11393
spec 11361 223 11394
spec 92 231 1227
mp 11345 11395 11396
mp 230 11397 1227
mp 11308 11340 11398
mp 11288 11302 11399
+ 521 1
= 11401 11052
imp 11402 89
all 11403
imp 11404 89
= 11280 521
imp 11406 89
all 11407
imp 11408 89
= 11294 11243
imp 11410 89
all 11411
imp 11412 89
+ 11243 1
= 11414 5
imp 11415 89
all 11416
imp 11417 89
imp 11418 11298
imp 11413 11419
+ 11260 1348
+ 11421 1
= 11422 17
imp 11423 89
all 11424
imp 11425 89
= 11422 5
imp 11427 89
all 11428
imp 11429 89
imp 108 11430
imp 11426 11431
all 11432
spec 125 10685 1227
spec 11433 234 11434
spec 11420 235 11435
* 226 168
+ 11437 1
= 11438 521
imp 11439 89
all 11440
imp 11441 89
= 11280 11437
imp 11443 89
all 11444
imp 11445 89
* 444 246
= 11294 11447
imp 11448 89
all 11449
imp 11450 89
+ 11447 1
= 11452 5
imp 11453 89
all 11454
imp 11455 89
imp 11456 11298
imp 11451 11457
spec 11433 10681 11434
spec 11458 234 11459
= 10685 10681
= 11279 1
imp 11462 11298
spec 110 10685 1227
spec 11463 10681 11464
= 1 11437
mulS 223 5
law 11467
refl 10681
law 11469
subst 11466 10681 10685 11468 11470
mp 11461 11465 11471
mp 11446 11460 11472
= 11452 1171
imp 11474 89
all 11475
imp 11476 89
imp 1803 11477
imp 10318 11478
= 2123 1348
imp 11480 89
all 11481
imp 11482 89
* 1348 17
+ 11484 1
= 11485 2990
imp 11486 89
all 11487
imp 11488 89
imp 108 11489
imp 11483 11490
all 11491
= 2136 112
imp 11493 89
all 11494
imp 11495 89
* 1387 17
+ 11497 1
= 11498 148
imp 11499 89
all 11500
imp 11501 89
imp 108 11502
imp 11496 11503
all 11504
all 11505
spec 157 223 1227
spec 11506 223 11507
spec 11492 6 11508
spec 11479 1 11509
mp 10314 11510 10352
mp 186 11511 1227
mp 11442 11473 11512
mp 11409 11436 11513
= 235 235
spec 11403 17 1227
mp 11515 11516 11166
intro 11517
mp 11405 11514 11518
mp 11284 11400 11519
mp 11239 11278 11520
= 235 232
= 11052 1
imp 11523 11253
spec 110 235 1227
spec 11524 232 11525
= 1 11034
refl 232
law 11528
subst 11527 232 225 1227 11529
subst 11523 225 232 11530 1227
mp 11522 11526 11531
mp 11235 11521 11532
mp 11229 11230 11533
intro 11534
imp 204 89
spec 221 1 1227
spec 220 5 11537
mp 11536 11538 1227
mp 186 11535 11539
intro 11540
dne 11541
intro 11542
intro 11543
intro 11544
gen 11545
gen 11546
gen 11547
gen 11548
gen 11549
gen 11550
mp 245 11223 11551
intro 11552
imp 6496 89
spec 209 5 6478
imp 672 664
spec 206 5 1227
spec 11556 1 11557
mp 200 11558 1227
mp 204 11555 11559
spec 9052 1 9053
subst 6496 1 5 1227 6498
mp 104 11561 11562
mp 108 1227 11563
intro 11564
mp 11554 11560 11565
intro 11566
gen 11567
gen 11568
mp 222 11553 11569
intro 11570
spec 3254 1 3255
spec 6241 5 11572
spec 2053 1 2054
mp 108 11574 1227
mp 187 11575 1227
mp 186 11573 11576
mp 204 11577 1227
mp 3236 3237 11578
intro 11579
dne 11580
intro 11581
intro 11582
gen 11583
gen 11584
mp 215 11571 11585
intro 11586
mp 192 8782 1227
= 224 112
imp 11589 89
all 11590
imp 11591 89
spec 11590 1 1227
+ 223 5
= 11594 1
= 1 133
refl 135
law 11597
subst 11596 135 17 1227 11598
subst 4414 17 135 11599 4421
= 11594 128
+ 51 2980
+ 112 193
+ 127 6
= 1 11604
= 11604 1
+ 112 415
+ 127 4763
= 11608 1
+ 51 113
+ 51 2781
= 11611 415
spec 5002 1 5003
refl 11610
law 11614
subst 11612 113 2980 11613 11615
+ 127 415
+ 51 128
= 11617 11618
spec 5014 51 5015
spec 11619 1 11620
subst 11609 11610 11602 11616 11621
= 11604 128
refl 11603
law 11624
subst 11623 193 415 7265 11625
subst 11606 11607 11602 11622 11626
subst 11605 11603 11602 11627 11625
+ 5405 1
+ 4744 5
= 11630 1
+ 4744 1
= 11632 11618
spec 6651 112 6652
spec 11633 1 11634
subst 11631 11610 11602 11616 11635
= 11594 13
refl 386
law 11638
subst 11637 246 5405 5630 11639
subst 11595 11629 11602 11636 11640
subst 11595 11602 11603 11628 11641
subst 11601 193 5 8021 11642
subst 11595 135 17 11600 11643
mp 6236 11593 11644
intro 11645
mp 11592 1227 11646
intro 11647
gen 11648
mp 196 11588 11649
intro 11650
dne 11651
mp 6239 1227 11652
intro 11653
= 112 113
= 1 5616
refl 7221
law 11657
subst 11656 7221 17 7637 11658
subst 11655 0 1 8789 11659
subst 10764 25 5 1227 11660
mp 37 1227 11661
intro 11662
dne 11663
mp 6239 1227 11664
intro 11665
mp 192 11654 11666
intro 11667
dne 11668
mp 6239 1227 11669
intro 11670
gen 11671
mp 107 1227 11672
intro 11673
dne 11674
intro 11675
intro 11676
gen 11677
gen 11678
mp 211 11587 11679
intro 11680
imp 186 89
= 8 168
imp 11683 89
all 11684
imp 11685 89
imp 11682 11686
all 11687
imp 206 11688
all 11689
imp 97 89
imp 11691 8817
all 11692
ind 206
mp 97 1227 6247
intro 11695
dne 11696
intro 11697
gen 11698
mp 11693 11694 11699
= 25 246
imp 11701 89
all 11702
imp 11703 89
spec 175 1 1227
spec 174 17 11705
imp 8879 709
spec 11707 1 1227
= 224 6
imp 11709 89
all 11710
imp 11711 89
imp 885 11712
spec 175 17 1227
spec 11713 1 11714
mp 121 11715 1227
subst 3251 193 5 8021 11716
mp 6239 1227 11717
intro 11718
mp 672 11708 11719
mp 664 11706 11720
subst 8875 193 5 8021 11721
mp 11704 1227 11722
intro 11723
gen 11724
mp 196 11588 11725
intro 11726
dne 11727
mp 11686 1227 11728
intro 11729
spec 97 6 1227
subst 8800 0 1 8789 11731
mp 11686 1227 11732
intro 11733
mp 192 11730 11734
intro 11735
dne 11736
intro 11737
gen 11738
intro 11739
gen 11740
mp 11690 11700 11741
mp 207 11681 11742
intro 11743
= 193 0
imp 11745 89
= 6 193
imp 11747 89
all 11748
imp 11749 89
imp 11746 11750
imp 198 11751
all 11752
= 0 0
imp 11754 89
= 0 193
imp 11756 89
all 11757
imp 11758 89
imp 11755 11759
ind 198
refl 0
law 11762
mp 11754 1227 11763
intro 11764
dne 11765
intro 11766
mp 11760 11761 11767
= 193 193
spec 11748 1 1227
refl 193
law 11771
mp 11769 11770 11772
intro 11773
intro 11774
intro 11775
gen 11776
mp 11753 11768 11777
mp 199 11744 11778
intro 11779
mp 186 11573 1227
spec 110 1 1227
spec 109 5 11782
subst 2088 5 1 1227 2090
mp 6496 11783 11784
mp 204 11781 11785
mp 3236 3237 11786
intro 11787
intro 11788
gen 11789
gen 11790
mp 190 11780 11791
intro 11792
nz 1
law 11794
+ 5 193
= 11796 7219
+ 1 6
= 11798 7251
= 6 0
imp 11799 11800
+ 1 168
= 11802 13
= 168 5
imp 11803 11804
all 11805
spec 46 193 1227
spec 11806 0 11807
spec 11801 5 11808
+ 17 6
= 11810 1
= 1 7221
refl 7219
law 11813
subst 11812 7219 5 7225 11814
subst 7197 5 7219 11815 1227
+ 17 4763
= 11817 1
+ 17 415
= 11819 7207
spec 4855 51 4856
spec 11820 1 11821
subst 11818 6095 7194 7205 11822
= 11810 25
refl 11796
law 11825
subst 11824 193 415 7265 11826
subst 11811 6094 7194 11823 11827
subst 11811 7194 7 7240 11828
subst 11811 7 7219 11816 11829
mp 11797 11809 11830
mp 11745 11795 11831
mp 89 1227 11832
intro 11833
gen 11834
mp 179 1227 11835
intro 11836
dne 11837
intro 11838
gen 11839
mp 182 11793 11840
intro 11841
spec 9163 1 1227
+ 246 5
= 11844 193
= 1 135
refl 25
law 11847
subst 11846 25 5 1227 11848
subst 2088 5 25 11849 2090
= 11844 1
+ 51 42
s 25
s 135
= 1 11854
= 11854 1
+ 42 51
+ 5 112
+ 11858 51
= 11859 1
+ 1 7198
spec 6096 17 6098
+ 1 7216
+ 5 5612
= 11864 8
refl 11863
law 11866
subst 11865 7216 7198 7632 11867
+ 11858 1
= 11869 4853
spec 22 17 4544
spec 11870 51 11871
subst 11860 11863 11861 11868 11872
subst 11860 11861 11852 11862 11873
s 42
= 1 11859
+ 42 0
s 11877
+ 11858 0
s 11879
= 11880 193
add0 42
law 11882
refl 11878
law 11884
subst 11881 11877 42 11883 11885
addS 42 0
law 11887
subst 11860 11878 11875 11886 11888
refl 11857
law 11890
subst 11876 11857 11875 11889 11891
= 11854 193
spec 2981 1 2982
refl 11853
law 11895
subst 11893 25 42 11894 11896
subst 11856 11875 11857 11892 11897
subst 11856 11857 11852 11874 11898
subst 11855 11853 11852 11899 11896
+ 5405 5
= 11901 1
+ 51 135
= 11903 415
refl 7207
law 11905
subst 11904 25 42 11894 11906
= 11629 11610
spec 6651 17 6652
spec 11908 1 11909
subst 11902 7207 11852 11907 11910
= 11844 13
refl 169
law 11913
subst 11912 168 7198 7647 11914
subst 11851 7206 11852 11911 11915
subst 11851 11852 11853 11900 11916
subst 11845 25 5 11850 11917
mp 170 11843 11918
intro 11919
mp 9165 1227 11920
intro 11921
gen 11922
mp 107 1227 11923
intro 11924
dne 11925
intro 11926
gen 11927
gen 11928
mp 176 11842 11929
intro 11930
spec 130 1 1227
+ 113 5
= 11933 18
= 5329 113
= 2781 112
imp 11935 11936
= 2642 8
= 2641 5
imp 11938 11939
all 11940
spec 40 113 1227
spec 11941 17 11942
spec 11937 5 11943
+ 2781 17
= 11945 1
+ 1 11858
+ 133 5
= 1 11948
= 11948 1
+ 17 127
+ 11951 5
= 11952 1
+ 5 2980
spec 32 112 4871
+ 17 2781
= 11956 25
refl 4853
law 11958
subst 11957 113 2980 11613 11959
+ 11951 1
+ 17 128
= 11961 11962
spec 4501 112 4502
spec 11963 1 11964
subst 11953 4853 11954 11960 11965
subst 11953 11954 11947 11955 11966
= 11948 13
spec 5002 5 5003
refl 159
law 11970
subst 11968 135 11858 11969 11971
subst 11950 11869 11947 11967 11972
subst 11949 159 11947 11973 11971
+ 2980 5
+ 5 127
+ 11976 17
= 11977 1
+ 1 135
+ 5 133
= 11980 8
refl 11979
law 11982
subst 11981 135 11858 11969 11983
+ 11976 1
= 11985 5023
spec 22 112 4544
spec 11986 5 11987
subst 11978 11979 11947 11984 11988
= 11945 42
refl 11933
law 11991
subst 11990 113 2980 11613 11992
subst 11946 11975 11947 11989 11993
subst 11946 11947 159 11974 11994
subst 11946 159 18 1227 11995
mp 11934 11944 11996
mp 114 11932 11997
intro 11998
mp 132 1227 11999
intro 12000
gen 12001
mp 162 1227 12002
intro 12003
dne 12004
intro 12005
gen 12006
gen 12007
gen 12008
mp 167 11931 12009
intro 12010
* 225 112
+ 12012 1
= 12013 146
imp 12014 89
all 12015
imp 12016 89
* 362 127
+ 12018 1
= 12019 12012
imp 12020 89
all 12021
imp 12022 89
+ 5238 5109
+ 12012 12024
= 12025 146
spec 12021 12024 1227
+ 1501 64
+ 12018 12028
= 12029 548
= 1 4383
refl 801
law 12032
subst 12031 801 127 1227 12033
subst 3899 127 801 12034 3901
* 4383 5
+ 1501 12036
+ 12018 12037
* 4383 1
= 12038 12039
= 1 2781
refl 113
law 12042
subst 12041 113 17 1227 12043
subst 4414 17 113 12044 4421
= 12038 1
+ 5238 1021
+ 4427 12047
+ 64 12048
* 801 113
* 4383 2781
= 1 12051
= 12051 1
+ 5 225
* 12054 2980
+ 17 362
* 12056 11976
= 12057 1
+ 64 5238
+ 4427 1021
+ 12059 12060
+ 5262 1501
+ 363 1356
+ 12062 12063
= 12064 1
+ 5238 12060
+ 64 12066
+ 1501 12063
+ 5262 12068
= 12069 5280
+ 1501 4471
+ 363 6636
= 12071 12072
spec 7691 4427 7692
spec 12073 1021 12074
refl 12067
law 12076
subst 12070 12066 12048 12075 12077
+ 12062 1
+ 5262 6636
= 12079 12080
spec 5396 5238 5397
spec 12081 12060 12082
subst 12065 12067 12049 12078 12083
* 5 2980
* 225 2980
+ 12085 12086
* 17 11976
* 362 11976
+ 12088 12089
= 12090 1
+ 12059 12086
+ 12062 12089
= 12093 12079
= 12089 1
+ 4760 12012
+ 5082 12018
= 12097 1
+ 4427 12012
+ 363 12018
= 12100 4471
spec 5089 112 5090
refl 12099
law 12103
subst 12101 12012 1021 12102 12104
+ 1 12018
= 12097 12106
refl 12096
law 12108
subst 12107 4760 4427 5091 12109
subst 12098 12099 12060 12105 12110
* 362 8
+ 5082 5088
= 12112 12113
* 449 8
* 449 5
+ 12116 7835
= 12115 12117
all 12118
spec 74 225 1227
spec 12119 1 12120
spec 12114 112 12121
subst 12095 12096 12060 12111 12122
refl 12092
law 12124
subst 12094 12086 12060 12123 12125
+ 1 12089
= 12090 12127
= 12088 1
+ 59 5238
+ 69 1501
= 12131 7511
refl 12130
law 12133
subst 12132 59 64 6696 12134
spec 4612 1 4613
spec 72 112 12136
subst 12129 12130 12059 12135 12137
refl 12087
law 12139
subst 12128 12085 12059 12138 12140
subst 12091 12092 12061 12126 12141
* 12056 1
+ 70 5088
= 12143 12144
* 135 1
+ 638 59
= 12146 12147
all 12148
spec 80 5 1227
spec 12149 225 12150
spec 12145 2980 12151
subst 12058 12087 12061 12142 12152
subst 12058 12061 12049 12084 12153
* 12054 113
* 12056 2781
= 12156 12143
refl 12155
law 12158
subst 12157 113 2980 11613 12159
* 1 2781
= 12051 12161
spec 4706 5 4707
refl 12050
law 12164
subst 12162 801 12054 12163 12165
subst 12053 12155 12055 12160 12166
subst 12053 12055 12049 12154 12167
subst 12052 12050 12049 12168 12165
+ 4427 5238
+ 64 12170
+ 1021 12171
+ 363 1501
+ 5262 12173
+ 1356 12174
= 12175 1
+ 1021 12170
+ 64 12177
+ 1356 12173
+ 5262 12179
= 12180 5280
= 12179 1
+ 1021 5238
+ 4427 12183
+ 1356 1501
+ 363 12185
= 12186 4471
+ 1356 1
+ 1 1356
= 12188 12189
spec 15 1021 1227
spec 12190 5238 12191
refl 12184
law 12193
subst 12187 12183 12047 12192 12194
+ 1356 4471
+ 363 12188
= 12196 12197
+ 1411 8
+ 1411 1
+ 5 12200
= 12199 12201
all 12202
spec 34 1021 1227
spec 12203 4427 12204
spec 12198 5238 12205
subst 12182 12184 12048 12195 12206
refl 12178
law 12208
subst 12181 12177 12048 12207 12209
+ 1356 5280
+ 5262 12188
= 12211 12212
spec 12203 64 12204
spec 12213 12170 12214
subst 12176 12178 12049 12210 12215
* 801 1
+ 5238 12217
+ 1021 12218
+ 1356 12037
= 12220 12188
= 12037 1
+ 64 4427
+ 5238 12223
+ 5262 363
+ 1501 12225
= 12226 1
+ 5238 4427
+ 64 12228
+ 1501 363
+ 5262 12230
= 12231 5280
spec 7512 4427 7513
refl 12229
law 12234
subst 12232 12228 12170 12233 12235
+ 1501 5280
= 12237 12080
spec 7691 64 7692
spec 12238 4427 12239
subst 12227 12229 12171 12236 12240
= 12037 6636
= 12036 1
* 12054 1
* 12056 5
= 12245 1
+ 59 4760
+ 69 5082
= 12248 1
+ 64 4760
+ 5262 5082
= 12251 5280
refl 12250
law 12253
subst 12252 4760 4427 5091 12254
= 12248 5095
refl 12247
law 12257
subst 12256 59 64 6696 12258
subst 12249 12250 12223 12255 12259
spec 12145 1 12151
subst 12246 12247 12223 12260 12261
= 12036 64
refl 12217
law 12264
subst 12263 801 12054 12163 12265
subst 12243 12244 12223 12262 12266
refl 12218
law 12268
subst 12242 12217 12223 12267 12269
subst 12222 12224 12171 12241 12270
refl 12219
law 12272
subst 12221 12218 12171 12271 12273
+ 1 12037
= 12038 12275
+ 12012 12218
refl 12277
law 12278
subst 12276 12012 1021 12102 12279
subst 12046 12219 12172 12274 12280
subst 12046 12172 12049 12216 12281
subst 12046 12049 12050 12169 12282
subst 12040 113 17 12045 12283
subst 12030 801 127 12035 12284
mp 12026 12027 12285
intro 12286
mp 12023 1227 12287
intro 12288
gen 12289
mp 116 1227 12290
intro 12291
dne 12292
mp 12017 1227 12293
intro 12294
gen 12295
mp 131 1227 12296
intro 12297
dne 12298
intro 12299
intro 12300
gen 12301
gen 12302
gen 12303
gen 12304
mp 158 12011 12305
intro 12306
+ 225 112
+ 12308 1
= 12309 133
imp 12310 89
all 12311
imp 12312 89
+ 362 127
+ 12314 1
= 12315 12308
imp 12316 89
all 12317
imp 12318 89
+ 12308 8
= 12320 133
spec 12317 8 1227
+ 12314 18
= 12323 2980
+ 4383 1
= 12323 12325
= 12323 1
+ 112 225
+ 5 12328
+ 1 12329
+ 801 113
+ 4383 2781
= 1 12332
= 12332 1
+ 12054 2980
+ 12056 11976
= 12336 1
+ 1 12328
+ 5 12338
spec 32 12328 4871
+ 225 2980
+ 5 12341
+ 362 11976
+ 17 12343
= 12344 25
= 12343 1
+ 1 12308
+ 5 12314
= 12348 8
spec 4706 112 4707
refl 12347
law 12351
subst 12349 12308 12328 12350 12352
+ 362 8
+ 5 2703
= 12354 12355
+ 449 8
+ 5 2718
= 12357 12358
all 12359
spec 34 225 1227
spec 12360 1 12361
spec 12356 112 12362
subst 12346 12347 12338 12353 12363
refl 12342
law 12365
subst 12345 12341 12338 12364 12366
+ 12056 1
+ 17 2703
= 12368 12369
spec 4501 225 4502
spec 12370 2980 12371
subst 12337 12342 12339 12367 12372
subst 12337 12339 12330 12340 12373
+ 12054 113
+ 12056 2781
= 12376 12368
refl 12375
law 12378
subst 12377 113 2980 11613 12379
+ 1 2781
= 12332 12381
refl 12331
law 12383
subst 12382 801 12054 12163 12384
subst 12334 12375 12335 12380 12385
subst 12334 12335 12330 12374 12386
subst 12333 12331 12330 12387 12384
+ 12328 13
+ 127 362
+ 12390 4554
= 12391 1
+ 1 12054
+ 112 12393
+ 5 12056
+ 127 12395
= 12396 1
+ 112 12054
+ 1 12398
+ 127 12056
+ 5 12400
= 12401 8
+ 127 25
= 12403 11962
spec 5014 5 5015
spec 12404 225 12405
refl 12399
law 12407
subst 12402 12398 12329 12406 12408
spec 5024 12054 5025
subst 12397 12399 12330 12409 12410
+ 225 13
+ 112 12412
+ 362 4554
+ 127 12414
= 12415 128
= 12414 1
+ 1 801
+ 5 4383
= 12419 8
refl 12418
law 12421
subst 12420 801 12054 12163 12422
spec 12356 5 12362
subst 12417 12418 12393 12423 12424
refl 12413
law 12426
subst 12416 12412 12393 12425 12427
+ 12390 1
+ 127 2703
= 12429 12430
+ 801 1
= 12432 5011
all 12433
spec 23 112 1227
spec 12434 225 12435
spec 12431 13 12436
subst 12392 12413 12394 12428 12437
subst 12392 12394 12330 12411 12438
+ 12328 8
+ 12390 18
= 12441 12429
refl 12440
law 12443
subst 12442 8 13 4813 12444
+ 1 18
= 12323 12446
refl 12320
law 12448
subst 12447 12308 12328 12350 12449
subst 12327 12440 12389 12445 12450
subst 12327 12389 12330 12439 12451
subst 12327 12330 12331 12388 12452
subst 12326 113 17 12045 12453
subst 12324 801 127 12035 12454
mp 12321 12322 12455
intro 12456
mp 12319 1227 12457
intro 12458
gen 12459
mp 116 1227 12460
intro 12461
dne 12462
mp 12313 1227 12463
intro 12464
gen 12465
mp 131 1227 12466
intro 12467
dne 12468
intro 12469
intro 12470
gen 12471
gen 12472
gen 12473
gen 12474
mp 145 12307 12475
intro 12476
= 5022 17
spec 9075 8 1227
+ 225 18
= 12480 1
= 12480 13
= 1 2641
subst 12483 2781 112 1227 2788
refl 112
law 12485
subst 6434 112 2781 12484 12486
+ 1 11976
+ 2641 5
= 1 12489
= 12489 1
+ 2977 5
= 12492 1
+ 5 4548
spec 32 127 4871
+ 17 801
= 12496 25
spec 4778 1 4779
refl 5023
law 12499
subst 12497 128 4548 12498 12500
+ 2977 1
+ 17 2691
= 12502 12503
spec 4501 127 4502
spec 12504 1 12505
subst 12493 5023 12494 12501 12506
subst 12493 12494 12488 12495 12507
= 12489 13
spec 4778 5 4779
refl 5329
law 12511
subst 12509 2781 11976 12510 12512
subst 12491 11985 12488 12508 12513
subst 12490 5329 12488 12514 12512
+ 127 13
+ 225 4554
= 12517 1
+ 5 2641
= 12519 8
refl 12381
law 12521
subst 12520 2781 11976 12510 12522
all 12356
spec 34 127 1227
spec 12524 1 12525
spec 5013 5 12526
subst 12518 12381 12488 12523 12527
= 12480 2691
refl 5022
law 12530
subst 12529 8 13 4813 12531
subst 12481 12516 12488 12528 12532
subst 12481 12488 5329 12515 12533
subst 12482 2781 112 12487 12534
subst 12481 113 17 12045 12535
mp 12478 12479 12536
intro 12537
mp 9077 1227 12538
intro 12539
gen 12540
mp 116 1227 12541
intro 12542
dne 12543
mp 4047 1227 12544
intro 12545
gen 12546
mp 116 1227 12547
intro 12548
dne 12549
intro 12550
intro 12551
gen 12552
gen 12553
gen 12554
mp 126 12477 12555
intro 12556
= 7219 1
spec 106 0 1227
= 7221 1
subst 12560 5 1 1227 7225
mp 12558 12559 12561
intro 12562
intro 12563
gen 12564
gen 12565
mp 111 12557 12566
intro 12567
= 7246 193
spec 100 51 1227
= 1 6
subst 12571 193 415 7265 11772
subst 7250 415 193 12572 7248
mp 12569 12570 12573
intro 12574
gen 12575
mp 103 12568 12576
intro 12577
spec 95 1 1227
spec 3 1 1227
mp 3 12579 12580
intro 12581
gen 12582
mp 98 12578 12583
intro 12584
= 7251 1
spec 90 0 1227
mp 12586 12587 7255
intro 12588
gen 12589
mp 93 12585 12590
intro 12591
* 69 193
* 5 193
* 17 12594
= 12593 12595
imp 84 12596
all 12597
* 59 0
* 1 0
* 5 12600
= 12599 12601
ind 84
* 69 0
= 12604 1
* 5 0
* 17 0
= 12607 70
= 1 12606
mul0 1
law 12610
refl 12600
law 12612
subst 12609 12600 0 12611 12613
refl 12606
law 12615
subst 12608 0 12600 12614 12616
= 1 12607
mul0 5
law 12619
subst 12618 12606 0 12620 12616
subst 8783 12606 12601 12617 12621
mul0 59
law 12623
subst 12605 0 12601 12622 12624
mp 12602 12603 12625
* 694 6
= 12627 1
+ 82 69
* 694 5
+ 12630 694
= 12631 1
+ 83 69
+ 7943 694
= 12634 1
+ 59 5
* 17 12636
+ 69 17
* 112 12638
= 12639 638
* 17 6
= 1 12641
mulS 5 1
law 12643
refl 12594
law 12645
subst 12642 12594 12636 12644 12646
refl 12637
law 12648
subst 12640 12636 12594 12647 12649
= 1 12639
+ 69 1
* 112 12652
+ 7943 638
= 12653 12654
spec 5463 59 5464
spec 12655 5 12656
subst 12651 12637 12633 12657 12649
subst 12635 12637 12595 12650 12658
= 12631 6999
refl 12629
law 12661
subst 12660 82 83 1227 12662
subst 12632 12633 12595 12659 12663
mulS 69 1
law 12665
subst 12628 12629 12595 12664 12666
intro 12667
gen 12668
mp 12598 12626 12669
gen 12670
gen 12671
mp 87 12592 12672
intro 12673
+ 112 17
* 12675 5
= 12676 1
* 1 18
* 5 12675
= 12679 1
+ 6604 64
+ 5238 5262
= 12682 1
+ 70 64
+ 148 5262
+ 148 1
= 12685 12686
spec 66 1 1227
spec 65 5 12688
refl 12684
law 12690
subst 12687 64 59 12689 12691
+ 1 5262
= 12682 12693
spec 65 17 12688
refl 12681
law 12696
subst 12694 6604 70 12695 12697
subst 12683 12684 77 12692 12698
* 5 113
+ 5238 59
= 12700 12701
spec 73 17 4649
spec 12702 5 12703
subst 12680 12681 77 12699 12704
* 12675 1
* 1 12675
= 12706 12707
spec 66 18 1227
spec 12708 1 12709
subst 12677 12678 77 12705 12710
gen 12711
gen 12712
gen 12713
mp 81 12674 12714
intro 12715
* 17 11796
* 17 193
+ 69 12718
= 12717 12719
imp 72 12720
all 12721
* 5 7251
+ 59 12606
= 12723 12724
ind 72
* 17 7219
= 12727 1
= 69 1
+ 59 0
+ 69 0
= 12731 12652
refl 12730
law 12733
subst 12732 0 12606 12621 12734
= 1 12731
add0 59
law 12737
subst 12736 12730 59 12738 12734
subst 12729 12730 12724 12735 12739
= 12727 70
refl 12723
law 12742
subst 12741 7251 1 7255 12743
subst 12728 59 12724 12740 12744
mp 12725 12726 12745
* 112 11810
= 12747 1
* 17 9
s 18
* 112 12750
= 12751 1
+ 68 17
* 112 18
+ 12754 112
= 12755 1
+ 71 17
+ 694 148
+ 12758 112
= 12759 1
+ 70 17
+ 69 12761
+ 148 112
+ 694 12763
+ 694 1
= 12764 12765
* 112 6
= 1 12767
mulS 17 1
law 12769
refl 12718
law 12771
subst 12768 12718 12761 12770 12772
refl 12762
law 12774
subst 12766 12761 12718 12773 12775
+ 12758 1
+ 694 12686
= 12777 12778
+ 5233 5
+ 12780 1
+ 5233 8
= 12781 12782
all 12783
spec 23 69 1227
spec 12784 70 12785
spec 12779 17 12786
subst 12760 12762 12719 12776 12787
= 12755 2980
refl 12753
law 12790
subst 12789 68 71 1227 12791
subst 12756 12757 12719 12788 12792
mulS 17 8
law 12794
subst 12752 12753 12719 12793 12795
= 12747 638
addS 5 1
law 12798
refl 12717
law 12800
subst 12797 11796 9 12799 12801
subst 12748 12749 12719 12796 12802
intro 12803
gen 12804
mp 12722 12746 12805
gen 12806
gen 12807
mp 75 12716 12808
intro 12809
= 12594 10428
imp 65 12811
all 12812
= 12600 48
ind 65
= 12606 1
* 0 5
= 1 12817
spec 49 1 1227
refl 48
law 12820
subst 12818 48 0 12819 12821
subst 12816 0 48 12822 12611
mp 12814 12815 12823
= 12641 1
= 12638 1
+ 64 5
* 6 17
= 1 12828
spec 62 1 1227
spec 61 5 12830
refl 10428
law 12832
subst 12829 10428 12827 12831 12833
= 12638 42
refl 12636
law 12836
subst 12835 59 64 1227 12837
subst 12826 12827 10428 12834 12838
subst 12825 12636 10428 12839 12644
intro 12840
gen 12841
mp 12813 12824 12842
gen 12843
mp 67 12810 12844
intro 12845
* 6 193
+ 12594 193
= 12847 12848
imp 61 12849
all 12850
+ 12600 0
= 10569 12852
ind 61
= 10573 1
+ 12606 0
= 1 12856
add0 12600
law 12858
refl 12852
law 12860
subst 12857 12852 12600 12859 12861
subst 8783 12600 12852 12862 12614
subst 12855 0 12852 12863 10577
mp 12853 12854 12864
* 168 6
= 12866 1
+ 7476 168
= 12868 1
+ 60 6
+ 69 5
+ 12871 168
= 12872 1
+ 60 5
s 12874
+ 12871 17
s 12876
= 12877 1
+ 12636 1
s 12879
+ 12638 5
s 12881
= 12882 1
+ 12636 193
+ 12638 6
= 12885 11798
refl 12884
law 12887
subst 12886 12636 12594 12647 12888
= 1 12885
addS 12636 1
law 12891
subst 12890 12884 12880 12892 12888
subst 12883 12884 12848 12889 12893
= 12877 193
+ 12871 1
+ 12652 5
= 12896 12897
+ 784 1
+ 12765 5
= 12899 12900
all 12901
spec 29 59 1227
spec 12902 1 12903
spec 12898 5 12904
refl 12875
law 12906
subst 12895 12874 12879 12905 12907
subst 12878 12880 12848 12894 12908
addS 60 5
law 12910
subst 12873 12875 12848 12909 12911
= 12868 11802
subst 12913 58 60 1227 10697
subst 12869 12870 12848 12912 12914
mulS 6 1
law 12916
subst 12867 10695 12848 12915 12917
intro 12918
gen 12919
mp 12851 12865 12920
gen 12921
mp 63 12846 12922
intro 12923
* 51 193
= 12925 193
imp 56 12926
all 12927
* 51 0
= 12929 0
ind 56
mul0 51
law 12932
mp 12930 12931 12933
* 51 6
= 12935 1
+ 55 51
+ 343 51
= 12938 1
+ 55 0
s 12940
+ 343 0
s 12942
= 12943 1
s 55
= 344 193
refl 12945
law 12947
subst 12946 55 1 1227 12948
= 12943 193
add0 55
law 12951
refl 12941
law 12953
subst 12950 12940 55 12952 12954
subst 12944 12945 193 12949 12955
addS 55 0
law 12957
subst 12939 12941 193 12956 12958
mulS 51 1
law 12960
subst 12936 12937 193 12959 12961
intro 12962
gen 12963
mp 12928 12934 12964
mp 57 12924 12965
intro 12966
= 1052 1
+ 12600 1
+ 12606 5
= 12970 1
= 12970 13
refl 12969
law 12973
subst 12972 12600 0 12611 12974
subst 12971 2 1 12580 12975
mulS 1 0
law 12977
subst 12968 12969 1 12976 12978
gen 12979
mp 54 12967 12980
intro 12981
* 0 193
= 12983 0
imp 49 12984
all 12985
* 0 0
= 12987 0
ind 49
mul0 0
law 12990
mp 12988 12989 12991
* 0 6
= 12993 1
+ 48 0
+ 12817 0
= 12996 1
add0 48
law 12998
subst 12997 48 0 1227 12999
mulS 0 1
law 13001
subst 12994 12995 0 13000 13002
intro 13003
gen 13004
mp 12986 12992 13005
mp 50 12982 13006
intro 13007
= 113 25
imp 13009 9831
= 128 8
= 127 5
imp 13011 13012
all 13013
spec 40 17 1227
spec 13014 5 13015
spec 13010 1 13016
= 135 1
= 11858 1
spec 14 5 7247
subst 13019 13 8 13020 1227
subst 13018 42 8 13021 11894
mp 36 13017 13022
intro 13023
gen 13024
gen 13025
gen 13026
mp 47 13008 13027
intro 13028
+ 17 193
= 13030 11796
imp 13031 37
imp 38 13032
all 13033
= 7219 7251
imp 13035 104
ind 38
subst 12560 7251 1 7255 1227
subst 2050 7219 1 13038 11815
intro 13039
mp 13036 13037 13040
= 11853 9
inj 25 8
law 13043
+ 112 6
= 13045 1
subst 13046 11796 9 12799 1227
= 1 13045
addS 17 1
law 13049
refl 13030
law 13051
subst 13048 13030 11853 13050 13052
subst 11856 13030 9 13047 13053
mp 13042 13044 13054
mp 36 1227 13055
intro 13056
intro 13057
gen 13058
mp 13034 13041 13059
gen 13060
gen 13061
mp 41 13029 13062
intro 13063
+ 112 18
= 13065 1
+ 12675 5
= 13067 1
+ 4554 1
+ 17 112
+ 13070 1
= 13071 5307
spec 4501 17 4502
spec 13072 1 13073
= 13067 13
spec 2981 5 2982
refl 19
law 13077
subst 13075 18 4554 13076 13078
subst 13068 13069 31 13074 13079
= 1 13067
+ 12675 1
= 13082 5306
spec 5331 5 5332
spec 13083 1 13084
subst 13081 19 20 13085 13078
subst 13066 19 31 13080 13086
gen 13087
gen 13088
gen 13089
mp 35 13064 13090
intro 13091
+ 17 13
+ 135 17
= 1 13094
spec 5331 1 5332
spec 4500 5 13096
refl 26
law 13098
subst 13095 26 13093 13097 13099
= 13065 113
refl 20
law 13102
subst 13101 8 13 4813 13103
subst 13066 13093 26 13100 13104
subst 13068 20 26 13105 13085
gen 13106
gen 13107
gen 13108
mp 30 13092 13109
intro 13110
+ 18 193
+ 17 11796
= 13112 13113
imp 21 13114
all 13115
+ 8 0
+ 5 7251
= 13117 13118
ind 21
+ 18 0
= 13121 1
= 18 25
= 1 7219
refl 7251
law 13125
subst 13124 7251 1 7255 13126
refl 8
law 13128
subst 13123 1 7251 13127 13129
add0 8
law 13131
subst 13122 8 13118 13130 13132
mp 13119 13120 13133
+ 12675 6
= 13135 1
s 19
s 13067
= 13138 1
s 20
s 13065
= 13141 1
+ 17 9
+ 112 12750
= 13144 113
= 1 11810
subst 13146 11796 9 12799 11826
refl 13143
law 13148
subst 13145 9 11796 13147 13149
= 1 13144
addS 17 8
law 13152
subst 13151 13143 13140 13153 13149
subst 13142 13143 13113 13150 13154
= 13138 193
refl 13137
law 13157
subst 13156 19 20 1227 13158
subst 13139 13140 13113 13155 13159
addS 18 1
law 13161
subst 13136 13137 13113 13160 13162
intro 13163
gen 13164
mp 13116 13134 13165
gen 13166
gen 13167
mp 24 13111 13168
intro 13169
= 11796 7189
imp 14 13171
all 13172
= 7251 2
ind 14
+ 0 5
= 1 13176
refl 2
law 13178
subst 13177 2 1 12580 13179
subst 12558 1 2 13180 7255
mp 13174 13175 13181
= 12750 1
s 13
= 1 7192
spec 11 1 1227
spec 10 5 13186
subst 13185 7189 13184 13187 7267
= 12750 193
refl 9
law 13190
subst 13189 8 13 1227 13191
subst 13183 13184 7189 13188 13192
subst 11811 9 7189 13193 12799
intro 13194
gen 13195
mp 13173 13182 13196
gen 13197
mp 16 13170 13198
intro 13199
+ 6 193
s 11796
= 13201 13202
imp 10 13203
all 13204
+ 193 0
= 13206 7252
ind 10
+ 6 0
= 13209 1
subst 11747 1 7251 13127 11772
add0 193
law 13212
subst 13210 193 7252 13211 13213
mp 13207 13208 13214
+ 168 6
= 13216 1
s 7
s 7195
= 13219 1
s 9
s 12750
= 13222 193
refl 13221
law 13224
subst 13223 9 11796 13147 13225
= 13219 193
refl 13218
law 13228
subst 13227 7 9 1227 13229
subst 13220 13221 13202 13226 13230
addS 6 1
law 13232
subst 13217 13218 13202 13231 13233
intro 13234
gen 13235
mp 13205 13215 13236
gen 13237
mp 12 13200 13238
intro 13239
+ 0 193
= 13241 193
imp 3 13242
all 13243
+ 0 0
= 13245 0
ind 3
add0 0
law 13248
mp 13246 13247 13249
+ 0 6
= 13251 1
s 2
s 13176
= 13254 193
refl 13253
law 13256
subst 13255 2 1 1227 13257
addS 0 1
law 13259
subst 13252 13253 193 13258 13260
intro 13261
gen 13262
mp 13244 13250 13263
mp 4 13240 13264"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 1 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 5 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * (Nat.succ 0))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ 0)))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * (Nat.succ 0))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ 0)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (n1 = (Nat.succ 0))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Peanlib.Checked.norm_one_pow

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace Peanlib.Checked.norm_one_pow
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

end Peanlib.Checked.norm_one_pow

namespace Peanlib.Checked.norm_one_pow
open Peanlib.Compare

theorem equivalent :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * (Nat.succ 0))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ 0)))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))))) ↔
    (∀ a0 : Nat, ((1 ^ a0) = 1)) :=
  (forall_congr' (fun a0 : Nat => (by
    constructor
    · intro source
      exact Iff.rfl.mp (source (1 ^ a0) ((nPowerIff Peanlib.Checked.power_total.exportedNegative 1 a0 (1 ^ a0)).mpr rfl))
    · intro source g0 hg0
      have eg0 := (nPowerIff Peanlib.Checked.power_total.exportedNegative 1 a0 g0).mp hg0
      subst g0
      exact Iff.rfl.mpr source)))

theorem original : (∀ a0 : Nat, ((1 ^ a0) = 1)) :=
  equivalent.mp exportedNegative

open Lean in
run_cmd do
  for n in [``equivalent, ``original] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms in {n} = {deps}"

end Peanlib.Checked.norm_one_pow


namespace Peanlib.Checked.norm_zero_pow
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
s 25
= 24 26
imp 27 9
all 28
imp 29 9
s 5
+ 31 3
v n3
* 23 33
s 34
= 32 35
imp 36 9
all 37
imp 38 9
v n4
* 3 35
+ 41 5
= 40 42
imp 43 9
all 44
imp 45 9
imp 46 9
imp 39 47
imp 48 9
* 5 0
s 50
+ 51 3
s 23
* 53 33
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 40 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 49 68
imp 30 69
all 70
all 71
s 33
+ 73 3
s 40
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 33
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 72 92
imp 93 9
imp 94 9
imp 22 95
imp 96 9
imp 97 9
all 98
imp 99 9
imp 100 9
all 101
imp 102 9
= 3 0
imp 103 104
all 105
all 106"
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
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 8 6
imp 86 76
all 87
imp 88 76
all 89
= 5 1
= 25 5
imp 92 76
all 93
imp 94 76
imp 91 95
all 96
all 97
v n3
+ 99 1
= 100 17
imp 101 76
all 102
imp 103 76
= 100 5
imp 105 76
all 106
imp 107 76
imp 95 108
imp 104 109
all 110
all 111
all 112
v n4
+ 114 1
= 115 99
imp 116 76
all 117
imp 118 76
+ 114 17
+ 120 1
+ 99 5
= 121 122
imp 123 76
all 124
imp 125 76
imp 95 126
imp 119 127
all 128
all 129
all 130
all 131
* 114 17
+ 133 1
* 99 5
= 134 135
imp 136 76
all 137
imp 138 76
imp 95 139
imp 119 140
all 141
all 142
all 143
all 144
s 17
+ 146 1
= 147 6
imp 148 76
all 149
imp 150 76
imp 95 151
all 152
all 153
= 7 5
imp 155 76
all 156
imp 157 76
imp 158 76
all 159
= 1 0
imp 161 76
s 1
= 5 163
imp 164 76
all 165
imp 166 76
imp 162 167
all 168
imp 95 76
= 8 17
imp 171 76
all 172
imp 173 76
imp 170 174
all 175
all 176
imp 91 76
= 147 5
imp 179 76
all 180
imp 181 76
imp 178 182
imp 95 183
all 184
all 185
imp 174 91
imp 95 187
all 188
all 189
s 0
+ 191 1
= 192 6
imp 193 76
all 194
imp 195 76
all 196
s 99
= 7 198
imp 199 76
all 200
imp 201 76
* 198 1
+ 203 5
= 204 17
imp 205 76
all 206
imp 207 76
imp 208 76
imp 202 209
imp 210 76
imp 211 76
all 212
imp 213 76
all 214
all 215
* 146 99
s 217
= 7 218
imp 219 76
all 220
imp 221 76
* 218 1
+ 223 5
= 224 114
imp 225 76
all 226
imp 227 76
imp 228 76
imp 222 229
imp 230 76
* 1 218
+ 232 5
= 114 233
imp 234 76
all 235
imp 236 76
imp 237 76
imp 222 238
imp 239 76
imp 231 240
all 241
all 242
all 243
all 244
imp 240 76
all 246
imp 247 76
all 248
all 249
all 250
= 7 17
imp 252 76
all 253
imp 254 76
imp 170 255
all 256
all 257
s 114
+ 259 1
v n5
s 261
= 260 262
imp 263 76
all 264
imp 265 76
* 259 5
+ 267 99
= 268 261
* 259 1
+ 270 17
= 271 261
imp 272 174
imp 269 273
imp 266 274
all 275
all 276
all 277
all 278
all 279
all 280
= 147 198
imp 282 76
all 283
imp 284 76
+ 203 17
= 286 114
imp 287 76
all 288
imp 289 76
imp 290 76
imp 285 291
imp 292 76
= 204 114
imp 294 76
all 295
imp 296 76
imp 297 76
imp 202 298
imp 299 76
imp 300 91
imp 293 301
all 302
all 303
all 304
all 305
imp 240 231
all 307
all 308
all 309
all 310
* 198 114
s 312
= 147 313
imp 314 76
all 315
imp 316 76
* 1 313
+ 318 17
= 261 319
imp 320 76
all 321
imp 322 76
imp 323 76
imp 317 324
imp 325 76
= 7 313
imp 327 76
all 328
imp 329 76
+ 318 5
= 261 331
imp 332 76
all 333
imp 334 76
imp 335 76
imp 330 336
imp 337 76
imp 338 91
imp 326 339
all 340
all 341
all 342
all 343
all 344
s 191
+ 346 1
* 191 5
s 348
= 347 349
imp 350 76
all 351
imp 352 76
* 1 349
+ 354 191
= 17 355
imp 356 76
all 357
imp 358 76
imp 359 76
imp 353 360
imp 361 76
v n6
s 363
= 147 364
imp 365 76
all 366
imp 367 76
v n7
* 5 369
s 370
+ 371 1
s 146
* 373 99
s 374
= 372 375
imp 376 76
all 377
imp 378 76
* 1 375
+ 380 370
= 114 381
imp 382 76
all 383
imp 384 76
imp 385 76
imp 379 386
imp 387 76
imp 240 388
imp 368 389
all 390
all 391
+ 198 1
s 259
* 394 5
s 395
= 393 396
imp 397 76
all 398
imp 399 76
* 1 396
+ 401 99
= 17 402
imp 403 76
all 404
imp 405 76
imp 406 76
imp 400 407
imp 408 76
imp 409 76
imp 392 410
imp 411 76
imp 412 76
imp 362 413
imp 414 76
imp 415 76
all 416
imp 417 76
imp 418 76
all 419
imp 420 76
= 147 369
imp 422 76
all 423
imp 424 76
v n8
* 5 426
s 427
+ 428 1
= 429 375
imp 430 76
all 431
imp 432 76
+ 380 427
= 114 434
imp 435 76
all 436
imp 437 76
imp 438 76
imp 433 439
imp 440 76
imp 240 441
imp 425 442
all 443
all 444
* 262 5
s 446
= 393 447
imp 448 76
all 449
imp 450 76
* 1 447
+ 452 99
= 17 453
imp 454 76
all 455
imp 456 76
imp 457 76
imp 451 458
imp 459 76
imp 460 76
imp 445 461
imp 462 76
imp 463 76
imp 362 464
imp 465 76
imp 466 76
all 467
imp 468 76
imp 469 76
all 470
imp 471 76
* 1 99
= 5 473
imp 474 76
imp 472 475
imp 476 76
imp 477 76
all 478
imp 479 76
imp 421 480
all 481
all 482
all 483
* 5 0
s 485
+ 486 1
= 487 375
imp 488 76
all 489
imp 490 76
+ 380 485
= 114 492
imp 493 76
all 494
imp 495 76
imp 496 76
imp 491 497
imp 498 76
imp 240 499
imp 368 500
all 501
all 502
imp 503 410
imp 504 76
imp 505 76
imp 362 506
imp 507 76
imp 508 76
all 509
imp 510 76
imp 511 76
all 512
imp 513 76
imp 514 161
all 515
all 516
s 369
= 147 518
imp 519 76
all 520
imp 521 76
imp 522 500
all 523
all 524
s 262
* 526 5
s 527
= 393 528
imp 529 76
all 530
imp 531 76
* 1 528
+ 533 99
= 17 534
imp 535 76
all 536
imp 537 76
imp 538 76
imp 532 539
imp 540 76
imp 541 76
imp 525 542
imp 543 76
imp 544 76
imp 362 545
imp 546 76
imp 547 76
all 548
imp 549 76
imp 550 76
all 551
imp 552 76
imp 553 161
hyp
spec 516 5 555
spec 554 1 556
mp 514 557 555
intro 558
gen 559
gen 560
intro 561
imp 425 500
all 563
all 564
imp 565 461
imp 566 76
imp 567 76
imp 362 568
imp 569 76
imp 570 76
all 571
imp 572 76
imp 573 76
all 574
imp 575 76
* 1 0
= 5 577
imp 578 76
imp 576 579
imp 580 76
imp 581 76
all 582
= 147 426
imp 584 76
all 585
imp 586 76
imp 587 500
all 588
all 589
* 364 5
s 591
= 393 592
imp 593 76
all 594
imp 595 76
* 1 592
+ 597 99
= 17 598
imp 599 76
all 600
imp 601 76
imp 602 76
imp 596 603
imp 604 76
imp 605 76
imp 590 606
imp 607 76
imp 608 76
imp 362 609
imp 610 76
imp 611 76
all 612
imp 613 76
imp 614 76
all 615
imp 616 76
imp 617 579
imp 618 76
imp 619 76
all 620
imp 621 76
imp 553 622
imp 583 76
imp 514 624
all 625
spec 483 0 555
spec 626 5 627
spec 623 1 628
mp 514 629 555
= 5 0
= 17 1
mul0 1
law 633
subst 632 577 0 634 555
intro 635
mp 578 555 555
intro 637
intro 638
mp 580 555 639
intro 640
dne 641
mp 578 636 642
intro 643
mp 576 555 555
intro 645
intro 646
mp 580 555 647
intro 648
dne 649
mp 576 644 650
intro 651
mp 581 652 555
mp 631 555 653
intro 654
gen 655
mp 583 630 656
intro 657
dne 658
intro 659
gen 660
gen 661
mp 517 562 662
intro 663
v n9
* 5 665
s 666
+ 667 1
= 668 375
imp 669 76
all 670
imp 671 76
+ 380 666
= 114 673
imp 674 76
all 675
imp 676 76
imp 677 76
imp 672 678
imp 679 76
imp 240 680
imp 587 681
all 682
all 683
imp 684 606
imp 685 76
imp 686 76
imp 362 687
imp 688 76
imp 689 76
all 690
imp 691 76
imp 692 76
all 693
imp 694 76
* 1 114
= 17 696
imp 697 76
imp 695 698
imp 699 76
imp 700 76
all 701
imp 702 76
= 147 665
imp 704 76
all 705
imp 706 76
v n10
* 5 708
s 709
+ 710 1
= 711 375
imp 712 76
all 713
imp 714 76
+ 380 709
= 114 716
imp 717 76
all 718
imp 719 76
imp 720 76
imp 715 721
imp 722 76
imp 240 723
imp 707 724
all 725
all 726
* 518 5
s 728
= 393 729
imp 730 76
all 731
imp 732 76
* 1 729
+ 734 99
= 17 735
imp 736 76
all 737
imp 738 76
imp 739 76
imp 733 740
imp 741 76
imp 742 76
imp 727 743
imp 744 76
imp 745 76
imp 362 746
imp 747 76
imp 748 76
all 749
imp 750 76
imp 751 76
all 752
imp 753 76
* 1 261
= 99 755
imp 756 76
imp 754 757
imp 758 76
imp 759 76
all 760
imp 761 76
* 262 17
s 763
= 7 764
imp 765 76
all 766
imp 767 76
* 1 764
+ 769 5
= 99 770
imp 771 76
all 772
imp 773 76
imp 774 76
imp 768 775
imp 776 76
imp 777 76
all 778
= 261 233
imp 780 76
all 781
imp 782 76
imp 783 76
imp 222 784
imp 785 76
imp 786 76
all 787
imp 788 76
all 789
spec 250 5 555
spec 790 1 791
spec 248 99 792
= 147 708
imp 794 76
all 795
imp 796 76
v n11
* 5 798
s 799
+ 800 1
= 801 375
imp 802 76
all 803
imp 804 76
+ 380 799
= 114 806
imp 807 76
all 808
imp 809 76
imp 810 76
imp 805 811
imp 812 76
imp 240 813
imp 797 814
all 815
all 816
s 426
* 818 5
s 819
= 393 820
imp 821 76
all 822
imp 823 76
* 1 820
+ 825 99
= 17 826
imp 827 76
all 828
imp 829 76
imp 830 76
imp 824 831
imp 832 76
imp 833 76
imp 817 834
imp 835 76
imp 836 76
imp 362 837
imp 838 76
imp 839 76
all 840
imp 841 76
imp 842 76
all 843
imp 844 76
* 1 363
= 114 846
imp 847 76
imp 845 848
imp 849 76
imp 850 76
all 851
imp 852 76
spec 851 1 555
= 114 355
imp 855 76
all 856
imp 857 76
imp 858 76
imp 353 859
imp 860 76
= 363 233
imp 862 76
all 863
imp 864 76
imp 865 76
imp 222 866
imp 867 76
= 363 673
imp 869 76
all 870
imp 871 76
imp 872 76
imp 672 873
imp 874 76
imp 868 875
imp 587 876
all 877
all 878
= 147 592
imp 880 76
all 881
imp 882 76
+ 597 17
= 114 884
imp 885 76
all 886
imp 887 76
imp 888 76
imp 883 889
imp 890 76
imp 891 76
imp 879 892
imp 893 76
imp 894 76
imp 861 895
imp 896 76
imp 897 76
all 898
imp 899 76
spec 752 17 555
* 191 17
s 902
= 347 903
imp 904 76
all 905
imp 906 76
* 1 903
+ 908 191
= 99 909
imp 910 76
all 911
imp 912 76
imp 913 76
imp 907 914
imp 915 76
* 146 114
s 917
= 7 918
imp 919 76
all 920
imp 921 76
* 1 918
+ 923 5
= 261 924
imp 925 76
all 926
imp 927 76
imp 928 76
imp 922 929
imp 930 76
* 373 114
s 932
= 429 933
imp 934 76
all 935
imp 936 76
* 1 933
+ 938 427
= 261 939
imp 940 76
all 941
imp 942 76
imp 943 76
imp 937 944
imp 945 76
imp 931 946
imp 425 947
all 948
all 949
imp 950 778
imp 951 76
imp 952 76
imp 916 953
imp 954 76
spec 898 5 555
mp 916 555 555
= 393 818
imp 958 76
all 959
imp 960 76
* 198 261
s 962
= 7 963
imp 964 76
all 965
imp 966 76
* 1 963
+ 968 5
= 363 969
imp 970 76
all 971
imp 972 76
imp 973 76
imp 967 974
imp 975 76
s 198
* 977 261
s 978
= 668 979
imp 980 76
all 981
imp 982 76
* 1 979
+ 984 666
= 363 985
imp 986 76
all 987
imp 988 76
imp 989 76
imp 983 990
imp 991 76
imp 976 992
imp 961 993
s 665
= 147 995
imp 996 76
all 997
imp 998 76
* 146 363
s 1000
= 7 1001
imp 1002 76
all 1003
imp 1004 76
* 1 1001
+ 1006 5
= 369 1007
imp 1008 76
all 1009
imp 1010 76
imp 1011 76
imp 1005 1012
imp 1013 76
* 373 363
s 1015
= 711 1016
imp 1017 76
all 1018
imp 1019 76
* 1 1016
+ 1021 709
= 369 1022
imp 1023 76
all 1024
imp 1025 76
imp 1026 76
imp 1020 1027
imp 1028 76
imp 1014 1029
imp 999 1030
all 1031
spec 1032 5 555
spec 994 1 1033
+ 369 1
= 1035 518
imp 1036 76
all 1037
imp 1038 76
= 393 426
imp 1040 76
all 1041
imp 1042 76
+ 426 1
= 1044 5
imp 1045 76
all 1046
imp 1047 76
= 393 5
imp 1049 76
all 1050
imp 1051 76
imp 1048 1052
imp 1043 1053
= 260 17
imp 1055 76
all 1056
imp 1057 76
= 260 5
imp 1059 76
all 1060
imp 1061 76
imp 95 1062
imp 1058 1063
all 1064
spec 112 6 555
spec 1065 363 1066
spec 1054 364 1067
mp 425 1068 555
spec 89 363 555
mp 1039 1069 1070
mp 522 1034 1071
mp 931 1072 555
intro 1073
intro 1074
gen 1075
gen 1076
mp 950 555 1077
mp 777 1078 555
intro 1079
mp 952 957 1080
intro 1081
mp 955 956 1082
intro 1083
mp 900 901 1084
intro 1085
mp 754 555 1086
* 5 363
s 1088
+ 1089 1
* 526 17
s 1091
= 1090 1092
imp 1093 76
all 1094
imp 1095 76
* 1 1092
+ 1097 1088
= 99 1098
imp 1099 76
all 1100
imp 1101 76
imp 1102 76
imp 1096 1103
imp 1104 76
= 260 1092
imp 1106 76
all 1107
imp 1108 76
+ 1097 114
= 99 1110
imp 1111 76
all 1112
imp 1113 76
imp 1114 76
imp 1109 1115
imp 1116 76
+ 262 1
s 364
* 1119 99
s 1120
= 1118 1121
imp 1122 76
all 1123
imp 1124 76
* 1 1121
+ 1126 261
= 114 1127
imp 1128 76
all 1129
imp 1130 76
imp 1131 76
imp 1125 1132
imp 1133 76
= 7 1121
imp 1135 76
all 1136
imp 1137 76
+ 1126 5
= 114 1139
imp 1140 76
all 1141
imp 1142 76
imp 1143 76
imp 1138 1144
imp 1145 76
= 114 1
imp 1146 1147
imp 1134 1148
s 518
* 1150 114
s 1151
= 147 1152
imp 1153 76
all 1154
imp 1155 76
* 1 1152
+ 1157 17
= 261 1158
imp 1159 76
all 1160
imp 1161 76
imp 1162 76
imp 1156 1163
imp 1164 76
= 7 1152
imp 1166 76
all 1167
imp 1168 76
+ 1157 5
= 261 1170
imp 1171 76
all 1172
imp 1173 76
imp 1174 76
imp 1169 1175
imp 1176 76
imp 1177 91
imp 1165 1178
all 1179
= 147 963
imp 1181 76
all 1182
imp 1183 76
+ 968 17
= 363 1185
imp 1186 76
all 1187
imp 1188 76
imp 1189 76
imp 1184 1190
imp 1191 76
imp 976 91
imp 1192 1193
all 1194
all 1195
= 369 319
imp 1197 76
all 1198
imp 1199 76
imp 1200 76
imp 317 1201
imp 1202 76
= 369 331
imp 1204 76
all 1205
imp 1206 76
imp 1207 76
imp 330 1208
imp 1209 76
imp 1210 91
imp 1203 1211
all 1212
all 1213
all 1214
spec 344 17 555
spec 1215 5 1216
spec 1196 259 1217
spec 1180 99 1218
spec 1149 755 1219
mp 1117 1220 555
= 1118 262
imp 1222 76
all 1223
imp 1224 76
+ 364 1
= 1226 364
imp 1227 76
all 1228
imp 1229 76
* 364 99
s 1231
= 7 1232
imp 1233 76
all 1234
imp 1235 76
* 1 1232
+ 1237 5
= 114 1238
imp 1239 76
all 1240
imp 1241 76
imp 1242 76
imp 1236 1243
imp 1244 76
= 372 1121
imp 1246 76
all 1247
imp 1248 76
+ 1126 370
= 114 1250
imp 1251 76
all 1252
imp 1253 76
imp 1254 76
imp 1249 1255
imp 1256 76
imp 1245 1257
imp 1230 1258
imp 522 947
all 1260
spec 1261 114 555
spec 1259 1 1262
spec 79 259 555
mp 1225 1263 1264
mp 777 1265 555
mp 1105 1221 1266
mp 756 1087 1267
intro 1268
mp 759 854 1269
intro 1270
mp 853 555 1271
intro 1272
gen 1273
mp 779 793 1274
intro 1275
dne 1276
intro 1277
mp 409 555 555
intro 1279
intro 1280
mp 411 555 1281
intro 1282
dne 1283
mp 409 1278 1284
intro 1285
mp 392 555 555
intro 1287
intro 1288
mp 411 555 1289
intro 1290
dne 1291
mp 392 1286 1292
intro 1293
mp 412 555 555
intro 1295
intro 1296
mp 414 555 1297
intro 1298
dne 1299
mp 412 1294 1300
intro 1301
mp 362 555 555
intro 1303
intro 1304
mp 414 555 1305
intro 1306
dne 1307
mp 362 1302 1308
intro 1309
mp 415 1310 555
mp 762 555 1311
intro 1312
gen 1313
mp 417 555 1314
intro 1315
dne 1316
mp 703 555 1317
intro 1318
gen 1319
mp 420 555 1320
intro 1321
dne 1322
intro 1323
gen 1324
gen 1325
gen 1326
mp 484 664 1327
intro 1328
* 313 1
+ 1330 5
= 1331 261
imp 1332 76
all 1333
imp 1334 76
imp 1335 76
imp 330 1336
imp 1337 76
+ 1330 17
= 1339 261
imp 1340 76
all 1341
imp 1342 76
imp 1343 76
imp 317 1344
imp 1345 76
* 259 261
s 1347
= 393 1348
imp 1349 76
all 1350
imp 1351 76
* 1348 1
+ 1353 99
= 1354 363
imp 1355 76
all 1356
imp 1357 76
imp 1358 76
imp 1352 1359
imp 1360 76
= 7 1348
imp 1362 76
all 1363
imp 1364 76
+ 1353 5
= 1366 363
imp 1367 76
all 1368
imp 1369 76
imp 1370 76
imp 1365 1371
imp 1372 76
imp 1373 632
imp 1361 1374
* 262 363
s 1376
= 147 1377
imp 1378 76
all 1379
imp 1380 76
* 1377 1
+ 1382 17
= 1383 369
imp 1384 76
all 1385
imp 1386 76
imp 1387 76
imp 1381 1388
imp 1389 76
= 7 1377
imp 1391 76
all 1392
imp 1393 76
+ 1382 5
= 1395 369
imp 1396 76
all 1397
imp 1398 76
imp 1399 76
imp 1394 1400
imp 1401 76
imp 1402 91
imp 1390 1403
all 1404
= 286 426
imp 1406 76
all 1407
imp 1408 76
imp 1409 76
imp 285 1410
imp 1411 76
= 204 426
imp 1413 76
all 1414
imp 1415 76
imp 1416 76
imp 202 1417
imp 1418 76
imp 1419 91
imp 1412 1420
all 1421
all 1422
spec 305 114 555
spec 1423 217 1424
spec 1405 5 1425
spec 1375 1 1426
* 1 1348
+ 1428 5
= 363 1429
imp 1430 76
all 1431
imp 1432 76
imp 1433 76
imp 1365 1434
imp 1435 76
imp 1436 1373
* 1001 1
+ 1438 5
= 1439 369
imp 1440 76
all 1441
imp 1442 76
imp 1443 76
imp 1005 1444
imp 1445 76
imp 1014 1446
all 1447
= 426 233
imp 1449 76
all 1450
imp 1451 76
imp 1452 76
imp 222 1453
imp 1454 76
= 224 426
imp 1456 76
all 1457
imp 1458 76
imp 1459 76
imp 222 1460
imp 1461 76
imp 1455 1462
all 1463
all 1464
spec 310 114 555
spec 1465 99 1466
spec 1448 17 1467
spec 1437 5 1468
mp 326 1469 555
mp 1346 1427 1470
spec 1437 1 1468
mp 338 1472 555
mp 1338 1471 1473
intro 1474
intro 1475
gen 1476
gen 1477
gen 1478
gen 1479
gen 1480
mp 345 1329 1481
intro 1482
mp 222 555 555
intro 1484
intro 1485
mp 239 555 1486
intro 1487
dne 1488
mp 222 555 1489
mp 237 555 555
intro 1491
intro 1492
mp 239 555 1493
intro 1494
dne 1495
spec 1341 1 555
* 313 5
+ 1498 17
= 1499 1
= 1 261
refl 114
law 1502
subst 1501 114 233 555 1503
= 1499 42
= 1330 318
spec 59 218 555
spec 1506 1 1507
refl 224
law 1509
subst 1505 223 232 1508 1510
subst 1500 233 114 1504 1511
mp 225 1497 1512
intro 1513
mp 1343 555 1514
intro 1515
gen 1516
mp 236 1496 1517
intro 1518
dne 1519
mp 228 1490 1520
intro 1521
intro 1522
gen 1523
gen 1524
gen 1525
gen 1526
mp 311 1483 1527
intro 1528
imp 272 76
all 1530
= 99 17
+ 267 17
= 268 1533
+ 1 114
+ 1 99
= 1535 1536
= 114 99
imp 1537 1538
+ 1 261
= 1540 13
= 261 5
imp 1541 1542
all 1543
spec 46 99 555
spec 1544 17 1545
spec 1539 267 1546
+ 763 114
= 1548 1
= 363 1
* 262 1
+ 1551 99
+ 763 99
= 1552 1553
= 1 5
= 1 17
= 8 99
imp 1557 76
all 1558
imp 1559 76
imp 1560 632
imp 108 1561
spec 189 5 555
spec 1562 1 1563
= 393 262
imp 1565 76
all 1566
imp 1567 76
= 260 364
imp 1569 76
all 1570
imp 1571 76
+ 446 99
= 1573 363
+ 1551 114
= 1575 363
imp 1576 174
imp 1574 1577
imp 1572 1578
= 1118 518
imp 1580 76
all 1581
imp 1582 76
+ 591 114
= 1584 369
* 364 1
+ 1586 261
= 1587 369
imp 1588 174
imp 1585 1589
imp 1583 1590
all 1591
= 1226 818
imp 1593 76
all 1594
imp 1595 76
+ 728 261
= 1597 426
* 518 1
+ 1599 17
= 1600 426
imp 1601 174
imp 1598 1602
imp 1596 1603
all 1604
all 1605
= 260 995
imp 1607 76
all 1608
imp 1609 76
+ 819 99
= 1611 665
* 818 1
+ 1613 17
= 1614 665
imp 1615 174
imp 1612 1616
imp 1610 1617
all 1618
all 1619
all 1620
= 268 708
= 271 708
imp 1623 174
imp 1622 1624
imp 266 1625
all 1626
all 1627
all 1628
all 1629
spec 280 261 555
spec 1630 114 1631
spec 1621 17 1632
spec 1606 99 1633
spec 1592 1 1634
spec 1579 5 1635
mp 1568 1636 555
mp 272 1637 555
mp 269 1638 555
mp 95 1564 1639
= 1118 364
imp 1641 76
all 1642
imp 1643 76
= 1548 363
= 1552 363
imp 1646 1560
imp 1645 1647
imp 1644 1648
= 1226 518
imp 1650 76
all 1651
imp 1652 76
+ 591 261
= 1654 369
+ 1586 114
= 1656 369
imp 1657 174
imp 1655 1658
imp 1653 1659
all 1660
+ 518 1
= 1662 818
imp 1663 76
all 1664
imp 1665 76
+ 728 363
= 1667 426
imp 1668 1602
imp 1666 1669
all 1670
all 1671
spec 1621 99 1632
spec 1672 17 1673
spec 1661 5 1674
spec 1649 1 1675
mp 266 1676 555
mp 269 1677 555
mp 272 1678 555
mp 174 1640 1679
refl 5
law 1681
subst 1556 5 1 1680 1682
refl 1
law 1684
subst 1555 1 5 1683 1685
refl 1533
law 1687
subst 1554 5 1 1686 1688
= 1 1573
refl 271
law 1691
subst 1690 271 261 555 1692
subst 1550 271 1533 1689 1693
subst 1549 261 1533 1694 555
mp 1534 1547 1695
mp 1532 555 1696
intro 1697
gen 1698
mp 1531 555 1699
intro 1700
dne 1701
mp 37 555 1702
intro 1703
gen 1704
mp 289 555 1705
intro 1706
dne 1707
intro 1708
mp 297 555 555
intro 1710
intro 1711
mp 299 555 1712
intro 1713
dne 1714
mp 297 1709 1715
intro 1716
mp 202 555 555
intro 1718
intro 1719
mp 299 555 1720
intro 1721
dne 1722
mp 202 1717 1723
intro 1724
mp 300 1725 555
intro 1726
mp 290 555 555
intro 1728
intro 1729
mp 292 555 1730
intro 1731
dne 1732
mp 290 1727 1733
intro 1734
mp 285 555 555
intro 1736
intro 1737
mp 292 555 1738
intro 1739
dne 1740
mp 285 1735 1741
intro 1742
mp 293 1743 555
intro 1744
intro 1745
gen 1746
gen 1747
gen 1748
gen 1749
mp 306 1529 1750
intro 1751
s 1548
+ 1753 1
= 1754 1548
imp 1755 76
all 1756
imp 1757 76
spec 159 268 555
+ 1573 1
= 1760 1548
imp 1761 76
all 1762
imp 1763 76
= 1754 1573
imp 1765 76
all 1766
imp 1767 76
+ 1231 261
s 1769
+ 1770 1
* 364 17
+ 1772 114
= 1771 1773
imp 1774 76
all 1775
imp 1776 76
+ 1773 1
= 1778 5
imp 1779 76
all 1780
imp 1781 76
= 1771 5
imp 1783 76
all 1784
imp 1785 76
imp 1782 1786
imp 1777 1787
* 518 114
+ 1789 363
s 1790
+ 1791 1
= 1792 17
imp 1793 76
all 1794
imp 1795 76
= 1792 5
imp 1797 76
all 1798
imp 1799 76
imp 95 1800
imp 1796 1801
all 1802
s 268
spec 112 1804 555
spec 1803 271 1805
spec 1788 268 1806
+ 763 262
+ 1808 1
= 1809 1573
imp 1810 76
all 1811
imp 1812 76
= 1754 1808
imp 1814 76
all 1815
imp 1816 76
+ 1231 364
= 1771 1818
imp 1819 76
all 1820
imp 1821 76
+ 1818 1
= 1823 5
imp 1824 76
all 1825
imp 1826 76
imp 1827 1786
imp 1822 1828
+ 267 259
spec 1803 1830 1805
spec 1829 271 1831
+ 763 259
+ 1833 1
= 1834 1808
imp 1835 76
all 1836
imp 1837 76
= 1754 1833
imp 1839 76
all 1840
imp 1841 76
+ 1231 262
= 1771 1843
imp 1844 76
all 1845
imp 1846 76
+ 1843 1
= 1848 5
imp 1849 76
all 1850
imp 1851 76
imp 1852 1786
imp 1847 1853
+ 267 198
spec 1803 1855 1805
spec 1854 1830 1856
= 1804 1855
= 1753 1
imp 1859 1786
spec 97 1804 555
spec 1860 1855 1861
= 1 1833
addS 267 99
law 1864
refl 1855
law 1866
subst 1863 1855 1804 1865 1867
mp 1858 1862 1868
mp 1842 1857 1869
+ 763 1
= 1871 763
imp 1872 76
all 1873
imp 1874 76
+ 1231 1
= 1876 1231
imp 1877 76
all 1878
imp 1879 76
= 1118 5
imp 1881 76
all 1882
imp 1883 76
+ 1231 5
= 1848 1885
imp 1886 76
all 1887
imp 1888 76
imp 1884 1889
imp 1880 1890
+ 1789 1
= 1892 1789
imp 1893 76
all 1894
imp 1895 76
+ 1789 17
+ 1897 1
+ 1789 5
= 1898 1899
imp 1900 76
all 1901
imp 1902 76
imp 95 1903
imp 1896 1904
all 1905
* 818 261
+ 1907 1
= 1908 99
imp 1909 76
all 1910
imp 1911 76
+ 1907 17
+ 1913 1
= 1914 122
imp 1915 76
all 1916
imp 1917 76
imp 95 1918
imp 1912 1919
all 1920
all 1921
spec 131 267 555
spec 1922 267 1923
spec 1906 198 1924
spec 1891 259 1925
spec 79 267 555
mp 1875 1926 1927
mp 266 1928 555
mp 1838 1870 1929
mp 1817 1832 1930
+ 446 1
= 1932 1573
imp 1933 76
all 1934
imp 1935 76
= 1809 446
imp 1937 76
all 1938
imp 1939 76
= 1823 1772
imp 1941 76
all 1942
imp 1943 76
+ 1772 1
= 1945 5
imp 1946 76
all 1947
imp 1948 76
imp 1949 1827
imp 1944 1950
+ 1789 518
+ 1952 1
= 1953 17
imp 1954 76
all 1955
imp 1956 76
= 1953 5
imp 1958 76
all 1959
imp 1960 76
imp 95 1961
imp 1957 1962
all 1963
spec 112 1830 555
spec 1964 270 1965
spec 1951 271 1966
* 262 146
+ 1968 1
= 1969 446
imp 1970 76
all 1971
imp 1972 76
= 1809 1968
imp 1974 76
all 1975
imp 1976 76
* 364 198
= 1823 1978
imp 1979 76
all 1980
imp 1981 76
+ 1978 1
= 1983 5
imp 1984 76
all 1985
imp 1986 76
imp 1987 1827
imp 1982 1988
* 259 6
spec 1964 1990 1965
spec 1989 270 1991
= 1830 1990
= 1808 1
imp 1994 1827
spec 97 1830 555
spec 1995 1990 1996
= 1 1968
mulS 259 5
law 1999
refl 1990
law 2001
subst 1998 1990 1830 2000 2002
mp 1993 1997 2003
mp 1977 1992 2004
= 1983 591
imp 2006 76
all 2007
imp 2008 76
imp 1052 2009
imp 1230 2010
= 1662 518
imp 2012 76
all 2013
imp 2014 76
* 518 17
+ 2016 1
= 2017 728
imp 2018 76
all 2019
imp 2020 76
imp 95 2021
imp 2015 2022
all 2023
+ 818 1
= 2025 99
imp 2026 76
all 2027
imp 2028 76
* 818 17
+ 2030 1
= 2031 135
imp 2032 76
all 2033
imp 2034 76
imp 95 2035
imp 2029 2036
all 2037
all 2038
spec 144 259 555
spec 2039 259 2040
spec 2024 6 2041
spec 2011 1 2042
mp 1225 2043 1264
mp 182 2044 555
mp 1973 2005 2045
mp 1940 1967 2046
= 271 271
spec 1934 17 555
mp 2048 2049 1692
intro 2050
mp 1936 2047 2051
mp 1813 1931 2052
mp 1768 1807 2053
= 271 268
= 1573 1
imp 2056 1782
spec 97 271 555
spec 2057 268 2058
= 1 1548
refl 268
law 2061
subst 2060 268 261 555 2062
subst 2056 261 268 2063 555
mp 2055 2059 2064
mp 1764 2054 2065
mp 1758 1759 2066
intro 2067
imp 174 76
spec 257 1 555
spec 256 5 2070
mp 2069 2071 555
mp 182 2068 2072
intro 2073
dne 2074
intro 2075
intro 2076
intro 2077
gen 2078
gen 2079
gen 2080
gen 2081
gen 2082
gen 2083
mp 281 1752 2084
intro 2085
imp 1555 76
spec 185 1 555
spec 184 5 2088
imp 108 76
imp 2090 1560
spec 176 5 555
spec 2091 1 2092
mp 170 2093 555
mp 174 2089 2094
imp 632 108
spec 97 5 555
spec 2096 1 2097
subst 1555 1 5 555 1685
mp 91 2098 2099
mp 95 555 2100
intro 2101
mp 2087 2095 2102
intro 2103
gen 2104
gen 2105
mp 258 2086 2106
intro 2107
imp 231 76
all 2109
= 1331 17
imp 2111 76
all 2112
imp 2113 76
imp 2114 76
imp 330 2115
imp 2116 76
imp 2117 76
all 2118
imp 2119 76
* 163 5
spec 215 2121 555
spec 2120 17 2122
imp 338 76
all 2124
imp 2125 76
spec 2124 1 555
imp 1338 338
* 146 261
s 2129
= 7 2130
imp 2131 76
all 2132
imp 2133 76
* 2130 1
+ 2135 5
= 2136 363
imp 2137 76
all 2138
imp 2139 76
imp 2140 76
imp 2134 2141
imp 2142 76
* 1 2130
+ 2144 5
= 363 2145
imp 2146 76
all 2147
imp 2148 76
imp 2149 76
imp 2134 2150
imp 2151 76
imp 2143 2152
all 2153
= 224 369
imp 2155 76
all 2156
imp 2157 76
imp 2158 76
imp 222 2159
imp 2160 76
= 369 233
imp 2162 76
all 2163
imp 2164 76
imp 2165 76
imp 222 2166
imp 2167 76
imp 2161 2168
all 2169
all 2170
spec 244 99 555
spec 2171 17 2172
spec 2154 5 2173
spec 2128 1 2174
mp 231 2175 555
mp 240 2127 2176
intro 2177
mp 2126 555 2178
intro 2179
gen 2180
mp 2110 2123 2181
intro 2182
dne 2183
gen 2184
gen 2185
gen 2186
mp 251 2108 2187
intro 2188
mp 230 555 1486
intro 2190
dne 2191
mp 222 555 2192
mp 228 555 555
intro 2194
intro 2195
mp 230 555 2196
intro 2197
dne 2198
spec 321 1 555
= 261 1
= 1 1499
subst 2202 224 114 555 1510
subst 2201 224 233 1511 2203
mp 234 2200 2204
intro 2205
mp 323 555 2206
intro 2207
gen 2208
mp 227 2199 2209
intro 2210
dne 2211
mp 237 2193 2212
intro 2213
intro 2214
gen 2215
gen 2216
gen 2217
gen 2218
mp 245 2189 2219
intro 2220
= 204 146
imp 2222 76
all 2223
imp 2224 76
imp 2225 76
imp 202 2226
imp 2227 76
imp 2228 76
all 2229
imp 2230 76
imp 214 2231
all 2232
= 7 146
imp 2234 76
all 2235
imp 2236 76
* 146 1
+ 2238 5
= 2239 0
imp 2240 76
all 2241
imp 2242 76
imp 2243 76
imp 2237 2244
imp 2245 76
imp 2246 76
all 2247
imp 2248 76
ind 214
+ 51 0
= 2251 0
imp 2252 76
all 2253
imp 2254 76
imp 2255 76
imp 196 2256
imp 2257 76
spec 2247 0 555
spec 196 1 555
mp 196 555 2260
* 163 0
+ 2262 0
= 2263 0
spec 2253 0 555
* 6 0
+ 2266 0
= 2267 1
mul0 163
law 2269
add0 2262
law 2271
subst 2268 2262 0 2270 2272
mp 2264 2265 2273
intro 2274
mp 2255 2261 2275
intro 2276
mp 2258 2259 2277
intro 2278
mp 2249 2250 2279
= 7 259
imp 2281 76
all 2282
imp 2283 76
+ 270 5
= 2285 198
imp 2286 76
all 2287
imp 2288 76
imp 2289 76
imp 2284 2290
imp 2291 76
imp 2292 76
all 2293
imp 2294 76
mp 208 555 555
intro 2296
intro 2297
mp 210 555 2298
intro 2299
dne 2300
= 7 262
imp 2302 76
all 2303
imp 2304 76
+ 1551 5
= 2306 259
imp 2307 76
all 2308
imp 2309 76
imp 2310 76
imp 2305 2311
imp 2312 76
imp 2313 76
all 2314
imp 2315 76
= 6 198
imp 2317 76
+ 373 1
= 2319 259
imp 2320 76
all 2321
imp 2322 76
+ 270 146
= 2324 198
imp 2325 76
all 2326
imp 2327 76
imp 2328 76
imp 2323 2329
imp 2330 76
spec 2314 6 555
= 147 259
imp 2333 76
all 2334
imp 2335 76
= 146 1
imp 2337 76
+ 977 1
= 2339 5
imp 2340 76
all 2341
imp 2342 76
imp 2338 2343
imp 1052 2344
spec 185 6 555
spec 2345 198 2346
mp 2336 2347 555
mp 2318 2348 555
mp 2323 555 2349
+ 203 6
= 2351 146
spec 2326 1 555
+ 267 146
= 2354 1
s 204
s 1533
= 2357 163
refl 2356
law 2359
subst 2358 204 17 555 2360
addS 203 5
law 2362
subst 2355 2356 146 2361 2363
mp 2352 2353 2364
intro 2365
mp 2328 2350 2366
intro 2367
mp 2331 2332 2368
intro 2369
mp 2316 555 2370
intro 2371
= 192 259
imp 2373 76
all 2374
imp 2375 76
+ 270 0
= 2377 198
imp 2378 76
all 2379
imp 2380 76
imp 2381 76
imp 2376 2382
imp 2383 76
spec 2314 0 555
spec 196 99 555
mp 2376 555 2386
* 198 163
+ 2388 0
= 2389 146
spec 2379 163 555
+ 1990 0
= 2392 1
+ 203 198
= 1830 1
+ 57 1
+ 57 146
= 2396 2397
= 1 259
= 1 146
refl 6
law 2401
subst 2400 6 198 555 2402
refl 198
law 2404
subst 2399 198 6 2403 2405
+ 51 6
refl 2407
law 2408
subst 2398 6 198 2406 2409
subst 2395 2351 146 2364 2410
mulS 198 1
law 2412
add0 2388
law 2414
subst 2393 2388 2394 2413 2415
subst 2393 2394 146 2411 2416
mp 2390 2391 2417
intro 2418
mp 2381 2387 2419
intro 2420
mp 2384 2385 2421
intro 2422
mp 2316 555 2423
intro 2424
mp 2318 2372 2425
intro 2426
dne 2427
mp 2316 555 2428
intro 2429
gen 2430
mp 207 2301 2431
intro 2432
dne 2433
intro 2434
mp 210 555 1720
intro 2436
dne 2437
mp 202 2435 2438
mp 2295 555 2439
intro 2440
gen 2441
mp 213 555 2442
intro 2443
dne 2444
intro 2445
gen 2446
mp 2233 2280 2447
gen 2448
mp 216 2221 2449
intro 2450
imp 84 196
spec 153 0 555
spec 2452 1 2453
spec 84 1 555
mp 84 2454 2455
gen 2456
mp 197 2451 2457
intro 2458
= 147 17
imp 2460 76
all 2461
imp 2462 76
spec 159 5 555
= 393 17
imp 2465 76
all 2466
imp 2467 76
imp 95 1052
imp 2468 2469
spec 1065 1 1066
spec 2470 5 2471
imp 632 76
imp 2473 1052
imp 108 2474
spec 185 5 555
spec 2475 1 2476
mp 95 2477 555
mp 178 2478 555
mp 182 2472 2479
mp 174 2480 555
mp 2463 2464 2481
intro 2482
dne 2483
intro 2484
intro 2485
gen 2486
gen 2487
mp 190 2459 2488
intro 2489
spec 168 1 555
mp 162 2491 555
= 260 99
imp 2493 76
all 2494
imp 2495 76
spec 2494 1 555
+ 259 5
= 2498 1
= 1 99
= 1 120
refl 122
law 2502
subst 2501 122 17 555 2503
refl 17
law 2505
subst 2500 17 122 2504 2506
= 2498 115
subst 1556 5 163 555 1682
+ 191 1536
+ 99 163
+ 114 6
= 1 2512
= 2512 1
+ 99 192
+ 191 5
+ 114 2516
= 2517 1
+ 191 100
+ 114 5
+ 191 2520
= 2521 192
= 115 1535
spec 15 99 555
spec 2523 1 2524
refl 2519
law 2526
subst 2522 100 1536 2525 2527
+ 114 192
+ 191 115
= 2529 2530
+ 261 8
+ 261 1
+ 5 2533
= 2532 2534
all 2535
spec 34 99 555
spec 2536 191 2537
spec 2531 1 2538
subst 2518 2519 2510 2528 2539
= 2512 115
= 6 1
+ 1 191
spec 15 1 555
spec 14 191 2544
+ 5 191
= 1 2546
= 2546 1
+ 1 0
s 2549
+ 5 0
s 2551
= 2552 163
add0 1
law 2554
refl 2550
law 2556
subst 2553 2549 1 2555 2557
addS 1 0
law 2559
subst 2548 2550 163 2558 2560
refl 2543
law 2562
subst 2547 2543 163 2561 2563
subst 2542 2543 192 2545 2564
refl 2511
law 2566
subst 2541 163 192 2565 2567
subst 2514 2515 2510 2540 2568
subst 2513 2511 2510 2569 2567
+ 191 99
+ 2571 1
+ 191 114
+ 2573 5
= 2574 1
+ 2573 1
= 2576 2530
+ 2516 1
+ 191 8
= 2578 2579
all 2580
spec 23 191 555
spec 2581 99 2582
spec 2577 1 2583
subst 2575 2519 2510 2528 2584
= 2498 13
= 259 1
+ 99 191
spec 2523 191 2524
+ 114 191
= 1 2590
= 2590 1
+ 99 0
s 2593
+ 114 0
s 2595
= 2596 163
add0 99
law 2598
refl 2594
law 2600
subst 2597 2593 99 2599 2601
addS 99 0
law 2603
subst 2592 2594 198 2602 2604
refl 2588
law 2606
subst 2591 2588 198 2605 2607
subst 2587 2588 2571 2589 2608
refl 393
law 2610
subst 2586 198 2571 2609 2611
subst 2499 2572 2510 2585 2612
subst 2499 2510 2511 2570 2613
subst 2508 163 5 2509 2614
subst 2499 122 17 2507 2615
mp 2465 2497 2616
intro 2617
mp 2496 555 2618
intro 2619
gen 2620
mp 166 2492 2621
intro 2622
dne 2623
mp 2468 555 2624
intro 2625
= 99 1
= 99 100
subst 1555 1 0 555 1685
= 1 2593
+ 17 0
add0 17
law 2632
refl 2631
law 2634
subst 2630 2631 17 2633 2635
subst 2628 0 1 2629 2636
subst 2627 25 5 555 2637
mp 37 555 2638
intro 2639
dne 2640
mp 2468 555 2641
intro 2642
mp 162 2626 2643
intro 2644
dne 2645
mp 2468 555 2646
intro 2647
gen 2648
mp 94 555 2649
intro 2650
dne 2651
intro 2652
intro 2653
gen 2654
gen 2655
mp 186 2490 2656
intro 2657
imp 182 76
= 8 146
imp 2660 76
all 2661
imp 2662 76
imp 2659 2663
all 2664
imp 176 2665
all 2666
imp 84 76
= 8 0
imp 2669 76
all 2670
imp 2671 76
imp 2668 2672
all 2673
ind 176
mp 84 555 2455
intro 2676
dne 2677
intro 2678
gen 2679
mp 2674 2675 2680
= 25 198
imp 2682 76
all 2683
imp 2684 76
= 8 259
imp 2686 76
all 2687
imp 2688 76
spec 153 1 555
spec 152 17 2690
= 115 5
imp 2692 76
all 2693
imp 2694 76
imp 2695 76
= 8 114
imp 2697 76
all 2698
imp 2699 76
imp 2696 2700
spec 2701 1 555
= 260 6
imp 2703 76
all 2704
imp 2705 76
imp 2695 2706
spec 153 17 555
spec 2707 1 2708
mp 108 2709 555
subst 1062 163 5 2509 2710
mp 2468 555 2711
intro 2712
mp 2090 2702 2713
mp 1560 2691 2714
subst 2689 163 5 2509 2715
mp 2685 555 2716
intro 2717
gen 2718
mp 166 2492 2719
intro 2720
dne 2721
mp 2663 555 2722
intro 2723
= 8 198
imp 2725 76
all 2726
imp 2727 76
spec 84 6 555
subst 2728 0 1 2629 2729
mp 2663 555 2730
intro 2731
mp 162 2724 2732
intro 2733
dne 2734
intro 2735
gen 2736
intro 2737
gen 2738
mp 2667 2681 2739
mp 177 2658 2740
intro 2741
= 163 0
imp 2743 76
= 6 163
imp 2745 76
all 2746
imp 2747 76
imp 2744 2748
imp 168 2749
all 2750
= 0 0
imp 2752 76
= 0 163
imp 2754 76
all 2755
imp 2756 76
imp 2753 2757
ind 168
refl 0
law 2760
mp 2752 555 2761
intro 2762
dne 2763
intro 2764
mp 2758 2759 2765
= 163 163
spec 2746 1 555
refl 163
law 2769
mp 2767 2768 2770
intro 2771
intro 2772
intro 2773
gen 2774
mp 2751 2766 2775
mp 169 2742 2776
intro 2777
nz 1
law 2779
+ 5 163
= 2781 2551
+ 1 6
= 2783 2549
= 6 0
imp 2784 2785
+ 1 146
= 2787 13
= 146 5
imp 2788 2789
all 2790
spec 46 163 555
spec 2791 0 2792
spec 2786 5 2793
+ 17 6
= 2795 1
+ 146 5
= 2797 1
= 1 2631
add0 5
law 2800
refl 2551
law 2802
subst 2799 2551 5 2801 2803
subst 2798 5 2551 2804 555
+ 191 13
= 1 2797
+ 191 17
+ 2808 5
= 2809 1
+ 191 18
= 2811 192
= 25 42
spec 15 5 555
spec 2813 1 2814
refl 2579
law 2816
subst 2812 8 13 2815 2817
+ 2808 1
+ 191 25
= 2819 2820
spec 2581 5 2582
spec 2821 1 2822
subst 2810 2579 2806 2818 2823
= 2797 13
spec 2813 191 2814
+ 17 191
= 1 2827
= 2827 1
s 2631
= 2830 163
refl 2552
law 2832
subst 2831 2551 5 2801 2833
addS 5 0
law 2835
subst 2829 2552 6 2834 2836
refl 2546
law 2838
subst 2828 2546 6 2837 2839
subst 2337 2546 2516 2826 2840
refl 7
law 2842
subst 2825 6 2516 2841 2843
subst 2798 2578 2806 2824 2844
subst 2807 7 2806 2845 2843
+ 5 192
+ 17 2516
= 2848 1
+ 17 192
= 2850 2820
+ 99 8
+ 5 100
= 2852 2853
all 2854
spec 34 5 555
spec 2855 191 2856
spec 2851 1 2857
subst 2849 2579 2806 2818 2858
= 2795 25
refl 2781
law 2861
subst 2860 163 192 2565 2862
subst 2796 2847 2806 2859 2863
subst 2796 2806 7 2846 2864
subst 2796 7 2551 2805 2865
mp 2782 2794 2866
mp 2743 2780 2867
mp 76 555 2868
intro 2869
gen 2870
mp 157 555 2871
intro 2872
dne 2873
intro 2874
gen 2875
mp 160 2778 2876
intro 2877
= 393 146
imp 2879 76
all 2880
imp 2881 76
spec 2880 1 555
+ 198 5
= 2884 163
= 1 122
refl 25
law 2887
subst 2886 25 5 555 2888
subst 1556 5 25 2889 1682
= 2884 1
+ 191 42
s 25
s 122
= 1 2894
= 2894 1
+ 42 191
+ 5 99
+ 2898 191
= 2899 1
+ 1 2808
= 2847 2579
spec 34 1 555
spec 33 191 2903
spec 2902 17 2904
+ 1 2827
+ 5 2588
= 2907 8
= 100 1536
spec 15 17 555
spec 2909 191 2910
refl 2906
law 2912
subst 2908 2827 2808 2911 2913
+ 2898 1
= 2915 2853
spec 23 1 555
spec 22 17 2917
spec 2916 191 2918
subst 2900 2906 2901 2914 2919
subst 2900 2901 2892 2905 2920
s 42
= 1 2899
+ 42 0
s 2924
+ 2898 0
s 2926
= 2927 163
add0 42
law 2929
refl 2925
law 2931
subst 2928 2924 42 2930 2932
addS 42 0
law 2934
subst 2900 2925 2922 2933 2935
refl 2897
law 2937
subst 2923 2897 2922 2936 2938
= 2894 163
spec 2909 1 2910
refl 2893
law 2942
subst 2940 25 42 2941 2943
subst 2896 2922 2897 2939 2944
subst 2896 2897 2892 2921 2945
subst 2895 2893 2892 2946 2943
+ 2571 5
= 2948 1
+ 191 122
= 2950 192
refl 2820
law 2952
subst 2951 25 42 2941 2953
= 2572 2519
spec 2581 17 2582
spec 2955 1 2956
subst 2949 2820 2892 2954 2957
= 2884 13
= 198 1
= 1 2588
= 2588 1
= 2594 163
refl 2830
law 2964
subst 2963 2631 17 2633 2965
addS 17 0
law 2967
subst 2962 2830 146 2966 2968
refl 2827
law 2970
subst 2961 2827 146 2969 2971
subst 2960 2827 2808 2911 2972
refl 147
law 2974
subst 2959 146 2808 2973 2975
subst 2891 2819 2892 2958 2976
subst 2891 2892 2893 2947 2977
subst 2885 25 5 2890 2978
mp 148 2883 2979
intro 2980
mp 2882 555 2981
intro 2982
gen 2983
mp 94 555 2984
intro 2985
dne 2986
intro 2987
gen 2988
gen 2989
mp 154 2878 2990
intro 2991
* 261 99
+ 2993 1
= 2994 133
imp 2995 76
all 2996
imp 2997 76
* 363 114
+ 2999 1
= 3000 2993
imp 3001 76
all 3002
imp 3003 76
* 5 99
* 114 1
+ 3005 3006
+ 2993 3007
= 3008 133
spec 3002 3007 555
* 17 114
+ 3011 57
+ 2999 3012
= 3013 473
+ 261 5
+ 363 17
= 1 3016
refl 3015
law 3018
subst 3017 3015 114 555 3019
subst 1501 114 3015 3020 1503
* 3016 5
+ 3011 3022
+ 2999 3023
* 3016 1
= 3024 3025
= 1 2520
refl 100
law 3028
subst 3027 100 17 555 3029
subst 2500 17 100 3030 2506
= 3024 1
* 99 261
+ 3005 3033
+ 755 3034
+ 57 3035
* 3015 100
* 3016 2520
= 1 3038
= 3038 1
+ 5 261
* 3041 1536
+ 17 363
+ 5 114
* 3043 3044
= 3045 1
+ 57 3005
+ 755 3033
+ 3047 3048
* 5 17
+ 3050 3011
* 114 363
+ 1088 3052
+ 3051 3053
= 3054 1
+ 3005 3048
+ 57 3056
+ 3011 3053
+ 3050 3058
+ 3050 1
= 3059 3060
+ 1088 1
+ 3011 3062
+ 3011 1
+ 1088 3064
= 3063 3065
+ 3033 8
+ 3033 1
+ 5 3068
= 3067 3069
all 3070
spec 34 3005 555
spec 3071 755 3072
spec 3066 3033 3073
refl 3057
law 3075
subst 3061 3056 3035 3074 3076
+ 3051 1
+ 3050 3064
= 3078 3079
* 17 99
+ 3081 5
+ 3082 1
+ 3081 8
= 3083 3084
all 3085
spec 23 57 555
spec 3086 3005 3087
spec 3080 3048 3088
subst 3055 3057 3036 3077 3089
* 5 1536
* 261 1536
+ 3091 3092
* 17 3044
* 363 3044
+ 3094 3095
= 3096 1
+ 3047 3092
+ 3051 3095
= 3099 3078
= 3095 1
* 261 1
+ 3102 2993
* 363 5
+ 3104 2999
= 3105 1
+ 755 2993
+ 1088 2999
= 3108 3062
* 363 1
= 3110 846
spec 59 261 555
spec 3111 99 3112
refl 3107
law 3114
subst 3109 2993 3033 3113 3115
+ 1 2999
= 3105 3117
spec 3111 1 3112
refl 3103
law 3120
subst 3118 3102 755 3119 3121
subst 3106 3107 3048 3116 3122
* 363 8
+ 3104 3110
= 3124 3125
* 369 8
* 369 5
* 369 1
+ 3128 3129
= 3127 3130
all 3131
spec 67 261 555
spec 3132 1 3133
spec 3126 99 3134
subst 3101 3103 3048 3123 3135
refl 3098
law 3137
subst 3100 3092 3048 3136 3138
+ 1 3095
= 3096 3140
= 3094 1
+ 52 3005
+ 62 3011
+ 1 3011
= 3144 3145
* 1 17
= 63 3147
spec 59 5 555
spec 3148 1 3149
refl 3143
law 3151
subst 3146 52 57 3150 3152
* 99 8
* 99 1
+ 135 3155
= 3154 3156
all 3157
spec 67 5 555
spec 3158 1 3159
spec 65 99 3160
subst 3142 3143 3047 3153 3161
refl 3093
law 3163
subst 3141 3091 3047 3162 3164
subst 3097 3098 3049 3139 3165
* 3043 1
+ 63 3110
= 3167 3168
* 122 1
+ 3155 52
= 3170 3171
all 3172
spec 73 5 555
spec 3173 261 3174
spec 3169 1536 3175
subst 3046 3093 3049 3166 3176
subst 3046 3049 3036 3090 3177
* 3041 100
* 3043 2520
= 3180 3167
refl 3179
law 3182
subst 3181 100 1536 2525 3183
* 1 2520
= 3038 3185
+ 363 1
+ 1 363
= 3187 3188
spec 15 261 555
spec 3189 5 3190
refl 3037
law 3192
subst 3186 3015 3041 3191 3193
subst 3040 3179 3042 3184 3194
subst 3040 3042 3036 3178 3195
subst 3039 3037 3036 3196 3193
+ 755 3005
+ 57 3198
+ 3033 3199
+ 1088 3011
+ 3050 3201
+ 3052 3202
= 3203 1
+ 3033 3198
+ 57 3205
+ 3052 3201
+ 3050 3207
= 3208 3060
= 3207 1
+ 3033 3005
+ 755 3211
+ 3052 3011
+ 1088 3213
= 3214 3062
+ 3052 1
+ 1 3052
= 3216 3217
spec 15 3033 555
spec 3218 3005 3219
refl 3212
law 3221
subst 3215 3211 3034 3220 3222
+ 3052 3062
+ 1088 3216
= 3224 3225
* 261 369
+ 3227 8
+ 3227 1
+ 5 3229
= 3228 3230
all 3231
spec 34 3033 555
spec 3232 755 3233
spec 3226 3005 3234
subst 3210 3212 3035 3223 3235
refl 3206
law 3237
subst 3209 3205 3035 3236 3238
+ 3052 3060
+ 3050 3216
= 3240 3241
spec 3232 57 3233
spec 3242 3198 3243
subst 3204 3206 3036 3239 3244
* 3015 1
+ 3005 3246
+ 3033 3247
+ 3052 3023
= 3249 3216
= 3023 1
+ 57 755
+ 3005 3252
+ 3050 1088
+ 3011 3254
= 3255 1
+ 3005 755
+ 57 3257
+ 3011 1088
+ 3050 3259
= 3260 3060
= 3064 3145
spec 15 3005 555
spec 3262 755 3263
refl 3258
law 3265
subst 3261 3257 3198 3264 3266
+ 3011 3060
= 3268 3079
spec 3071 57 3072
spec 3269 755 3270
subst 3256 3258 3199 3267 3271
= 3023 3064
= 3022 1
* 3041 1
* 3043 5
= 3276 1
+ 52 3102
+ 62 3104
= 3279 1
+ 57 3102
+ 3050 3104
= 3282 3060
refl 3281
law 3284
subst 3283 3102 755 3119 3285
+ 1 3104
= 3279 3287
refl 3278
law 3289
subst 3288 52 57 3150 3290
subst 3280 3281 3252 3286 3291
spec 3169 1 3175
subst 3277 3278 3252 3292 3293
= 3022 57
refl 3246
law 3296
subst 3295 3015 3041 3191 3297
subst 3274 3275 3252 3294 3298
refl 3247
law 3300
subst 3273 3246 3252 3299 3301
subst 3251 3253 3199 3272 3302
refl 3248
law 3304
subst 3250 3247 3199 3303 3305
+ 1 3023
= 3024 3307
+ 2993 3247
refl 3309
law 3310
subst 3308 2993 3033 3113 3311
subst 3032 3248 3200 3306 3312
subst 3032 3200 3036 3245 3313
subst 3032 3036 3037 3197 3314
subst 3026 100 17 3031 3315
subst 3014 3015 114 3021 3316
mp 3009 3010 3317
intro 3318
mp 3004 555 3319
intro 3320
gen 3321
mp 103 555 3322
intro 3323
dne 3324
mp 2998 555 3325
intro 3326
gen 3327
mp 118 555 3328
intro 3329
dne 3330
intro 3331
intro 3332
gen 3333
gen 3334
gen 3335
gen 3336
mp 145 2992 3337
intro 3338
+ 261 99
+ 3340 1
= 3341 120
imp 3342 76
all 3343
imp 3344 76
+ 363 114
+ 3346 1
= 3347 3340
imp 3348 76
all 3349
imp 3350 76
+ 3340 8
= 3352 120
spec 3349 8 555
+ 3346 18
= 3355 1536
+ 3016 1
= 3355 3357
= 3355 1
+ 99 261
+ 5 3360
+ 1 3361
+ 3015 100
+ 3016 2520
= 1 3364
= 3364 1
+ 3041 1536
+ 3043 3044
= 3368 1
+ 1 3360
+ 5 3370
spec 2855 1 2856
spec 32 3360 3372
+ 261 1536
+ 5 3374
+ 363 3044
+ 17 3376
= 3377 25
= 3376 1
+ 1 3340
+ 5 3346
= 3381 8
spec 3189 99 3190
refl 3380
law 3384
subst 3382 3340 3360 3383 3385
+ 363 8
+ 5 3187
= 3387 3388
+ 369 8
+ 5 1035
= 3390 3391
all 3392
spec 34 261 555
spec 3393 1 3394
spec 3389 99 3395
subst 3379 3380 3370 3386 3396
refl 3375
law 3398
subst 3378 3374 3370 3397 3399
+ 3043 1
+ 17 3187
= 3401 3402
+ 122 1
= 3404 2852
all 3405
spec 23 5 555
spec 3406 261 3407
spec 3403 1536 3408
subst 3369 3375 3371 3400 3409
subst 3369 3371 3362 3373 3410
+ 3041 100
+ 3043 2520
= 3413 3401
refl 3412
law 3415
subst 3414 100 1536 2525 3416
+ 1 2520
= 3364 3418
refl 3363
law 3420
subst 3419 3015 3041 3191 3421
subst 3366 3412 3367 3417 3422
subst 3366 3367 3362 3411 3423
subst 3365 3363 3362 3424 3421
+ 3360 13
+ 114 363
+ 5 17
+ 3427 3428
= 3429 1
+ 1 3041
+ 99 3431
+ 5 3043
+ 114 3433
= 3434 1
+ 99 3041
+ 1 3436
+ 114 3043
+ 5 3438
= 3439 8
+ 114 25
+ 17 115
= 3441 3442
spec 2536 5 2537
spec 3443 261 3444
refl 3437
law 3446
subst 3440 3436 3361 3445 3447
+ 114 8
+ 5 115
= 3449 3450
spec 2536 1 2537
spec 3451 3041 3452
subst 3435 3437 3362 3448 3453
+ 261 13
+ 99 3455
+ 363 3428
+ 114 3457
= 3458 115
= 3457 1
+ 1 3015
+ 5 3016
= 3462 8
refl 3461
law 3464
subst 3463 3015 3041 3191 3465
spec 3389 5 3395
subst 3460 3461 3431 3466 3467
refl 3456
law 3469
subst 3459 3455 3431 3468 3470
+ 3427 1
+ 114 3187
= 3472 3473
+ 3015 1
= 3475 2532
all 3476
spec 23 99 555
spec 3477 261 3478
spec 3474 13 3479
subst 3430 3456 3432 3471 3480
subst 3430 3432 3362 3454 3481
+ 3360 8
+ 3427 18
= 3484 3472
refl 3483
law 3486
subst 3485 8 13 2815 3487
+ 1 18
= 3355 3489
refl 3352
law 3491
subst 3490 3340 3360 3383 3492
subst 3359 3483 3426 3488 3493
subst 3359 3426 3362 3482 3494
subst 3359 3362 3363 3425 3495
subst 3358 100 17 3031 3496
subst 3356 3015 114 3021 3497
mp 3353 3354 3498
intro 3499
mp 3351 555 3500
intro 3501
gen 3502
mp 103 555 3503
intro 3504
dne 3505
mp 3345 555 3506
intro 3507
gen 3508
mp 118 555 3509
intro 3510
dne 3511
intro 3512
intro 3513
gen 3514
gen 3515
gen 3516
gen 3517
mp 132 3339 3518
intro 3519
= 115 17
imp 3521 76
all 3522
imp 3523 76
= 2533 99
imp 3525 76
all 3526
imp 3527 76
= 3449 17
spec 3526 8 555
+ 261 18
= 3531 1
= 3531 13
= 1 114
+ 261 17
= 1 3535
refl 2520
law 3537
subst 3536 2520 99 555 3538
refl 99
law 3540
subst 3534 99 2520 3539 3541
+ 1 3044
+ 2520 1
+ 3535 5
= 1 3545
= 3545 1
+ 3044 1
+ 17 261
+ 3549 5
= 3550 1
+ 5 1535
spec 32 114 3372
+ 17 3015
= 3554 25
= 2533 1540
spec 15 114 555
spec 3556 1 3557
refl 3450
law 3559
subst 3555 115 1535 3558 3560
+ 3549 1
+ 17 2533
= 3562 3563
spec 3406 114 3407
spec 3564 1 3565
subst 3551 3450 3552 3561 3566
subst 3551 3552 3543 3553 3567
= 3545 13
spec 3556 5 3557
refl 3544
law 3571
subst 3569 2520 3044 3570 3572
subst 3547 3548 3543 3568 3573
subst 3546 3544 3543 3574 3572
+ 114 13
+ 261 3428
= 3577 1
+ 5 3535
= 3579 8
refl 3418
law 3581
subst 3580 2520 3044 3570 3582
all 3389
spec 34 114 555
spec 3584 1 3585
spec 2535 5 3586
subst 3578 3418 3543 3583 3587
= 3531 2533
refl 3449
law 3590
subst 3589 8 13 2815 3591
subst 3532 3576 3543 3588 3592
subst 3532 3543 3544 3575 3593
subst 3533 2520 99 3542 3594
subst 3532 100 17 3031 3595
mp 3529 3530 3596
intro 3597
mp 3528 555 3598
intro 3599
gen 3600
mp 103 555 3601
intro 3602
dne 3603
mp 3524 555 3604
intro 3605
gen 3606
mp 103 555 3607
intro 3608
dne 3609
intro 3610
intro 3611
gen 3612
gen 3613
gen 3614
mp 113 3520 3615
intro 3616
= 2551 1
spec 93 0 555
= 2631 1
subst 3620 5 1 555 2801
mp 3618 3619 3621
intro 3622
intro 3623
gen 3624
gen 3625
mp 98 3617 3626
intro 3627
= 2543 163
spec 87 191 555
= 1 6
subst 3631 163 192 2565 2770
subst 2548 192 163 3632 2545
mp 3629 3630 3633
intro 3634
gen 3635
mp 90 3628 3636
intro 3637
spec 82 1 555
spec 3 1 555
mp 3 3639 3640
intro 3641
gen 3642
mp 85 3638 3643
intro 3644
= 2549 1
spec 77 0 555
mp 3646 3647 2555
intro 3648
gen 3649
mp 80 3645 3650
intro 3651
+ 99 17
* 3653 5
= 3654 1
* 1 18
* 5 3653
= 3657 1
+ 3147 57
+ 3005 3050
= 3660 1
+ 63 57
+ 135 3050
+ 135 1
= 3663 3664
spec 59 1 555
spec 58 5 3666
refl 3662
law 3668
subst 3665 57 52 3667 3669
+ 1 3050
= 3660 3671
spec 58 17 3666
refl 3659
law 3674
subst 3672 3147 63 3673 3675
subst 3661 3662 70 3670 3676
* 5 100
+ 3005 52
= 3678 3679
spec 67 1 555
spec 66 17 3681
spec 3680 5 3682
subst 3658 3659 70 3677 3683
* 3653 1
* 1 3653
= 3685 3686
spec 59 18 555
spec 3687 1 3688
subst 3655 3656 70 3684 3689
gen 3690
gen 3691
gen 3692
mp 74 3652 3693
intro 3694
* 17 2781
* 17 163
+ 62 3697
= 3696 3698
imp 65 3699
all 3700
* 5 2549
+ 52 485
= 3702 3703
ind 65
* 17 2551
= 3706 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 3710 3711
* 17 0
= 1 3713
mul0 5
law 3715
refl 485
law 3717
subst 3714 485 0 3716 3718
refl 3709
law 3720
subst 3712 0 485 3719 3721
= 1 3710
add0 52
law 3724
subst 3723 3709 52 3725 3721
subst 3708 3709 3703 3722 3726
= 3706 63
refl 3702
law 3729
subst 3728 2549 1 2555 3730
subst 3707 52 3703 3727 3731
mp 3704 3705 3732
* 99 2795
= 3734 1
* 17 9
s 18
* 99 3737
= 3738 1
+ 61 17
* 99 18
+ 3741 99
= 3742 1
+ 64 17
* 99 17
+ 3745 135
+ 3746 99
= 3747 1
+ 63 17
+ 62 3749
+ 135 99
+ 3745 3751
+ 3745 1
= 3752 3753
* 99 6
= 1 3755
mulS 17 1
law 3757
refl 3697
law 3759
subst 3756 3697 3749 3758 3760
refl 3750
law 3762
subst 3754 3749 3697 3761 3763
+ 3746 1
+ 3745 3664
= 3765 3766
* 114 99
+ 3768 5
+ 3769 1
+ 3768 8
= 3770 3771
all 3772
spec 23 62 555
spec 3773 63 3774
spec 3767 17 3775
subst 3748 3750 3698 3764 3776
= 3742 1536
refl 3740
law 3779
subst 3778 61 64 555 3780
subst 3743 3744 3698 3777 3781
mulS 17 8
law 3783
subst 3739 3740 3698 3782 3784
= 3734 3155
addS 5 1
law 3787
refl 3696
law 3789
subst 3786 2781 9 3788 3790
subst 3735 3736 3698 3785 3791
intro 3792
gen 3793
mp 3701 3733 3794
gen 3795
gen 3796
mp 68 3695 3797
intro 3798
* 5 163
= 3800 2121
imp 58 3801
all 3802
= 577 48
ind 58
= 485 1
* 0 5
= 1 3807
spec 49 1 555
refl 48
law 3810
subst 3808 48 0 3809 3811
subst 3806 0 48 3812 634
mp 3804 3805 3813
* 17 6
= 3815 1
+ 52 5
+ 62 17
= 3818 1
+ 57 5
* 6 17
= 1 3821
spec 55 1 555
spec 54 5 3823
refl 2121
law 3825
subst 3822 2121 3820 3824 3826
= 3818 42
refl 3817
law 3829
subst 3828 52 57 555 3830
subst 3819 3820 2121 3827 3831
mulS 5 1
law 3833
subst 3816 3817 2121 3832 3834
intro 3835
gen 3836
mp 3803 3814 3837
gen 3838
mp 60 3799 3839
intro 3840
* 6 163
+ 3800 163
= 3842 3843
imp 54 3844
all 3845
+ 577 0
= 2262 3847
ind 54
= 2266 1
= 0 1
+ 485 0
= 1 3852
add0 577
law 3854
refl 3847
law 3856
subst 3853 3847 577 3855 3857
= 1 485
refl 577
law 3860
subst 3859 577 0 634 3861
subst 3851 577 3847 3858 3862
subst 3850 0 3847 3863 2270
mp 3848 3849 3864
* 146 6
= 3866 1
* 146 5
+ 3868 146
= 3869 1
+ 53 6
+ 62 5
+ 3872 146
= 3873 1
+ 53 5
s 3875
+ 3872 17
s 3877
= 3878 1
+ 3817 1
s 3880
+ 3818 5
s 3882
= 3883 1
+ 3817 163
+ 3818 6
= 3886 2783
= 1 3815
refl 3800
law 3889
subst 3888 3800 3817 3834 3890
refl 3885
law 3892
subst 3887 3817 3800 3891 3893
= 1 3886
addS 3817 1
law 3896
subst 3895 3885 3881 3897 3893
subst 3884 3885 3843 3894 3898
= 3878 163
+ 3872 1
+ 3711 5
= 3901 3902
+ 3745 5
+ 3904 1
+ 3753 5
= 3905 3906
all 3907
spec 29 52 555
spec 3908 1 3909
spec 3903 5 3910
refl 3876
law 3912
subst 3900 3875 3880 3911 3913
subst 3879 3881 3843 3899 3914
addS 53 5
law 3916
subst 3874 3876 3843 3915 3917
= 3869 2787
subst 3919 51 53 555 2409
subst 3870 3871 3843 3918 3920
mulS 6 1
law 3922
subst 3867 2407 3843 3921 3923
intro 3924
gen 3925
mp 3846 3865 3926
gen 3927
mp 56 3841 3928
intro 3929
* 0 163
= 3931 0
imp 49 3932
all 3933
* 0 0
= 3935 0
ind 49
mul0 0
law 3938
mp 3936 3937 3939
* 0 6
= 3941 1
+ 48 0
+ 3807 0
= 3944 1
add0 48
law 3946
subst 3945 48 0 555 3947
mulS 0 1
law 3949
subst 3942 3943 0 3948 3950
intro 3951
gen 3952
mp 3934 3940 3953
mp 50 3930 3954
intro 3955
= 100 25
imp 3957 1532
= 115 8
= 114 5
imp 3959 3960
all 3961
spec 40 17 555
spec 3962 5 3963
spec 3958 1 3964
= 122 1
= 2898 1
spec 14 5 2544
subst 3967 13 8 3968 555
subst 3966 42 8 3969 2941
mp 36 3965 3970
intro 3971
gen 3972
gen 3973
gen 3974
mp 47 3956 3975
intro 3976
+ 17 163
= 3978 2781
imp 3979 37
imp 38 3980
all 3981
= 2551 2549
imp 3983 91
ind 38
subst 3620 2549 1 2555 555
subst 632 2551 1 3986 2804
intro 3987
mp 3984 3985 3988
= 2893 9
inj 25 8
law 3991
+ 99 6
= 3993 1
subst 3994 2781 9 3788 555
= 1 3993
addS 17 1
law 3997
refl 3978
law 3999
subst 3996 3978 2893 3998 4000
subst 2896 3978 9 3995 4001
mp 3990 3992 4002
mp 36 555 4003
intro 4004
intro 4005
gen 4006
mp 3982 3989 4007
gen 4008
gen 4009
mp 41 3977 4010
intro 4011
+ 99 18
= 4013 1
+ 3653 5
= 4015 1
+ 3428 1
+ 17 99
+ 4018 1
+ 17 100
= 4019 4020
spec 3406 17 3407
spec 4021 1 4022
= 4015 13
spec 2909 5 2910
refl 19
law 4026
subst 4024 18 3428 4025 4027
subst 4016 4017 31 4023 4028
= 1 4015
+ 3653 1
+ 99 25
= 4031 4032
= 3544 3449
all 4034
spec 23 17 555
spec 4035 5 4036
spec 4033 1 4037
subst 4030 19 20 4038 4027
subst 4014 19 31 4029 4039
gen 4040
gen 4041
gen 4042
mp 35 4012 4043
intro 4044
+ 17 13
+ 122 17
= 1 4047
spec 4035 1 4036
spec 3405 5 4049
refl 26
law 4051
subst 4048 26 4046 4050 4052
= 4013 100
refl 20
law 4055
subst 4054 8 13 2815 4056
subst 4014 4046 26 4053 4057
subst 4016 20 26 4058 4038
gen 4059
gen 4060
gen 4061
mp 30 4045 4062
intro 4063
+ 18 163
+ 17 2781
= 4065 4066
imp 21 4067
all 4068
+ 8 0
+ 5 2549
= 4070 4071
ind 21
+ 18 0
= 4074 1
= 18 25
= 1 2551
refl 2549
law 4078
subst 4077 2549 1 2555 4079
refl 8
law 4081
subst 4076 1 2549 4080 4082
add0 8
law 4084
subst 4075 8 4071 4083 4085
mp 4072 4073 4086
+ 3653 6
= 4088 1
s 19
s 4015
= 4091 1
s 20
s 4013
= 4094 1
+ 17 9
+ 99 3737
= 4097 100
= 1 2795
subst 4099 2781 9 3788 2862
refl 4096
law 4101
subst 4098 9 2781 4100 4102
= 1 4097
addS 17 8
law 4105
subst 4104 4096 4093 4106 4102
subst 4095 4096 4066 4103 4107
= 4091 163
refl 4090
law 4110
subst 4109 19 20 555 4111
subst 4092 4093 4066 4108 4112
addS 18 1
law 4114
subst 4089 4090 4066 4113 4115
intro 4116
gen 4117
mp 4069 4087 4118
gen 4119
gen 4120
mp 24 4064 4121
intro 4122
+ 163 5
= 2781 4124
imp 14 4125
all 4126
= 2549 2
ind 14
+ 0 5
= 1 4130
refl 2
law 4132
subst 4131 2 1 3640 4133
subst 3618 1 2 4134 2555
mp 4128 4129 4135
= 3737 1
s 13
+ 6 17
= 1 4139
spec 11 1 555
spec 10 5 4141
refl 4124
law 4143
subst 4140 4124 4138 4142 4144
= 3737 163
refl 9
law 4147
subst 4146 8 13 555 4148
subst 4137 4138 4124 4145 4149
subst 2796 9 4124 4150 3788
intro 4151
gen 4152
mp 4127 4136 4153
gen 4154
mp 16 4123 4155
intro 4156
+ 6 163
s 2781
= 4158 4159
imp 10 4160
all 4161
+ 163 0
= 4163 2550
ind 10
+ 6 0
= 4166 1
subst 2745 1 2549 4080 2770
add0 163
law 4169
subst 4167 163 2550 4168 4170
mp 4164 4165 4171
+ 146 6
= 4173 1
s 7
s 2797
= 4176 1
s 9
s 3737
= 4179 163
refl 4178
law 4181
subst 4180 9 2781 4100 4182
= 4176 163
refl 4175
law 4185
subst 4184 7 9 555 4186
subst 4177 4178 4159 4183 4187
addS 6 1
law 4189
subst 4174 4175 4159 4188 4190
intro 4191
gen 4192
mp 4162 4172 4193
gen 4194
mp 12 4157 4195
intro 4196
+ 0 163
= 4198 163
imp 3 4199
all 4200
+ 0 0
= 4202 0
ind 3
add0 0
law 4205
mp 4203 4204 4206
+ 0 6
= 4208 1
s 2
s 4130
= 4211 163
refl 4210
law 4213
subst 4212 2 1 555 4214
addS 0 1
law 4216
subst 4209 4210 163 4215 4217
intro 4218
gen 4219
mp 4201 4207 4220
mp 4 4197 4221"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 3 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ n0)) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * 0))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ n0))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * 0))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) + n1)))))))) → (n1 = 0)))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Peanlib.Checked.norm_zero_pow

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace Peanlib.Checked.norm_zero_pow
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

end Peanlib.Checked.norm_zero_pow

namespace Peanlib.Checked.norm_zero_pow
open Peanlib.Compare

theorem equivalent :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ n0)) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * 0))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = 0)))) ↔
    (∀ a0 : Nat, ((0 ^ (Nat.succ a0)) = 0)) :=
  (forall_congr' (fun a0 : Nat => (by
    constructor
    · intro source
      exact Iff.rfl.mp (source (0 ^ (Nat.succ a0)) ((nPowerIff Peanlib.Checked.power_total.exportedNegative 0 (Nat.succ a0) (0 ^ (Nat.succ a0))).mpr rfl))
    · intro source g0 hg0
      have eg0 := (nPowerIff Peanlib.Checked.power_total.exportedNegative 0 (Nat.succ a0) g0).mp hg0
      subst g0
      exact Iff.rfl.mpr source)))

theorem original : (∀ a0 : Nat, ((0 ^ (Nat.succ a0)) = 0)) :=
  equivalent.mp exportedNegative

open Lean in
run_cmd do
  for n in [``equivalent, ``original] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms in {n} = {deps}"

end Peanlib.Checked.norm_zero_pow
