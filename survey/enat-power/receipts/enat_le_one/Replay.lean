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
  peanis_table% "v n1
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
= 1 3
imp 10 6
= 1 4
imp 12 6
imp 13 6
imp 11 14
imp 15 6
imp 16 6
imp 9 17
imp 17 9
imp 19 6
imp 18 20
imp 21 6
all 22"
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
v n3
+ 99 1
= 100 17
imp 101 89
all 102
imp 103 89
= 25 5
imp 105 89
all 106
imp 107 89
= 100 5
imp 109 89
all 110
imp 111 89
imp 108 112
imp 104 113
all 114
all 115
all 116
= 7 5
imp 118 89
all 119
imp 120 89
imp 121 89
all 122
= 1 0
imp 124 89
s 1
= 5 126
imp 127 89
all 128
imp 129 89
imp 125 130
all 131
= 5 1
imp 133 89
s 17
+ 135 1
= 136 5
imp 137 89
all 138
imp 139 89
imp 134 140
imp 108 141
all 142
all 143
= 8 17
imp 145 89
all 146
imp 147 89
imp 148 133
imp 108 149
all 150
all 151
= 1 51
imp 153 89
imp 154 89
imp 125 155
imp 156 89
imp 157 89
= 8 51
imp 159 89
all 160
imp 161 89
imp 158 162
imp 162 158
hyp
mp 154 165 165
intro 166
intro 167
mp 156 165 168
intro 169
dne 170
+ 51 1
= 172 5
imp 173 89
all 174
imp 175 89
spec 151 1 165
spec 150 51 177
mp 162 178 165
= 0 1
imp 180 89
imp 181 176
imp 97 182
spec 143 0 165
spec 183 1 184
spec 97 1 165
mp 97 185 186
mp 125 165 165
intro 188
intro 189
mp 156 165 190
intro 191
dne 192
refl 0
law 194
subst 124 0 1 165 195
mp 124 193 196
intro 197
mp 181 187 198
mp 176 179 199
mp 153 171 200
intro 201
intro 202
mp 164 165 203
= 1 5
mp 154 188 165
intro 206
mp 157 165 207
intro 208
dne 209
refl 1
law 211
subst 205 1 51 210 212
spec 92 51 165
subst 162 51 1 213 214
mp 162 165 215
intro 216
subst 205 1 0 165 212
spec 97 51 165
subst 162 0 1 218 219
mp 162 165 220
intro 221
mp 125 217 222
intro 223
dne 224
intro 225
mp 163 204 226
intro 227
gen 228
intro 229
= 136 17
imp 231 89
all 232
imp 233 89
spec 122 5 165
s 99
+ 236 1
= 237 17
imp 238 89
all 239
imp 240 89
= 237 5
imp 242 89
all 243
imp 244 89
imp 108 245
imp 241 246
v n4
s 248
+ 249 1
= 250 17
imp 251 89
all 252
imp 253 89
= 250 5
imp 255 89
all 256
imp 257 89
imp 108 258
imp 254 259
all 260
spec 116 6 165
spec 261 1 262
spec 247 5 263
= 17 1
imp 265 89
imp 266 245
imp 112 267
spec 143 5 165
spec 268 1 269
mp 108 270 165
mp 134 271 165
mp 140 264 272
mp 148 273 165
mp 234 235 274
intro 275
dne 276
intro 277
intro 278
gen 279
gen 280
mp 152 230 281
intro 282
spec 131 1 165
mp 125 284 165
= 250 99
imp 286 89
all 287
imp 288 89
spec 287 1 165
+ 249 5
= 291 1
+ 99 5
= 1 99
+ 248 17
= 1 295
refl 293
law 297
subst 296 293 17 165 298
refl 17
law 300
subst 294 17 293 299 301
+ 248 1
= 291 303
= 1 17
refl 5
law 306
subst 305 5 126 165 307
+ 1 99
+ 51 309
+ 99 126
+ 248 6
= 1 312
= 312 1
+ 99 172
+ 51 5
+ 248 316
= 317 1
+ 51 100
+ 248 5
+ 51 320
= 321 172
+ 1 248
= 303 323
spec 15 99 165
spec 324 1 325
refl 319
law 327
subst 322 100 309 326 328
+ 248 172
+ 51 303
= 330 331
v n5
+ 333 8
+ 333 1
+ 5 335
= 334 336
all 337
spec 34 99 165
spec 338 51 339
spec 332 1 340
subst 318 319 310 329 341
= 312 303
= 6 1
+ 1 51
spec 15 1 165
spec 14 51 346
+ 5 51
= 1 348
= 348 1
+ 1 0
s 351
+ 5 0
s 353
= 354 126
add0 1
law 356
refl 352
law 358
subst 355 351 1 357 359
addS 1 0
law 361
subst 350 352 126 360 362
refl 345
law 364
subst 349 345 126 363 365
subst 344 345 172 347 366
refl 311
law 368
subst 343 126 172 367 369
subst 314 315 310 342 370
subst 313 311 310 371 369
+ 51 99
+ 373 1
+ 51 248
+ 375 5
= 376 1
+ 375 1
= 378 331
+ 316 1
+ 51 8
= 380 381
all 382
spec 23 51 165
spec 383 99 384
spec 379 1 385
subst 377 319 310 329 386
= 291 13
= 249 1
+ 99 51
spec 324 51 325
+ 248 51
= 1 392
= 392 1
+ 99 0
s 395
+ 248 0
s 397
= 398 126
add0 99
law 400
refl 396
law 402
subst 399 395 99 401 403
addS 99 0
law 405
subst 394 396 236 404 406
refl 390
law 408
subst 393 390 236 407 409
subst 389 390 373 391 410
refl 237
law 412
subst 388 236 373 411 413
subst 292 374 310 387 414
subst 292 310 311 372 415
subst 304 126 5 308 416
subst 292 293 17 302 417
mp 238 290 418
intro 419
mp 289 165 420
intro 421
gen 422
mp 129 285 423
intro 424
dne 425
mp 241 165 426
intro 427
= 99 1
= 99 100
= 1 395
+ 17 0
add0 17
law 433
refl 432
law 435
subst 431 432 17 434 436
subst 430 0 1 218 437
subst 429 25 5 165 438
mp 37 165 439
intro 440
dne 441
mp 241 165 442
intro 443
mp 125 428 444
intro 445
dne 446
mp 241 165 447
intro 448
gen 449
mp 107 165 450
intro 451
dne 452
intro 453
intro 454
gen 455
gen 456
mp 144 283 457
intro 458
= 126 0
imp 460 89
= 6 126
imp 462 89
all 463
imp 464 89
imp 461 465
imp 131 466
all 467
= 0 0
imp 469 89
= 0 126
imp 471 89
all 472
imp 473 89
imp 470 474
ind 131
mp 469 165 195
intro 477
dne 478
intro 479
mp 475 476 480
= 126 126
spec 463 1 165
refl 126
law 484
mp 482 483 485
intro 486
intro 487
intro 488
gen 489
mp 468 481 490
mp 132 459 491
intro 492
nz 1
law 494
+ 5 126
= 496 353
+ 1 6
= 498 351
= 6 0
imp 499 500
+ 1 135
= 502 13
= 135 5
imp 503 504
all 505
spec 46 126 165
spec 506 0 507
spec 501 5 508
+ 17 6
= 510 1
+ 135 5
= 512 1
= 1 432
add0 5
law 515
refl 353
law 517
subst 514 353 5 516 518
subst 513 5 353 519 165
+ 51 13
= 1 512
+ 51 17
+ 523 5
= 524 1
+ 51 18
= 526 172
= 25 42
spec 15 5 165
spec 528 1 529
refl 381
law 531
subst 527 8 13 530 532
+ 523 1
+ 51 25
= 534 535
spec 383 5 384
spec 536 1 537
subst 525 381 521 533 538
= 512 13
= 135 1
spec 528 51 529
+ 17 51
= 1 543
= 543 1
s 432
= 546 126
refl 354
law 548
subst 547 353 5 516 549
addS 5 0
law 551
subst 545 354 6 550 552
refl 348
law 554
subst 544 348 6 553 555
subst 541 348 316 542 556
refl 7
law 558
subst 540 6 316 557 559
subst 513 380 521 539 560
subst 522 7 521 561 559
+ 5 172
+ 17 316
= 564 1
+ 17 172
= 566 535
+ 99 8
+ 5 100
= 568 569
all 570
spec 34 5 165
spec 571 51 572
spec 567 1 573
subst 565 381 521 533 574
= 510 25
refl 496
law 577
subst 576 126 172 367 578
subst 511 563 521 575 579
subst 511 521 7 562 580
subst 511 7 353 520 581
mp 497 509 582
mp 460 495 583
mp 89 165 584
intro 585
gen 586
mp 120 165 587
intro 588
dne 589
intro 590
gen 591
mp 123 493 592
intro 593
= 303 17
imp 595 89
all 596
imp 597 89
= 335 99
imp 599 89
all 600
imp 601 89
+ 248 8
= 603 17
spec 600 8 165
+ 333 18
= 606 1
= 1 320
refl 100
law 609
subst 608 100 17 165 610
subst 294 17 100 611 301
= 606 13
= 1 248
+ 333 17
= 1 615
refl 320
law 617
subst 616 320 99 165 618
refl 99
law 620
subst 614 99 320 619 621
+ 5 248
+ 1 623
+ 320 1
+ 615 5
= 1 626
= 626 1
+ 623 1
+ 17 333
+ 630 5
= 631 1
+ 5 323
spec 571 1 572
spec 32 248 634
+ 5 303
+ 333 5
+ 17 637
= 638 25
+ 1 333
= 335 640
spec 15 248 165
spec 641 1 642
refl 636
law 644
subst 639 303 323 643 645
+ 630 1
+ 17 335
= 647 648
+ 293 1
= 650 568
all 651
spec 23 5 165
spec 652 248 653
spec 649 1 654
subst 632 636 633 646 655
subst 632 633 624 635 656
= 626 13
spec 641 5 642
refl 625
law 660
subst 658 320 623 659 661
subst 628 629 624 657 662
subst 627 625 624 663 661
+ 248 13
+ 5 17
+ 333 666
= 667 1
+ 1 320
+ 5 615
= 670 8
refl 669
law 672
subst 671 320 623 659 673
v n6
+ 675 8
+ 675 1
+ 5 677
= 676 678
all 679
spec 34 248 165
spec 680 1 681
spec 337 5 682
subst 668 669 624 674 683
= 606 335
refl 603
law 686
subst 685 8 13 530 687
subst 607 665 624 684 688
subst 607 624 625 664 689
subst 613 320 99 622 690
subst 607 100 17 612 691
mp 604 605 692
intro 693
mp 602 165 694
intro 695
gen 696
mp 103 165 697
intro 698
dne 699
mp 598 165 700
intro 701
gen 702
mp 103 165 703
intro 704
dne 705
intro 706
intro 707
gen 708
gen 709
gen 710
mp 117 594 711
intro 712
spec 95 1 165
spec 3 1 165
mp 3 714 715
intro 716
gen 717
mp 98 713 718
intro 719
= 351 1
spec 90 0 165
mp 721 722 357
intro 723
gen 724
mp 93 720 725
intro 726
* 69 126
* 5 126
* 17 729
= 728 730
imp 84 731
all 732
* 59 0
* 1 0
* 5 735
= 734 736
ind 84
* 69 0
= 739 1
* 5 0
* 17 0
= 742 70
= 1 741
mul0 1
law 745
refl 735
law 747
subst 744 735 0 746 748
refl 741
law 750
subst 743 0 735 749 751
= 1 742
mul0 5
law 754
subst 753 741 0 755 751
subst 180 741 736 752 756
mul0 59
law 758
subst 740 0 736 757 759
mp 737 738 760
* 99 17
* 762 6
= 763 1
+ 82 69
* 762 5
+ 766 762
= 767 1
+ 83 69
* 99 69
+ 770 762
= 771 1
+ 59 5
* 17 773
+ 69 17
* 99 775
* 99 1
= 776 777
* 17 6
= 1 779
mulS 5 1
law 781
refl 729
law 783
subst 780 729 773 782 784
refl 774
law 786
subst 778 773 729 785 787
= 1 776
+ 69 1
* 99 790
+ 770 777
= 791 792
* 248 8
* 248 5
* 248 1
+ 795 796
= 794 797
all 798
spec 74 17 165
spec 799 59 800
spec 793 5 801
subst 789 774 769 802 787
subst 772 774 730 788 803
+ 1 762
= 767 805
refl 765
law 807
subst 806 82 83 165 808
subst 768 769 730 804 809
mulS 69 1
law 811
subst 764 765 730 810 812
intro 813
gen 814
mp 733 761 815
gen 816
gen 817
mp 87 727 818
intro 819
+ 99 17
* 821 5
= 822 1
* 1 18
* 5 821
= 825 1
* 1 17
+ 827 64
* 5 99
* 5 17
+ 829 830
= 831 1
+ 70 64
* 99 5
+ 834 830
+ 834 1
= 835 836
spec 66 1 165
spec 65 5 838
refl 833
law 840
subst 837 64 59 839 841
+ 1 830
= 831 843
spec 65 17 838
refl 828
law 846
subst 844 827 70 845 847
subst 832 833 77 842 848
* 5 100
+ 829 59
= 850 851
spec 74 1 165
spec 73 17 853
spec 852 5 854
subst 826 828 77 849 855
* 821 1
* 1 821
= 857 858
spec 66 18 165
spec 859 1 860
subst 823 824 77 856 861
gen 862
gen 863
gen 864
mp 81 820 865
intro 866
* 17 496
* 17 126
+ 69 869
= 868 870
imp 72 871
all 872
* 5 351
+ 59 741
= 874 875
ind 72
* 17 353
= 878 1
= 69 1
+ 59 0
+ 69 0
= 882 790
refl 881
law 884
subst 883 0 741 756 885
= 1 882
add0 59
law 888
subst 887 881 59 889 885
subst 880 881 875 886 890
= 878 70
refl 874
law 893
subst 892 351 1 357 894
subst 879 59 875 891 895
mp 876 877 896
* 99 510
= 898 1
* 17 9
s 18
* 99 901
= 902 1
+ 68 17
* 99 18
+ 905 99
= 906 1
+ 71 17
+ 762 834
+ 909 99
= 910 1
+ 70 17
+ 69 912
+ 834 99
+ 762 914
+ 762 1
= 915 916
* 99 6
= 1 918
mulS 17 1
law 920
refl 869
law 922
subst 919 869 912 921 923
refl 913
law 925
subst 917 912 869 924 926
+ 909 1
+ 762 836
= 928 929
* 248 99
+ 931 5
+ 932 1
+ 931 8
= 933 934
all 935
spec 23 69 165
spec 936 70 937
spec 930 17 938
subst 911 913 870 927 939
= 906 309
refl 904
law 942
subst 941 68 71 165 943
subst 907 908 870 940 944
mulS 17 8
law 946
subst 903 904 870 945 947
= 898 777
addS 5 1
law 950
refl 868
law 952
subst 949 496 9 951 953
subst 899 900 870 948 954
intro 955
gen 956
mp 873 897 957
gen 958
gen 959
mp 75 867 960
intro 961
* 126 5
= 729 963
imp 65 964
all 965
= 735 48
ind 65
= 741 1
* 0 5
= 1 970
spec 49 1 165
refl 48
law 973
subst 971 48 0 972 974
subst 969 0 48 975 746
mp 967 968 976
= 779 1
= 775 1
+ 64 5
* 6 17
= 1 981
spec 62 1 165
spec 61 5 983
refl 963
law 985
subst 982 963 980 984 986
= 775 42
refl 773
law 989
subst 988 59 64 165 990
subst 979 980 963 987 991
subst 978 773 963 992 782
intro 993
gen 994
mp 966 977 995
gen 996
mp 67 962 997
intro 998
* 6 126
+ 729 126
= 1000 1001
imp 61 1002
all 1003
* 126 0
+ 735 0
= 1005 1006
ind 61
* 6 0
= 1009 1
+ 741 0
= 1 1011
add0 735
law 1013
refl 1006
law 1015
subst 1012 1006 735 1014 1016
subst 180 735 1006 1017 749
mul0 126
law 1019
subst 1010 0 1006 1018 1020
mp 1007 1008 1021
* 135 6
= 1023 1
+ 58 6
* 135 5
+ 1026 135
= 1027 1
+ 60 6
+ 69 5
+ 1030 135
= 1031 1
+ 60 5
s 1033
+ 1030 17
s 1035
= 1036 1
+ 773 1
s 1038
+ 775 5
s 1040
= 1041 1
+ 773 126
+ 775 6
= 1044 498
refl 1043
law 1046
subst 1045 773 729 785 1047
= 1 1044
addS 773 1
law 1050
subst 1049 1043 1039 1051 1047
subst 1042 1043 1001 1048 1052
= 1036 126
+ 1030 1
+ 790 5
= 1055 1056
+ 762 5
+ 1058 1
+ 916 5
= 1059 1060
all 1061
spec 29 59 165
spec 1062 1 1063
spec 1057 5 1064
refl 1034
law 1066
subst 1054 1033 1038 1065 1067
subst 1037 1039 1001 1053 1068
addS 60 5
law 1070
subst 1032 1034 1001 1069 1071
= 1027 502
refl 1025
law 1074
subst 1073 58 60 165 1075
subst 1028 1029 1001 1072 1076
mulS 6 1
law 1078
subst 1024 1025 1001 1077 1079
intro 1080
gen 1081
mp 1004 1022 1082
gen 1083
mp 63 999 1084
intro 1085
* 51 126
= 1087 126
imp 56 1088
all 1089
* 51 0
= 1091 0
ind 56
mul0 51
law 1094
mp 1092 1093 1095
* 51 6
= 1097 1
+ 55 51
* 51 5
+ 1100 51
= 1101 1
+ 55 0
s 1103
+ 1100 0
s 1105
= 1106 1
s 55
s 1100
= 1109 126
refl 1108
law 1111
subst 1110 55 1 165 1112
= 1106 126
add0 55
law 1115
refl 1104
law 1117
subst 1114 1103 55 1116 1118
subst 1107 1108 126 1113 1119
addS 55 0
law 1121
subst 1102 1104 126 1120 1122
mulS 51 1
law 1124
subst 1098 1099 126 1123 1125
intro 1126
gen 1127
mp 1090 1096 1128
mp 57 1086 1129
intro 1130
* 5 51
= 1132 1
+ 735 1
+ 741 5
= 1135 1
= 1135 13
refl 1134
law 1138
subst 1137 735 0 746 1139
subst 1136 2 1 715 1140
mulS 1 0
law 1142
subst 1133 1134 1 1141 1143
gen 1144
mp 54 1131 1145
intro 1146
* 0 126
= 1148 0
imp 49 1149
all 1150
* 0 0
= 1152 0
ind 49
mul0 0
law 1155
mp 1153 1154 1156
* 0 6
= 1158 1
+ 48 0
+ 970 0
= 1161 1
add0 48
law 1163
subst 1162 48 0 165 1164
mulS 0 1
law 1166
subst 1159 1160 0 1165 1167
intro 1168
gen 1169
mp 1151 1157 1170
mp 50 1147 1171
intro 1172
= 100 25
= 99 17
imp 1174 1175
= 303 8
= 248 5
imp 1177 1178
all 1179
spec 40 17 165
spec 1180 5 1181
spec 1176 1 1182
= 293 1
+ 5 99
= 1185 1
spec 14 5 346
subst 1186 13 8 1187 165
= 100 309
spec 15 17 165
spec 1189 1 1190
subst 1184 42 8 1188 1191
mp 36 1183 1192
intro 1193
gen 1194
gen 1195
gen 1196
mp 47 1173 1197
intro 1198
+ 17 126
= 1200 496
imp 1201 37
imp 38 1202
all 1203
= 353 351
imp 1205 133
ind 38
= 432 1
subst 1208 351 1 357 165
subst 265 353 1 1209 519
intro 1210
mp 1206 1207 1211
s 25
= 1213 9
inj 25 8
law 1215
s 293
= 1217 1
+ 99 6
= 1219 1
subst 1220 496 9 951 165
= 1 1219
addS 17 1
law 1223
refl 1200
law 1225
subst 1222 1200 1213 1224 1226
subst 1218 1200 9 1221 1227
mp 1214 1216 1228
mp 36 165 1229
intro 1230
intro 1231
gen 1232
mp 1204 1212 1233
gen 1234
gen 1235
mp 41 1199 1236
intro 1237
+ 99 18
= 1239 1
+ 821 5
= 1241 1
+ 666 1
+ 17 99
+ 1244 1
+ 17 100
= 1245 1246
spec 652 17 653
spec 1247 1 1248
= 1241 13
spec 1189 5 1190
refl 19
law 1252
subst 1250 18 666 1251 1253
subst 1242 1243 31 1249 1254
= 1 1241
+ 821 1
+ 99 25
= 1257 1258
= 625 603
all 1260
spec 23 17 165
spec 1261 5 1262
spec 1259 1 1263
subst 1256 19 20 1264 1253
subst 1240 19 31 1255 1265
gen 1266
gen 1267
gen 1268
mp 35 1238 1269
intro 1270
+ 17 13
+ 293 17
= 1 1273
spec 1261 1 1262
spec 651 5 1275
refl 26
law 1277
subst 1274 26 1272 1276 1278
= 1239 100
refl 20
law 1281
subst 1280 8 13 530 1282
subst 1240 1272 26 1279 1283
subst 1242 20 26 1284 1264
gen 1285
gen 1286
gen 1287
mp 30 1271 1288
intro 1289
+ 18 126
+ 17 496
= 1291 1292
imp 21 1293
all 1294
+ 8 0
+ 5 351
= 1296 1297
ind 21
+ 18 0
= 1300 1
= 18 25
= 1 353
refl 351
law 1304
subst 1303 351 1 357 1305
refl 8
law 1307
subst 1302 1 351 1306 1308
add0 8
law 1310
subst 1301 8 1297 1309 1311
mp 1298 1299 1312
+ 821 6
= 1314 1
s 19
s 1241
= 1317 1
s 20
s 1239
= 1320 1
+ 17 9
+ 99 901
= 1323 100
= 1 510
subst 1325 496 9 951 578
refl 1322
law 1327
subst 1324 9 496 1326 1328
= 1 1323
addS 17 8
law 1331
subst 1330 1322 1319 1332 1328
subst 1321 1322 1292 1329 1333
= 1317 126
refl 1316
law 1336
subst 1335 19 20 165 1337
subst 1318 1319 1292 1334 1338
addS 18 1
law 1340
subst 1315 1316 1292 1339 1341
intro 1342
gen 1343
mp 1295 1313 1344
gen 1345
gen 1346
mp 24 1290 1347
intro 1348
+ 126 5
= 496 1350
imp 14 1351
all 1352
= 351 2
ind 14
= 353 1
+ 0 5
= 1 1357
refl 2
law 1359
subst 1358 2 1 715 1360
subst 1356 1 2 1361 357
mp 1354 1355 1362
= 901 1
s 13
+ 6 17
= 1 1366
spec 11 1 165
spec 10 5 1368
refl 1350
law 1370
subst 1367 1350 1365 1369 1371
= 901 126
refl 9
law 1374
subst 1373 8 13 165 1375
subst 1364 1365 1350 1372 1376
subst 511 9 1350 1377 951
intro 1378
gen 1379
mp 1353 1363 1380
gen 1381
mp 16 1349 1382
intro 1383
+ 6 126
s 496
= 1385 1386
imp 10 1387
all 1388
+ 126 0
= 1390 352
ind 10
+ 6 0
= 1393 1
subst 462 1 351 1306 485
add0 126
law 1396
subst 1394 126 352 1395 1397
mp 1391 1392 1398
+ 135 6
= 1400 1
s 7
s 512
= 1403 1
s 9
s 901
= 1406 126
refl 1405
law 1408
subst 1407 9 496 1326 1409
= 1403 126
refl 1402
law 1412
subst 1411 7 9 165 1413
subst 1404 1405 1386 1410 1414
addS 6 1
law 1416
subst 1401 1402 1386 1415 1417
intro 1418
gen 1419
mp 1389 1399 1420
gen 1421
mp 12 1384 1422
intro 1423
+ 0 126
= 1425 126
imp 3 1426
all 1427
+ 0 0
= 1429 0
ind 3
add0 0
law 1432
mp 1430 1431 1433
+ 0 6
= 1435 1
s 2
s 1357
= 1438 126
refl 1437
law 1440
subst 1439 2 1 165 1441
addS 0 1
law 1443
subst 1436 1437 126 1442 1444
intro 1445
gen 1446
mp 1428 1434 1447
mp 4 1424 1448"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, (((n0 + n1) = (Nat.succ 0)) → False)) → False) → (((((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → False)) → False) → False)) → (((((((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → False)) → False) → False) → ((∀ n1 : Nat, (((n0 + n1) = (Nat.succ 0)) → False)) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, ((n0 + n1) = (Nat.succ 0))) → ((((n0 = 0) → False) ∧ ((n0 = (Nat.succ 0)) → False)) → False)) ∧ (((((n0 = 0) → False) ∧ ((n0 = (Nat.succ 0)) → False)) → False) → (∃ n1 : Nat, ((n0 + n1) = (Nat.succ 0)))))) :=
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
