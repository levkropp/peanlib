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
z
s 1
= 0 2
v n0
= 4 2
imp 3 5
bot
imp 3 7
= 4 1
imp 8 9
imp 9 8
imp 10 7
imp 11 12
imp 13 7
imp 5 3
imp 6 7
imp 15 16
imp 17 7
imp 18 7
imp 14 19
imp 20 7
imp 10 21
imp 6 22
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
= 5 1
= 25 5
imp 95 89
all 96
imp 97 89
imp 94 98
all 99
all 100
v n3
+ 102 1
= 103 17
imp 104 89
all 105
imp 106 89
= 103 5
imp 108 89
all 109
imp 110 89
imp 98 111
imp 107 112
all 113
all 114
all 115
s 17
+ 117 1
= 118 6
imp 119 89
all 120
imp 121 89
imp 98 122
all 123
all 124
= 7 5
imp 126 89
all 127
imp 128 89
imp 129 89
all 130
= 118 5
imp 132 89
all 133
imp 134 89
imp 94 89
imp 135 136
all 137
all 138
+ 51 1
= 140 6
imp 141 89
all 142
imp 143 89
all 144
= 1 51
= 5 51
imp 146 147
imp 147 146
imp 149 89
imp 148 150
imp 151 89
= 1 0
imp 147 89
imp 153 154
imp 154 153
imp 156 89
imp 155 157
imp 158 89
hyp
= 0 51
= 140 51
imp 162 89
all 163
imp 164 89
= 140 5
imp 166 89
all 167
imp 168 89
= 0 1
imp 170 89
imp 169 171
spec 138 0 160
spec 172 51 173
spec 144 0 160
mp 165 174 175
mp 147 160 160
= 1 5
refl 1
law 179
subst 178 1 0 160 180
subst 170 1 51 177 181
mp 161 176 182
intro 183
intro 184
mp 155 160 185
mp 154 160 160
intro 187
mp 156 186 188
intro 189
mp 159 160 190
subst 178 1 0 187 180
subst 170 1 51 160 192
mp 161 176 193
intro 194
dne 195
intro 196
mp 148 160 197
intro 177
mp 149 198 199
intro 200
mp 152 191 201
intro 202
intro 203
intro 204
gen 205
gen 206
intro 207
imp 92 144
spec 124 0 160
spec 209 1 210
spec 92 1 160
mp 92 211 212
gen 213
mp 145 208 214
intro 215
= 118 17
imp 217 89
all 218
imp 219 89
spec 130 5 160
= 8 17
imp 222 89
all 223
imp 224 89
s 102
+ 226 1
= 227 17
imp 228 89
all 229
imp 230 89
= 227 5
imp 232 89
all 233
imp 234 89
imp 98 235
imp 231 236
v n4
s 238
+ 239 1
= 240 17
imp 241 89
all 242
imp 243 89
= 240 5
imp 245 89
all 246
imp 247 89
imp 98 248
imp 244 249
all 250
spec 115 6 160
spec 251 1 252
spec 237 5 253
mp 135 254 160
spec 100 1 160
spec 99 5 256
= 1 17
refl 5
law 259
subst 258 5 1 160 260
mp 178 257 261
mp 225 255 262
mp 220 221 263
intro 264
intro 265
gen 266
gen 267
mp 139 216 268
intro 269
s 1
= 271 0
nz 1
law 273
+ 5 271
+ 5 0
= 275 276
+ 1 6
+ 1 0
= 278 279
= 6 0
imp 280 281
+ 1 117
= 283 13
= 117 5
imp 284 285
all 286
spec 46 271 160
spec 287 0 288
spec 282 5 289
+ 17 6
= 291 1
+ 117 5
= 293 1
+ 17 0
= 1 295
add0 5
law 297
refl 276
law 299
subst 296 276 5 298 300
subst 294 5 276 301 160
+ 51 13
= 1 293
+ 51 5
+ 305 1
+ 51 17
+ 307 5
= 308 1
+ 51 8
+ 51 18
= 311 140
= 25 42
spec 15 5 160
spec 313 1 314
refl 310
law 316
subst 312 8 13 315 317
+ 307 1
+ 51 25
= 319 320
= 306 310
all 322
spec 23 51 160
spec 323 5 324
spec 321 1 325
subst 309 310 303 318 326
= 293 13
= 117 1
+ 5 51
spec 313 51 314
+ 17 51
= 1 332
= 332 1
s 276
s 295
= 336 271
refl 335
law 338
subst 337 276 5 298 339
addS 5 0
law 341
subst 334 335 6 340 342
refl 330
law 344
subst 333 330 6 343 345
subst 329 330 305 331 346
refl 7
law 348
subst 328 6 305 347 349
subst 294 306 303 327 350
subst 304 7 303 351 349
+ 5 140
+ 17 305
= 354 1
+ 17 140
= 356 320
+ 102 8
+ 5 103
= 358 359
all 360
spec 34 5 160
spec 361 51 362
spec 357 1 363
subst 355 310 303 318 364
= 291 25
= 6 1
+ 1 51
spec 15 1 160
spec 14 51 369
= 1 330
= 330 1
s 279
= 335 271
add0 1
law 375
refl 373
law 377
subst 374 279 1 376 378
addS 1 0
law 380
subst 372 373 271 379 381
refl 368
law 383
subst 371 368 271 382 384
subst 367 368 140 370 385
refl 275
law 387
subst 366 271 140 386 388
subst 292 353 303 365 389
subst 292 303 7 352 390
subst 292 7 276 302 391
mp 277 290 392
mp 272 274 393
mp 89 160 394
intro 395
gen 396
mp 128 160 397
intro 398
dne 399
intro 400
gen 401
mp 131 270 402
intro 403
= 227 117
imp 405 89
all 406
imp 407 89
spec 406 1 160
+ 226 5
= 410 271
+ 102 5
= 1 412
refl 25
law 414
subst 413 25 5 160 415
subst 258 5 25 416 260
= 410 1
+ 51 42
s 25
s 412
= 1 421
= 421 1
+ 42 51
+ 5 102
+ 425 51
= 426 1
+ 1 307
= 353 310
spec 34 1 160
spec 33 51 430
spec 429 17 431
+ 1 332
+ 102 51
+ 5 434
= 435 8
+ 1 102
= 103 437
spec 15 17 160
spec 438 51 439
refl 433
law 441
subst 436 332 307 440 442
+ 425 1
= 444 359
spec 23 1 160
spec 22 17 446
spec 445 51 447
subst 427 433 428 443 448
subst 427 428 419 432 449
s 42
= 1 426
+ 42 0
s 453
+ 425 0
s 455
= 456 271
add0 42
law 458
refl 454
law 460
subst 457 453 42 459 461
addS 42 0
law 463
subst 427 454 451 462 464
refl 424
law 466
subst 452 424 451 465 467
= 421 271
spec 438 1 439
refl 420
law 471
subst 469 25 42 470 472
subst 423 451 424 468 473
subst 423 424 419 450 474
subst 422 420 419 475 472
+ 51 102
+ 477 5
= 478 1
+ 51 412
= 480 140
refl 320
law 482
subst 481 25 42 470 483
+ 477 1
+ 51 103
= 485 486
spec 323 17 324
spec 487 1 488
subst 479 320 419 484 489
= 410 13
= 226 1
= 1 434
= 434 1
+ 102 0
s 495
= 496 271
add0 17
law 498
refl 336
law 500
subst 497 295 17 499 501
addS 17 0
law 503
subst 494 336 117 502 504
refl 332
law 506
subst 493 332 117 505 507
subst 492 332 307 440 508
refl 118
law 510
subst 491 117 307 509 511
subst 418 319 419 490 512
subst 418 419 420 476 513
subst 411 25 5 417 514
mp 119 409 515
intro 516
mp 408 160 517
intro 518
gen 519
mp 97 160 520
intro 521
dne 522
intro 523
gen 524
gen 525
mp 125 404 526
intro 527
+ 238 1
= 529 17
imp 530 89
all 531
imp 532 89
v n5
+ 534 1
= 535 102
imp 536 89
all 537
imp 538 89
+ 238 8
= 540 17
spec 537 8 160
+ 534 18
= 543 1
= 1 102
+ 238 5
= 1 546
refl 103
law 548
subst 547 103 17 160 549
refl 17
law 551
subst 545 17 103 550 552
= 543 13
= 1 238
+ 534 17
= 1 556
refl 546
law 558
subst 557 546 102 160 559
refl 102
law 561
subst 555 102 546 560 562
+ 5 238
+ 1 564
+ 546 1
+ 556 5
= 1 567
= 567 1
+ 564 1
+ 17 534
+ 571 5
= 572 1
+ 1 238
+ 5 574
spec 361 1 362
spec 32 238 576
+ 5 529
+ 534 5
+ 17 579
= 580 25
+ 1 534
= 535 582
spec 15 238 160
spec 583 1 584
refl 578
law 586
subst 581 529 574 585 587
+ 571 1
+ 17 535
= 589 590
+ 412 1
= 592 358
all 593
spec 23 5 160
spec 594 238 595
spec 591 1 596
subst 573 578 575 588 597
subst 573 575 565 577 598
= 567 13
spec 583 5 584
refl 566
law 602
subst 600 546 564 601 603
subst 569 570 565 599 604
subst 568 566 565 605 603
+ 238 13
+ 5 17
+ 534 608
= 609 1
+ 1 546
+ 5 556
= 612 8
refl 611
law 614
subst 613 546 564 601 615
+ 534 8
+ 5 535
= 617 618
v n6
+ 620 8
+ 620 1
+ 5 622
= 621 623
all 624
spec 34 238 160
spec 625 1 626
spec 619 5 627
subst 610 611 565 616 628
= 543 535
refl 540
law 631
subst 630 8 13 315 632
subst 544 607 565 629 633
subst 544 565 566 606 634
subst 554 546 102 563 635
subst 544 103 17 553 636
mp 541 542 637
intro 638
mp 539 160 639
intro 640
gen 641
mp 106 160 642
intro 643
dne 644
mp 533 160 645
intro 646
gen 647
mp 106 160 648
intro 649
dne 650
intro 651
intro 652
gen 653
gen 654
gen 655
mp 116 528 656
intro 657
= 276 1
spec 96 0 160
= 295 1
subst 661 5 1 160 298
mp 659 660 662
intro 663
intro 664
gen 665
gen 666
mp 101 658 667
intro 668
spec 90 1 160
spec 3 1 160
mp 3 670 671
intro 672
gen 673
mp 93 669 674
intro 675
* 69 271
* 5 271
* 17 678
= 677 679
imp 84 680
all 681
* 59 0
* 1 0
* 5 684
= 683 685
ind 84
* 69 0
= 688 1
* 5 0
* 17 0
= 691 70
= 1 690
mul0 1
law 694
refl 684
law 696
subst 693 684 0 695 697
refl 690
law 699
subst 692 0 684 698 700
= 1 691
mul0 5
law 703
subst 702 690 0 704 700
subst 170 690 685 701 705
mul0 59
law 707
subst 689 0 685 706 708
mp 686 687 709
* 102 17
* 711 6
= 712 1
+ 82 69
* 711 5
+ 715 711
= 716 1
+ 83 69
* 102 69
+ 719 711
= 720 1
+ 59 5
* 17 722
+ 69 17
* 102 724
* 102 1
= 725 726
* 17 6
= 1 728
mulS 5 1
law 730
refl 678
law 732
subst 729 678 722 731 733
refl 723
law 735
subst 727 722 678 734 736
= 1 725
+ 69 1
* 102 739
+ 719 726
= 740 741
* 238 8
* 238 5
* 238 1
+ 744 745
= 743 746
all 747
spec 74 17 160
spec 748 59 749
spec 742 5 750
subst 738 723 718 751 736
subst 721 723 679 737 752
+ 1 711
= 716 754
refl 714
law 756
subst 755 82 83 160 757
subst 717 718 679 753 758
mulS 69 1
law 760
subst 713 714 679 759 761
intro 762
gen 763
mp 682 710 764
gen 765
gen 766
mp 87 676 767
intro 768
+ 102 17
* 770 5
= 771 1
* 1 18
* 5 770
= 774 1
* 1 17
+ 776 64
* 5 102
* 5 17
+ 778 779
= 780 1
+ 70 64
* 102 5
+ 783 779
+ 783 1
= 784 785
spec 66 1 160
spec 65 5 787
refl 782
law 789
subst 786 64 59 788 790
+ 1 779
= 780 792
spec 65 17 787
refl 777
law 795
subst 793 776 70 794 796
subst 781 782 77 791 797
* 5 103
+ 778 59
= 799 800
spec 74 1 160
spec 73 17 802
spec 801 5 803
subst 775 777 77 798 804
* 770 1
* 1 770
= 806 807
spec 66 18 160
spec 808 1 809
subst 772 773 77 805 810
gen 811
gen 812
gen 813
mp 81 769 814
intro 815
* 17 275
* 17 271
+ 69 818
= 817 819
imp 72 820
all 821
* 5 279
+ 59 690
= 823 824
ind 72
* 17 276
= 827 1
= 69 1
+ 59 0
+ 69 0
= 831 739
refl 830
law 833
subst 832 0 690 705 834
= 1 831
add0 59
law 837
subst 836 830 59 838 834
subst 829 830 824 835 839
= 827 70
refl 823
law 842
subst 841 279 1 376 843
subst 828 59 824 840 844
mp 825 826 845
* 102 291
= 847 1
* 17 9
s 18
* 102 850
= 851 1
+ 68 17
* 102 18
+ 854 102
= 855 1
+ 71 17
+ 711 783
+ 858 102
= 859 1
+ 70 17
+ 69 861
+ 783 102
+ 711 863
+ 711 1
= 864 865
* 102 6
= 1 867
mulS 17 1
law 869
refl 818
law 871
subst 868 818 861 870 872
refl 862
law 874
subst 866 861 818 873 875
+ 858 1
+ 711 785
= 877 878
* 238 102
+ 880 5
+ 881 1
+ 880 8
= 882 883
all 884
spec 23 69 160
spec 885 70 886
spec 879 17 887
subst 860 862 819 876 888
= 855 437
refl 853
law 891
subst 890 68 71 160 892
subst 856 857 819 889 893
mulS 17 8
law 895
subst 852 853 819 894 896
= 847 726
addS 5 1
law 899
refl 817
law 901
subst 898 275 9 900 902
subst 848 849 819 897 903
intro 904
gen 905
mp 822 846 906
gen 907
gen 908
mp 75 816 909
intro 910
* 271 5
= 678 912
imp 65 913
all 914
= 684 48
ind 65
= 690 1
* 0 5
= 1 919
spec 49 1 160
refl 48
law 922
subst 920 48 0 921 923
subst 918 0 48 924 695
mp 916 917 925
= 728 1
= 724 1
+ 64 5
* 6 17
= 1 930
spec 62 1 160
spec 61 5 932
refl 912
law 934
subst 931 912 929 933 935
= 724 42
refl 722
law 938
subst 937 59 64 160 939
subst 928 929 912 936 940
subst 927 722 912 941 731
intro 942
gen 943
mp 915 926 944
gen 945
mp 67 911 946
intro 947
* 6 271
+ 678 271
= 949 950
imp 61 951
all 952
* 271 0
+ 684 0
= 954 955
ind 61
* 6 0
= 958 1
+ 690 0
= 1 960
add0 684
law 962
refl 955
law 964
subst 961 955 684 963 965
subst 170 684 955 966 698
mul0 271
law 968
subst 959 0 955 967 969
mp 956 957 970
* 117 6
= 972 1
+ 58 6
* 117 5
+ 975 117
= 976 1
+ 60 6
+ 69 5
+ 979 117
= 980 1
+ 60 5
s 982
+ 979 17
s 984
= 985 1
+ 722 1
s 987
+ 724 5
s 989
= 990 1
+ 722 271
+ 724 6
= 993 278
refl 992
law 995
subst 994 722 678 734 996
= 1 993
addS 722 1
law 999
subst 998 992 988 1000 996
subst 991 992 950 997 1001
= 985 271
+ 979 1
+ 739 5
= 1004 1005
+ 711 5
+ 1007 1
+ 865 5
= 1008 1009
all 1010
spec 29 59 160
spec 1011 1 1012
spec 1006 5 1013
refl 983
law 1015
subst 1003 982 987 1014 1016
subst 986 988 950 1002 1017
addS 60 5
law 1019
subst 981 983 950 1018 1020
= 976 283
refl 974
law 1023
subst 1022 58 60 160 1024
subst 977 978 950 1021 1025
mulS 6 1
law 1027
subst 973 974 950 1026 1028
intro 1029
gen 1030
mp 953 971 1031
gen 1032
mp 63 948 1033
intro 1034
* 51 271
= 1036 271
imp 56 1037
all 1038
* 51 0
= 1040 0
ind 56
mul0 51
law 1043
mp 1041 1042 1044
* 51 6
= 1046 1
+ 55 51
* 51 5
+ 1049 51
= 1050 1
+ 55 0
s 1052
+ 1049 0
s 1054
= 1055 1
s 55
s 1049
= 1058 271
refl 1057
law 1060
subst 1059 55 1 160 1061
= 1055 271
add0 55
law 1064
refl 1053
law 1066
subst 1063 1052 55 1065 1067
subst 1056 1057 271 1062 1068
addS 55 0
law 1070
subst 1051 1053 271 1069 1071
mulS 51 1
law 1073
subst 1047 1048 271 1072 1074
intro 1075
gen 1076
mp 1039 1045 1077
mp 57 1035 1078
intro 1079
* 5 51
= 1081 1
+ 684 1
+ 690 5
= 1084 1
= 1084 13
refl 1083
law 1087
subst 1086 684 0 695 1088
subst 1085 2 1 671 1089
mulS 1 0
law 1091
subst 1082 1083 1 1090 1092
gen 1093
mp 54 1080 1094
intro 1095
* 0 271
= 1097 0
imp 49 1098
all 1099
* 0 0
= 1101 0
ind 49
mul0 0
law 1104
mp 1102 1103 1105
* 0 6
= 1107 1
+ 48 0
+ 919 0
= 1110 1
add0 48
law 1112
subst 1111 48 0 160 1113
mulS 0 1
law 1115
subst 1108 1109 0 1114 1116
intro 1117
gen 1118
mp 1100 1106 1119
mp 50 1096 1120
intro 1121
= 103 25
= 102 17
imp 1123 1124
= 529 8
= 238 5
imp 1126 1127
all 1128
spec 40 17 160
spec 1129 5 1130
spec 1125 1 1131
= 412 1
= 425 1
spec 14 5 369
subst 1134 13 8 1135 160
subst 1133 42 8 1136 470
mp 36 1132 1137
intro 1138
gen 1139
gen 1140
gen 1141
mp 47 1122 1142
intro 1143
+ 17 271
= 1145 275
imp 1146 37
imp 38 1147
all 1148
= 276 279
imp 1150 94
ind 38
= 17 1
subst 661 279 1 376 160
subst 1153 276 1 1154 301
intro 1155
mp 1151 1152 1156
= 420 9
inj 25 8
law 1159
+ 102 6
= 1161 1
subst 1162 275 9 900 160
= 1 1161
addS 17 1
law 1165
refl 1145
law 1167
subst 1164 1145 420 1166 1168
subst 423 1145 9 1163 1169
mp 1158 1160 1170
mp 36 160 1171
intro 1172
intro 1173
gen 1174
mp 1149 1157 1175
gen 1176
gen 1177
mp 41 1144 1178
intro 1179
+ 102 18
= 1181 1
+ 770 5
= 1183 1
+ 608 1
+ 17 102
+ 1186 1
+ 17 103
= 1187 1188
spec 594 17 595
spec 1189 1 1190
= 1183 13
spec 438 5 439
refl 19
law 1194
subst 1192 18 608 1193 1195
subst 1184 1185 31 1191 1196
= 1 1183
+ 770 1
+ 102 25
= 1199 1200
= 566 540
all 1202
spec 23 17 160
spec 1203 5 1204
spec 1201 1 1205
subst 1198 19 20 1206 1195
subst 1182 19 31 1197 1207
gen 1208
gen 1209
gen 1210
mp 35 1180 1211
intro 1212
+ 17 13
+ 412 17
= 1 1215
spec 1203 1 1204
spec 593 5 1217
refl 26
law 1219
subst 1216 26 1214 1218 1220
= 1181 103
refl 20
law 1223
subst 1222 8 13 315 1224
subst 1182 1214 26 1221 1225
subst 1184 20 26 1226 1206
gen 1227
gen 1228
gen 1229
mp 30 1213 1230
intro 1231
+ 18 271
+ 17 275
= 1233 1234
imp 21 1235
all 1236
+ 8 0
+ 5 279
= 1238 1239
ind 21
+ 18 0
= 1242 1
= 18 25
= 1 276
refl 279
law 1246
subst 1245 279 1 376 1247
refl 8
law 1249
subst 1244 1 279 1248 1250
add0 8
law 1252
subst 1243 8 1239 1251 1253
mp 1240 1241 1254
+ 770 6
= 1256 1
s 19
s 1183
= 1259 1
s 20
s 1181
= 1262 1
+ 17 9
+ 102 850
= 1265 103
= 1 291
subst 1267 275 9 900 388
refl 1264
law 1269
subst 1266 9 275 1268 1270
= 1 1265
addS 17 8
law 1273
subst 1272 1264 1261 1274 1270
subst 1263 1264 1234 1271 1275
= 1259 271
refl 1258
law 1278
subst 1277 19 20 160 1279
subst 1260 1261 1234 1276 1280
addS 18 1
law 1282
subst 1257 1258 1234 1281 1283
intro 1284
gen 1285
mp 1237 1255 1286
gen 1287
gen 1288
mp 24 1232 1289
intro 1290
+ 271 5
= 275 1292
imp 14 1293
all 1294
= 279 2
ind 14
+ 0 5
= 1 1298
refl 2
law 1300
subst 1299 2 1 671 1301
subst 659 1 2 1302 376
mp 1296 1297 1303
= 850 1
s 13
+ 6 17
= 1 1307
spec 11 1 160
spec 10 5 1309
refl 1292
law 1311
subst 1308 1292 1306 1310 1312
= 850 271
refl 9
law 1315
subst 1314 8 13 160 1316
subst 1305 1306 1292 1313 1317
subst 292 9 1292 1318 900
intro 1319
gen 1320
mp 1295 1304 1321
gen 1322
mp 16 1291 1323
intro 1324
+ 6 271
s 275
= 1326 1327
imp 10 1328
all 1329
+ 271 0
= 1331 373
ind 10
+ 6 0
= 1334 1
= 6 271
refl 271
law 1337
subst 1336 1 279 1248 1338
add0 271
law 1340
subst 1335 271 373 1339 1341
mp 1332 1333 1342
+ 117 6
= 1344 1
s 7
s 293
= 1347 1
s 9
s 850
= 1350 271
refl 1349
law 1352
subst 1351 9 275 1268 1353
= 1347 271
refl 1346
law 1356
subst 1355 7 9 160 1357
subst 1348 1349 1327 1354 1358
addS 6 1
law 1360
subst 1345 1346 1327 1359 1361
intro 1362
gen 1363
mp 1330 1343 1364
gen 1365
mp 12 1325 1366
intro 1367
+ 0 271
= 1369 271
imp 3 1370
all 1371
+ 0 0
= 1373 0
ind 3
add0 0
law 1376
mp 1374 1375 1377
+ 0 6
= 1379 1
s 2
s 1298
= 1382 271
refl 1381
law 1384
subst 1383 2 1 160 1385
addS 0 1
law 1387
subst 1380 1381 271 1386 1388
intro 1389
gen 1390
mp 1372 1378 1391
mp 4 1368 1392"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → (n1 = 0)) → ((((((n1 = 0) → ((n0 = (Nat.succ 0)) → False)) → ((((n0 = (Nat.succ 0)) → False) → (n1 = 0)) → False)) → False) → (((((n1 = (Nat.succ 0)) → (n0 = (Nat.succ 0))) → (((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → (n1 = 0)) → ((((n1 = 0) → ((n0 = (Nat.succ 0)) → False)) ∧ (((n0 = (Nat.succ 0)) → False) → (n1 = 0))) ∧ (((n1 = (Nat.succ 0)) → (n0 = (Nat.succ 0))) ∧ ((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))))))))) :=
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
