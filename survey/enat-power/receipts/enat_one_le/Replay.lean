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
  peanis_table% "z
s 0
v n0
+ 1 2
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
= 2 0
imp 10 6
imp 9 11
imp 11 9
imp 13 6
imp 12 14
imp 15 6
all 16"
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
= 7 5
imp 117 89
all 118
imp 119 89
imp 120 89
all 121
s 17
+ 123 1
= 124 5
imp 125 89
all 126
imp 127 89
imp 94 89
imp 128 129
all 130
all 131
= 1 0
imp 133 89
s 1
= 5 135
imp 136 89
all 137
imp 138 89
imp 134 139
all 140
imp 129 128
imp 98 142
all 143
all 144
+ 51 1
= 146 5
imp 147 89
all 148
imp 149 89
imp 134 150
imp 150 134
hyp
= 0 1
imp 154 89
imp 150 155
spec 131 0 153
spec 156 1 157
mp 150 158 153
= 1 5
refl 1
law 161
subst 160 1 0 153 162
mp 154 159 163
intro 164
intro 165
mp 152 153 166
imp 155 150
imp 92 168
spec 144 0 153
spec 169 1 170
spec 92 1 153
mp 92 171 172
refl 0
law 174
subst 133 0 1 153 175
mp 133 153 176
intro 177
mp 155 173 178
intro 179
mp 151 167 180
intro 181
gen 182
intro 183
s 102
+ 185 1
= 186 17
imp 187 89
all 188
imp 189 89
spec 140 1 153
mp 134 191 153
v n4
s 193
+ 194 1
= 195 102
imp 196 89
all 197
imp 198 89
spec 197 1 153
+ 194 5
= 201 1
+ 102 5
= 1 102
+ 193 17
= 1 205
refl 203
law 207
subst 206 203 17 153 208
refl 17
law 210
subst 204 17 203 209 211
+ 193 1
= 201 213
= 1 17
refl 5
law 216
subst 215 5 135 153 217
+ 1 102
+ 51 219
+ 102 135
+ 193 6
= 1 222
= 222 1
+ 102 146
+ 51 5
+ 193 226
= 227 1
+ 51 103
+ 193 5
+ 51 230
= 231 146
+ 1 193
= 213 233
spec 15 102 153
spec 234 1 235
refl 229
law 237
subst 232 103 219 236 238
+ 193 146
+ 51 213
= 240 241
v n5
+ 243 8
+ 243 1
+ 5 245
= 244 246
all 247
spec 34 102 153
spec 248 51 249
spec 242 1 250
subst 228 229 220 239 251
= 222 213
= 6 1
+ 1 51
spec 15 1 153
spec 14 51 256
+ 5 51
= 1 258
= 258 1
+ 1 0
s 261
+ 5 0
s 263
= 264 135
add0 1
law 266
refl 262
law 268
subst 265 261 1 267 269
addS 1 0
law 271
subst 260 262 135 270 272
refl 255
law 274
subst 259 255 135 273 275
subst 254 255 146 257 276
refl 221
law 278
subst 253 135 146 277 279
subst 224 225 220 252 280
subst 223 221 220 281 279
+ 51 102
+ 283 1
+ 51 193
+ 285 5
= 286 1
+ 285 1
= 288 241
+ 226 1
+ 51 8
= 290 291
all 292
spec 23 51 153
spec 293 102 294
spec 289 1 295
subst 287 229 220 239 296
= 201 13
= 194 1
+ 102 51
spec 234 51 235
+ 193 51
= 1 302
= 302 1
+ 102 0
s 305
+ 193 0
s 307
= 308 135
add0 102
law 310
refl 306
law 312
subst 309 305 102 311 313
addS 102 0
law 315
subst 304 306 185 314 316
refl 300
law 318
subst 303 300 185 317 319
subst 299 300 283 301 320
refl 186
law 322
subst 298 185 283 321 323
subst 202 284 220 297 324
subst 202 220 221 282 325
subst 214 135 5 218 326
subst 202 203 17 212 327
mp 187 200 328
intro 329
mp 199 153 330
intro 331
gen 332
mp 138 192 333
intro 334
dne 335
mp 190 153 336
intro 337
= 102 1
= 102 103
= 1 305
+ 17 0
add0 17
law 343
refl 342
law 345
subst 341 342 17 344 346
subst 340 0 1 163 347
subst 339 25 5 153 348
mp 37 153 349
intro 350
dne 351
mp 190 153 352
intro 353
mp 134 338 354
intro 355
dne 356
mp 190 153 357
intro 358
gen 359
mp 97 153 360
intro 361
dne 362
intro 363
intro 364
gen 365
gen 366
mp 145 184 367
intro 368
= 135 0
imp 370 89
= 6 135
imp 372 89
all 373
imp 374 89
imp 371 375
imp 140 376
all 377
= 0 0
imp 379 89
= 0 135
imp 381 89
all 382
imp 383 89
imp 380 384
ind 140
mp 379 153 175
intro 387
dne 388
intro 389
mp 385 386 390
= 135 135
spec 373 1 153
refl 135
law 394
mp 392 393 395
intro 396
intro 397
intro 398
gen 399
mp 378 391 400
mp 141 369 401
intro 402
= 124 17
imp 404 89
all 405
imp 406 89
spec 121 5 153
= 8 17
imp 409 89
all 410
imp 411 89
= 186 5
imp 413 89
all 414
imp 415 89
imp 98 416
imp 190 417
= 195 17
imp 419 89
all 420
imp 421 89
= 195 5
imp 423 89
all 424
imp 425 89
imp 98 426
imp 422 427
all 428
spec 115 6 153
spec 429 1 430
spec 418 5 431
mp 128 432 153
spec 100 1 153
spec 99 5 434
subst 215 5 1 153 217
mp 160 435 436
mp 412 433 437
mp 407 408 438
intro 439
intro 440
gen 441
gen 442
mp 132 403 443
intro 444
nz 1
law 446
+ 5 135
= 448 263
+ 1 6
= 450 261
= 6 0
imp 451 452
+ 1 123
= 454 13
= 123 5
imp 455 456
all 457
spec 46 135 153
spec 458 0 459
spec 453 5 460
+ 17 6
= 462 1
+ 123 5
= 464 1
= 1 342
add0 5
law 467
refl 263
law 469
subst 466 263 5 468 470
subst 465 5 263 471 153
+ 51 13
= 1 464
+ 51 17
+ 475 5
= 476 1
+ 51 18
= 478 146
= 25 42
spec 15 5 153
spec 480 1 481
refl 291
law 483
subst 479 8 13 482 484
+ 475 1
+ 51 25
= 486 487
spec 293 5 294
spec 488 1 489
subst 477 291 473 485 490
= 464 13
= 123 1
spec 480 51 481
+ 17 51
= 1 495
= 495 1
s 342
= 498 135
refl 264
law 500
subst 499 263 5 468 501
addS 5 0
law 503
subst 497 264 6 502 504
refl 258
law 506
subst 496 258 6 505 507
subst 493 258 226 494 508
refl 7
law 510
subst 492 6 226 509 511
subst 465 290 473 491 512
subst 474 7 473 513 511
+ 5 146
+ 17 226
= 516 1
+ 17 146
= 518 487
+ 102 8
+ 5 103
= 520 521
all 522
spec 34 5 153
spec 523 51 524
spec 519 1 525
subst 517 291 473 485 526
= 462 25
refl 448
law 529
subst 528 135 146 277 530
subst 463 515 473 527 531
subst 463 473 7 514 532
subst 463 7 263 472 533
mp 449 461 534
mp 370 447 535
mp 89 153 536
intro 537
gen 538
mp 119 153 539
intro 540
dne 541
intro 542
gen 543
mp 122 445 544
intro 545
= 213 17
imp 547 89
all 548
imp 549 89
= 245 102
imp 551 89
all 552
imp 553 89
+ 193 8
= 555 17
spec 552 8 153
+ 243 18
= 558 1
= 1 230
refl 103
law 561
subst 560 103 17 153 562
subst 204 17 103 563 211
= 558 13
= 1 193
+ 243 17
= 1 567
refl 230
law 569
subst 568 230 102 153 570
refl 102
law 572
subst 566 102 230 571 573
+ 5 193
+ 1 575
+ 230 1
+ 567 5
= 1 578
= 578 1
+ 575 1
+ 17 243
+ 582 5
= 583 1
+ 5 233
spec 523 1 524
spec 32 193 586
+ 5 213
+ 243 5
+ 17 589
= 590 25
+ 1 243
= 245 592
spec 15 193 153
spec 593 1 594
refl 588
law 596
subst 591 213 233 595 597
+ 582 1
+ 17 245
= 599 600
+ 203 1
= 602 520
all 603
spec 23 5 153
spec 604 193 605
spec 601 1 606
subst 584 588 585 598 607
subst 584 585 576 587 608
= 578 13
spec 593 5 594
refl 577
law 612
subst 610 230 575 611 613
subst 580 581 576 609 614
subst 579 577 576 615 613
+ 193 13
+ 5 17
+ 243 618
= 619 1
+ 1 230
+ 5 567
= 622 8
refl 621
law 624
subst 623 230 575 611 625
v n6
+ 627 8
+ 627 1
+ 5 629
= 628 630
all 631
spec 34 193 153
spec 632 1 633
spec 247 5 634
subst 620 621 576 626 635
= 558 245
refl 555
law 638
subst 637 8 13 482 639
subst 559 617 576 636 640
subst 559 576 577 616 641
subst 565 230 102 574 642
subst 559 103 17 564 643
mp 556 557 644
intro 645
mp 554 153 646
intro 647
gen 648
mp 106 153 649
intro 650
dne 651
mp 550 153 652
intro 653
gen 654
mp 106 153 655
intro 656
dne 657
intro 658
intro 659
gen 660
gen 661
gen 662
mp 116 546 663
intro 664
= 263 1
spec 96 0 153
= 342 1
subst 668 5 1 153 468
mp 666 667 669
intro 670
intro 671
gen 672
gen 673
mp 101 665 674
intro 675
spec 90 1 153
spec 3 1 153
mp 3 677 678
intro 679
gen 680
mp 93 676 681
intro 682
* 69 135
* 5 135
* 17 685
= 684 686
imp 84 687
all 688
* 59 0
* 1 0
* 5 691
= 690 692
ind 84
* 69 0
= 695 1
* 5 0
* 17 0
= 698 70
= 1 697
mul0 1
law 701
refl 691
law 703
subst 700 691 0 702 704
refl 697
law 706
subst 699 0 691 705 707
= 1 698
mul0 5
law 710
subst 709 697 0 711 707
subst 154 697 692 708 712
mul0 59
law 714
subst 696 0 692 713 715
mp 693 694 716
* 102 17
* 718 6
= 719 1
+ 82 69
* 718 5
+ 722 718
= 723 1
+ 83 69
* 102 69
+ 726 718
= 727 1
+ 59 5
* 17 729
+ 69 17
* 102 731
* 102 1
= 732 733
* 17 6
= 1 735
mulS 5 1
law 737
refl 685
law 739
subst 736 685 729 738 740
refl 730
law 742
subst 734 729 685 741 743
= 1 732
+ 69 1
* 102 746
+ 726 733
= 747 748
* 193 8
* 193 5
* 193 1
+ 751 752
= 750 753
all 754
spec 74 17 153
spec 755 59 756
spec 749 5 757
subst 745 730 725 758 743
subst 728 730 686 744 759
+ 1 718
= 723 761
refl 721
law 763
subst 762 82 83 153 764
subst 724 725 686 760 765
mulS 69 1
law 767
subst 720 721 686 766 768
intro 769
gen 770
mp 689 717 771
gen 772
gen 773
mp 87 683 774
intro 775
+ 102 17
* 777 5
= 778 1
* 1 18
* 5 777
= 781 1
* 1 17
+ 783 64
* 5 102
* 5 17
+ 785 786
= 787 1
+ 70 64
* 102 5
+ 790 786
+ 790 1
= 791 792
spec 66 1 153
spec 65 5 794
refl 789
law 796
subst 793 64 59 795 797
+ 1 786
= 787 799
spec 65 17 794
refl 784
law 802
subst 800 783 70 801 803
subst 788 789 77 798 804
* 5 103
+ 785 59
= 806 807
spec 74 1 153
spec 73 17 809
spec 808 5 810
subst 782 784 77 805 811
* 777 1
* 1 777
= 813 814
spec 66 18 153
spec 815 1 816
subst 779 780 77 812 817
gen 818
gen 819
gen 820
mp 81 776 821
intro 822
* 17 448
* 17 135
+ 69 825
= 824 826
imp 72 827
all 828
* 5 261
+ 59 697
= 830 831
ind 72
* 17 263
= 834 1
= 69 1
+ 59 0
+ 69 0
= 838 746
refl 837
law 840
subst 839 0 697 712 841
= 1 838
add0 59
law 844
subst 843 837 59 845 841
subst 836 837 831 842 846
= 834 70
refl 830
law 849
subst 848 261 1 267 850
subst 835 59 831 847 851
mp 832 833 852
* 102 462
= 854 1
* 17 9
s 18
* 102 857
= 858 1
+ 68 17
* 102 18
+ 861 102
= 862 1
+ 71 17
+ 718 790
+ 865 102
= 866 1
+ 70 17
+ 69 868
+ 790 102
+ 718 870
+ 718 1
= 871 872
* 102 6
= 1 874
mulS 17 1
law 876
refl 825
law 878
subst 875 825 868 877 879
refl 869
law 881
subst 873 868 825 880 882
+ 865 1
+ 718 792
= 884 885
* 193 102
+ 887 5
+ 888 1
+ 887 8
= 889 890
all 891
spec 23 69 153
spec 892 70 893
spec 886 17 894
subst 867 869 826 883 895
= 862 219
refl 860
law 898
subst 897 68 71 153 899
subst 863 864 826 896 900
mulS 17 8
law 902
subst 859 860 826 901 903
= 854 733
addS 5 1
law 906
refl 824
law 908
subst 905 448 9 907 909
subst 855 856 826 904 910
intro 911
gen 912
mp 829 853 913
gen 914
gen 915
mp 75 823 916
intro 917
* 135 5
= 685 919
imp 65 920
all 921
= 691 48
ind 65
= 697 1
* 0 5
= 1 926
spec 49 1 153
refl 48
law 929
subst 927 48 0 928 930
subst 925 0 48 931 702
mp 923 924 932
= 735 1
= 731 1
+ 64 5
* 6 17
= 1 937
spec 62 1 153
spec 61 5 939
refl 919
law 941
subst 938 919 936 940 942
= 731 42
refl 729
law 945
subst 944 59 64 153 946
subst 935 936 919 943 947
subst 934 729 919 948 738
intro 949
gen 950
mp 922 933 951
gen 952
mp 67 918 953
intro 954
* 6 135
+ 685 135
= 956 957
imp 61 958
all 959
* 135 0
+ 691 0
= 961 962
ind 61
* 6 0
= 965 1
+ 697 0
= 1 967
add0 691
law 969
refl 962
law 971
subst 968 962 691 970 972
subst 154 691 962 973 705
mul0 135
law 975
subst 966 0 962 974 976
mp 963 964 977
* 123 6
= 979 1
+ 58 6
* 123 5
+ 982 123
= 983 1
+ 60 6
+ 69 5
+ 986 123
= 987 1
+ 60 5
s 989
+ 986 17
s 991
= 992 1
+ 729 1
s 994
+ 731 5
s 996
= 997 1
+ 729 135
+ 731 6
= 1000 450
refl 999
law 1002
subst 1001 729 685 741 1003
= 1 1000
addS 729 1
law 1006
subst 1005 999 995 1007 1003
subst 998 999 957 1004 1008
= 992 135
+ 986 1
+ 746 5
= 1011 1012
+ 718 5
+ 1014 1
+ 872 5
= 1015 1016
all 1017
spec 29 59 153
spec 1018 1 1019
spec 1013 5 1020
refl 990
law 1022
subst 1010 989 994 1021 1023
subst 993 995 957 1009 1024
addS 60 5
law 1026
subst 988 990 957 1025 1027
= 983 454
refl 981
law 1030
subst 1029 58 60 153 1031
subst 984 985 957 1028 1032
mulS 6 1
law 1034
subst 980 981 957 1033 1035
intro 1036
gen 1037
mp 960 978 1038
gen 1039
mp 63 955 1040
intro 1041
* 51 135
= 1043 135
imp 56 1044
all 1045
* 51 0
= 1047 0
ind 56
mul0 51
law 1050
mp 1048 1049 1051
* 51 6
= 1053 1
+ 55 51
* 51 5
+ 1056 51
= 1057 1
+ 55 0
s 1059
+ 1056 0
s 1061
= 1062 1
s 55
s 1056
= 1065 135
refl 1064
law 1067
subst 1066 55 1 153 1068
= 1062 135
add0 55
law 1071
refl 1060
law 1073
subst 1070 1059 55 1072 1074
subst 1063 1064 135 1069 1075
addS 55 0
law 1077
subst 1058 1060 135 1076 1078
mulS 51 1
law 1080
subst 1054 1055 135 1079 1081
intro 1082
gen 1083
mp 1046 1052 1084
mp 57 1042 1085
intro 1086
* 5 51
= 1088 1
+ 691 1
+ 697 5
= 1091 1
= 1091 13
refl 1090
law 1094
subst 1093 691 0 702 1095
subst 1092 2 1 678 1096
mulS 1 0
law 1098
subst 1089 1090 1 1097 1099
gen 1100
mp 54 1087 1101
intro 1102
* 0 135
= 1104 0
imp 49 1105
all 1106
* 0 0
= 1108 0
ind 49
mul0 0
law 1111
mp 1109 1110 1112
* 0 6
= 1114 1
+ 48 0
+ 926 0
= 1117 1
add0 48
law 1119
subst 1118 48 0 153 1120
mulS 0 1
law 1122
subst 1115 1116 0 1121 1123
intro 1124
gen 1125
mp 1107 1113 1126
mp 50 1103 1127
intro 1128
= 103 25
= 102 17
imp 1130 1131
= 213 8
= 193 5
imp 1133 1134
all 1135
spec 40 17 153
spec 1136 5 1137
spec 1132 1 1138
= 203 1
+ 5 102
= 1141 1
spec 14 5 256
subst 1142 13 8 1143 153
= 103 219
spec 15 17 153
spec 1145 1 1146
subst 1140 42 8 1144 1147
mp 36 1139 1148
intro 1149
gen 1150
gen 1151
gen 1152
mp 47 1129 1153
intro 1154
+ 17 135
= 1156 448
imp 1157 37
imp 38 1158
all 1159
= 263 261
imp 1161 94
ind 38
= 17 1
subst 668 261 1 267 153
subst 1164 263 1 1165 471
intro 1166
mp 1162 1163 1167
s 25
= 1169 9
inj 25 8
law 1171
s 203
= 1173 1
+ 102 6
= 1175 1
subst 1176 448 9 907 153
= 1 1175
addS 17 1
law 1179
refl 1156
law 1181
subst 1178 1156 1169 1180 1182
subst 1174 1156 9 1177 1183
mp 1170 1172 1184
mp 36 153 1185
intro 1186
intro 1187
gen 1188
mp 1160 1168 1189
gen 1190
gen 1191
mp 41 1155 1192
intro 1193
+ 102 18
= 1195 1
+ 777 5
= 1197 1
+ 618 1
+ 17 102
+ 1200 1
+ 17 103
= 1201 1202
spec 604 17 605
spec 1203 1 1204
= 1197 13
spec 1145 5 1146
refl 19
law 1208
subst 1206 18 618 1207 1209
subst 1198 1199 31 1205 1210
= 1 1197
+ 777 1
+ 102 25
= 1213 1214
= 577 555
all 1216
spec 23 17 153
spec 1217 5 1218
spec 1215 1 1219
subst 1212 19 20 1220 1209
subst 1196 19 31 1211 1221
gen 1222
gen 1223
gen 1224
mp 35 1194 1225
intro 1226
+ 17 13
+ 203 17
= 1 1229
spec 1217 1 1218
spec 603 5 1231
refl 26
law 1233
subst 1230 26 1228 1232 1234
= 1195 103
refl 20
law 1237
subst 1236 8 13 482 1238
subst 1196 1228 26 1235 1239
subst 1198 20 26 1240 1220
gen 1241
gen 1242
gen 1243
mp 30 1227 1244
intro 1245
+ 18 135
+ 17 448
= 1247 1248
imp 21 1249
all 1250
+ 8 0
+ 5 261
= 1252 1253
ind 21
+ 18 0
= 1256 1
= 18 25
= 1 263
refl 261
law 1260
subst 1259 261 1 267 1261
refl 8
law 1263
subst 1258 1 261 1262 1264
add0 8
law 1266
subst 1257 8 1253 1265 1267
mp 1254 1255 1268
+ 777 6
= 1270 1
s 19
s 1197
= 1273 1
s 20
s 1195
= 1276 1
+ 17 9
+ 102 857
= 1279 103
= 1 462
subst 1281 448 9 907 530
refl 1278
law 1283
subst 1280 9 448 1282 1284
= 1 1279
addS 17 8
law 1287
subst 1286 1278 1275 1288 1284
subst 1277 1278 1248 1285 1289
= 1273 135
refl 1272
law 1292
subst 1291 19 20 153 1293
subst 1274 1275 1248 1290 1294
addS 18 1
law 1296
subst 1271 1272 1248 1295 1297
intro 1298
gen 1299
mp 1251 1269 1300
gen 1301
gen 1302
mp 24 1246 1303
intro 1304
+ 135 5
= 448 1306
imp 14 1307
all 1308
= 261 2
ind 14
+ 0 5
= 1 1312
refl 2
law 1314
subst 1313 2 1 678 1315
subst 666 1 2 1316 267
mp 1310 1311 1317
= 857 1
s 13
+ 6 17
= 1 1321
spec 11 1 153
spec 10 5 1323
refl 1306
law 1325
subst 1322 1306 1320 1324 1326
= 857 135
refl 9
law 1329
subst 1328 8 13 153 1330
subst 1319 1320 1306 1327 1331
subst 463 9 1306 1332 907
intro 1333
gen 1334
mp 1309 1318 1335
gen 1336
mp 16 1305 1337
intro 1338
+ 6 135
s 448
= 1340 1341
imp 10 1342
all 1343
+ 135 0
= 1345 262
ind 10
+ 6 0
= 1348 1
subst 372 1 261 1262 395
add0 135
law 1351
subst 1349 135 262 1350 1352
mp 1346 1347 1353
+ 123 6
= 1355 1
s 7
s 464
= 1358 1
s 9
s 857
= 1361 135
refl 1360
law 1363
subst 1362 9 448 1282 1364
= 1358 135
refl 1357
law 1367
subst 1366 7 9 153 1368
subst 1359 1360 1341 1365 1369
addS 6 1
law 1371
subst 1356 1357 1341 1370 1372
intro 1373
gen 1374
mp 1344 1354 1375
gen 1376
mp 12 1339 1377
intro 1378
+ 0 135
= 1380 135
imp 3 1381
all 1382
+ 0 0
= 1384 0
ind 3
add0 0
law 1387
mp 1385 1386 1388
+ 0 6
= 1390 1
s 2
s 1312
= 1393 135
refl 1392
law 1395
subst 1394 2 1 153 1396
addS 0 1
law 1398
subst 1391 1392 135 1397 1399
intro 1400
gen 1401
mp 1383 1389 1402
mp 4 1379 1403"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → ((n0 = 0) → False)) → ((((n0 = 0) → False) → ((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → ((n0 = 0) → False)) ∧ (((n0 = 0) → False) → (∃ n1 : Nat, (((Nat.succ 0) + n1) = n0))))) :=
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
