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
  peanis_table% "v n2
z
= 0 1
bot
imp 2 3
v n1
s 5
v n0
+ 6 7
v n3
= 8 9
imp 10 3
all 11
imp 12 3
imp 4 13
= 5 1
imp 15 3
= 8 0
imp 17 3
all 18
imp 19 3
imp 16 20
imp 14 21
imp 21 14
imp 23 3
imp 22 24
imp 25 3
all 26
= 5 7
imp 27 28
all 29
all 30"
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
= 5 1
= 25 5
bot
imp 89 90
all 91
imp 92 90
imp 88 93
all 94
all 95
v n3
+ 97 1
= 98 17
imp 99 90
all 100
imp 101 90
= 98 5
imp 103 90
all 104
imp 105 90
imp 93 106
imp 102 107
all 108
all 109
all 110
= 7 5
imp 112 90
all 113
imp 114 90
imp 115 90
all 116
= 1 0
imp 118 90
s 1
= 5 120
imp 121 90
all 122
imp 123 90
imp 119 124
all 125
imp 88 90
s 17
+ 128 1
= 129 5
imp 130 90
all 131
imp 132 90
imp 127 133
imp 93 134
all 135
all 136
= 8 17
imp 138 90
all 139
imp 140 90
imp 141 88
imp 93 142
all 143
all 144
= 17 0
imp 146 90
= 7 97
imp 148 90
all 149
imp 150 90
imp 147 151
= 5 0
imp 153 90
= 7 17
imp 155 90
all 156
imp 157 90
imp 154 158
imp 152 159
all 160
imp 93 90
imp 154 162
imp 163 90
imp 119 164
imp 161 165
imp 165 161
imp 167 90
imp 166 168
imp 169 90
all 170
all 171
imp 141 90
imp 119 173
imp 174 90
imp 154 175
hyp
= 8 97
imp 178 90
all 179
imp 180 90
= 17 1
imp 181 182
imp 106 183
spec 144 5 177
spec 184 1 185
mp 119 177 177
mp 93 177 177
intro 188
intro 189
mp 163 187 190
intro 191
dne 192
mp 93 186 193
mp 154 177 177
mp 141 177 177
intro 196
intro 197
mp 174 195 198
intro 199
dne 200
mp 141 194 201
mp 88 177 202
intro 203
intro 187
intro 205
mp 174 195 206
intro 207
dne 208
mp 118 209 177
intro 210
dne 211
mp 88 177 212
intro 213
mp 119 204 214
intro 215
dne 216
mp 88 177 217
intro 218
intro 195
intro 220
mp 163 187 221
intro 222
dne 223
mp 153 224 177
intro 225
dne 226
mp 88 177 227
intro 228
= 1 5
refl 1
law 231
subst 230 1 0 177 232
subst 182 0 1 233 177
mp 88 177 234
intro 235
mp 119 229 236
intro 237
dne 238
mp 88 177 239
intro 240
mp 154 219 241
intro 242
dne 243
intro 244
imp 159 152
all 246
imp 247 176
imp 176 247
imp 249 90
imp 248 250
spec 171 1 177
spec 170 5 252
mp 248 177 177
intro 254
intro 255
mp 251 253 256
intro 257
dne 258
imp 246 90
imp 160 260
= 97 0
imp 262 90
v n4
= 7 264
imp 265 90
all 266
imp 267 90
imp 263 268
imp 269 152
imp 152 269
imp 271 90
imp 270 272
imp 273 90
spec 274 1 177
mp 246 177 177
intro 276
intro 277
mp 261 275 278
intro 279
dne 280
mp 159 281 177
intro 282
gen 283
mp 247 259 284
mp 176 245 285
intro 286
imp 269 159
all 288
imp 106 90
imp 147 290
imp 291 90
imp 119 292
imp 289 293
imp 293 289
imp 295 90
imp 294 296
imp 297 90
spec 171 5 177
spec 298 1 299
mp 166 177 177
intro 301
intro 302
mp 169 300 303
intro 304
dne 305
mp 160 177 177
intro 307
intro 308
mp 261 275 309
intro 310
dne 311
mp 152 312 177
intro 313
gen 314
mp 161 306 315
mp 165 287 316
intro 317
gen 318
gen 319
intro 320
= 17 120
imp 322 90
all 323
spec 125 5 177
mp 154 325 177
= 1 97
refl 17
law 328
subst 327 17 120 177 329
spec 270 1 177
= 120 17
= 6 1
imp 333 133
spec 95 120 177
spec 334 17 335
mp 332 336 330
intro 337
mp 152 331 338
mp 154 339 177
subst 181 120 17 330 340
mp 102 177 341
intro 342
gen 343
mp 324 326 344
intro 345
dne 346
mp 93 195 347
intro 348
intro 349
spec 116 1 177
spec 160 1 177
mp 153 177 177
intro 353
dne 354
intro 355
mp 159 352 356
mp 119 357 177
mp 115 351 358
intro 359
mp 154 350 360
intro 361
intro 362
mp 166 177 363
= 129 264
imp 365 90
all 366
imp 367 90
+ 264 1
= 369 5
imp 370 90
all 371
imp 372 90
imp 373 133
imp 368 374
s 97
+ 376 1
= 377 17
imp 378 90
all 379
imp 380 90
= 377 5
imp 382 90
all 383
imp 384 90
imp 93 385
imp 381 386
all 387
spec 110 120 177
spec 388 17 389
spec 375 5 390
imp 102 90
imp 147 392
mp 147 177 177
intro 394
intro 395
mp 393 195 396
intro 397
dne 398
mp 147 177 399
mp 151 391 400
mp 102 177 177
intro 402
intro 403
mp 393 195 404
intro 405
dne 406
mp 102 401 407
intro 408
intro 409
gen 410
intro 411
mp 167 364 412
intro 413
gen 414
gen 415
mp 172 321 416
intro 417
= 129 17
imp 419 90
all 420
imp 421 90
spec 116 5 177
s 264
+ 424 1
= 425 17
imp 426 90
all 427
imp 428 90
= 425 5
imp 430 90
all 431
imp 432 90
imp 93 433
imp 429 434
all 435
spec 110 6 177
spec 436 1 437
spec 387 5 438
imp 182 90
imp 440 385
imp 106 441
spec 136 5 177
spec 442 1 443
mp 93 444 177
mp 127 445 177
mp 133 439 446
mp 141 447 177
mp 422 423 448
intro 449
dne 450
intro 451
intro 452
gen 453
gen 454
mp 145 418 455
intro 456
spec 125 1 177
mp 119 458 177
= 425 97
imp 460 90
all 461
imp 462 90
spec 461 1 177
+ 424 5
= 465 1
+ 97 5
+ 264 17
= 1 468
refl 467
law 470
subst 469 467 17 177 471
subst 327 17 467 472 329
= 465 369
= 1 17
refl 5
law 476
subst 475 5 120 177 477
+ 1 97
+ 51 479
+ 97 120
+ 264 6
= 1 482
= 482 1
+ 51 1
+ 97 485
+ 51 5
+ 264 487
= 488 1
+ 51 98
+ 264 5
+ 51 491
= 492 485
+ 1 264
= 369 494
spec 15 97 177
spec 495 1 496
refl 490
law 498
subst 493 98 479 497 499
+ 264 485
+ 51 369
= 501 502
v n5
+ 504 8
+ 504 1
+ 5 506
= 505 507
all 508
spec 34 97 177
spec 509 51 510
spec 503 1 511
subst 489 490 480 500 512
= 482 369
+ 1 51
spec 15 1 177
spec 14 51 516
+ 5 51
= 1 518
= 518 1
+ 1 0
s 521
+ 5 0
s 523
= 524 120
add0 1
law 526
refl 522
law 528
subst 525 521 1 527 529
addS 1 0
law 531
subst 520 522 120 530 532
refl 515
law 534
subst 519 515 120 533 535
subst 333 515 485 517 536
refl 481
law 538
subst 514 120 485 537 539
subst 484 486 480 513 540
subst 483 481 480 541 539
+ 51 97
+ 543 1
+ 51 264
+ 545 5
= 546 1
+ 545 1
= 548 502
+ 487 1
+ 51 8
= 550 551
all 552
spec 23 51 177
spec 553 97 554
spec 549 1 555
subst 547 490 480 500 556
= 465 13
= 424 1
+ 97 51
spec 495 51 496
+ 264 51
= 1 562
= 562 1
+ 97 0
s 565
+ 264 0
s 567
= 568 120
add0 97
law 570
refl 566
law 572
subst 569 565 97 571 573
addS 97 0
law 575
subst 564 566 376 574 576
refl 560
law 578
subst 563 560 376 577 579
subst 559 560 543 561 580
refl 377
law 582
subst 558 376 543 581 583
subst 466 544 480 557 584
subst 466 480 481 542 585
subst 474 120 5 478 586
subst 466 467 17 473 587
mp 378 464 588
intro 589
mp 463 177 590
intro 591
gen 592
mp 123 459 593
intro 594
dne 595
mp 381 177 596
intro 597
= 97 1
= 97 98
= 1 565
+ 17 0
add0 17
law 603
refl 602
law 605
subst 601 602 17 604 606
subst 600 0 1 233 607
subst 599 25 5 177 608
mp 37 177 609
intro 610
dne 611
mp 381 177 612
intro 613
mp 119 598 614
intro 615
dne 616
mp 381 177 617
intro 618
gen 619
mp 92 177 620
intro 621
dne 622
intro 623
intro 624
gen 625
gen 626
mp 137 457 627
intro 628
= 120 0
imp 630 90
= 6 120
imp 632 90
all 633
imp 634 90
imp 631 635
imp 125 636
all 637
= 0 0
imp 639 90
= 0 120
imp 641 90
all 642
imp 643 90
imp 640 644
ind 125
refl 0
law 647
mp 639 177 648
intro 649
dne 650
intro 651
mp 645 646 652
= 120 120
spec 633 1 177
refl 120
law 656
mp 654 655 657
intro 658
intro 659
intro 660
gen 661
mp 638 653 662
mp 126 629 663
intro 664
nz 1
law 666
+ 5 120
= 668 523
+ 1 6
= 670 521
= 6 0
imp 671 672
+ 1 128
= 674 13
= 128 5
imp 675 676
all 677
spec 46 120 177
spec 678 0 679
spec 673 5 680
+ 17 6
= 682 1
+ 128 5
= 684 1
= 1 602
add0 5
law 687
refl 523
law 689
subst 686 523 5 688 690
subst 685 5 523 691 177
+ 51 13
= 1 684
+ 51 17
+ 695 5
= 696 1
+ 51 18
= 698 485
= 25 42
spec 15 5 177
spec 700 1 701
refl 551
law 703
subst 699 8 13 702 704
+ 695 1
+ 51 25
= 706 707
spec 553 5 554
spec 708 1 709
subst 697 551 693 705 710
= 684 13
= 128 1
spec 700 51 701
+ 17 51
= 1 715
= 715 1
s 602
= 718 120
refl 524
law 720
subst 719 523 5 688 721
addS 5 0
law 723
subst 717 524 6 722 724
refl 518
law 726
subst 716 518 6 725 727
subst 713 518 487 714 728
refl 7
law 730
subst 712 6 487 729 731
subst 685 550 693 711 732
subst 694 7 693 733 731
+ 5 485
+ 17 487
= 736 1
+ 17 485
= 738 707
+ 97 8
+ 5 98
= 740 741
all 742
spec 34 5 177
spec 743 51 744
spec 739 1 745
subst 737 551 693 705 746
= 682 25
refl 668
law 749
subst 748 120 485 537 750
subst 683 735 693 747 751
subst 683 693 7 734 752
subst 683 7 523 692 753
mp 669 681 754
mp 630 667 755
mp 90 177 756
intro 757
gen 758
mp 114 177 759
intro 760
dne 761
intro 762
gen 763
mp 117 665 764
intro 765
= 369 17
imp 767 90
all 768
imp 769 90
= 506 97
imp 771 90
all 772
imp 773 90
+ 264 8
= 775 17
spec 772 8 177
+ 504 18
= 778 1
= 1 491
refl 98
law 781
subst 780 98 17 177 782
subst 327 17 98 783 329
= 778 13
= 1 264
+ 504 17
= 1 787
refl 491
law 789
subst 788 491 97 177 790
refl 97
law 792
subst 786 97 491 791 793
+ 5 264
+ 1 795
+ 491 1
+ 787 5
= 1 798
= 798 1
+ 795 1
+ 17 504
+ 802 5
= 803 1
+ 5 494
spec 743 1 744
spec 32 264 806
+ 5 369
+ 504 5
+ 17 809
= 810 25
+ 1 504
= 506 812
spec 15 264 177
spec 813 1 814
refl 808
law 816
subst 811 369 494 815 817
+ 802 1
+ 17 506
= 819 820
+ 467 1
= 822 740
all 823
spec 23 5 177
spec 824 264 825
spec 821 1 826
subst 804 808 805 818 827
subst 804 805 796 807 828
= 798 13
spec 813 5 814
refl 797
law 832
subst 830 491 795 831 833
subst 800 801 796 829 834
subst 799 797 796 835 833
+ 264 13
+ 5 17
+ 504 838
= 839 1
+ 1 491
+ 5 787
= 842 8
refl 841
law 844
subst 843 491 795 831 845
v n6
+ 847 8
+ 847 1
+ 5 849
= 848 850
all 851
spec 34 264 177
spec 852 1 853
spec 508 5 854
subst 840 841 796 846 855
= 778 506
refl 775
law 858
subst 857 8 13 702 859
subst 779 837 796 856 860
subst 779 796 797 836 861
subst 785 491 97 794 862
subst 779 98 17 784 863
mp 776 777 864
intro 865
mp 774 177 866
intro 867
gen 868
mp 101 177 869
intro 870
dne 871
mp 770 177 872
intro 873
gen 874
mp 101 177 875
intro 876
dne 877
intro 878
intro 879
gen 880
gen 881
gen 882
mp 111 766 883
intro 884
= 523 1
spec 91 0 177
= 602 1
subst 888 5 1 177 688
mp 886 887 889
intro 890
intro 891
gen 892
gen 893
mp 96 885 894
intro 895
* 69 120
* 5 120
* 17 898
= 897 899
imp 84 900
all 901
* 59 0
* 1 0
* 5 904
= 903 905
ind 84
* 69 0
= 908 1
= 0 1
* 5 0
* 17 0
= 912 70
= 1 911
mul0 1
law 915
refl 904
law 917
subst 914 904 0 916 918
refl 911
law 920
subst 913 0 904 919 921
= 1 912
mul0 5
law 924
subst 923 911 0 925 921
subst 910 911 905 922 926
mul0 59
law 928
subst 909 0 905 927 929
mp 906 907 930
* 97 17
* 932 6
= 933 1
+ 82 69
* 932 5
+ 936 932
= 937 1
+ 83 69
* 97 69
+ 940 932
= 941 1
+ 59 5
* 17 943
+ 69 17
* 97 945
* 97 1
= 946 947
* 17 6
= 1 949
mulS 5 1
law 951
refl 898
law 953
subst 950 898 943 952 954
refl 944
law 956
subst 948 943 898 955 957
= 1 946
+ 69 1
* 97 960
+ 940 947
= 961 962
* 264 8
* 264 5
* 264 1
+ 965 966
= 964 967
all 968
spec 74 17 177
spec 969 59 970
spec 963 5 971
subst 959 944 939 972 957
subst 942 944 899 958 973
+ 1 932
= 937 975
refl 935
law 977
subst 976 82 83 177 978
subst 938 939 899 974 979
mulS 69 1
law 981
subst 934 935 899 980 982
intro 983
gen 984
mp 902 931 985
gen 986
gen 987
mp 87 896 988
intro 989
+ 97 17
* 991 5
= 992 1
* 1 18
* 5 991
= 995 1
* 1 17
+ 997 64
* 5 97
* 5 17
+ 999 1000
= 1001 1
+ 70 64
* 97 5
+ 1004 1000
+ 1004 1
= 1005 1006
spec 66 1 177
spec 65 5 1008
refl 1003
law 1010
subst 1007 64 59 1009 1011
+ 1 1000
= 1001 1013
spec 65 17 1008
refl 998
law 1016
subst 1014 997 70 1015 1017
subst 1002 1003 77 1012 1018
* 5 98
+ 999 59
= 1020 1021
spec 74 1 177
spec 73 17 1023
spec 1022 5 1024
subst 996 998 77 1019 1025
* 991 1
* 1 991
= 1027 1028
spec 66 18 177
spec 1029 1 1030
subst 993 994 77 1026 1031
gen 1032
gen 1033
gen 1034
mp 81 990 1035
intro 1036
* 17 668
* 17 120
+ 69 1039
= 1038 1040
imp 72 1041
all 1042
* 5 521
+ 59 911
= 1044 1045
ind 72
* 17 523
= 1048 1
= 69 1
+ 59 0
+ 69 0
= 1052 960
refl 1051
law 1054
subst 1053 0 911 926 1055
= 1 1052
add0 59
law 1058
subst 1057 1051 59 1059 1055
subst 1050 1051 1045 1056 1060
= 1048 70
refl 1044
law 1063
subst 1062 521 1 527 1064
subst 1049 59 1045 1061 1065
mp 1046 1047 1066
* 97 682
= 1068 1
* 17 9
s 18
* 97 1071
= 1072 1
+ 68 17
* 97 18
+ 1075 97
= 1076 1
+ 71 17
+ 932 1004
+ 1079 97
= 1080 1
+ 70 17
+ 69 1082
+ 1004 97
+ 932 1084
+ 932 1
= 1085 1086
* 97 6
= 1 1088
mulS 17 1
law 1090
refl 1039
law 1092
subst 1089 1039 1082 1091 1093
refl 1083
law 1095
subst 1087 1082 1039 1094 1096
+ 1079 1
+ 932 1006
= 1098 1099
* 264 97
+ 1101 5
+ 1102 1
+ 1101 8
= 1103 1104
all 1105
spec 23 69 177
spec 1106 70 1107
spec 1100 17 1108
subst 1081 1083 1040 1097 1109
= 1076 479
refl 1074
law 1112
subst 1111 68 71 177 1113
subst 1077 1078 1040 1110 1114
mulS 17 8
law 1116
subst 1073 1074 1040 1115 1117
= 1068 947
addS 5 1
law 1120
refl 1038
law 1122
subst 1119 668 9 1121 1123
subst 1069 1070 1040 1118 1124
intro 1125
gen 1126
mp 1043 1067 1127
gen 1128
gen 1129
mp 75 1037 1130
intro 1131
* 120 5
= 898 1133
imp 65 1134
all 1135
= 904 48
ind 65
= 911 1
* 0 5
= 1 1140
spec 49 1 177
refl 48
law 1143
subst 1141 48 0 1142 1144
subst 1139 0 48 1145 916
mp 1137 1138 1146
= 949 1
= 945 1
+ 64 5
* 6 17
= 1 1151
spec 62 1 177
spec 61 5 1153
refl 1133
law 1155
subst 1152 1133 1150 1154 1156
= 945 42
refl 943
law 1159
subst 1158 59 64 177 1160
subst 1149 1150 1133 1157 1161
subst 1148 943 1133 1162 952
intro 1163
gen 1164
mp 1136 1147 1165
gen 1166
mp 67 1132 1167
intro 1168
* 6 120
+ 898 120
= 1170 1171
imp 61 1172
all 1173
* 120 0
+ 904 0
= 1175 1176
ind 61
* 6 0
= 1179 1
+ 911 0
= 1 1181
add0 904
law 1183
refl 1176
law 1185
subst 1182 1176 904 1184 1186
subst 910 904 1176 1187 919
mul0 120
law 1189
subst 1180 0 1176 1188 1190
mp 1177 1178 1191
* 128 6
= 1193 1
+ 58 6
* 128 5
+ 1196 128
= 1197 1
+ 60 6
+ 69 5
+ 1200 128
= 1201 1
+ 60 5
s 1203
+ 1200 17
s 1205
= 1206 1
+ 943 1
s 1208
+ 945 5
s 1210
= 1211 1
+ 943 120
+ 945 6
= 1214 670
refl 1213
law 1216
subst 1215 943 898 955 1217
= 1 1214
addS 943 1
law 1220
subst 1219 1213 1209 1221 1217
subst 1212 1213 1171 1218 1222
= 1206 120
+ 1200 1
+ 960 5
= 1225 1226
+ 932 5
+ 1228 1
+ 1086 5
= 1229 1230
all 1231
spec 29 59 177
spec 1232 1 1233
spec 1227 5 1234
refl 1204
law 1236
subst 1224 1203 1208 1235 1237
subst 1207 1209 1171 1223 1238
addS 60 5
law 1240
subst 1202 1204 1171 1239 1241
= 1197 674
refl 1195
law 1244
subst 1243 58 60 177 1245
subst 1198 1199 1171 1242 1246
mulS 6 1
law 1248
subst 1194 1195 1171 1247 1249
intro 1250
gen 1251
mp 1174 1192 1252
gen 1253
mp 63 1169 1254
intro 1255
* 51 120
= 1257 120
imp 56 1258
all 1259
* 51 0
= 1261 0
ind 56
mul0 51
law 1264
mp 1262 1263 1265
* 51 6
= 1267 1
+ 55 51
* 51 5
+ 1270 51
= 1271 1
+ 55 0
s 1273
+ 1270 0
s 1275
= 1276 1
s 55
s 1270
= 1279 120
refl 1278
law 1281
subst 1280 55 1 177 1282
= 1276 120
add0 55
law 1285
refl 1274
law 1287
subst 1284 1273 55 1286 1288
subst 1277 1278 120 1283 1289
addS 55 0
law 1291
subst 1272 1274 120 1290 1292
mulS 51 1
law 1294
subst 1268 1269 120 1293 1295
intro 1296
gen 1297
mp 1260 1266 1298
mp 57 1256 1299
intro 1300
* 5 51
= 1302 1
+ 904 1
+ 911 5
= 1305 1
spec 3 1 177
= 1305 13
refl 1304
law 1309
subst 1308 904 0 916 1310
subst 1306 2 1 1307 1311
mulS 1 0
law 1313
subst 1303 1304 1 1312 1314
gen 1315
mp 54 1301 1316
intro 1317
* 0 120
= 1319 0
imp 49 1320
all 1321
* 0 0
= 1323 0
ind 49
mul0 0
law 1326
mp 1324 1325 1327
* 0 6
= 1329 1
+ 48 0
+ 1140 0
= 1332 1
add0 48
law 1334
subst 1333 48 0 177 1335
mulS 0 1
law 1337
subst 1330 1331 0 1336 1338
intro 1339
gen 1340
mp 1322 1328 1341
mp 50 1318 1342
intro 1343
= 98 25
= 97 17
imp 1345 1346
= 369 8
= 264 5
imp 1348 1349
all 1350
spec 40 17 177
spec 1351 5 1352
spec 1347 1 1353
= 467 1
+ 5 97
= 1356 1
spec 14 5 516
subst 1357 13 8 1358 177
= 98 479
spec 15 17 177
spec 1360 1 1361
subst 1355 42 8 1359 1362
mp 36 1354 1363
intro 1364
gen 1365
gen 1366
gen 1367
mp 47 1344 1368
intro 1369
+ 17 120
= 1371 668
imp 1372 37
imp 38 1373
all 1374
= 523 521
imp 1376 88
ind 38
subst 888 521 1 527 177
subst 182 523 1 1379 691
intro 1380
mp 1377 1378 1381
s 25
= 1383 9
inj 25 8
law 1385
s 467
= 1387 1
+ 97 6
= 1389 1
subst 1390 668 9 1121 177
= 1 1389
addS 17 1
law 1393
refl 1371
law 1395
subst 1392 1371 1383 1394 1396
subst 1388 1371 9 1391 1397
mp 1384 1386 1398
mp 36 177 1399
intro 1400
intro 1401
gen 1402
mp 1375 1382 1403
gen 1404
gen 1405
mp 41 1370 1406
intro 1407
+ 97 18
= 1409 1
+ 991 5
= 1411 1
+ 838 1
+ 17 97
+ 1414 1
+ 17 98
= 1415 1416
spec 824 17 825
spec 1417 1 1418
= 1411 13
spec 1360 5 1361
refl 19
law 1422
subst 1420 18 838 1421 1423
subst 1412 1413 31 1419 1424
= 1 1411
+ 991 1
+ 97 25
= 1427 1428
= 797 775
all 1430
spec 23 17 177
spec 1431 5 1432
spec 1429 1 1433
subst 1426 19 20 1434 1423
subst 1410 19 31 1425 1435
gen 1436
gen 1437
gen 1438
mp 35 1408 1439
intro 1440
+ 17 13
+ 467 17
= 1 1443
spec 1431 1 1432
spec 823 5 1445
refl 26
law 1447
subst 1444 26 1442 1446 1448
= 1409 98
refl 20
law 1451
subst 1450 8 13 702 1452
subst 1410 1442 26 1449 1453
subst 1412 20 26 1454 1434
gen 1455
gen 1456
gen 1457
mp 30 1441 1458
intro 1459
+ 18 120
+ 17 668
= 1461 1462
imp 21 1463
all 1464
+ 8 0
+ 5 521
= 1466 1467
ind 21
+ 18 0
= 1470 1
= 18 25
= 1 523
refl 521
law 1474
subst 1473 521 1 527 1475
refl 8
law 1477
subst 1472 1 521 1476 1478
add0 8
law 1480
subst 1471 8 1467 1479 1481
mp 1468 1469 1482
+ 991 6
= 1484 1
s 19
s 1411
= 1487 1
s 20
s 1409
= 1490 1
+ 17 9
+ 97 1071
= 1493 98
= 1 682
subst 1495 668 9 1121 750
refl 1492
law 1497
subst 1494 9 668 1496 1498
= 1 1493
addS 17 8
law 1501
subst 1500 1492 1489 1502 1498
subst 1491 1492 1462 1499 1503
= 1487 120
refl 1486
law 1506
subst 1505 19 20 177 1507
subst 1488 1489 1462 1504 1508
addS 18 1
law 1510
subst 1485 1486 1462 1509 1511
intro 1512
gen 1513
mp 1465 1483 1514
gen 1515
gen 1516
mp 24 1460 1517
intro 1518
+ 120 5
= 668 1520
imp 14 1521
all 1522
= 521 2
ind 14
+ 0 5
= 1 1526
refl 2
law 1528
subst 1527 2 1 1307 1529
subst 886 1 2 1530 527
mp 1524 1525 1531
= 1071 1
s 13
+ 6 17
= 1 1535
spec 11 1 177
spec 10 5 1537
refl 1520
law 1539
subst 1536 1520 1534 1538 1540
= 1071 120
refl 9
law 1543
subst 1542 8 13 177 1544
subst 1533 1534 1520 1541 1545
subst 683 9 1520 1546 1121
intro 1547
gen 1548
mp 1523 1532 1549
gen 1550
mp 16 1519 1551
intro 1552
+ 6 120
s 668
= 1554 1555
imp 10 1556
all 1557
+ 120 0
= 1559 522
ind 10
+ 6 0
= 1562 1
subst 632 1 521 1476 657
add0 120
law 1565
subst 1563 120 522 1564 1566
mp 1560 1561 1567
+ 128 6
= 1569 1
s 7
s 684
= 1572 1
s 9
s 1071
= 1575 120
refl 1574
law 1577
subst 1576 9 668 1496 1578
= 1572 120
refl 1571
law 1581
subst 1580 7 9 177 1582
subst 1573 1574 1555 1579 1583
addS 6 1
law 1585
subst 1570 1571 1555 1584 1586
intro 1587
gen 1588
mp 1558 1568 1589
gen 1590
mp 12 1553 1591
intro 1592
+ 0 120
= 1594 120
imp 3 1595
all 1596
+ 0 0
= 1598 0
ind 3
add0 0
law 1601
mp 1599 1600 1602
+ 0 6
= 1604 1
s 2
s 1526
= 1607 120
refl 1606
law 1609
subst 1608 2 1 177 1610
addS 0 1
law 1612
subst 1605 1606 120 1611 1613
intro 1614
gen 1615
mp 1597 1603 1616
mp 4 1593 1617"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((((((n0 = 0) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False)) → (((n1 = 0) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False))) → (((((n1 = 0) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False)) → (((n0 = 0) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False))) → False)) → False)) → (n0 = n1)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((((n0 = 0) → False) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0))) → (((n1 = 0) → False) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)))) ∧ ((((n1 = 0) → False) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n1))) → (((n0 = 0) → False) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))) → (n0 = n1)))) :=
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
