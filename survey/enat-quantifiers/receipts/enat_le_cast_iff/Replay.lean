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
= 0 1
bot
imp 2 3
v n2
v n0
+ 5 6
s 0
= 7 8
imp 9 3
all 10
imp 11 3
imp 12 3
imp 4 13
imp 14 3
+ 0 6
= 16 5
imp 17 3
all 18
imp 19 3
s 6
= 21 5
imp 22 3
imp 20 23
imp 24 3
imp 25 3
all 26
imp 27 3
imp 15 28
imp 28 15
imp 30 3
imp 29 31
imp 32 3
all 33
all 34"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
= 2 5
bot
imp 43 44
all 45
imp 46 44
all 47
= 5 1
= 25 5
imp 50 44
all 51
imp 52 44
imp 49 53
all 54
all 55
v n3
+ 57 1
= 58 17
imp 59 44
all 60
imp 61 44
= 58 5
imp 63 44
all 64
imp 65 44
imp 53 66
imp 62 67
all 68
all 69
all 70
+ 57 5
+ 72 1
= 73 18
imp 74 44
all 75
imp 76 44
imp 77 62
all 78
all 79
all 80
s 17
+ 82 1
= 83 6
imp 84 44
all 85
imp 86 44
imp 53 87
all 88
all 89
= 7 5
imp 91 44
all 92
imp 93 44
imp 94 44
all 95
= 83 5
imp 97 44
all 98
imp 99 44
imp 49 44
imp 100 101
all 102
all 103
= 1 0
imp 105 44
s 1
= 5 107
imp 108 44
all 109
imp 110 44
imp 106 111
all 112
imp 87 53
all 114
all 115
s 0
+ 117 1
= 118 6
imp 119 44
all 120
imp 121 44
all 122
= 8 17
imp 124 44
all 125
imp 126 44
= 107 17
imp 128 44
imp 127 129
imp 130 44
imp 131 44
all 132
imp 133 44
= 5 0
imp 135 44
= 25 6
imp 137 44
all 138
imp 139 44
imp 140 44
imp 136 141
imp 142 44
imp 134 143
imp 143 134
hyp
= 17 107
imp 147 44
all 148
spec 112 5 146
mp 136 146 146
intro 151
intro 152
mp 142 146 153
intro 154
dne 155
mp 136 150 156
= 8 57
imp 158 44
all 159
imp 160 44
= 107 57
imp 162 44
imp 161 163
imp 164 44
imp 165 44
all 166
imp 167 44
spec 166 1 146
= 7 82
imp 170 44
all 171
imp 172 44
spec 115 1 146
spec 114 5 174
s 57
= 8 176
imp 177 44
all 178
imp 179 44
= 17 0
imp 181 44
= 58 82
imp 183 44
all 184
imp 185 44
imp 186 44
imp 182 187
mp 186 146 146
intro 189
intro 190
mp 188 146 191
intro 192
dne 193
subst 180 17 107 146 194
mp 173 175 195
mp 127 146 196
= 1 57
refl 17
law 199
subst 198 17 107 146 200
mp 128 197 201
intro 202
mp 131 169 203
intro 204
mp 168 146 205
intro 206
gen 207
mp 149 157 208
intro 209
dne 210
intro 211
mp 145 146 212
imp 188 44
= 107 0
= 0 107
= 118 5
imp 217 44
all 218
imp 219 44
= 0 1
imp 221 44
imp 220 222
spec 103 0 146
spec 223 107 224
spec 122 1 146
mp 122 225 226
= 1 6
refl 107
law 229
subst 228 107 0 146 230
mp 216 227 231
intro 232
= 6 1
mp 128 146 146
intro 235
intro 236
mp 130 146 237
intro 238
dne 239
subst 234 17 0 146 240
mp 215 233 241
intro 242
mp 182 146 243
= 58 6
imp 245 44
all 246
imp 247 44
v n4
+ 249 1
= 250 82
imp 251 44
all 252
imp 253 44
= 250 5
imp 255 44
all 256
imp 257 44
imp 100 258
imp 254 259
v n5
+ 261 1
= 262 17
imp 263 44
all 264
imp 265 44
= 262 5
imp 267 44
all 268
imp 269 44
imp 53 270
imp 266 271
all 272
spec 70 17 146
spec 273 107 274
spec 260 6 275
= 57 1
imp 277 258
spec 55 17 146
spec 278 107 279
subst 228 107 17 240 230
mp 147 280 281
mp 248 276 282
spec 89 1 146
spec 88 5 284
mp 127 146 146
intro 286
intro 287
mp 130 146 288
intro 289
dne 290
mp 127 285 291
mp 173 283 292
mp 186 244 293
intro 294
mp 214 146 295
intro 296
gen 297
mp 133 146 298
intro 299
dne 300
intro 301
mp 144 213 302
intro 303
gen 304
gen 305
intro 306
imp 47 122
spec 89 0 146
spec 308 1 309
spec 47 1 146
mp 47 310 311
gen 312
mp 123 307 313
intro 314
+ 17 117
+ 316 1
+ 5 117
= 317 318
imp 319 44
all 320
imp 321 44
+ 249 5
+ 323 1
= 324 18
imp 325 44
all 326
imp 327 44
= 250 17
imp 329 44
all 330
imp 331 44
imp 328 332
all 333
spec 80 5 146
spec 334 1 335
spec 78 117 336
= 83 318
imp 338 44
all 339
imp 340 44
= 317 82
imp 342 44
all 343
imp 344 44
+ 57 117
+ 346 1
= 347 176
imp 348 44
all 349
imp 350 44
+ 176 1
= 352 5
imp 353 44
all 354
imp 355 44
= 347 5
imp 357 44
all 358
imp 359 44
imp 356 360
imp 351 361
+ 1 117
+ 249 117
+ 364 1
= 365 17
imp 366 44
all 367
imp 368 44
= 365 5
imp 370 44
all 371
imp 372 44
imp 53 373
imp 369 374
all 375
spec 70 318 146
spec 376 6 377
spec 362 363 378
= 318 6
= 316 1
imp 381 360
spec 55 318 146
spec 382 6 383
+ 117 5
= 1 82
= 82 1
= 25 37
spec 15 5 146
spec 388 117 389
= 1 316
+ 5 0
s 392
+ 17 0
s 394
= 395 107
add0 5
law 397
refl 393
law 399
subst 396 392 5 398 400
addS 5 0
law 402
subst 381 393 6 401 403
refl 318
law 405
subst 391 318 6 404 406
subst 387 318 385 390 407
refl 6
law 409
subst 386 6 385 408 410
subst 381 385 6 411 390
mp 380 384 412
mp 345 379 413
= 7 318
imp 415 44
all 416
imp 417 44
= 352 82
imp 419 44
all 420
imp 421 44
imp 100 356
imp 422 423
s 249
+ 425 1
= 426 17
imp 427 44
all 428
imp 429 44
= 426 5
imp 431 44
all 432
imp 433 44
imp 53 434
imp 430 435
all 436
spec 70 6 146
spec 437 107 438
spec 424 363 439
mp 87 440 146
= 107 363
imp 234 100
spec 55 107 146
spec 443 363 444
= 1 318
spec 15 1 146
spec 14 117 447
refl 363
law 449
subst 446 363 118 448 450
= 318 1
+ 1 0
s 453
= 393 107
add0 1
law 456
refl 454
law 458
subst 455 453 1 457 459
addS 1 0
law 461
subst 452 454 107 460 462
subst 446 363 107 463 450
subst 234 363 118 448 464
subst 234 118 363 451 465
mp 442 445 466
mp 418 441 467
mp 341 414 468
mp 322 337 469
intro 470
gen 471
gen 472
mp 116 315 473
intro 474
imp 215 44
= 6 107
imp 477 44
all 478
imp 479 44
imp 476 480
imp 112 481
all 482
= 0 0
imp 484 44
imp 216 44
all 486
imp 487 44
imp 485 488
ind 112
refl 0
law 491
mp 484 146 492
intro 493
dne 494
intro 495
mp 489 490 496
= 107 107
spec 478 1 146
mp 498 499 230
intro 500
intro 501
intro 502
gen 503
mp 483 497 504
mp 113 475 505
intro 506
= 83 17
imp 508 44
all 509
imp 510 44
spec 95 5 146
= 352 17
imp 513 44
all 514
imp 515 44
imp 53 356
imp 516 517
spec 437 1 438
spec 518 5 519
mp 100 520 146
= 1 5
spec 55 1 146
spec 54 5 523
= 1 17
refl 5
law 526
subst 525 5 1 146 527
mp 522 524 528
mp 127 521 529
mp 511 512 530
intro 531
intro 532
gen 533
gen 534
mp 104 507 535
intro 536
nz 1
law 538
+ 5 107
= 540 392
+ 1 6
= 542 453
= 6 0
imp 543 544
+ 1 82
= 546 13
= 82 5
imp 547 548
all 549
spec 41 107 146
spec 550 0 551
spec 545 5 552
+ 17 6
= 554 1
+ 82 5
= 556 1
= 1 394
refl 392
law 559
subst 558 392 5 398 560
subst 557 5 392 561 146
+ 117 13
= 1 556
+ 385 1
+ 117 17
+ 566 5
= 567 1
+ 117 8
+ 117 18
= 570 118
spec 388 1 389
refl 569
law 573
subst 571 8 13 572 574
+ 566 1
+ 117 25
= 576 577
= 565 569
all 579
spec 23 117 146
spec 580 5 581
spec 578 1 582
subst 568 569 563 575 583
= 556 13
refl 7
law 586
subst 585 6 385 408 587
subst 557 565 563 584 588
subst 564 7 563 589 587
+ 5 118
+ 17 385
= 592 1
+ 17 118
= 594 577
+ 57 8
+ 5 58
= 596 597
all 598
spec 29 5 146
spec 599 117 600
spec 595 1 601
subst 593 569 563 575 602
= 554 25
refl 540
law 605
subst 604 107 118 465 606
subst 555 591 563 603 607
subst 555 563 7 590 608
subst 555 7 392 562 609
mp 541 553 610
mp 215 539 611
mp 44 146 612
intro 613
gen 614
mp 93 146 615
intro 616
dne 617
intro 618
gen 619
mp 96 537 620
intro 621
spec 420 1 146
+ 176 5
= 624 107
= 1 72
refl 25
law 627
subst 626 25 5 146 628
subst 525 5 25 629 527
= 624 1
+ 117 37
s 25
s 72
= 1 634
= 634 1
+ 37 117
+ 5 57
+ 638 117
= 639 1
+ 1 566
= 591 569
spec 29 1 146
spec 28 117 643
spec 642 17 644
+ 1 316
+ 5 346
= 647 8
+ 1 57
= 58 649
spec 15 17 146
spec 650 117 651
refl 646
law 653
subst 648 316 566 652 654
+ 638 1
= 656 597
spec 23 1 146
spec 22 17 658
spec 657 117 659
subst 640 646 641 655 660
subst 640 641 632 645 661
s 37
= 1 639
+ 37 0
s 665
+ 638 0
s 667
= 668 107
add0 37
law 670
refl 666
law 672
subst 669 665 37 671 673
addS 37 0
law 675
subst 640 666 663 674 676
refl 637
law 678
subst 664 637 663 677 679
= 634 107
spec 650 1 651
refl 633
law 683
subst 681 25 37 682 684
subst 636 663 637 680 685
subst 636 637 632 662 686
subst 635 633 632 687 684
+ 117 57
+ 689 5
= 690 1
+ 117 72
= 692 118
refl 577
law 694
subst 693 25 37 682 695
+ 689 1
+ 117 58
= 697 698
spec 580 17 581
spec 699 1 700
subst 691 577 632 696 701
= 624 13
= 176 1
= 1 346
= 346 1
+ 57 0
s 707
= 708 107
add0 17
law 710
refl 395
law 712
subst 709 394 17 711 713
addS 17 0
law 715
subst 706 395 82 714 716
refl 316
law 718
subst 705 316 82 717 719
subst 704 316 566 652 720
refl 83
law 722
subst 703 82 566 721 723
subst 631 576 632 702 724
subst 631 632 633 688 725
subst 625 25 5 630 726
mp 84 623 727
intro 728
mp 422 146 729
intro 730
gen 731
mp 52 146 732
intro 733
dne 734
intro 735
gen 736
gen 737
mp 90 622 738
intro 739
= 250 57
imp 741 44
all 742
imp 743 44
spec 742 1 146
+ 58 5
= 746 18
= 324 58
= 323 57
imp 748 749
+ 261 17
+ 751 1
= 752 8
= 751 5
imp 753 754
all 755
spec 35 58 146
spec 756 17 757
spec 750 5 758
+ 323 17
= 760 1
+ 1 638
+ 249 17
+ 763 5
= 1 764
= 764 1
+ 17 249
+ 767 5
= 768 1
+ 5 649
spec 599 1 600
spec 27 57 771
+ 17 323
= 773 25
+ 1 249
= 250 775
spec 15 57 146
spec 776 1 777
refl 597
law 779
subst 774 58 649 778 780
+ 767 1
+ 17 250
= 782 783
= 73 596
all 785
spec 23 5 146
spec 786 57 787
spec 784 1 788
subst 769 597 770 781 789
subst 769 770 762 772 790
= 764 13
spec 776 5 777
refl 73
law 794
subst 792 72 638 793 795
subst 766 656 762 791 796
subst 765 73 762 797 795
+ 649 5
+ 5 249
+ 800 17
= 801 1
+ 1 72
+ 5 763
= 804 8
refl 803
law 806
subst 805 72 638 793 807
+ 800 1
+ 5 250
= 809 810
spec 22 57 658
spec 811 5 812
subst 802 803 762 808 813
= 760 37
refl 746
law 816
subst 815 58 649 778 817
subst 761 799 762 814 818
subst 761 762 73 798 819
subst 761 73 18 146 820
mp 747 759 821
mp 59 745 822
intro 823
mp 744 146 824
intro 825
gen 826
mp 76 146 827
intro 828
dne 829
intro 830
gen 831
gen 832
gen 833
mp 81 740 834
intro 835
= 262 57
imp 837 44
all 838
imp 839 44
+ 249 8
= 841 17
spec 838 8 146
+ 261 18
= 844 1
= 1 323
refl 58
law 847
subst 846 58 17 146 848
subst 198 17 58 849 200
= 844 13
= 1 249
= 1 751
refl 323
law 854
subst 853 323 57 146 855
refl 57
law 857
subst 852 57 323 856 858
+ 1 800
+ 751 5
= 1 861
= 861 1
+ 17 261
+ 864 5
= 865 1
+ 5 775
spec 27 249 771
+ 261 5
+ 17 869
= 870 25
+ 1 261
= 262 872
spec 15 249 146
spec 873 1 874
refl 810
law 876
subst 871 250 775 875 877
+ 864 1
+ 17 262
= 879 880
spec 786 249 787
spec 881 1 882
subst 866 810 867 878 883
subst 866 867 860 868 884
= 861 13
spec 873 5 874
refl 324
law 888
subst 886 323 800 887 889
subst 863 809 860 885 890
subst 862 324 860 891 889
+ 249 13
+ 5 17
+ 261 894
= 895 1
+ 1 323
+ 5 751
= 898 8
refl 897
law 900
subst 899 323 800 887 901
+ 261 8
+ 5 262
= 903 904
v n6
+ 906 8
+ 906 1
+ 5 908
= 907 909
all 910
spec 29 249 146
spec 911 1 912
spec 905 5 913
subst 896 897 860 902 914
= 844 262
refl 841
law 917
subst 916 8 13 572 918
subst 845 893 860 915 919
subst 845 860 324 892 920
subst 851 323 57 859 921
subst 845 58 17 850 922
mp 842 843 923
intro 924
mp 840 146 925
intro 926
gen 927
mp 61 146 928
intro 929
dne 930
mp 332 146 931
intro 932
gen 933
mp 61 146 934
intro 935
dne 936
intro 937
intro 938
gen 939
gen 940
gen 941
mp 71 836 942
intro 943
= 392 1
spec 51 0 146
= 394 1
subst 947 5 1 146 398
mp 945 946 948
intro 949
intro 950
gen 951
gen 952
mp 56 944 953
intro 954
spec 45 1 146
spec 3 1 146
mp 3 956 957
intro 958
gen 959
mp 48 955 960
intro 961
= 58 25
= 57 17
imp 963 964
= 250 8
= 249 5
imp 966 967
all 968
spec 35 17 146
spec 969 5 970
spec 965 1 971
= 72 1
= 638 1
spec 14 5 447
subst 974 13 8 975 146
subst 973 37 8 976 682
mp 31 972 977
intro 978
gen 979
gen 980
gen 981
mp 42 962 982
intro 983
+ 17 107
= 985 540
imp 986 32
imp 33 987
all 988
= 392 453
imp 990 49
ind 33
= 17 1
subst 947 453 1 457 146
subst 993 392 1 994 561
intro 995
mp 991 992 996
= 633 9
inj 25 8
law 999
+ 57 6
= 1001 1
addS 5 1
law 1003
subst 1002 540 9 1004 146
= 1 1001
addS 17 1
law 1007
refl 985
law 1009
subst 1006 985 633 1008 1010
subst 636 985 9 1005 1011
mp 998 1000 1012
mp 31 146 1013
intro 1014
intro 1015
gen 1016
mp 989 997 1017
gen 1018
gen 1019
mp 36 984 1020
intro 1021
+ 57 18
= 1023 1
+ 57 17
+ 1025 5
= 1026 1
+ 894 1
+ 17 57
+ 1029 1
+ 17 58
= 1030 1031
spec 786 17 787
spec 1032 1 1033
= 1026 13
spec 650 5 651
refl 19
law 1037
subst 1035 18 894 1036 1038
subst 1027 1028 26 1034 1039
= 1 1026
+ 1025 1
+ 57 25
= 1042 1043
= 324 841
all 1045
spec 23 17 146
spec 1046 5 1047
spec 1044 1 1048
subst 1041 19 20 1049 1038
subst 1024 19 26 1040 1050
gen 1051
gen 1052
gen 1053
mp 30 1022 1054
intro 1055
+ 18 107
+ 17 540
= 1057 1058
imp 21 1059
all 1060
+ 8 0
+ 5 453
= 1062 1063
ind 21
+ 18 0
= 1066 1
= 18 25
= 1 392
refl 453
law 1070
subst 1069 453 1 457 1071
refl 8
law 1073
subst 1068 1 453 1072 1074
add0 8
law 1076
subst 1067 8 1063 1075 1077
mp 1064 1065 1078
+ 1025 6
= 1080 1
s 19
s 1026
= 1083 1
s 20
s 1023
= 1086 1
+ 17 9
s 18
+ 57 1089
= 1090 58
= 1 554
subst 1092 540 9 1004 606
refl 1088
law 1094
subst 1091 9 540 1093 1095
= 1 1090
addS 17 8
law 1098
subst 1097 1088 1085 1099 1095
subst 1087 1088 1058 1096 1100
= 1083 107
refl 1082
law 1103
subst 1102 19 20 146 1104
subst 1084 1085 1058 1101 1105
addS 18 1
law 1107
subst 1081 1082 1058 1106 1108
intro 1109
gen 1110
mp 1061 1079 1111
gen 1112
gen 1113
mp 24 1056 1114
intro 1115
+ 107 5
= 540 1117
imp 14 1118
all 1119
= 453 2
ind 14
+ 0 5
= 1 1123
refl 2
law 1125
subst 1124 2 1 957 1126
subst 945 1 2 1127 457
mp 1121 1122 1128
= 1089 1
s 13
+ 6 17
= 1 1132
spec 11 1 146
spec 10 5 1134
refl 1117
law 1136
subst 1133 1117 1131 1135 1137
= 1089 107
refl 9
law 1140
subst 1139 8 13 146 1141
subst 1130 1131 1117 1138 1142
subst 555 9 1117 1143 1004
intro 1144
gen 1145
mp 1120 1129 1146
gen 1147
mp 16 1116 1148
intro 1149
+ 6 107
s 540
= 1151 1152
imp 10 1153
all 1154
+ 107 0
= 1156 454
ind 10
+ 6 0
= 1159 1
subst 477 1 453 1072 230
add0 107
law 1162
subst 1160 107 454 1161 1163
mp 1157 1158 1164
+ 82 6
= 1166 1
s 7
s 556
= 1169 1
s 9
s 1089
= 1172 107
refl 1171
law 1174
subst 1173 9 540 1093 1175
= 1169 107
refl 1168
law 1178
subst 1177 7 9 146 1179
subst 1170 1171 1152 1176 1180
addS 6 1
law 1182
subst 1167 1168 1152 1181 1183
intro 1184
gen 1185
mp 1155 1165 1186
gen 1187
mp 12 1150 1188
intro 1189
+ 0 107
= 1191 107
imp 3 1192
all 1193
+ 0 0
= 1195 0
ind 3
add0 0
law 1198
mp 1196 1197 1199
+ 0 6
= 1201 1
s 2
s 1123
= 1204 107
refl 1203
law 1206
subst 1205 2 1 146 1207
addS 0 1
law 1209
subst 1202 1203 107 1208 1210
intro 1211
gen 1212
mp 1194 1200 1213
mp 4 1190 1214"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((((n0 = 0) → False) → (((∀ n2 : Nat, (((n0 + n2) = (Nat.succ n1)) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → (((Nat.succ n2) = n0) → False)) → False) → False)) → False)) → ((((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → (((Nat.succ n2) = n0) → False)) → False) → False)) → False) → ((((n0 = 0) → False) → (((∀ n2 : Nat, (((n0 + n2) = (Nat.succ n1)) → False)) → False) → False)) → False)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((n0 = 0) → False) ∧ (∃ n2 : Nat, ((n0 + n2) = (Nat.succ n1)))) → (∃ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n1)) ∧ ((Nat.succ n2) = n0)))) ∧ ((∃ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n1)) ∧ ((Nat.succ n2) = n0))) → (((n0 = 0) → False) ∧ (∃ n2 : Nat, ((n0 + n2) = (Nat.succ n1)))))))) :=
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
