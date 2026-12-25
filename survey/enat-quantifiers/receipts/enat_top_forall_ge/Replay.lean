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
v n1
= 3 1
bot
imp 4 5
s 3
+ 7 0
v n2
= 8 9
imp 10 5
all 11
imp 12 5
imp 6 13
all 14
imp 2 15
imp 15 2
imp 17 5
imp 16 18
imp 19 5
all 20"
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
= 7 5
bot
imp 88 89
all 90
imp 91 89
imp 92 89
all 93
= 5 0
imp 95 89
= 7 17
imp 97 89
all 98
imp 99 89
imp 96 100
all 101
= 1 0
imp 102 103
imp 103 102
hyp
mp 95 106 106
intro 107
dne 108
intro 109
gen 110
intro 111
mp 105 106 112
spec 93 1 106
imp 103 89
spec 101 1 106
mp 115 116 106
mp 92 114 117
intro 118
dne 119
intro 120
mp 104 113 121
intro 122
gen 123
intro 124
s 1
= 126 0
nz 1
law 128
+ 5 126
+ 5 0
= 130 131
+ 1 6
+ 1 0
= 133 134
= 6 0
imp 135 136
s 17
+ 1 138
= 139 13
= 138 5
imp 140 141
all 142
spec 46 126 106
spec 143 0 144
spec 137 5 145
+ 17 6
= 147 1
+ 138 5
= 149 1
+ 17 0
= 1 151
add0 5
law 153
refl 131
law 155
subst 152 131 5 154 156
subst 150 5 131 157 106
+ 51 13
= 1 149
+ 51 5
+ 161 1
+ 51 17
+ 163 5
= 164 1
+ 51 8
+ 51 18
+ 51 1
= 167 168
= 25 42
spec 15 5 106
spec 170 1 171
refl 166
law 173
subst 169 8 13 172 174
+ 163 1
+ 51 25
= 176 177
= 162 166
all 179
spec 23 51 106
spec 180 5 181
spec 178 1 182
subst 165 166 159 175 183
= 149 13
= 138 1
+ 5 51
spec 170 51 171
+ 17 51
= 1 189
= 189 1
s 131
s 151
= 193 126
refl 192
law 195
subst 194 131 5 154 196
addS 5 0
law 198
subst 191 192 6 197 199
refl 187
law 201
subst 190 187 6 200 202
subst 186 187 161 188 203
refl 7
law 205
subst 185 6 161 204 206
subst 150 162 159 184 207
subst 160 7 159 208 206
+ 5 168
+ 17 161
= 211 1
+ 17 168
= 213 177
v n3
+ 215 8
+ 215 1
+ 5 217
= 216 218
all 219
spec 34 5 106
spec 220 51 221
spec 214 1 222
subst 212 166 159 175 223
= 147 25
= 6 1
+ 1 51
spec 15 1 106
spec 14 51 228
= 1 187
= 187 1
s 134
= 192 126
add0 1
law 234
refl 232
law 236
subst 233 134 1 235 237
addS 1 0
law 239
subst 231 232 126 238 240
refl 227
law 242
subst 230 227 126 241 243
subst 226 227 168 229 244
refl 130
law 246
subst 225 126 168 245 247
subst 148 210 159 224 248
subst 148 159 7 209 249
subst 148 7 131 158 250
mp 132 146 251
mp 127 129 252
mp 89 106 253
intro 254
gen 255
mp 91 106 256
intro 257
dne 258
intro 259
gen 260
mp 94 125 261
intro 262
* 69 126
* 5 126
* 17 265
= 264 266
imp 84 267
all 268
* 59 0
* 1 0
* 5 271
= 270 272
ind 84
* 69 0
= 275 1
= 0 1
* 5 0
* 17 0
= 279 70
= 1 278
mul0 1
law 282
refl 271
law 284
subst 281 271 0 283 285
refl 278
law 287
subst 280 0 271 286 288
= 1 279
mul0 5
law 291
subst 290 278 0 292 288
subst 277 278 272 289 293
mul0 59
law 295
subst 276 0 272 294 296
mp 273 274 297
* 215 17
* 299 6
= 300 1
+ 82 69
* 299 5
+ 303 299
= 304 1
+ 83 69
* 215 69
+ 307 299
= 308 1
+ 59 5
* 17 310
+ 69 17
* 215 312
* 215 1
= 313 314
* 17 6
= 1 316
mulS 5 1
law 318
refl 265
law 320
subst 317 265 310 319 321
refl 311
law 323
subst 315 310 265 322 324
= 1 313
+ 69 1
* 215 327
+ 307 314
= 328 329
v n4
* 331 8
* 331 5
* 331 1
+ 333 334
= 332 335
all 336
spec 74 17 106
spec 337 59 338
spec 330 5 339
subst 326 311 306 340 324
subst 309 311 266 325 341
+ 1 299
= 304 343
refl 302
law 345
subst 344 82 83 106 346
subst 305 306 266 342 347
mulS 69 1
law 349
subst 301 302 266 348 350
intro 351
gen 352
mp 269 298 353
gen 354
gen 355
mp 87 263 356
intro 357
+ 215 17
* 359 5
= 360 1
* 1 18
* 5 359
= 363 1
* 1 17
+ 365 64
* 5 215
* 5 17
+ 367 368
= 369 1
+ 70 64
* 215 5
+ 372 368
+ 372 1
= 373 374
spec 66 1 106
spec 65 5 376
refl 371
law 378
subst 375 64 59 377 379
+ 1 368
= 369 381
spec 65 17 376
refl 366
law 384
subst 382 365 70 383 385
subst 370 371 77 380 386
* 5 217
+ 367 59
= 388 389
spec 74 1 106
spec 73 17 391
spec 390 5 392
subst 364 366 77 387 393
* 359 1
* 1 359
= 395 396
spec 66 18 106
spec 397 1 398
subst 361 362 77 394 399
gen 400
gen 401
gen 402
mp 81 358 403
intro 404
* 17 130
* 17 126
+ 69 407
= 406 408
imp 72 409
all 410
* 5 134
+ 59 278
= 412 413
ind 72
* 17 131
= 416 1
= 69 1
+ 59 0
+ 69 0
= 420 327
refl 419
law 422
subst 421 0 278 293 423
= 1 420
add0 59
law 426
subst 425 419 59 427 423
subst 418 419 413 424 428
= 416 70
refl 412
law 431
subst 430 134 1 235 432
subst 417 59 413 429 433
mp 414 415 434
* 215 147
= 436 1
* 17 9
s 18
* 215 439
= 440 1
+ 68 17
* 215 18
+ 443 215
= 444 1
+ 71 17
+ 299 372
+ 447 215
= 448 1
+ 70 17
+ 69 450
+ 372 215
+ 299 452
+ 299 1
= 453 454
* 215 6
= 1 456
mulS 17 1
law 458
refl 407
law 460
subst 457 407 450 459 461
refl 451
law 463
subst 455 450 407 462 464
+ 447 1
+ 299 374
= 466 467
* 331 215
+ 469 5
+ 470 1
+ 469 8
= 471 472
all 473
spec 23 69 106
spec 474 70 475
spec 468 17 476
subst 449 451 408 465 477
+ 1 215
= 444 479
refl 442
law 481
subst 480 68 71 106 482
subst 445 446 408 478 483
mulS 17 8
law 485
subst 441 442 408 484 486
= 436 314
addS 5 1
law 489
refl 406
law 491
subst 488 130 9 490 492
subst 437 438 408 487 493
intro 494
gen 495
mp 411 435 496
gen 497
gen 498
mp 75 405 499
intro 500
* 126 5
= 265 502
imp 65 503
all 504
= 271 48
ind 65
= 278 1
* 0 5
= 1 509
spec 49 1 106
refl 48
law 512
subst 510 48 0 511 513
subst 508 0 48 514 283
mp 506 507 515
= 316 1
= 312 1
+ 64 5
* 6 17
= 1 520
spec 62 1 106
spec 61 5 522
refl 502
law 524
subst 521 502 519 523 525
= 312 42
refl 310
law 528
subst 527 59 64 106 529
subst 518 519 502 526 530
subst 517 310 502 531 319
intro 532
gen 533
mp 505 516 534
gen 535
mp 67 501 536
intro 537
* 6 126
+ 265 126
= 539 540
imp 61 541
all 542
* 126 0
+ 271 0
= 544 545
ind 61
* 6 0
= 548 1
+ 278 0
= 1 550
add0 271
law 552
refl 545
law 554
subst 551 545 271 553 555
subst 277 271 545 556 286
mul0 126
law 558
subst 549 0 545 557 559
mp 546 547 560
* 138 6
= 562 1
+ 58 6
* 138 5
+ 565 138
= 566 1
+ 60 6
+ 69 5
+ 569 138
= 570 1
+ 60 5
s 572
+ 569 17
s 574
= 575 1
+ 310 1
s 577
+ 312 5
s 579
= 580 1
+ 310 126
+ 312 6
= 583 133
refl 582
law 585
subst 584 310 265 322 586
= 1 583
addS 310 1
law 589
subst 588 582 578 590 586
subst 581 582 540 587 591
= 575 126
+ 569 1
+ 327 5
= 594 595
+ 299 5
+ 597 1
+ 454 5
= 598 599
all 600
spec 29 59 106
spec 601 1 602
spec 596 5 603
refl 573
law 605
subst 593 572 577 604 606
subst 576 578 540 592 607
addS 60 5
law 609
subst 571 573 540 608 610
= 566 139
refl 564
law 613
subst 612 58 60 106 614
subst 567 568 540 611 615
mulS 6 1
law 617
subst 563 564 540 616 618
intro 619
gen 620
mp 543 561 621
gen 622
mp 63 538 623
intro 624
* 51 126
= 626 126
imp 56 627
all 628
* 51 0
= 630 0
ind 56
mul0 51
law 633
mp 631 632 634
* 51 6
= 636 1
+ 55 51
* 51 5
+ 639 51
= 640 1
+ 55 0
s 642
+ 639 0
s 644
= 645 1
s 55
s 639
= 648 126
refl 647
law 650
subst 649 55 1 106 651
= 645 126
add0 55
law 654
refl 643
law 656
subst 653 642 55 655 657
subst 646 647 126 652 658
addS 55 0
law 660
subst 641 643 126 659 661
mulS 51 1
law 663
subst 637 638 126 662 664
intro 665
gen 666
mp 629 635 667
mp 57 625 668
intro 669
* 5 51
= 671 1
+ 271 1
+ 278 5
= 674 1
spec 3 1 106
= 674 13
refl 673
law 678
subst 677 271 0 283 679
subst 675 2 1 676 680
mulS 1 0
law 682
subst 672 673 1 681 683
gen 684
mp 54 670 685
intro 686
* 0 126
= 688 0
imp 49 689
all 690
* 0 0
= 692 0
ind 49
mul0 0
law 695
mp 693 694 696
* 0 6
= 698 1
+ 48 0
+ 509 0
= 701 1
add0 48
law 703
subst 702 48 0 106 704
mulS 0 1
law 706
subst 699 700 0 705 707
intro 708
gen 709
mp 691 697 710
mp 50 687 711
intro 712
= 217 25
= 215 17
imp 714 715
+ 331 1
= 717 8
= 331 5
imp 718 719
all 720
spec 40 17 106
spec 721 5 722
spec 716 1 723
+ 215 5
= 725 1
+ 5 215
= 727 1
spec 14 5 228
subst 728 13 8 729 106
= 217 479
spec 15 17 106
spec 731 1 732
subst 726 42 8 730 733
mp 36 724 734
intro 735
gen 736
gen 737
gen 738
mp 47 713 739
intro 740
+ 17 126
= 742 130
imp 743 37
imp 38 744
all 745
= 131 134
= 5 1
imp 747 748
ind 38
= 17 1
= 151 1
subst 752 134 1 235 106
subst 751 131 1 753 157
intro 754
mp 749 750 755
s 25
= 757 9
inj 25 8
law 759
s 725
= 761 1
+ 215 6
= 763 1
subst 764 130 9 490 106
= 1 763
addS 17 1
law 767
refl 742
law 769
subst 766 742 757 768 770
subst 762 742 9 765 771
mp 758 760 772
mp 36 106 773
intro 774
intro 775
gen 776
mp 746 756 777
gen 778
gen 779
mp 41 741 780
intro 781
+ 215 18
= 783 1
+ 359 5
= 785 1
+ 5 17
+ 787 1
+ 17 215
+ 789 1
+ 17 217
= 790 791
+ 725 1
= 793 216
all 794
spec 23 5 106
spec 795 17 796
spec 792 1 797
= 785 13
spec 731 5 732
refl 19
law 801
subst 799 18 787 800 802
subst 786 788 31 798 803
= 1 785
+ 359 1
+ 215 25
= 806 807
+ 331 5
+ 809 1
+ 331 8
= 810 811
all 812
spec 23 17 106
spec 813 5 814
spec 808 1 815
subst 805 19 20 816 802
subst 784 19 31 804 817
gen 818
gen 819
gen 820
mp 35 782 821
intro 822
+ 17 13
+ 725 17
= 1 825
spec 813 1 814
spec 794 5 827
refl 26
law 829
subst 826 26 824 828 830
= 783 217
refl 20
law 833
subst 832 8 13 172 834
subst 784 824 26 831 835
subst 786 20 26 836 816
gen 837
gen 838
gen 839
mp 30 823 840
intro 841
+ 18 126
+ 17 130
= 843 844
imp 21 845
all 846
+ 8 0
+ 5 134
= 848 849
ind 21
+ 18 0
= 852 1
= 18 25
= 1 131
refl 134
law 856
subst 855 134 1 235 857
refl 8
law 859
subst 854 1 134 858 860
add0 8
law 862
subst 853 8 849 861 863
mp 850 851 864
+ 359 6
= 866 1
s 19
s 785
= 869 1
s 20
s 783
= 872 1
+ 17 9
+ 215 439
= 875 217
= 1 147
subst 877 130 9 490 247
refl 874
law 879
subst 876 9 130 878 880
= 1 875
addS 17 8
law 883
subst 882 874 871 884 880
subst 873 874 844 881 885
= 869 126
refl 868
law 888
subst 887 19 20 106 889
subst 870 871 844 886 890
addS 18 1
law 892
subst 867 868 844 891 893
intro 894
gen 895
mp 847 865 896
gen 897
gen 898
mp 24 842 899
intro 900
+ 126 5
= 130 902
imp 14 903
all 904
= 134 2
ind 14
= 131 1
+ 0 5
= 1 909
refl 2
law 911
subst 910 2 1 676 912
subst 908 1 2 913 235
mp 906 907 914
= 439 1
s 13
+ 6 17
= 1 918
spec 11 1 106
spec 10 5 920
refl 902
law 922
subst 919 902 917 921 923
= 439 126
refl 9
law 926
subst 925 8 13 106 927
subst 916 917 902 924 928
subst 148 9 902 929 490
intro 930
gen 931
mp 905 915 932
gen 933
mp 16 901 934
intro 935
+ 6 126
s 130
= 937 938
imp 10 939
all 940
+ 126 0
= 942 232
ind 10
+ 6 0
= 945 1
= 6 126
refl 126
law 948
subst 947 1 134 858 949
add0 126
law 951
subst 946 126 232 950 952
mp 943 944 953
+ 138 6
= 955 1
s 7
s 149
= 958 1
s 9
s 439
= 961 126
refl 960
law 963
subst 962 9 130 878 964
= 958 126
refl 957
law 967
subst 966 7 9 106 968
subst 959 960 938 965 969
addS 6 1
law 971
subst 956 957 938 970 972
intro 973
gen 974
mp 941 954 975
gen 976
mp 12 936 977
intro 978
+ 0 126
= 980 126
imp 3 981
all 982
+ 0 0
= 984 0
ind 3
add0 0
law 987
mp 985 986 988
+ 0 6
= 990 1
s 2
s 909
= 993 126
refl 992
law 995
subst 994 2 1 106 996
addS 0 1
law 998
subst 991 992 126 997 999
intro 1000
gen 1001
mp 983 989 1002
mp 4 979 1003"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, ((((n0 = 0) → (∀ n1 : Nat, (((n0 = 0) → False) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False)))) → (((∀ n1 : Nat, (((n0 = 0) → False) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False))) → (n0 = 0)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((n0 = 0) → (∀ n1 : Nat, (((n0 = 0) → False) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0))))) ∧ ((∀ n1 : Nat, (((n0 = 0) → False) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)))) → (n0 = 0)))) :=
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
