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
s 0
v n1
= 3 4
bot
imp 5 6
all 7
imp 2 8
imp 8 2
imp 10 6
imp 9 11
imp 12 6
all 13"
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
= 1 0
imp 140 89
s 1
= 5 142
imp 143 89
all 144
imp 145 89
imp 141 146
all 147
+ 51 1
= 149 6
imp 150 89
all 151
imp 152 89
all 153
= 142 5
imp 155 89
all 156
imp 157 140
imp 140 157
hyp
= 142 0
= 0 142
= 149 5
imp 163 89
all 164
imp 165 89
= 0 1
imp 167 89
imp 166 168
spec 138 0 160
spec 169 142 170
spec 153 1 160
mp 153 171 172
= 1 6
refl 142
law 175
subst 174 142 0 160 176
mp 162 173 177
intro 178
= 6 1
subst 180 5 0 160 160
mp 161 179 181
intro 182
gen 183
intro 184
mp 159 160 185
spec 147 1 160
mp 141 187 160
= 142 17
imp 189 89
spec 190 1 160
= 1 17
refl 5
law 193
subst 192 5 142 160 194
mp 155 191 195
mp 89 160 196
intro 197
gen 198
mp 145 188 199
intro 200
dne 201
intro 202
dne 203
intro 204
mp 158 186 205
intro 206
gen 207
intro 208
imp 92 153
spec 124 0 160
spec 210 1 211
spec 92 1 160
mp 92 212 213
gen 214
mp 154 209 215
intro 216
imp 161 89
= 6 142
imp 219 89
all 220
imp 221 89
imp 218 222
imp 147 223
all 224
= 0 0
imp 226 89
imp 162 89
all 228
imp 229 89
imp 227 230
ind 147
refl 0
law 233
mp 226 160 234
intro 235
dne 236
intro 237
mp 231 232 238
= 142 142
spec 220 1 160
mp 240 241 176
intro 242
intro 243
intro 244
gen 245
mp 225 239 246
mp 148 217 247
intro 248
= 118 17
imp 250 89
all 251
imp 252 89
spec 130 5 160
= 8 17
imp 255 89
all 256
imp 257 89
s 102
+ 259 1
= 260 17
imp 261 89
all 262
imp 263 89
= 260 5
imp 265 89
all 266
imp 267 89
imp 98 268
imp 264 269
v n4
s 271
+ 272 1
= 273 17
imp 274 89
all 275
imp 276 89
= 273 5
imp 278 89
all 279
imp 280 89
imp 98 281
imp 277 282
all 283
spec 115 6 160
spec 284 1 285
spec 270 5 286
mp 135 287 160
= 1 5
spec 100 1 160
spec 99 5 290
subst 192 5 1 160 194
mp 289 291 292
mp 258 288 293
mp 253 254 294
intro 295
intro 296
gen 297
gen 298
mp 139 249 299
intro 300
nz 1
law 302
+ 5 142
+ 5 0
= 304 305
+ 1 6
+ 1 0
= 307 308
= 6 0
imp 309 310
+ 1 117
= 312 13
= 117 5
imp 313 314
all 315
spec 46 142 160
spec 316 0 317
spec 311 5 318
+ 17 6
= 320 1
+ 117 5
= 322 1
+ 17 0
= 1 324
add0 5
law 326
refl 305
law 328
subst 325 305 5 327 329
subst 323 5 305 330 160
+ 51 13
= 1 322
+ 51 5
+ 334 1
+ 51 17
+ 336 5
= 337 1
+ 51 8
+ 51 18
= 340 149
= 25 42
spec 15 5 160
spec 342 1 343
refl 339
law 345
subst 341 8 13 344 346
+ 336 1
+ 51 25
= 348 349
= 335 339
all 351
spec 23 51 160
spec 352 5 353
spec 350 1 354
subst 338 339 332 347 355
= 322 13
= 117 1
+ 5 51
spec 342 51 343
+ 17 51
= 1 361
= 361 1
s 305
s 324
= 365 142
refl 364
law 367
subst 366 305 5 327 368
addS 5 0
law 370
subst 363 364 6 369 371
refl 359
law 373
subst 362 359 6 372 374
subst 358 359 334 360 375
refl 7
law 377
subst 357 6 334 376 378
subst 323 335 332 356 379
subst 333 7 332 380 378
+ 5 149
+ 17 334
= 383 1
+ 17 149
= 385 349
+ 102 8
+ 5 103
= 387 388
all 389
spec 34 5 160
spec 390 51 391
spec 386 1 392
subst 384 339 332 347 393
= 320 25
+ 1 51
spec 15 1 160
spec 14 51 397
= 1 359
= 359 1
s 308
= 364 142
add0 1
law 403
refl 401
law 405
subst 402 308 1 404 406
addS 1 0
law 408
subst 400 401 142 407 409
refl 396
law 411
subst 399 396 142 410 412
subst 180 396 149 398 413
refl 304
law 415
subst 395 142 149 414 416
subst 321 382 332 394 417
subst 321 332 7 381 418
subst 321 7 305 331 419
mp 306 319 420
mp 161 303 421
mp 89 160 422
intro 423
gen 424
mp 128 160 425
intro 426
dne 427
intro 428
gen 429
mp 131 301 430
intro 431
= 260 117
imp 433 89
all 434
imp 435 89
spec 434 1 160
+ 259 5
= 438 142
+ 102 5
= 1 440
refl 25
law 442
subst 441 25 5 160 443
subst 192 5 25 444 194
= 438 1
+ 51 42
s 25
s 440
= 1 449
= 449 1
+ 42 51
+ 5 102
+ 453 51
= 454 1
+ 1 336
= 382 339
spec 34 1 160
spec 33 51 458
spec 457 17 459
+ 1 361
+ 102 51
+ 5 462
= 463 8
+ 1 102
= 103 465
spec 15 17 160
spec 466 51 467
refl 461
law 469
subst 464 361 336 468 470
+ 453 1
= 472 388
spec 23 1 160
spec 22 17 474
spec 473 51 475
subst 455 461 456 471 476
subst 455 456 447 460 477
s 42
= 1 454
+ 42 0
s 481
+ 453 0
s 483
= 484 142
add0 42
law 486
refl 482
law 488
subst 485 481 42 487 489
addS 42 0
law 491
subst 455 482 479 490 492
refl 452
law 494
subst 480 452 479 493 495
= 449 142
spec 466 1 467
refl 448
law 499
subst 497 25 42 498 500
subst 451 479 452 496 501
subst 451 452 447 478 502
subst 450 448 447 503 500
+ 51 102
+ 505 5
= 506 1
+ 51 440
= 508 149
refl 349
law 510
subst 509 25 42 498 511
+ 505 1
+ 51 103
= 513 514
spec 352 17 353
spec 515 1 516
subst 507 349 447 512 517
= 438 13
= 259 1
= 1 462
= 462 1
+ 102 0
s 523
= 524 142
add0 17
law 526
refl 365
law 528
subst 525 324 17 527 529
addS 17 0
law 531
subst 522 365 117 530 532
refl 361
law 534
subst 521 361 117 533 535
subst 520 361 336 468 536
refl 118
law 538
subst 519 117 336 537 539
subst 446 348 447 518 540
subst 446 447 448 504 541
subst 439 25 5 445 542
mp 119 437 543
intro 544
mp 436 160 545
intro 546
gen 547
mp 97 160 548
intro 549
dne 550
intro 551
gen 552
gen 553
mp 125 432 554
intro 555
+ 271 1
= 557 17
imp 558 89
all 559
imp 560 89
v n5
+ 562 1
= 563 102
imp 564 89
all 565
imp 566 89
+ 271 8
= 568 17
spec 565 8 160
+ 562 18
= 571 1
= 1 102
+ 271 5
= 1 574
refl 103
law 576
subst 575 103 17 160 577
refl 17
law 579
subst 573 17 103 578 580
= 571 13
= 1 271
+ 562 17
= 1 584
refl 574
law 586
subst 585 574 102 160 587
refl 102
law 589
subst 583 102 574 588 590
+ 5 271
+ 1 592
+ 574 1
+ 584 5
= 1 595
= 595 1
+ 592 1
+ 17 562
+ 599 5
= 600 1
+ 1 271
+ 5 602
spec 390 1 391
spec 32 271 604
+ 5 557
+ 562 5
+ 17 607
= 608 25
+ 1 562
= 563 610
spec 15 271 160
spec 611 1 612
refl 606
law 614
subst 609 557 602 613 615
+ 599 1
+ 17 563
= 617 618
+ 440 1
= 620 387
all 621
spec 23 5 160
spec 622 271 623
spec 619 1 624
subst 601 606 603 616 625
subst 601 603 593 605 626
= 595 13
spec 611 5 612
refl 594
law 630
subst 628 574 592 629 631
subst 597 598 593 627 632
subst 596 594 593 633 631
+ 271 13
+ 5 17
+ 562 636
= 637 1
+ 1 574
+ 5 584
= 640 8
refl 639
law 642
subst 641 574 592 629 643
+ 562 8
+ 5 563
= 645 646
v n6
+ 648 8
+ 648 1
+ 5 650
= 649 651
all 652
spec 34 271 160
spec 653 1 654
spec 647 5 655
subst 638 639 593 644 656
= 571 563
refl 568
law 659
subst 658 8 13 344 660
subst 572 635 593 657 661
subst 572 593 594 634 662
subst 582 574 102 591 663
subst 572 103 17 581 664
mp 569 570 665
intro 666
mp 567 160 667
intro 668
gen 669
mp 106 160 670
intro 671
dne 672
mp 561 160 673
intro 674
gen 675
mp 106 160 676
intro 677
dne 678
intro 679
intro 680
gen 681
gen 682
gen 683
mp 116 556 684
intro 685
= 305 1
spec 96 0 160
= 324 1
subst 689 5 1 160 327
mp 687 688 690
intro 691
intro 692
gen 693
gen 694
mp 101 686 695
intro 696
spec 90 1 160
spec 3 1 160
mp 3 698 699
intro 700
gen 701
mp 93 697 702
intro 703
* 69 142
* 5 142
* 17 706
= 705 707
imp 84 708
all 709
* 59 0
* 1 0
* 5 712
= 711 713
ind 84
* 69 0
= 716 1
* 5 0
* 17 0
= 719 70
= 1 718
mul0 1
law 722
refl 712
law 724
subst 721 712 0 723 725
refl 718
law 727
subst 720 0 712 726 728
= 1 719
mul0 5
law 731
subst 730 718 0 732 728
subst 167 718 713 729 733
mul0 59
law 735
subst 717 0 713 734 736
mp 714 715 737
* 102 17
* 739 6
= 740 1
+ 82 69
* 739 5
+ 743 739
= 744 1
+ 83 69
* 102 69
+ 747 739
= 748 1
+ 59 5
* 17 750
+ 69 17
* 102 752
* 102 1
= 753 754
* 17 6
= 1 756
mulS 5 1
law 758
refl 706
law 760
subst 757 706 750 759 761
refl 751
law 763
subst 755 750 706 762 764
= 1 753
+ 69 1
* 102 767
+ 747 754
= 768 769
* 271 8
* 271 5
* 271 1
+ 772 773
= 771 774
all 775
spec 74 17 160
spec 776 59 777
spec 770 5 778
subst 766 751 746 779 764
subst 749 751 707 765 780
+ 1 739
= 744 782
refl 742
law 784
subst 783 82 83 160 785
subst 745 746 707 781 786
mulS 69 1
law 788
subst 741 742 707 787 789
intro 790
gen 791
mp 710 738 792
gen 793
gen 794
mp 87 704 795
intro 796
+ 102 17
* 798 5
= 799 1
* 1 18
* 5 798
= 802 1
* 1 17
+ 804 64
* 5 102
* 5 17
+ 806 807
= 808 1
+ 70 64
* 102 5
+ 811 807
+ 811 1
= 812 813
spec 66 1 160
spec 65 5 815
refl 810
law 817
subst 814 64 59 816 818
+ 1 807
= 808 820
spec 65 17 815
refl 805
law 823
subst 821 804 70 822 824
subst 809 810 77 819 825
* 5 103
+ 806 59
= 827 828
spec 74 1 160
spec 73 17 830
spec 829 5 831
subst 803 805 77 826 832
* 798 1
* 1 798
= 834 835
spec 66 18 160
spec 836 1 837
subst 800 801 77 833 838
gen 839
gen 840
gen 841
mp 81 797 842
intro 843
* 17 304
* 17 142
+ 69 846
= 845 847
imp 72 848
all 849
* 5 308
+ 59 718
= 851 852
ind 72
* 17 305
= 855 1
= 69 1
+ 59 0
+ 69 0
= 859 767
refl 858
law 861
subst 860 0 718 733 862
= 1 859
add0 59
law 865
subst 864 858 59 866 862
subst 857 858 852 863 867
= 855 70
refl 851
law 870
subst 869 308 1 404 871
subst 856 59 852 868 872
mp 853 854 873
* 102 320
= 875 1
* 17 9
s 18
* 102 878
= 879 1
+ 68 17
* 102 18
+ 882 102
= 883 1
+ 71 17
+ 739 811
+ 886 102
= 887 1
+ 70 17
+ 69 889
+ 811 102
+ 739 891
+ 739 1
= 892 893
* 102 6
= 1 895
mulS 17 1
law 897
refl 846
law 899
subst 896 846 889 898 900
refl 890
law 902
subst 894 889 846 901 903
+ 886 1
+ 739 813
= 905 906
* 271 102
+ 908 5
+ 909 1
+ 908 8
= 910 911
all 912
spec 23 69 160
spec 913 70 914
spec 907 17 915
subst 888 890 847 904 916
= 883 465
refl 881
law 919
subst 918 68 71 160 920
subst 884 885 847 917 921
mulS 17 8
law 923
subst 880 881 847 922 924
= 875 754
addS 5 1
law 927
refl 845
law 929
subst 926 304 9 928 930
subst 876 877 847 925 931
intro 932
gen 933
mp 850 874 934
gen 935
gen 936
mp 75 844 937
intro 938
* 142 5
= 706 940
imp 65 941
all 942
= 712 48
ind 65
= 718 1
* 0 5
= 1 947
spec 49 1 160
refl 48
law 950
subst 948 48 0 949 951
subst 946 0 48 952 723
mp 944 945 953
= 756 1
= 752 1
+ 64 5
* 6 17
= 1 958
spec 62 1 160
spec 61 5 960
refl 940
law 962
subst 959 940 957 961 963
= 752 42
refl 750
law 966
subst 965 59 64 160 967
subst 956 957 940 964 968
subst 955 750 940 969 759
intro 970
gen 971
mp 943 954 972
gen 973
mp 67 939 974
intro 975
* 6 142
+ 706 142
= 977 978
imp 61 979
all 980
* 142 0
+ 712 0
= 982 983
ind 61
* 6 0
= 986 1
+ 718 0
= 1 988
add0 712
law 990
refl 983
law 992
subst 989 983 712 991 993
subst 167 712 983 994 726
mul0 142
law 996
subst 987 0 983 995 997
mp 984 985 998
* 117 6
= 1000 1
+ 58 6
* 117 5
+ 1003 117
= 1004 1
+ 60 6
+ 69 5
+ 1007 117
= 1008 1
+ 60 5
s 1010
+ 1007 17
s 1012
= 1013 1
+ 750 1
s 1015
+ 752 5
s 1017
= 1018 1
+ 750 142
+ 752 6
= 1021 307
refl 1020
law 1023
subst 1022 750 706 762 1024
= 1 1021
addS 750 1
law 1027
subst 1026 1020 1016 1028 1024
subst 1019 1020 978 1025 1029
= 1013 142
+ 1007 1
+ 767 5
= 1032 1033
+ 739 5
+ 1035 1
+ 893 5
= 1036 1037
all 1038
spec 29 59 160
spec 1039 1 1040
spec 1034 5 1041
refl 1011
law 1043
subst 1031 1010 1015 1042 1044
subst 1014 1016 978 1030 1045
addS 60 5
law 1047
subst 1009 1011 978 1046 1048
= 1004 312
refl 1002
law 1051
subst 1050 58 60 160 1052
subst 1005 1006 978 1049 1053
mulS 6 1
law 1055
subst 1001 1002 978 1054 1056
intro 1057
gen 1058
mp 981 999 1059
gen 1060
mp 63 976 1061
intro 1062
* 51 142
= 1064 142
imp 56 1065
all 1066
* 51 0
= 1068 0
ind 56
mul0 51
law 1071
mp 1069 1070 1072
* 51 6
= 1074 1
+ 55 51
* 51 5
+ 1077 51
= 1078 1
+ 55 0
s 1080
+ 1077 0
s 1082
= 1083 1
s 55
s 1077
= 1086 142
refl 1085
law 1088
subst 1087 55 1 160 1089
= 1083 142
add0 55
law 1092
refl 1081
law 1094
subst 1091 1080 55 1093 1095
subst 1084 1085 142 1090 1096
addS 55 0
law 1098
subst 1079 1081 142 1097 1099
mulS 51 1
law 1101
subst 1075 1076 142 1100 1102
intro 1103
gen 1104
mp 1067 1073 1105
mp 57 1063 1106
intro 1107
* 5 51
= 1109 1
+ 712 1
+ 718 5
= 1112 1
= 1112 13
refl 1111
law 1115
subst 1114 712 0 723 1116
subst 1113 2 1 699 1117
mulS 1 0
law 1119
subst 1110 1111 1 1118 1120
gen 1121
mp 54 1108 1122
intro 1123
* 0 142
= 1125 0
imp 49 1126
all 1127
* 0 0
= 1129 0
ind 49
mul0 0
law 1132
mp 1130 1131 1133
* 0 6
= 1135 1
+ 48 0
+ 947 0
= 1138 1
add0 48
law 1140
subst 1139 48 0 160 1141
mulS 0 1
law 1143
subst 1136 1137 0 1142 1144
intro 1145
gen 1146
mp 1128 1134 1147
mp 50 1124 1148
intro 1149
= 103 25
= 102 17
imp 1151 1152
= 557 8
= 271 5
imp 1154 1155
all 1156
spec 40 17 160
spec 1157 5 1158
spec 1153 1 1159
= 440 1
= 453 1
spec 14 5 397
subst 1162 13 8 1163 160
subst 1161 42 8 1164 498
mp 36 1160 1165
intro 1166
gen 1167
gen 1168
gen 1169
mp 47 1150 1170
intro 1171
+ 17 142
= 1173 304
imp 1174 37
imp 38 1175
all 1176
= 305 308
imp 1178 94
ind 38
= 17 1
subst 689 308 1 404 160
subst 1181 305 1 1182 330
intro 1183
mp 1179 1180 1184
= 448 9
inj 25 8
law 1187
+ 102 6
= 1189 1
subst 1190 304 9 928 160
= 1 1189
addS 17 1
law 1193
refl 1173
law 1195
subst 1192 1173 448 1194 1196
subst 451 1173 9 1191 1197
mp 1186 1188 1198
mp 36 160 1199
intro 1200
intro 1201
gen 1202
mp 1177 1185 1203
gen 1204
gen 1205
mp 41 1172 1206
intro 1207
+ 102 18
= 1209 1
+ 798 5
= 1211 1
+ 636 1
+ 17 102
+ 1214 1
+ 17 103
= 1215 1216
spec 622 17 623
spec 1217 1 1218
= 1211 13
spec 466 5 467
refl 19
law 1222
subst 1220 18 636 1221 1223
subst 1212 1213 31 1219 1224
= 1 1211
+ 798 1
+ 102 25
= 1227 1228
= 594 568
all 1230
spec 23 17 160
spec 1231 5 1232
spec 1229 1 1233
subst 1226 19 20 1234 1223
subst 1210 19 31 1225 1235
gen 1236
gen 1237
gen 1238
mp 35 1208 1239
intro 1240
+ 17 13
+ 440 17
= 1 1243
spec 1231 1 1232
spec 621 5 1245
refl 26
law 1247
subst 1244 26 1242 1246 1248
= 1209 103
refl 20
law 1251
subst 1250 8 13 344 1252
subst 1210 1242 26 1249 1253
subst 1212 20 26 1254 1234
gen 1255
gen 1256
gen 1257
mp 30 1241 1258
intro 1259
+ 18 142
+ 17 304
= 1261 1262
imp 21 1263
all 1264
+ 8 0
+ 5 308
= 1266 1267
ind 21
+ 18 0
= 1270 1
= 18 25
= 1 305
refl 308
law 1274
subst 1273 308 1 404 1275
refl 8
law 1277
subst 1272 1 308 1276 1278
add0 8
law 1280
subst 1271 8 1267 1279 1281
mp 1268 1269 1282
+ 798 6
= 1284 1
s 19
s 1211
= 1287 1
s 20
s 1209
= 1290 1
+ 17 9
+ 102 878
= 1293 103
= 1 320
subst 1295 304 9 928 416
refl 1292
law 1297
subst 1294 9 304 1296 1298
= 1 1293
addS 17 8
law 1301
subst 1300 1292 1289 1302 1298
subst 1291 1292 1262 1299 1303
= 1287 142
refl 1286
law 1306
subst 1305 19 20 160 1307
subst 1288 1289 1262 1304 1308
addS 18 1
law 1310
subst 1285 1286 1262 1309 1311
intro 1312
gen 1313
mp 1265 1283 1314
gen 1315
gen 1316
mp 24 1260 1317
intro 1318
+ 142 5
= 304 1320
imp 14 1321
all 1322
= 308 2
ind 14
+ 0 5
= 1 1326
refl 2
law 1328
subst 1327 2 1 699 1329
subst 687 1 2 1330 404
mp 1324 1325 1331
= 878 1
s 13
+ 6 17
= 1 1335
spec 11 1 160
spec 10 5 1337
refl 1320
law 1339
subst 1336 1320 1334 1338 1340
= 878 142
refl 9
law 1343
subst 1342 8 13 160 1344
subst 1333 1334 1320 1341 1345
subst 321 9 1320 1346 928
intro 1347
gen 1348
mp 1323 1332 1349
gen 1350
mp 16 1319 1351
intro 1352
+ 6 142
s 304
= 1354 1355
imp 10 1356
all 1357
+ 142 0
= 1359 401
ind 10
+ 6 0
= 1362 1
subst 219 1 308 1276 176
add0 142
law 1365
subst 1363 142 401 1364 1366
mp 1360 1361 1367
+ 117 6
= 1369 1
s 7
s 322
= 1372 1
s 9
s 878
= 1375 142
refl 1374
law 1377
subst 1376 9 304 1296 1378
= 1372 142
refl 1371
law 1381
subst 1380 7 9 160 1382
subst 1373 1374 1355 1379 1383
addS 6 1
law 1385
subst 1370 1371 1355 1384 1386
intro 1387
gen 1388
mp 1358 1368 1389
gen 1390
mp 12 1353 1391
intro 1392
+ 0 142
= 1394 142
imp 3 1395
all 1396
+ 0 0
= 1398 0
ind 3
add0 0
law 1401
mp 1399 1400 1402
+ 0 6
= 1404 1
s 2
s 1326
= 1407 142
refl 1406
law 1409
subst 1408 2 1 160 1410
addS 0 1
law 1412
subst 1405 1406 142 1411 1413
intro 1414
gen 1415
mp 1397 1403 1416
mp 4 1393 1417"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, ((((n0 = 0) → (∀ n1 : Nat, (((Nat.succ n1) = n0) → False))) → (((∀ n1 : Nat, (((Nat.succ n1) = n0) → False)) → (n0 = 0)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((n0 = 0) → (∀ n1 : Nat, (((Nat.succ n1) = n0) → False))) ∧ ((∀ n1 : Nat, (((Nat.succ n1) = n0) → False)) → (n0 = 0)))) :=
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
