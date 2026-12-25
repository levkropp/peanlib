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
  peanis_table% "v n3
v n1
+ 0 1
v n0
+ 2 3
v n2
+ 5 1
= 4 6
bot
imp 7 8
all 9
imp 10 8
+ 0 3
= 12 5
imp 13 8
all 14
imp 15 8
imp 11 16
imp 16 11
imp 18 8
imp 17 19
imp 20 8
all 21
all 22
all 23"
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
* 0 1
= 42 0
all 43
s 0
* 1 45
= 46 1
all 47
* 45 1
= 49 1
all 50
* 6 1
* 5 1
+ 53 1
= 52 54
all 55
all 56
* 1 5
= 53 58
all 59
all 60
* 17 8
* 17 5
* 17 1
+ 63 64
= 62 65
all 66
all 67
all 68
* 18 1
+ 64 53
= 70 71
all 72
all 73
all 74
* 63 1
* 17 53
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
v n4
+ 88 1
v n3
= 89 90
imp 91 83
all 92
imp 93 83
= 25 5
imp 95 83
all 96
imp 97 83
+ 88 17
+ 99 1
+ 90 5
= 100 101
imp 102 83
all 103
imp 104 83
imp 98 105
imp 94 106
all 107
all 108
all 109
all 110
+ 101 1
= 112 18
imp 113 83
all 114
imp 115 83
+ 90 1
= 117 17
imp 118 83
all 119
imp 120 83
imp 116 121
all 122
all 123
all 124
imp 121 116
hyp
+ 88 5
+ 128 1
= 129 101
imp 130 83
all 131
imp 132 83
imp 133 94
v n5
+ 135 5
+ 136 1
= 137 18
imp 138 83
all 139
imp 140 83
+ 135 1
= 142 17
imp 143 83
all 144
imp 145 83
imp 141 146
all 147
spec 124 17 127
spec 148 5 149
spec 134 1 150
mp 116 151 127
intro 152
mp 122 127 153
= 142 88
imp 155 83
all 156
imp 157 83
+ 135 17
+ 159 1
= 160 128
imp 161 83
all 162
imp 163 83
imp 98 164
imp 158 165
all 166
v n6
+ 168 1
= 169 90
imp 170 83
all 171
imp 172 83
+ 168 17
+ 174 1
= 175 101
imp 176 83
all 177
imp 178 83
imp 98 179
imp 173 180
all 181
all 182
spec 110 17 127
spec 183 5 184
spec 167 1 185
spec 107 1 186
mp 121 187 127
spec 86 1 127
mp 86 188 189
intro 190
mp 126 154 191
intro 192
gen 193
gen 194
gen 195
intro 196
spec 92 1 127
+ 117 5
= 199 18
= 129 117
= 128 90
imp 201 202
= 160 8
= 159 5
imp 204 205
all 206
spec 40 117 127
spec 207 17 208
spec 203 5 209
+ 128 17
= 211 1
+ 5 90
+ 1 213
+ 99 5
= 1 215
= 215 1
+ 213 1
+ 17 88
+ 219 5
= 220 1
+ 1 90
+ 5 222
+ 90 8
+ 5 117
= 224 225
all 226
spec 34 5 127
spec 227 1 228
spec 32 90 229
+ 17 128
= 231 25
+ 1 88
= 89 233
spec 15 90 127
spec 234 1 235
refl 225
law 237
subst 232 117 222 236 238
+ 219 1
+ 17 89
= 240 241
= 112 224
all 243
spec 23 5 127
spec 244 90 245
spec 242 1 246
subst 221 225 223 239 247
subst 221 223 214 230 248
= 215 13
spec 234 5 235
refl 112
law 252
subst 250 101 213 251 253
subst 217 218 214 249 254
subst 216 112 214 255 253
+ 222 5
+ 5 88
+ 258 17
= 259 1
+ 1 101
+ 5 99
= 262 8
refl 261
law 264
subst 263 101 213 251 265
+ 258 1
+ 5 89
= 267 268
spec 23 1 127
spec 22 90 270
spec 269 5 271
subst 260 261 214 266 272
+ 1 17
= 211 274
refl 199
law 276
subst 275 117 222 236 277
subst 212 257 214 273 278
subst 212 214 112 256 279
subst 212 112 18 127 280
mp 200 210 281
mp 118 198 282
intro 283
mp 94 127 284
intro 285
gen 286
mp 115 127 287
intro 288
dne 289
intro 290
gen 291
gen 292
gen 293
mp 125 197 294
intro 295
+ 135 90
+ 297 1
= 298 99
imp 299 83
all 300
imp 301 83
+ 168 88
+ 303 1
= 304 297
imp 305 83
all 306
imp 307 83
+ 297 8
= 309 99
spec 306 8 127
+ 303 18
= 312 222
= 1 135
= 1 174
refl 136
law 316
subst 315 136 88 127 317
refl 88
law 319
subst 314 88 136 318 320
= 312 175
= 1 90
= 1 128
refl 117
law 325
subst 324 117 17 127 326
refl 17
law 328
subst 323 17 117 327 329
= 312 1
+ 90 135
+ 5 332
+ 1 333
+ 136 117
+ 174 128
= 1 336
= 336 1
+ 5 135
+ 339 222
+ 17 168
+ 341 258
= 342 1
+ 1 332
+ 5 344
spec 32 332 229
+ 135 222
+ 5 347
+ 168 258
+ 17 349
= 350 25
= 349 1
+ 1 297
+ 5 303
= 354 8
+ 1 168
= 169 356
spec 15 135 127
spec 357 90 358
refl 353
law 360
subst 355 297 332 359 361
+ 168 8
+ 5 169
= 363 364
v n7
+ 366 8
+ 366 1
+ 5 368
= 367 369
all 370
spec 34 135 127
spec 371 1 372
spec 365 90 373
subst 352 353 344 362 374
refl 348
law 376
subst 351 347 344 375 377
+ 341 1
+ 17 169
= 379 380
spec 244 135 245
spec 381 222 382
subst 343 348 345 378 383
subst 343 345 334 346 384
+ 339 117
+ 341 128
= 387 379
refl 386
law 389
subst 388 117 222 236 390
+ 1 128
= 336 392
spec 357 5 358
refl 335
law 395
subst 393 136 339 394 396
subst 338 386 340 391 397
subst 338 340 334 385 398
subst 337 335 334 399 396
+ 332 13
+ 88 168
+ 5 17
+ 402 403
= 404 1
+ 1 339
+ 90 406
+ 5 341
+ 88 408
= 409 1
+ 90 339
+ 1 411
+ 88 341
+ 5 413
= 414 8
+ 88 25
= 416 241
+ 135 8
+ 5 142
= 418 419
all 420
spec 34 90 127
spec 421 5 422
spec 417 135 423
refl 412
law 425
subst 415 411 333 424 426
+ 88 8
= 428 268
spec 421 1 422
spec 429 339 430
subst 410 412 334 427 431
+ 135 13
+ 90 433
+ 168 403
+ 88 435
= 436 89
= 435 1
+ 1 136
+ 5 174
= 440 8
refl 439
law 442
subst 441 136 339 394 443
spec 365 5 373
subst 438 439 406 444 445
refl 434
law 447
subst 437 433 406 446 448
+ 402 1
+ 88 169
= 450 451
= 137 418
all 453
spec 23 90 127
spec 454 135 455
spec 452 13 456
subst 405 434 407 449 457
subst 405 407 334 432 458
+ 332 8
+ 402 18
= 461 450
= 25 274
spec 15 5 127
spec 463 1 464
refl 460
law 466
subst 462 8 13 465 467
+ 1 18
= 312 469
refl 309
law 471
subst 470 297 332 359 472
subst 331 460 401 468 473
subst 331 401 334 459 474
subst 331 334 335 400 475
subst 322 117 17 330 476
subst 313 136 88 321 477
mp 310 311 478
intro 479
mp 308 127 480
intro 481
gen 482
mp 120 127 483
intro 484
dne 485
mp 302 127 486
intro 487
gen 488
mp 93 127 489
intro 490
dne 491
intro 492
intro 493
gen 494
gen 495
gen 496
gen 497
mp 111 296 498
intro 499
+ 1 0
= 501 1
spec 84 0 127
add0 1
law 504
mp 502 503 505
intro 506
gen 507
mp 87 500 508
intro 509
s 1
* 63 511
* 5 511
* 17 513
= 512 514
imp 78 515
all 516
* 53 0
* 1 0
* 5 519
= 518 520
ind 78
* 63 0
= 523 1
= 0 1
* 5 0
* 17 0
= 527 64
= 1 526
mul0 1
law 530
refl 519
law 532
subst 529 519 0 531 533
refl 526
law 535
subst 528 0 519 534 536
= 1 527
mul0 5
law 539
subst 538 526 0 540 536
subst 525 526 520 537 541
mul0 53
law 543
subst 524 0 520 542 544
mp 521 522 545
* 90 17
* 547 6
= 548 1
+ 76 63
* 547 5
+ 551 547
= 552 1
+ 77 63
* 90 63
+ 555 547
= 556 1
+ 53 5
* 17 558
+ 63 17
* 90 560
* 90 1
= 561 562
* 17 6
= 1 564
mulS 5 1
law 566
refl 513
law 568
subst 565 513 558 567 569
refl 559
law 571
subst 563 558 513 570 572
= 1 561
+ 63 1
* 90 575
+ 555 562
= 576 577
* 88 8
* 88 5
* 88 1
+ 580 581
= 579 582
all 583
spec 68 17 127
spec 584 53 585
spec 578 5 586
subst 574 559 554 587 572
subst 557 559 514 573 588
+ 1 547
= 552 590
refl 550
law 592
subst 591 76 77 127 593
subst 553 554 514 589 594
mulS 63 1
law 596
subst 549 550 514 595 597
intro 598
gen 599
mp 517 546 600
gen 601
gen 602
mp 81 510 603
intro 604
+ 90 17
* 606 5
= 607 1
* 1 18
* 5 606
= 610 1
* 1 17
+ 612 58
* 5 90
* 5 17
+ 614 615
= 616 1
+ 64 58
* 90 5
+ 619 615
+ 619 1
= 620 621
spec 60 1 127
spec 59 5 623
refl 618
law 625
subst 622 58 53 624 626
+ 1 615
= 616 628
spec 59 17 623
refl 613
law 631
subst 629 612 64 630 632
subst 617 618 71 627 633
* 5 117
+ 614 53
= 635 636
spec 68 1 127
spec 67 17 638
spec 637 5 639
subst 611 613 71 634 640
* 606 1
* 1 606
= 642 643
spec 60 18 127
spec 644 1 645
subst 608 609 71 641 646
gen 647
gen 648
gen 649
mp 75 605 650
intro 651
+ 5 511
* 17 653
* 17 511
+ 63 655
= 654 656
imp 66 657
all 658
* 5 501
+ 53 526
= 660 661
ind 66
+ 5 0
* 17 664
= 665 1
= 63 1
+ 53 0
+ 63 0
= 669 575
refl 668
law 671
subst 670 0 526 541 672
= 1 669
add0 53
law 675
subst 674 668 53 676 672
subst 667 668 661 673 677
= 665 64
refl 660
law 680
subst 679 501 1 505 681
subst 666 53 661 678 682
mp 662 663 683
+ 17 6
* 90 685
= 686 1
* 17 9
s 18
* 90 689
= 690 1
+ 62 17
* 90 18
+ 693 90
= 694 1
+ 65 17
+ 547 619
+ 697 90
= 698 1
+ 64 17
+ 63 700
+ 619 90
+ 547 702
+ 547 1
= 703 704
* 90 6
= 1 706
mulS 17 1
law 708
refl 655
law 710
subst 707 655 700 709 711
refl 701
law 713
subst 705 700 655 712 714
+ 697 1
+ 547 621
= 716 717
* 88 90
+ 719 5
+ 720 1
+ 719 8
= 721 722
all 723
spec 23 63 127
spec 724 64 725
spec 718 17 726
subst 699 701 656 715 727
= 694 222
refl 692
law 730
subst 729 62 65 127 731
subst 695 696 656 728 732
mulS 17 8
law 734
subst 691 692 656 733 735
= 686 562
addS 5 1
law 738
refl 654
law 740
subst 737 653 9 739 741
subst 687 688 656 736 742
intro 743
gen 744
mp 659 684 745
gen 746
gen 747
mp 69 652 748
intro 749
* 511 5
= 513 751
imp 59 752
all 753
= 519 42
ind 59
= 526 1
* 0 5
= 1 758
spec 43 1 127
refl 42
law 761
subst 759 42 0 760 762
subst 757 0 42 763 531
mp 755 756 764
= 564 1
= 560 1
+ 58 5
* 6 17
= 1 769
spec 56 1 127
spec 55 5 771
refl 751
law 773
subst 770 751 768 772 774
= 560 274
refl 558
law 777
subst 776 53 58 127 778
subst 767 768 751 775 779
subst 766 558 751 780 567
intro 781
gen 782
mp 754 765 783
gen 784
mp 61 750 785
intro 786
* 6 511
+ 513 511
= 788 789
imp 55 790
all 791
* 511 0
+ 519 0
= 793 794
ind 55
* 6 0
= 797 1
+ 526 0
= 1 799
add0 519
law 801
refl 794
law 803
subst 800 794 519 802 804
subst 525 519 794 805 534
mul0 511
law 807
subst 798 0 794 806 808
mp 795 796 809
s 17
* 811 6
= 812 1
+ 52 6
* 811 5
+ 815 811
= 816 1
+ 54 6
+ 63 5
+ 819 811
= 820 1
+ 54 5
s 822
+ 819 17
s 824
= 825 1
+ 558 1
s 827
+ 560 5
s 829
= 830 1
+ 558 511
+ 560 6
+ 1 6
= 833 834
refl 832
law 836
subst 835 558 513 570 837
= 1 833
addS 558 1
law 840
subst 839 832 828 841 837
subst 831 832 789 838 842
= 825 511
+ 819 1
+ 575 5
= 845 846
+ 547 5
+ 848 1
+ 704 5
= 849 850
all 851
spec 29 53 127
spec 852 1 853
spec 847 5 854
refl 823
law 856
subst 844 822 827 855 857
subst 826 828 789 843 858
addS 54 5
law 860
subst 821 823 789 859 861
+ 1 811
= 816 863
refl 814
law 865
subst 864 52 54 127 866
subst 817 818 789 862 867
mulS 6 1
law 869
subst 813 814 789 868 870
intro 871
gen 872
mp 792 810 873
gen 874
mp 57 787 875
intro 876
* 45 511
= 878 511
imp 50 879
all 880
* 45 0
= 882 0
ind 50
mul0 45
law 885
mp 883 884 886
* 45 6
= 888 1
+ 49 45
* 45 5
+ 891 45
= 892 1
+ 49 0
s 894
+ 891 0
s 896
= 897 1
s 49
s 891
= 900 511
refl 899
law 902
subst 901 49 1 127 903
= 897 511
add0 49
law 906
refl 895
law 908
subst 905 894 49 907 909
subst 898 899 511 904 910
addS 49 0
law 912
subst 893 895 511 911 913
mulS 45 1
law 915
subst 889 890 511 914 916
intro 917
gen 918
mp 881 887 919
mp 51 877 920
intro 921
* 5 45
= 923 1
+ 519 1
+ 526 5
= 926 1
spec 3 1 127
= 926 13
refl 925
law 930
subst 929 519 0 531 931
subst 927 2 1 928 932
mulS 1 0
law 934
subst 924 925 1 933 935
gen 936
mp 48 922 937
intro 938
* 0 511
= 940 0
imp 43 941
all 942
* 0 0
= 944 0
ind 43
mul0 0
law 947
mp 945 946 948
* 0 6
= 950 1
+ 42 0
+ 758 0
= 953 1
add0 42
law 955
subst 954 42 0 127 956
mulS 0 1
law 958
subst 951 952 0 957 959
intro 960
gen 961
mp 943 949 962
mp 44 939 963
intro 964
+ 17 511
= 966 653
imp 967 37
imp 38 968
all 969
= 664 501
= 5 1
imp 971 972
ind 38
= 17 1
+ 17 0
= 976 1
subst 977 501 1 505 127
= 1 976
add0 5
law 980
refl 664
law 982
subst 979 664 5 981 983
subst 975 664 1 978 984
intro 985
mp 973 974 986
s 25
= 988 9
inj 25 8
law 990
s 101
= 992 1
+ 90 6
= 994 1
subst 995 653 9 739 127
= 1 994
addS 17 1
law 998
refl 966
law 1000
subst 997 966 988 999 1001
subst 993 966 9 996 1002
mp 989 991 1003
mp 36 127 1004
intro 1005
intro 1006
gen 1007
mp 970 987 1008
gen 1009
gen 1010
mp 41 965 1011
intro 1012
+ 90 18
= 1014 1
+ 606 5
= 1016 1
+ 403 1
+ 17 90
+ 1019 1
+ 17 117
= 1020 1021
spec 244 17 245
spec 1022 1 1023
= 1016 13
= 117 222
spec 15 17 127
spec 1026 5 1027
refl 19
law 1029
subst 1025 18 403 1028 1030
subst 1017 1018 31 1024 1031
= 1 1016
+ 606 1
+ 90 25
= 1034 1035
= 129 428
all 1037
spec 23 17 127
spec 1038 5 1039
spec 1036 1 1040
subst 1033 19 20 1041 1030
subst 1015 19 31 1032 1042
gen 1043
gen 1044
gen 1045
mp 35 1013 1046
intro 1047
+ 17 13
+ 101 17
= 1 1050
spec 1038 1 1039
spec 243 5 1052
refl 26
law 1054
subst 1051 26 1049 1053 1055
= 1014 117
refl 20
law 1058
subst 1057 8 13 465 1059
subst 1015 1049 26 1056 1060
subst 1017 20 26 1061 1041
gen 1062
gen 1063
gen 1064
mp 30 1048 1065
intro 1066
+ 18 511
+ 17 653
= 1068 1069
imp 21 1070
all 1071
+ 8 0
+ 5 501
= 1073 1074
ind 21
+ 18 0
= 1077 1
= 18 25
= 1 664
refl 501
law 1081
subst 1080 501 1 505 1082
refl 8
law 1084
subst 1079 1 501 1083 1085
add0 8
law 1087
subst 1078 8 1074 1086 1088
mp 1075 1076 1089
+ 606 6
= 1091 1
s 19
s 1016
= 1094 1
s 20
s 1014
= 1097 1
+ 17 9
+ 90 689
= 1100 117
= 1 685
refl 653
law 1103
subst 1102 653 9 739 1104
refl 1099
law 1106
subst 1101 9 653 1105 1107
= 1 1100
addS 17 8
law 1110
subst 1109 1099 1096 1111 1107
subst 1098 1099 1069 1108 1112
= 1094 511
refl 1093
law 1115
subst 1114 19 20 127 1116
subst 1095 1096 1069 1113 1117
addS 18 1
law 1119
subst 1092 1093 1069 1118 1120
intro 1121
gen 1122
mp 1072 1090 1123
gen 1124
gen 1125
mp 24 1067 1126
intro 1127
+ 511 5
= 653 1129
imp 14 1130
all 1131
= 501 2
ind 14
= 664 1
+ 0 5
= 1 1136
refl 2
law 1138
subst 1137 2 1 928 1139
subst 1135 1 2 1140 505
mp 1133 1134 1141
= 685 1
= 689 1
s 13
+ 6 17
= 1 1146
spec 11 1 127
spec 10 5 1148
refl 1129
law 1150
subst 1147 1129 1145 1149 1151
= 689 511
refl 9
law 1154
subst 1153 8 13 127 1155
subst 1144 1145 1129 1152 1156
subst 1143 9 1129 1157 739
intro 1158
gen 1159
mp 1132 1142 1160
gen 1161
mp 16 1128 1162
intro 1163
+ 6 511
s 653
= 1165 1166
imp 10 1167
all 1168
+ 511 0
s 501
= 1170 1171
ind 10
+ 6 0
= 1174 1
= 6 511
refl 511
law 1177
subst 1176 1 501 1083 1178
add0 511
law 1180
subst 1175 511 1171 1179 1181
mp 1172 1173 1182
+ 811 6
= 1184 1
s 7
+ 811 5
s 1187
= 1188 1
s 9
s 689
= 1191 511
refl 1190
law 1193
subst 1192 9 653 1105 1194
= 1188 511
refl 1186
law 1197
subst 1196 7 9 127 1198
subst 1189 1190 1166 1195 1199
addS 6 1
law 1201
subst 1185 1186 1166 1200 1202
intro 1203
gen 1204
mp 1169 1183 1205
gen 1206
mp 12 1164 1207
intro 1208
+ 0 511
= 1210 511
imp 3 1211
all 1212
+ 0 0
= 1214 0
ind 3
add0 0
law 1217
mp 1215 1216 1218
+ 0 6
= 1220 1
s 2
s 1136
= 1223 511
refl 1222
law 1225
subst 1224 2 1 127 1226
addS 0 1
law 1228
subst 1221 1222 511 1227 1229
intro 1230
gen 1231
mp 1213 1219 1232
mp 4 1209 1233"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((n0 + n2) + n3) = (n1 + n2)) → False)) → False) → ((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((n0 + n2) + n3) = (n1 + n2)) → False)) → False)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((n0 + n2) + n3) = (n1 + n2))) → (∃ n3 : Nat, ((n0 + n3) = n1))) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (∃ n3 : Nat, (((n0 + n2) + n3) = (n1 + n2)))))))) :=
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
