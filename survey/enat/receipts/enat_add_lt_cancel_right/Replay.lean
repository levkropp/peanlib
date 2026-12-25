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
s 2
v n0
+ 3 4
v n2
+ 6 1
= 5 7
bot
imp 8 9
all 10
imp 11 9
s 0
+ 13 4
= 14 6
imp 15 9
all 16
imp 17 9
imp 12 18
imp 18 12
imp 20 9
imp 19 21
imp 22 9
all 23
all 24
all 25"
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
= 5 1
= 25 5
imp 89 83
all 90
imp 91 83
imp 88 92
all 93
all 94
v n3
+ 96 1
= 97 17
imp 98 83
all 99
imp 100 83
= 97 5
imp 102 83
all 103
imp 104 83
imp 92 105
imp 101 106
all 107
all 108
all 109
v n4
+ 111 1
= 112 96
imp 113 83
all 114
imp 115 83
+ 111 17
+ 117 1
+ 96 5
= 118 119
imp 120 83
all 121
imp 122 83
imp 92 123
imp 116 124
all 125
all 126
all 127
all 128
+ 119 1
= 130 18
imp 131 83
all 132
imp 133 83
imp 134 101
all 135
all 136
all 137
s 119
+ 139 1
= 140 18
imp 141 83
all 142
imp 143 83
s 96
+ 145 1
= 146 17
imp 147 83
all 148
imp 149 83
imp 144 150
all 151
all 152
all 153
s 111
+ 155 1
= 156 96
imp 157 83
all 158
imp 159 83
s 117
+ 161 1
= 162 119
imp 163 83
all 164
imp 165 83
imp 92 166
imp 160 167
all 168
all 169
all 170
all 171
imp 150 144
hyp
+ 111 5
s 175
+ 176 1
= 177 119
imp 178 83
all 179
imp 180 83
imp 181 160
v n5
+ 183 5
s 184
+ 185 1
= 186 18
imp 187 83
all 188
imp 189 83
s 183
+ 191 1
= 192 17
imp 193 83
all 194
imp 195 83
imp 190 196
all 197
spec 153 17 174
spec 198 5 199
spec 182 1 200
mp 144 201 174
intro 202
mp 151 174 203
= 192 111
imp 205 83
all 206
imp 207 83
+ 183 17
s 209
+ 210 1
= 211 175
imp 212 83
all 213
imp 214 83
imp 92 215
imp 208 216
all 217
v n6
s 219
+ 220 1
= 221 96
imp 222 83
all 223
imp 224 83
+ 219 17
s 226
+ 227 1
= 228 119
imp 229 83
all 230
imp 231 83
imp 92 232
imp 225 233
all 234
all 235
spec 171 17 174
spec 236 5 237
spec 218 1 238
spec 168 1 239
mp 150 240 174
spec 86 1 174
mp 86 241 242
intro 243
mp 173 204 244
intro 245
gen 246
gen 247
gen 248
intro 249
+ 155 17
+ 251 1
= 252 119
imp 253 83
all 254
imp 255 83
= 162 251
imp 257 83
all 258
imp 259 83
+ 183 96
s 261
+ 262 1
+ 191 96
= 263 264
imp 265 83
all 266
imp 267 83
+ 264 1
= 269 5
imp 270 83
all 271
imp 272 83
= 263 5
imp 274 83
all 275
imp 276 83
imp 273 277
imp 268 278
+ 219 111
s 280
+ 281 1
= 282 17
imp 283 83
all 284
imp 285 83
= 282 5
imp 287 83
all 288
imp 289 83
imp 92 290
imp 286 291
all 292
+ 145 5
spec 109 139 174
spec 293 294 295
spec 279 25 296
= 139 294
= 161 1
imp 299 277
spec 94 139 174
spec 300 294 301
= 1 251
s 112
= 156 304
spec 11 96 174
spec 305 5 306
refl 294
law 308
subst 303 294 139 307 309
mp 298 302 310
mp 260 297 311
= 269 175
imp 313 83
all 314
imp 315 83
imp 105 316
imp 208 317
= 221 183
imp 319 83
all 320
imp 321 83
+ 220 17
+ 323 1
= 324 184
imp 325 83
all 326
imp 327 83
imp 92 328
imp 322 329
all 330
v n7
s 332
+ 333 1
= 334 96
imp 335 83
all 336
imp 337 83
+ 333 17
+ 339 1
= 340 119
imp 341 83
all 342
imp 343 83
imp 92 344
imp 338 345
all 346
all 347
spec 128 145 174
spec 348 17 349
spec 331 5 350
spec 318 1 351
mp 160 352 174
mp 92 353 174
mp 256 312 354
intro 355
intro 356
gen 357
gen 358
gen 359
gen 360
mp 172 250 361
intro 362
+ 294 1
= 364 18
imp 365 83
all 366
imp 367 83
+ 155 5
+ 369 1
= 370 119
imp 371 83
all 372
imp 373 83
imp 374 160
+ 191 5
+ 376 1
= 377 18
imp 378 83
all 379
imp 380 83
imp 381 196
all 382
s 17
spec 137 384 174
spec 383 5 385
spec 375 1 386
= 364 139
imp 388 83
all 389
imp 390 83
= 252 161
imp 392 83
all 393
imp 394 83
= 162 5
imp 396 83
all 397
imp 398 83
= 252 5
imp 400 83
all 401
imp 402 83
imp 399 403
imp 395 404
= 269 17
imp 406 83
all 407
imp 408 83
imp 92 273
imp 409 410
all 411
s 25
+ 384 1
spec 109 414 174
spec 412 413 415
spec 405 8 416
= 414 413
= 294 1
imp 419 403
spec 94 414 174
spec 420 413 421
s 97
= 146 423
spec 11 17 174
spec 424 1 425
mp 418 422 426
mp 391 417 427
mp 144 428 174
mp 368 387 429
intro 430
gen 431
gen 432
gen 433
mp 154 363 434
intro 435
spec 114 1 174
+ 97 5
= 438 18
+ 175 1
= 440 97
= 175 96
imp 441 442
+ 209 1
= 444 8
= 209 5
imp 445 446
all 447
spec 40 97 174
spec 448 17 449
spec 443 5 450
+ 175 17
= 452 1
+ 5 96
+ 1 454
+ 117 5
= 1 456
= 456 1
+ 454 1
+ 17 111
+ 460 5
= 461 1
+ 1 96
+ 5 463
+ 96 8
+ 5 97
= 465 466
all 467
spec 34 5 174
spec 468 1 469
spec 32 96 470
+ 17 175
= 472 25
+ 1 111
= 112 474
spec 15 96 174
spec 475 1 476
refl 466
law 478
subst 473 97 463 477 479
+ 460 1
+ 17 112
= 481 482
= 130 465
all 484
spec 23 5 174
spec 485 96 486
spec 483 1 487
subst 462 466 464 480 488
subst 462 464 455 471 489
= 456 13
spec 475 5 476
refl 130
law 493
subst 491 119 454 492 494
subst 458 459 455 490 495
subst 457 130 455 496 494
+ 463 5
+ 5 111
+ 499 17
= 500 1
+ 1 119
+ 5 117
= 503 8
refl 502
law 505
subst 504 119 454 492 506
+ 499 1
+ 5 112
= 508 509
spec 23 1 174
spec 22 96 511
spec 510 5 512
subst 501 502 455 507 513
+ 1 17
= 452 515
refl 438
law 517
subst 516 97 463 477 518
subst 453 498 455 514 519
subst 453 455 130 497 520
subst 453 130 18 174 521
mp 439 451 522
mp 98 437 523
intro 524
mp 116 174 525
intro 526
gen 527
mp 133 174 528
intro 529
dne 530
intro 531
gen 532
gen 533
gen 534
mp 138 436 535
intro 536
+ 261 1
= 538 117
imp 539 83
all 540
imp 541 83
+ 280 1
= 543 261
imp 544 83
all 545
imp 546 83
+ 261 8
= 548 117
spec 545 8 174
+ 280 18
= 551 463
= 1 183
= 1 226
refl 184
law 555
subst 554 184 111 174 556
refl 111
law 558
subst 553 111 184 557 559
+ 226 1
= 551 561
= 1 96
= 1 175
refl 97
law 565
subst 564 97 17 174 566
refl 17
law 568
subst 563 17 97 567 569
= 551 1
+ 96 183
+ 5 572
+ 1 573
+ 184 97
+ 226 175
= 1 576
= 576 1
+ 5 183
+ 579 463
+ 17 219
+ 581 499
= 582 1
+ 1 572
+ 5 584
spec 32 572 470
+ 183 463
+ 5 587
+ 219 499
+ 17 589
= 590 25
= 589 1
+ 1 261
+ 5 280
= 594 8
+ 219 1
+ 1 219
= 596 597
spec 15 183 174
spec 598 96 599
refl 593
law 601
subst 595 261 572 600 602
+ 219 8
+ 5 596
= 604 605
+ 332 8
+ 332 1
+ 5 608
= 607 609
all 610
spec 34 183 174
spec 611 1 612
spec 606 96 613
subst 592 593 584 603 614
refl 588
law 616
subst 591 587 584 615 617
+ 581 1
+ 17 596
= 619 620
spec 485 183 486
spec 621 463 622
subst 583 588 585 618 623
subst 583 585 574 586 624
+ 579 97
+ 581 175
= 627 619
refl 626
law 629
subst 628 97 463 477 630
+ 1 175
= 576 632
spec 598 5 599
refl 575
law 635
subst 633 184 579 634 636
subst 578 626 580 631 637
subst 578 580 574 625 638
subst 577 575 574 639 636
+ 572 13
+ 111 219
+ 5 17
+ 642 643
= 644 1
+ 1 579
+ 96 646
+ 5 581
+ 111 648
= 649 1
+ 96 579
+ 1 651
+ 111 581
+ 5 653
= 654 8
+ 111 25
= 656 482
+ 183 8
+ 183 1
+ 5 659
= 658 660
all 661
spec 34 96 174
spec 662 5 663
spec 657 183 664
refl 652
law 666
subst 655 651 573 665 667
+ 111 8
= 669 509
spec 662 1 663
spec 670 579 671
subst 650 652 574 668 672
+ 183 13
+ 96 674
+ 219 643
+ 111 676
= 677 112
= 676 1
+ 1 184
+ 5 226
= 681 8
refl 680
law 683
subst 682 184 579 634 684
spec 606 5 613
subst 679 680 646 685 686
refl 675
law 688
subst 678 674 646 687 689
+ 642 1
+ 111 596
= 691 692
+ 184 1
= 694 658
all 695
spec 23 96 174
spec 696 183 697
spec 693 13 698
subst 645 675 647 690 699
subst 645 647 574 673 700
+ 572 8
+ 642 18
= 703 691
= 25 515
spec 15 5 174
spec 705 1 706
refl 702
law 708
subst 704 8 13 707 709
+ 1 18
= 551 711
refl 548
law 713
subst 712 261 572 600 714
subst 571 702 641 710 715
subst 571 641 574 701 716
subst 571 574 575 640 717
subst 562 97 17 570 718
subst 552 184 111 560 719
mp 549 550 720
intro 721
mp 547 174 722
intro 723
gen 724
mp 100 174 725
intro 726
dne 727
mp 542 174 728
intro 729
gen 730
mp 115 174 731
intro 732
dne 733
intro 734
intro 735
gen 736
gen 737
gen 738
gen 739
mp 129 537 740
intro 741
= 112 17
imp 743 83
all 744
imp 745 83
= 659 96
imp 747 83
all 748
imp 749 83
= 669 17
spec 748 8 174
+ 183 18
= 753 1
= 753 13
= 1 111
= 1 209
refl 175
law 758
subst 757 175 96 174 759
refl 96
law 761
subst 756 96 175 760 762
+ 1 499
+ 209 5
= 1 765
= 765 1
+ 17 183
+ 768 5
= 769 1
+ 5 474
spec 32 111 470
+ 17 184
= 773 25
+ 1 183
= 659 775
spec 15 111 174
spec 776 1 777
refl 509
law 779
subst 774 112 474 778 780
+ 768 1
+ 17 659
= 782 783
spec 485 111 486
spec 784 1 785
subst 770 509 771 781 786
subst 770 771 764 772 787
= 765 13
spec 776 5 777
refl 440
law 791
subst 789 175 499 790 792
subst 767 508 764 788 793
subst 766 440 764 794 792
+ 111 13
+ 183 643
= 797 1
+ 5 209
= 799 8
refl 632
law 801
subst 800 175 499 790 802
all 606
spec 34 111 174
spec 804 1 805
spec 661 5 806
subst 798 632 764 803 807
= 753 659
refl 669
law 810
subst 809 8 13 707 811
subst 754 796 764 808 812
subst 754 764 440 795 813
subst 755 175 96 763 814
subst 754 97 17 570 815
mp 751 752 816
intro 817
mp 750 174 818
intro 819
gen 820
mp 100 174 821
intro 822
dne 823
mp 746 174 824
intro 825
gen 826
mp 100 174 827
intro 828
dne 829
intro 830
intro 831
gen 832
gen 833
gen 834
mp 110 742 835
intro 836
+ 5 0
= 838 1
spec 90 0 174
+ 17 0
= 841 1
add0 5
law 843
subst 842 5 1 174 844
mp 839 840 845
intro 846
intro 847
gen 848
gen 849
mp 95 837 850
intro 851
+ 1 0
= 853 1
spec 84 0 174
add0 1
law 856
mp 854 855 857
intro 858
gen 859
mp 87 852 860
intro 861
s 1
* 63 863
* 5 863
* 17 865
= 864 866
imp 78 867
all 868
* 53 0
* 1 0
* 5 871
= 870 872
ind 78
* 63 0
= 875 1
= 0 1
* 5 0
* 17 0
= 879 64
= 1 878
mul0 1
law 882
refl 871
law 884
subst 881 871 0 883 885
refl 878
law 887
subst 880 0 871 886 888
= 1 879
mul0 5
law 891
subst 890 878 0 892 888
subst 877 878 872 889 893
mul0 53
law 895
subst 876 0 872 894 896
mp 873 874 897
* 96 17
* 899 6
= 900 1
+ 76 63
* 899 5
+ 903 899
= 904 1
+ 77 63
* 96 63
+ 907 899
= 908 1
+ 53 5
* 17 910
+ 63 17
* 96 912
* 96 1
= 913 914
* 17 6
= 1 916
mulS 5 1
law 918
refl 865
law 920
subst 917 865 910 919 921
refl 911
law 923
subst 915 910 865 922 924
= 1 913
+ 63 1
* 96 927
+ 907 914
= 928 929
* 111 8
* 111 5
* 111 1
+ 932 933
= 931 934
all 935
spec 68 17 174
spec 936 53 937
spec 930 5 938
subst 926 911 906 939 924
subst 909 911 866 925 940
+ 1 899
= 904 942
refl 902
law 944
subst 943 76 77 174 945
subst 905 906 866 941 946
mulS 63 1
law 948
subst 901 902 866 947 949
intro 950
gen 951
mp 869 898 952
gen 953
gen 954
mp 81 862 955
intro 956
+ 96 17
* 958 5
= 959 1
* 1 18
* 5 958
= 962 1
* 1 17
+ 964 58
* 5 96
* 5 17
+ 966 967
= 968 1
+ 64 58
* 96 5
+ 971 967
+ 971 1
= 972 973
spec 60 1 174
spec 59 5 975
refl 970
law 977
subst 974 58 53 976 978
+ 1 967
= 968 980
spec 59 17 975
refl 965
law 983
subst 981 964 64 982 984
subst 969 970 71 979 985
* 5 97
+ 966 53
= 987 988
spec 68 1 174
spec 67 17 990
spec 989 5 991
subst 963 965 71 986 992
* 958 1
* 1 958
= 994 995
spec 60 18 174
spec 996 1 997
subst 960 961 71 993 998
gen 999
gen 1000
gen 1001
mp 75 957 1002
intro 1003
+ 5 863
* 17 1005
* 17 863
+ 63 1007
= 1006 1008
imp 66 1009
all 1010
* 5 853
+ 53 878
= 1012 1013
ind 66
* 17 838
= 1016 1
= 63 1
+ 53 0
+ 63 0
= 1020 927
refl 1019
law 1022
subst 1021 0 878 893 1023
= 1 1020
add0 53
law 1026
subst 1025 1019 53 1027 1023
subst 1018 1019 1013 1024 1028
= 1016 64
refl 1012
law 1031
subst 1030 853 1 857 1032
subst 1017 53 1013 1029 1033
mp 1014 1015 1034
+ 17 6
* 96 1036
= 1037 1
* 17 9
s 18
* 96 1040
= 1041 1
+ 62 17
* 96 18
+ 1044 96
= 1045 1
+ 65 17
+ 899 971
+ 1048 96
= 1049 1
+ 64 17
+ 63 1051
+ 971 96
+ 899 1053
+ 899 1
= 1054 1055
* 96 6
= 1 1057
mulS 17 1
law 1059
refl 1007
law 1061
subst 1058 1007 1051 1060 1062
refl 1052
law 1064
subst 1056 1051 1007 1063 1065
+ 1048 1
+ 899 973
= 1067 1068
* 111 96
+ 1070 5
+ 1071 1
+ 1070 8
= 1072 1073
all 1074
spec 23 63 174
spec 1075 64 1076
spec 1069 17 1077
subst 1050 1052 1008 1066 1078
= 1045 463
refl 1043
law 1081
subst 1080 62 65 174 1082
subst 1046 1047 1008 1079 1083
mulS 17 8
law 1085
subst 1042 1043 1008 1084 1086
= 1037 914
addS 5 1
law 1089
refl 1006
law 1091
subst 1088 1005 9 1090 1092
subst 1038 1039 1008 1087 1093
intro 1094
gen 1095
mp 1011 1035 1096
gen 1097
gen 1098
mp 69 1004 1099
intro 1100
* 863 5
= 865 1102
imp 59 1103
all 1104
= 871 42
ind 59
= 878 1
* 0 5
= 1 1109
spec 43 1 174
refl 42
law 1112
subst 1110 42 0 1111 1113
subst 1108 0 42 1114 883
mp 1106 1107 1115
= 916 1
= 912 1
+ 58 5
* 6 17
= 1 1120
spec 56 1 174
spec 55 5 1122
refl 1102
law 1124
subst 1121 1102 1119 1123 1125
= 912 515
refl 910
law 1128
subst 1127 53 58 174 1129
subst 1118 1119 1102 1126 1130
subst 1117 910 1102 1131 919
intro 1132
gen 1133
mp 1105 1116 1134
gen 1135
mp 61 1101 1136
intro 1137
* 6 863
+ 865 863
= 1139 1140
imp 55 1141
all 1142
* 863 0
+ 871 0
= 1144 1145
ind 55
* 6 0
= 1148 1
+ 878 0
= 1 1150
add0 871
law 1152
refl 1145
law 1154
subst 1151 1145 871 1153 1155
subst 877 871 1145 1156 886
mul0 863
law 1158
subst 1149 0 1145 1157 1159
mp 1146 1147 1160
* 384 6
= 1162 1
+ 52 6
* 384 5
+ 1165 384
= 1166 1
+ 54 6
+ 63 5
+ 1169 384
= 1170 1
+ 54 5
s 1172
+ 1169 17
s 1174
= 1175 1
+ 910 1
s 1177
+ 912 5
s 1179
= 1180 1
+ 910 863
+ 912 6
+ 1 6
= 1183 1184
refl 1182
law 1186
subst 1185 910 865 922 1187
= 1 1183
addS 910 1
law 1190
subst 1189 1182 1178 1191 1187
subst 1181 1182 1140 1188 1192
= 1175 863
+ 1169 1
+ 927 5
= 1195 1196
+ 899 5
+ 1198 1
+ 1055 5
= 1199 1200
all 1201
spec 29 53 174
spec 1202 1 1203
spec 1197 5 1204
refl 1173
law 1206
subst 1194 1172 1177 1205 1207
subst 1176 1178 1140 1193 1208
addS 54 5
law 1210
subst 1171 1173 1140 1209 1211
+ 1 384
= 1166 1213
refl 1164
law 1215
subst 1214 52 54 174 1216
subst 1167 1168 1140 1212 1217
mulS 6 1
law 1219
subst 1163 1164 1140 1218 1220
intro 1221
gen 1222
mp 1143 1161 1223
gen 1224
mp 57 1138 1225
intro 1226
* 45 863
= 1228 863
imp 50 1229
all 1230
* 45 0
= 1232 0
ind 50
mul0 45
law 1235
mp 1233 1234 1236
* 45 6
= 1238 1
+ 49 45
* 45 5
+ 1241 45
= 1242 1
+ 49 0
s 1244
+ 1241 0
s 1246
= 1247 1
s 49
s 1241
= 1250 863
refl 1249
law 1252
subst 1251 49 1 174 1253
= 1247 863
add0 49
law 1256
refl 1245
law 1258
subst 1255 1244 49 1257 1259
subst 1248 1249 863 1254 1260
addS 49 0
law 1262
subst 1243 1245 863 1261 1263
mulS 45 1
law 1265
subst 1239 1240 863 1264 1266
intro 1267
gen 1268
mp 1231 1237 1269
mp 51 1227 1270
intro 1271
* 5 45
= 1273 1
+ 871 1
+ 878 5
= 1276 1
spec 3 1 174
= 1276 13
refl 1275
law 1280
subst 1279 871 0 883 1281
subst 1277 2 1 1278 1282
mulS 1 0
law 1284
subst 1274 1275 1 1283 1285
gen 1286
mp 48 1272 1287
intro 1288
* 0 863
= 1290 0
imp 43 1291
all 1292
* 0 0
= 1294 0
ind 43
mul0 0
law 1297
mp 1295 1296 1298
* 0 6
= 1300 1
+ 42 0
+ 1109 0
= 1303 1
add0 42
law 1305
subst 1304 42 0 174 1306
mulS 0 1
law 1308
subst 1301 1302 0 1307 1309
intro 1310
gen 1311
mp 1293 1299 1312
mp 44 1289 1313
intro 1314
+ 17 863
= 1316 1005
imp 1317 37
imp 38 1318
all 1319
= 838 853
imp 1321 88
ind 38
= 17 1
subst 842 853 1 857 174
= 1 841
refl 838
law 1327
subst 1326 838 5 844 1328
subst 1324 838 1 1325 1329
intro 1330
mp 1322 1323 1331
= 413 9
inj 25 8
law 1334
= 139 1
+ 96 6
= 1337 1
subst 1338 1005 9 1090 174
= 1 1337
addS 17 1
law 1341
refl 1316
law 1343
subst 1340 1316 413 1342 1344
subst 1336 1316 9 1339 1345
mp 1333 1335 1346
mp 36 174 1347
intro 1348
intro 1349
gen 1350
mp 1320 1332 1351
gen 1352
gen 1353
mp 41 1315 1354
intro 1355
+ 96 18
= 1357 1
+ 958 5
= 1359 1
+ 643 1
+ 17 96
+ 1362 1
+ 17 97
= 1363 1364
spec 485 17 486
spec 1365 1 1366
= 1359 13
= 97 463
spec 15 17 174
spec 1369 5 1370
refl 19
law 1372
subst 1368 18 643 1371 1373
subst 1360 1361 31 1367 1374
= 1 1359
+ 958 1
+ 96 25
= 1377 1378
= 440 669
all 1380
spec 23 17 174
spec 1381 5 1382
spec 1379 1 1383
subst 1376 19 20 1384 1373
subst 1358 19 31 1375 1385
gen 1386
gen 1387
gen 1388
mp 35 1356 1389
intro 1390
+ 17 13
+ 119 17
= 1 1393
spec 1381 1 1382
spec 484 5 1395
refl 26
law 1397
subst 1394 26 1392 1396 1398
= 1357 97
refl 20
law 1401
subst 1400 8 13 707 1402
subst 1358 1392 26 1399 1403
subst 1360 20 26 1404 1384
gen 1405
gen 1406
gen 1407
mp 30 1391 1408
intro 1409
+ 18 863
+ 17 1005
= 1411 1412
imp 21 1413
all 1414
+ 8 0
+ 5 853
= 1416 1417
ind 21
+ 18 0
= 1420 1
= 18 25
= 1 838
refl 853
law 1424
subst 1423 853 1 857 1425
refl 8
law 1427
subst 1422 1 853 1426 1428
add0 8
law 1430
subst 1421 8 1417 1429 1431
mp 1418 1419 1432
+ 958 6
= 1434 1
s 19
s 1359
= 1437 1
s 20
s 1357
= 1440 1
+ 17 9
+ 96 1040
= 1443 97
= 1 1036
refl 1005
law 1446
subst 1445 1005 9 1090 1447
refl 1442
law 1449
subst 1444 9 1005 1448 1450
= 1 1443
addS 17 8
law 1453
subst 1452 1442 1439 1454 1450
subst 1441 1442 1412 1451 1455
= 1437 863
refl 1436
law 1458
subst 1457 19 20 174 1459
subst 1438 1439 1412 1456 1460
addS 18 1
law 1462
subst 1435 1436 1412 1461 1463
intro 1464
gen 1465
mp 1415 1433 1466
gen 1467
gen 1468
mp 24 1410 1469
intro 1470
+ 863 5
= 1005 1472
imp 14 1473
all 1474
= 853 2
ind 14
+ 0 5
= 1 1478
refl 2
law 1480
subst 1479 2 1 1278 1481
subst 839 1 2 1482 857
mp 1476 1477 1483
= 1036 1
= 1040 1
s 13
+ 6 17
= 1 1488
spec 11 1 174
spec 10 5 1490
refl 1472
law 1492
subst 1489 1472 1487 1491 1493
= 1040 863
refl 9
law 1496
subst 1495 8 13 174 1497
subst 1486 1487 1472 1494 1498
subst 1485 9 1472 1499 1090
intro 1500
gen 1501
mp 1475 1484 1502
gen 1503
mp 16 1471 1504
intro 1505
+ 6 863
s 1005
= 1507 1508
imp 10 1509
all 1510
+ 863 0
s 853
= 1512 1513
ind 10
+ 6 0
= 1516 1
= 6 863
refl 863
law 1519
subst 1518 1 853 1426 1520
add0 863
law 1522
subst 1517 863 1513 1521 1523
mp 1514 1515 1524
+ 384 6
= 1526 1
s 7
+ 384 5
s 1529
= 1530 1
s 9
s 1040
= 1533 863
refl 1532
law 1535
subst 1534 9 1005 1448 1536
= 1530 863
refl 1528
law 1539
subst 1538 7 9 174 1540
subst 1531 1532 1508 1537 1541
addS 6 1
law 1543
subst 1527 1528 1508 1542 1544
intro 1545
gen 1546
mp 1511 1525 1547
gen 1548
mp 12 1506 1549
intro 1550
+ 0 863
= 1552 863
imp 3 1553
all 1554
+ 0 0
= 1556 0
ind 3
add0 0
law 1559
mp 1557 1558 1560
+ 0 6
= 1562 1
s 2
s 1478
= 1565 863
refl 1564
law 1567
subst 1566 2 1 174 1568
addS 0 1
law 1570
subst 1563 1564 863 1569 1571
intro 1572
gen 1573
mp 1555 1561 1574
mp 4 1551 1575"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (n0 + n2)) + n3) = (n1 + n2)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False)) → ((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ (n0 + n2)) + n3) = (n1 + n2)) → False)) → False)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (n0 + n2)) + n3) = (n1 + n2))) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = n1))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (∃ n3 : Nat, (((Nat.succ (n0 + n2)) + n3) = (n1 + n2)))))))) :=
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
