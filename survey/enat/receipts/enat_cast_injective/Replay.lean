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
s 0
v n0
s 2
= 1 3
= 0 2
imp 4 5
imp 5 4
bot
imp 7 8
imp 6 9
imp 10 8
all 11
all 12"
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
= 5 1
= 25 5
bot
imp 44 45
all 46
imp 47 45
imp 43 48
all 49
all 50
v n3
+ 52 1
= 53 17
imp 54 45
all 55
imp 56 45
= 53 5
imp 58 45
all 59
imp 60 45
imp 48 61
imp 57 62
all 63
all 64
all 65
+ 52 5
+ 67 1
= 68 18
imp 69 45
all 70
imp 71 45
imp 72 57
all 73
all 74
all 75
= 7 5
imp 77 45
all 78
imp 79 45
imp 80 45
all 81
= 1 0
imp 83 45
s 1
= 5 85
imp 86 45
all 87
imp 88 45
imp 84 89
all 90
imp 43 45
s 17
+ 93 1
= 94 5
imp 95 45
all 96
imp 97 45
imp 92 98
imp 48 99
all 100
all 101
= 8 17
imp 103 45
all 104
imp 105 45
imp 106 43
imp 48 107
all 108
all 109
= 94 6
imp 111 45
all 112
imp 113 45
imp 114 48
all 115
all 116
= 6 85
imp 43 118
imp 118 43
hyp
= 8 52
imp 122 45
all 123
imp 124 45
= 17 1
imp 125 126
imp 61 127
spec 109 5 121
spec 128 1 129
s 52
+ 131 1
= 132 6
imp 133 45
all 134
imp 135 45
imp 136 61
spec 116 5 121
spec 137 1 138
= 93 1
= 132 5
imp 141 45
all 142
imp 143 45
imp 140 144
spec 50 6 121
spec 145 85 146
mp 118 147 121
mp 114 139 148
mp 48 130 149
= 7 93
imp 151 45
all 152
imp 153 45
spec 116 1 121
spec 115 5 155
= 85 6
= 6 1
imp 158 98
spec 50 85 121
spec 159 6 160
= 1 93
refl 6
law 163
subst 162 6 85 121 164
mp 157 161 165
mp 154 156 166
mp 106 150 167
intro 168
mp 120 121 169
= 93 85
subst 171 5 1 121 164
intro 172
mp 119 170 173
intro 174
gen 175
gen 176
intro 177
s 0
+ 17 179
+ 180 1
+ 5 179
= 181 182
imp 183 45
all 184
imp 185 45
v n4
+ 187 5
+ 188 1
= 189 18
imp 190 45
all 191
imp 192 45
+ 187 1
= 194 17
imp 195 45
all 196
imp 197 45
imp 193 198
all 199
spec 75 5 121
spec 200 1 201
spec 73 179 202
= 94 182
imp 204 45
all 205
imp 206 45
= 181 93
imp 208 45
all 209
imp 210 45
+ 52 179
+ 212 1
= 213 131
imp 214 45
all 215
imp 216 45
= 213 5
imp 218 45
all 219
imp 220 45
imp 144 221
imp 217 222
+ 1 179
+ 187 179
+ 225 1
= 226 17
imp 227 45
all 228
imp 229 45
= 226 5
imp 231 45
all 232
imp 233 45
imp 48 234
imp 230 235
all 236
spec 65 182 121
spec 237 6 238
spec 223 224 239
= 182 6
= 180 1
imp 242 221
spec 50 182 121
spec 243 6 244
+ 179 5
= 25 37
spec 15 5 121
spec 247 179 248
= 1 180
+ 5 0
s 251
+ 17 0
s 253
= 254 85
add0 5
law 256
refl 252
law 258
subst 255 251 5 257 259
addS 5 0
law 261
subst 242 252 6 260 262
refl 182
law 264
subst 250 182 6 263 265
subst 140 182 246 249 266
subst 162 6 246 267 164
subst 242 246 6 268 249
mp 241 245 269
mp 211 240 270
= 7 182
imp 272 45
all 273
imp 274 45
= 132 93
imp 276 45
all 277
imp 278 45
imp 98 144
imp 279 280
s 187
+ 282 1
= 283 17
imp 284 45
all 285
imp 286 45
= 283 5
imp 288 45
all 289
imp 290 45
imp 48 291
imp 287 292
all 293
spec 65 6 121
spec 294 85 295
spec 281 224 296
mp 114 297 121
= 85 224
spec 159 224 160
+ 179 1
= 1 182
spec 15 1 121
spec 14 179 303
refl 224
law 305
subst 302 224 301 304 306
= 182 1
+ 1 0
s 309
= 252 85
add0 1
law 312
refl 310
law 314
subst 311 309 1 313 315
addS 1 0
law 317
subst 308 310 85 316 318
subst 302 224 85 319 306
subst 158 224 301 304 320
subst 158 301 224 307 321
mp 299 300 322
mp 275 298 323
mp 207 271 324
mp 186 203 325
intro 326
gen 327
gen 328
mp 117 178 329
intro 330
= 94 17
imp 332 45
all 333
imp 334 45
spec 81 5 121
= 132 17
imp 337 45
all 338
imp 339 45
imp 48 144
imp 340 341
spec 294 1 295
spec 342 5 343
imp 126 45
imp 345 144
imp 61 346
spec 101 5 121
spec 347 1 348
mp 48 349 121
mp 92 350 121
mp 98 344 351
mp 106 352 121
mp 335 336 353
intro 354
dne 355
intro 356
intro 357
gen 358
gen 359
mp 110 331 360
intro 361
spec 90 1 121
mp 84 363 121
= 283 52
imp 365 45
all 366
imp 367 45
spec 366 1 121
+ 282 5
= 370 1
= 1 52
+ 187 17
= 1 373
refl 67
law 375
subst 374 67 17 121 376
refl 17
law 378
subst 372 17 67 377 379
= 370 194
= 1 17
refl 5
law 383
subst 382 5 85 121 384
+ 1 52
+ 179 386
+ 52 85
+ 187 6
= 1 389
= 389 1
+ 52 301
+ 187 246
= 393 1
+ 179 53
+ 179 188
= 396 301
+ 1 187
= 194 398
spec 15 52 121
spec 399 1 400
refl 395
law 402
subst 397 53 386 401 403
+ 187 301
+ 179 194
= 405 406
v n5
+ 408 8
+ 408 1
+ 5 410
= 409 411
all 412
spec 29 52 121
spec 413 179 414
spec 407 1 415
subst 394 395 387 404 416
= 389 194
refl 388
law 419
subst 418 85 301 321 420
subst 391 392 387 417 421
subst 390 388 387 422 420
+ 179 52
+ 424 1
+ 179 187
+ 426 5
= 427 1
+ 426 1
= 429 406
+ 246 1
+ 179 8
= 431 432
all 433
spec 23 179 121
spec 434 52 435
spec 430 1 436
subst 428 395 387 404 437
= 370 13
= 282 1
spec 399 179 400
= 1 225
= 225 1
+ 52 0
s 444
+ 187 0
s 446
= 447 85
add0 52
law 449
refl 445
law 451
subst 448 444 52 450 452
addS 52 0
law 454
subst 443 445 131 453 455
refl 212
law 457
subst 442 212 131 456 458
subst 440 212 424 441 459
refl 132
law 461
subst 439 131 424 460 462
subst 371 425 387 438 463
subst 371 387 388 423 464
subst 381 85 5 385 465
subst 371 67 17 380 466
mp 337 369 467
intro 468
mp 368 121 469
intro 470
gen 471
mp 88 364 472
intro 473
dne 474
mp 340 121 475
intro 476
= 52 1
= 52 53
= 1 5
refl 1
law 481
subst 480 1 0 121 482
= 1 444
add0 17
law 485
refl 253
law 487
subst 484 253 17 486 488
subst 479 0 1 483 489
subst 478 25 5 121 490
mp 32 121 491
intro 492
dne 493
mp 340 121 494
intro 495
mp 84 477 496
intro 497
dne 498
mp 340 121 499
intro 500
gen 501
mp 47 121 502
intro 503
dne 504
intro 505
intro 506
gen 507
gen 508
mp 102 362 509
intro 510
= 85 0
imp 512 45
imp 118 45
all 514
imp 515 45
imp 513 516
imp 90 517
all 518
= 0 0
imp 520 45
= 0 85
imp 522 45
all 523
imp 524 45
imp 521 525
ind 90
refl 0
law 528
mp 520 121 529
intro 530
dne 531
intro 532
mp 526 527 533
= 85 85
spec 514 1 121
refl 85
law 537
mp 535 536 538
intro 539
intro 540
intro 541
gen 542
mp 519 534 543
mp 91 511 544
intro 545
nz 1
law 547
+ 5 85
= 549 251
+ 1 6
= 551 309
= 6 0
imp 552 553
+ 1 93
= 555 13
= 93 5
imp 556 557
all 558
spec 41 85 121
spec 559 0 560
spec 554 5 561
+ 17 6
= 563 1
+ 93 5
= 565 1
= 1 253
refl 251
law 568
subst 567 251 5 257 569
subst 566 5 251 570 121
+ 179 13
= 1 565
+ 179 17
+ 574 5
= 575 1
+ 179 18
= 577 301
spec 247 1 248
refl 432
law 580
subst 578 8 13 579 581
+ 574 1
+ 179 25
= 583 584
spec 434 5 435
spec 585 1 586
subst 576 432 572 582 587
= 565 13
refl 7
law 590
subst 589 6 246 267 591
subst 566 431 572 588 592
subst 573 7 572 593 591
+ 5 301
+ 17 246
= 596 1
+ 17 301
= 598 584
+ 52 8
+ 5 53
= 600 601
all 602
spec 29 5 121
spec 603 179 604
spec 599 1 605
subst 597 432 572 582 606
= 563 25
refl 549
law 609
subst 608 85 301 321 610
subst 564 595 572 607 611
subst 564 572 7 594 612
subst 564 7 251 571 613
mp 550 562 614
mp 512 548 615
mp 45 121 616
intro 617
gen 618
mp 79 121 619
intro 620
dne 621
intro 622
gen 623
mp 82 546 624
intro 625
= 194 52
imp 627 45
all 628
imp 629 45
spec 628 1 121
+ 53 5
= 632 18
= 189 53
= 188 52
imp 634 635
+ 408 17
+ 637 1
= 638 8
= 637 5
imp 639 640
all 641
spec 35 53 121
spec 642 17 643
spec 636 5 644
+ 188 17
= 646 1
+ 5 52
+ 1 648
+ 373 5
= 1 650
= 650 1
+ 648 1
+ 17 187
+ 654 5
= 655 1
+ 5 386
spec 603 1 604
spec 27 52 658
+ 17 188
= 660 25
refl 601
law 662
subst 661 53 386 401 663
+ 654 1
+ 17 194
= 665 666
= 68 600
all 668
spec 23 5 121
spec 669 52 670
spec 667 1 671
subst 656 601 657 664 672
subst 656 657 649 659 673
= 650 13
spec 399 5 400
refl 68
law 677
subst 675 67 648 676 678
subst 652 653 649 674 679
subst 651 68 649 680 678
+ 386 5
+ 5 187
+ 683 17
= 684 1
+ 1 67
+ 5 373
= 687 8
refl 686
law 689
subst 688 67 648 676 690
+ 683 1
+ 5 194
= 692 693
spec 23 1 121
spec 22 52 695
spec 694 5 696
subst 685 686 649 691 697
= 646 37
refl 632
law 700
subst 699 53 386 401 701
subst 647 682 649 698 702
subst 647 649 68 681 703
subst 647 68 18 121 704
mp 633 645 705
mp 54 631 706
intro 707
mp 630 121 708
intro 709
gen 710
mp 71 121 711
intro 712
dne 713
intro 714
gen 715
gen 716
gen 717
mp 76 626 718
intro 719
= 410 52
imp 721 45
all 722
imp 723 45
+ 187 8
= 725 17
spec 722 8 121
+ 408 18
= 728 1
= 1 188
refl 53
law 731
subst 730 53 17 121 732
subst 372 17 53 733 379
= 728 13
= 1 187
= 1 637
refl 188
law 738
subst 737 188 52 121 739
refl 52
law 741
subst 736 52 188 740 742
+ 1 683
+ 637 5
= 1 745
= 745 1
+ 17 408
+ 748 5
= 749 1
+ 5 398
spec 27 187 658
+ 408 5
+ 17 753
= 754 25
+ 1 408
= 410 756
spec 15 187 121
spec 757 1 758
refl 693
law 760
subst 755 194 398 759 761
+ 748 1
+ 17 410
= 763 764
spec 669 187 670
spec 765 1 766
subst 750 693 751 762 767
subst 750 751 744 752 768
= 745 13
spec 757 5 758
refl 189
law 772
subst 770 188 683 771 773
subst 747 692 744 769 774
subst 746 189 744 775 773
+ 187 13
+ 5 17
+ 408 778
= 779 1
+ 1 188
+ 5 637
= 782 8
refl 781
law 784
subst 783 188 683 771 785
v n6
+ 787 8
+ 787 1
+ 5 789
= 788 790
all 791
spec 29 187 121
spec 792 1 793
spec 412 5 794
subst 780 781 744 786 795
= 728 410
refl 725
law 798
subst 797 8 13 579 799
subst 729 777 744 796 800
subst 729 744 189 776 801
subst 735 188 52 743 802
subst 729 53 17 734 803
mp 726 727 804
intro 805
mp 724 121 806
intro 807
gen 808
mp 56 121 809
intro 810
dne 811
mp 198 121 812
intro 813
gen 814
mp 56 121 815
intro 816
dne 817
intro 818
intro 819
gen 820
gen 821
gen 822
mp 66 720 823
intro 824
= 251 1
spec 46 0 121
= 253 1
subst 828 5 1 121 257
mp 826 827 829
intro 830
intro 831
gen 832
gen 833
mp 51 825 834
intro 835
= 53 25
= 52 17
imp 837 838
= 194 8
= 187 5
imp 840 841
all 842
spec 35 17 121
spec 843 5 844
spec 839 1 845
= 67 1
= 648 1
spec 14 5 303
subst 848 13 8 849 121
= 53 386
spec 15 17 121
spec 851 1 852
subst 847 37 8 850 853
mp 31 846 854
intro 855
gen 856
gen 857
gen 858
mp 42 836 859
intro 860
+ 17 85
= 862 549
imp 863 32
imp 33 864
all 865
= 251 309
imp 867 43
ind 33
subst 828 309 1 313 121
subst 126 251 1 870 570
intro 871
mp 868 869 872
s 25
= 874 9
inj 25 8
law 876
s 67
= 878 1
+ 52 6
= 880 1
addS 5 1
law 882
subst 881 549 9 883 121
= 1 880
addS 17 1
law 886
refl 862
law 888
subst 885 862 874 887 889
subst 879 862 9 884 890
mp 875 877 891
mp 31 121 892
intro 893
intro 894
gen 895
mp 866 873 896
gen 897
gen 898
mp 36 861 899
intro 900
+ 52 18
= 902 1
+ 52 17
+ 904 5
= 905 1
+ 778 1
+ 17 52
+ 908 1
+ 17 53
= 909 910
spec 669 17 670
spec 911 1 912
= 905 13
spec 851 5 852
refl 19
law 916
subst 914 18 778 915 917
subst 906 907 26 913 918
= 1 905
+ 904 1
+ 52 25
= 921 922
= 189 725
all 924
spec 23 17 121
spec 925 5 926
spec 923 1 927
subst 920 19 20 928 917
subst 903 19 26 919 929
gen 930
gen 931
gen 932
mp 30 901 933
intro 934
+ 18 85
+ 17 549
= 936 937
imp 21 938
all 939
+ 8 0
+ 5 309
= 941 942
ind 21
+ 18 0
= 945 1
= 18 25
= 1 251
refl 309
law 949
subst 948 309 1 313 950
refl 8
law 952
subst 947 1 309 951 953
add0 8
law 955
subst 946 8 942 954 956
mp 943 944 957
+ 904 6
= 959 1
s 19
s 905
= 962 1
s 20
s 902
= 965 1
+ 17 9
s 18
+ 52 968
= 969 53
= 1 563
subst 971 549 9 883 610
refl 967
law 973
subst 970 9 549 972 974
= 1 969
addS 17 8
law 977
subst 976 967 964 978 974
subst 966 967 937 975 979
= 962 85
refl 961
law 982
subst 981 19 20 121 983
subst 963 964 937 980 984
addS 18 1
law 986
subst 960 961 937 985 987
intro 988
gen 989
mp 940 958 990
gen 991
gen 992
mp 24 935 993
intro 994
+ 85 5
= 549 996
imp 14 997
all 998
= 309 2
ind 14
+ 0 5
= 1 1002
spec 3 1 121
refl 2
law 1005
subst 1003 2 1 1004 1006
subst 826 1 2 1007 313
mp 1000 1001 1008
= 968 1
s 13
+ 6 17
= 1 1012
spec 11 1 121
spec 10 5 1014
refl 996
law 1016
subst 1013 996 1011 1015 1017
= 968 85
refl 9
law 1020
subst 1019 8 13 121 1021
subst 1010 1011 996 1018 1022
subst 564 9 996 1023 883
intro 1024
gen 1025
mp 999 1009 1026
gen 1027
mp 16 995 1028
intro 1029
+ 6 85
s 549
= 1031 1032
imp 10 1033
all 1034
+ 85 0
= 1036 310
ind 10
+ 6 0
= 1039 1
subst 118 1 309 951 538
add0 85
law 1042
subst 1040 85 310 1041 1043
mp 1037 1038 1044
+ 93 6
= 1046 1
s 7
s 565
= 1049 1
s 9
s 968
= 1052 85
refl 1051
law 1054
subst 1053 9 549 972 1055
= 1049 85
refl 1048
law 1058
subst 1057 7 9 121 1059
subst 1050 1051 1032 1056 1060
addS 6 1
law 1062
subst 1047 1048 1032 1061 1063
intro 1064
gen 1065
mp 1035 1045 1066
gen 1067
mp 12 1030 1068
intro 1069
+ 0 85
= 1071 85
imp 3 1072
all 1073
+ 0 0
= 1075 0
ind 3
add0 0
law 1078
mp 1076 1077 1079
+ 0 6
= 1081 1
s 2
s 1002
= 1084 85
refl 1083
law 1086
subst 1085 2 1 121 1087
addS 0 1
law 1089
subst 1082 1083 85 1088 1090
intro 1091
gen 1092
mp 1074 1080 1093
mp 4 1070 1094"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ n0) = (Nat.succ n1)) → (n0 = n1)) → (((n0 = n1) → ((Nat.succ n0) = (Nat.succ n1))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((Nat.succ n0) = (Nat.succ n1)) → (n0 = n1)) ∧ ((n0 = n1) → ((Nat.succ n0) = (Nat.succ n1)))))) :=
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
