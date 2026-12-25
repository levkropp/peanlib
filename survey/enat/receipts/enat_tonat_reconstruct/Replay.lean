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
v n0
= 3 1
imp 2 4
bot
imp 2 6
s 3
= 0 8
imp 7 9
= 8 0
imp 11 7
imp 7 11
imp 13 6
imp 12 14
imp 15 6
imp 10 16
imp 5 17
all 18
all 19"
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
= 5 0
imp 146 89
s 1
= 148 5
imp 147 149
imp 149 147
hyp
= 148 0
= 0 148
= 140 5
imp 155 89
all 156
imp 157 89
= 0 1
imp 159 89
imp 158 160
spec 138 0 152
spec 161 148 162
spec 144 1 152
mp 144 163 164
= 1 6
refl 148
law 167
subst 166 148 0 152 168
mp 154 165 169
intro 170
= 6 1
subst 172 5 0 152 152
mp 153 171 173
intro 174
intro 175
mp 151 152 176
= 1 17
mp 147 152 152
refl 5
law 180
subst 178 5 148 179 181
intro 182
mp 150 177 183
intro 184
intro 185
intro 186
gen 187
gen 188
intro 189
imp 92 144
spec 124 0 152
spec 191 1 192
spec 92 1 152
mp 92 193 194
gen 195
mp 145 190 196
intro 197
= 118 17
imp 199 89
all 200
imp 201 89
spec 130 5 152
= 8 17
imp 204 89
all 205
imp 206 89
s 102
+ 208 1
= 209 17
imp 210 89
all 211
imp 212 89
= 209 5
imp 214 89
all 215
imp 216 89
imp 98 217
imp 213 218
v n4
s 220
+ 221 1
= 222 17
imp 223 89
all 224
imp 225 89
= 222 5
imp 227 89
all 228
imp 229 89
imp 98 230
imp 226 231
all 232
spec 115 6 152
spec 233 1 234
spec 219 5 235
mp 135 236 152
= 1 5
spec 100 1 152
spec 99 5 239
subst 178 5 1 152 181
mp 238 240 241
mp 207 237 242
mp 202 203 243
intro 244
intro 245
gen 246
gen 247
mp 139 198 248
intro 249
nz 1
law 251
+ 5 148
+ 5 0
= 253 254
+ 1 6
+ 1 0
= 256 257
= 6 0
imp 258 259
+ 1 117
= 261 13
= 117 5
imp 262 263
all 264
spec 46 148 152
spec 265 0 266
spec 260 5 267
+ 17 6
= 269 1
+ 117 5
= 271 1
+ 17 0
= 1 273
add0 5
law 275
refl 254
law 277
subst 274 254 5 276 278
subst 272 5 254 279 152
+ 51 13
= 1 271
+ 51 5
+ 283 1
+ 51 17
+ 285 5
= 286 1
+ 51 8
+ 51 18
= 289 140
= 25 42
spec 15 5 152
spec 291 1 292
refl 288
law 294
subst 290 8 13 293 295
+ 285 1
+ 51 25
= 297 298
= 284 288
all 300
spec 23 51 152
spec 301 5 302
spec 299 1 303
subst 287 288 281 296 304
= 271 13
= 117 1
+ 5 51
spec 291 51 292
+ 17 51
= 1 310
= 310 1
s 254
s 273
= 314 148
refl 313
law 316
subst 315 254 5 276 317
addS 5 0
law 319
subst 312 313 6 318 320
refl 308
law 322
subst 311 308 6 321 323
subst 307 308 283 309 324
refl 7
law 326
subst 306 6 283 325 327
subst 272 284 281 305 328
subst 282 7 281 329 327
+ 5 140
+ 17 283
= 332 1
+ 17 140
= 334 298
+ 102 8
+ 5 103
= 336 337
all 338
spec 34 5 152
spec 339 51 340
spec 335 1 341
subst 333 288 281 296 342
= 269 25
+ 1 51
spec 15 1 152
spec 14 51 346
= 1 308
= 308 1
s 257
= 313 148
add0 1
law 352
refl 350
law 354
subst 351 257 1 353 355
addS 1 0
law 357
subst 349 350 148 356 358
refl 345
law 360
subst 348 345 148 359 361
subst 172 345 140 347 362
refl 253
law 364
subst 344 148 140 363 365
subst 270 331 281 343 366
subst 270 281 7 330 367
subst 270 7 254 280 368
mp 255 268 369
mp 153 252 370
mp 89 152 371
intro 372
gen 373
mp 128 152 374
intro 375
dne 376
intro 377
gen 378
mp 131 250 379
intro 380
= 209 117
imp 382 89
all 383
imp 384 89
spec 383 1 152
+ 208 5
= 387 148
+ 102 5
= 1 389
refl 25
law 391
subst 390 25 5 152 392
subst 178 5 25 393 181
= 387 1
+ 51 42
s 25
s 389
= 1 398
= 398 1
+ 42 51
+ 5 102
+ 402 51
= 403 1
+ 1 285
= 331 288
spec 34 1 152
spec 33 51 407
spec 406 17 408
+ 1 310
+ 102 51
+ 5 411
= 412 8
+ 1 102
= 103 414
spec 15 17 152
spec 415 51 416
refl 410
law 418
subst 413 310 285 417 419
+ 402 1
= 421 337
spec 23 1 152
spec 22 17 423
spec 422 51 424
subst 404 410 405 420 425
subst 404 405 396 409 426
s 42
= 1 403
+ 42 0
s 430
+ 402 0
s 432
= 433 148
add0 42
law 435
refl 431
law 437
subst 434 430 42 436 438
addS 42 0
law 440
subst 404 431 428 439 441
refl 401
law 443
subst 429 401 428 442 444
= 398 148
spec 415 1 416
refl 397
law 448
subst 446 25 42 447 449
subst 400 428 401 445 450
subst 400 401 396 427 451
subst 399 397 396 452 449
+ 51 102
+ 454 5
= 455 1
+ 51 389
= 457 140
refl 298
law 459
subst 458 25 42 447 460
+ 454 1
+ 51 103
= 462 463
spec 301 17 302
spec 464 1 465
subst 456 298 396 461 466
= 387 13
= 208 1
= 1 411
= 411 1
+ 102 0
s 472
= 473 148
add0 17
law 475
refl 314
law 477
subst 474 273 17 476 478
addS 17 0
law 480
subst 471 314 117 479 481
refl 310
law 483
subst 470 310 117 482 484
subst 469 310 285 417 485
refl 118
law 487
subst 468 117 285 486 488
subst 395 297 396 467 489
subst 395 396 397 453 490
subst 388 25 5 394 491
mp 119 386 492
intro 493
mp 385 152 494
intro 495
gen 496
mp 97 152 497
intro 498
dne 499
intro 500
gen 501
gen 502
mp 125 381 503
intro 504
+ 220 1
= 506 17
imp 507 89
all 508
imp 509 89
v n5
+ 511 1
= 512 102
imp 513 89
all 514
imp 515 89
+ 220 8
= 517 17
spec 514 8 152
+ 511 18
= 520 1
= 1 102
+ 220 5
= 1 523
refl 103
law 525
subst 524 103 17 152 526
refl 17
law 528
subst 522 17 103 527 529
= 520 13
= 1 220
+ 511 17
= 1 533
refl 523
law 535
subst 534 523 102 152 536
refl 102
law 538
subst 532 102 523 537 539
+ 5 220
+ 1 541
+ 523 1
+ 533 5
= 1 544
= 544 1
+ 541 1
+ 17 511
+ 548 5
= 549 1
+ 1 220
+ 5 551
spec 339 1 340
spec 32 220 553
+ 5 506
+ 511 5
+ 17 556
= 557 25
+ 1 511
= 512 559
spec 15 220 152
spec 560 1 561
refl 555
law 563
subst 558 506 551 562 564
+ 548 1
+ 17 512
= 566 567
+ 389 1
= 569 336
all 570
spec 23 5 152
spec 571 220 572
spec 568 1 573
subst 550 555 552 565 574
subst 550 552 542 554 575
= 544 13
spec 560 5 561
refl 543
law 579
subst 577 523 541 578 580
subst 546 547 542 576 581
subst 545 543 542 582 580
+ 220 13
+ 5 17
+ 511 585
= 586 1
+ 1 523
+ 5 533
= 589 8
refl 588
law 591
subst 590 523 541 578 592
+ 511 8
+ 5 512
= 594 595
v n6
+ 597 8
+ 597 1
+ 5 599
= 598 600
all 601
spec 34 220 152
spec 602 1 603
spec 596 5 604
subst 587 588 542 593 605
= 520 512
refl 517
law 608
subst 607 8 13 293 609
subst 521 584 542 606 610
subst 521 542 543 583 611
subst 531 523 102 540 612
subst 521 103 17 530 613
mp 518 519 614
intro 615
mp 516 152 616
intro 617
gen 618
mp 106 152 619
intro 620
dne 621
mp 510 152 622
intro 623
gen 624
mp 106 152 625
intro 626
dne 627
intro 628
intro 629
gen 630
gen 631
gen 632
mp 116 505 633
intro 634
= 254 1
spec 96 0 152
= 273 1
subst 638 5 1 152 276
mp 636 637 639
intro 640
intro 641
gen 642
gen 643
mp 101 635 644
intro 645
spec 90 1 152
spec 3 1 152
mp 3 647 648
intro 649
gen 650
mp 93 646 651
intro 652
* 69 148
* 5 148
* 17 655
= 654 656
imp 84 657
all 658
* 59 0
* 1 0
* 5 661
= 660 662
ind 84
* 69 0
= 665 1
* 5 0
* 17 0
= 668 70
= 1 667
mul0 1
law 671
refl 661
law 673
subst 670 661 0 672 674
refl 667
law 676
subst 669 0 661 675 677
= 1 668
mul0 5
law 680
subst 679 667 0 681 677
subst 159 667 662 678 682
mul0 59
law 684
subst 666 0 662 683 685
mp 663 664 686
* 102 17
* 688 6
= 689 1
+ 82 69
* 688 5
+ 692 688
= 693 1
+ 83 69
* 102 69
+ 696 688
= 697 1
+ 59 5
* 17 699
+ 69 17
* 102 701
* 102 1
= 702 703
* 17 6
= 1 705
mulS 5 1
law 707
refl 655
law 709
subst 706 655 699 708 710
refl 700
law 712
subst 704 699 655 711 713
= 1 702
+ 69 1
* 102 716
+ 696 703
= 717 718
* 220 8
* 220 5
* 220 1
+ 721 722
= 720 723
all 724
spec 74 17 152
spec 725 59 726
spec 719 5 727
subst 715 700 695 728 713
subst 698 700 656 714 729
+ 1 688
= 693 731
refl 691
law 733
subst 732 82 83 152 734
subst 694 695 656 730 735
mulS 69 1
law 737
subst 690 691 656 736 738
intro 739
gen 740
mp 659 687 741
gen 742
gen 743
mp 87 653 744
intro 745
+ 102 17
* 747 5
= 748 1
* 1 18
* 5 747
= 751 1
* 1 17
+ 753 64
* 5 102
* 5 17
+ 755 756
= 757 1
+ 70 64
* 102 5
+ 760 756
+ 760 1
= 761 762
spec 66 1 152
spec 65 5 764
refl 759
law 766
subst 763 64 59 765 767
+ 1 756
= 757 769
spec 65 17 764
refl 754
law 772
subst 770 753 70 771 773
subst 758 759 77 768 774
* 5 103
+ 755 59
= 776 777
spec 74 1 152
spec 73 17 779
spec 778 5 780
subst 752 754 77 775 781
* 747 1
* 1 747
= 783 784
spec 66 18 152
spec 785 1 786
subst 749 750 77 782 787
gen 788
gen 789
gen 790
mp 81 746 791
intro 792
* 17 253
* 17 148
+ 69 795
= 794 796
imp 72 797
all 798
* 5 257
+ 59 667
= 800 801
ind 72
* 17 254
= 804 1
= 69 1
+ 59 0
+ 69 0
= 808 716
refl 807
law 810
subst 809 0 667 682 811
= 1 808
add0 59
law 814
subst 813 807 59 815 811
subst 806 807 801 812 816
= 804 70
refl 800
law 819
subst 818 257 1 353 820
subst 805 59 801 817 821
mp 802 803 822
* 102 269
= 824 1
* 17 9
s 18
* 102 827
= 828 1
+ 68 17
* 102 18
+ 831 102
= 832 1
+ 71 17
+ 688 760
+ 835 102
= 836 1
+ 70 17
+ 69 838
+ 760 102
+ 688 840
+ 688 1
= 841 842
* 102 6
= 1 844
mulS 17 1
law 846
refl 795
law 848
subst 845 795 838 847 849
refl 839
law 851
subst 843 838 795 850 852
+ 835 1
+ 688 762
= 854 855
* 220 102
+ 857 5
+ 858 1
+ 857 8
= 859 860
all 861
spec 23 69 152
spec 862 70 863
spec 856 17 864
subst 837 839 796 853 865
= 832 414
refl 830
law 868
subst 867 68 71 152 869
subst 833 834 796 866 870
mulS 17 8
law 872
subst 829 830 796 871 873
= 824 703
addS 5 1
law 876
refl 794
law 878
subst 875 253 9 877 879
subst 825 826 796 874 880
intro 881
gen 882
mp 799 823 883
gen 884
gen 885
mp 75 793 886
intro 887
* 148 5
= 655 889
imp 65 890
all 891
= 661 48
ind 65
= 667 1
* 0 5
= 1 896
spec 49 1 152
refl 48
law 899
subst 897 48 0 898 900
subst 895 0 48 901 672
mp 893 894 902
= 705 1
= 701 1
+ 64 5
* 6 17
= 1 907
spec 62 1 152
spec 61 5 909
refl 889
law 911
subst 908 889 906 910 912
= 701 42
refl 699
law 915
subst 914 59 64 152 916
subst 905 906 889 913 917
subst 904 699 889 918 708
intro 919
gen 920
mp 892 903 921
gen 922
mp 67 888 923
intro 924
* 6 148
+ 655 148
= 926 927
imp 61 928
all 929
* 148 0
+ 661 0
= 931 932
ind 61
* 6 0
= 935 1
+ 667 0
= 1 937
add0 661
law 939
refl 932
law 941
subst 938 932 661 940 942
subst 159 661 932 943 675
mul0 148
law 945
subst 936 0 932 944 946
mp 933 934 947
* 117 6
= 949 1
+ 58 6
* 117 5
+ 952 117
= 953 1
+ 60 6
+ 69 5
+ 956 117
= 957 1
+ 60 5
s 959
+ 956 17
s 961
= 962 1
+ 699 1
s 964
+ 701 5
s 966
= 967 1
+ 699 148
+ 701 6
= 970 256
refl 969
law 972
subst 971 699 655 711 973
= 1 970
addS 699 1
law 976
subst 975 969 965 977 973
subst 968 969 927 974 978
= 962 148
+ 956 1
+ 716 5
= 981 982
+ 688 5
+ 984 1
+ 842 5
= 985 986
all 987
spec 29 59 152
spec 988 1 989
spec 983 5 990
refl 960
law 992
subst 980 959 964 991 993
subst 963 965 927 979 994
addS 60 5
law 996
subst 958 960 927 995 997
= 953 261
refl 951
law 1000
subst 999 58 60 152 1001
subst 954 955 927 998 1002
mulS 6 1
law 1004
subst 950 951 927 1003 1005
intro 1006
gen 1007
mp 930 948 1008
gen 1009
mp 63 925 1010
intro 1011
* 51 148
= 1013 148
imp 56 1014
all 1015
* 51 0
= 1017 0
ind 56
mul0 51
law 1020
mp 1018 1019 1021
* 51 6
= 1023 1
+ 55 51
* 51 5
+ 1026 51
= 1027 1
+ 55 0
s 1029
+ 1026 0
s 1031
= 1032 1
s 55
s 1026
= 1035 148
refl 1034
law 1037
subst 1036 55 1 152 1038
= 1032 148
add0 55
law 1041
refl 1030
law 1043
subst 1040 1029 55 1042 1044
subst 1033 1034 148 1039 1045
addS 55 0
law 1047
subst 1028 1030 148 1046 1048
mulS 51 1
law 1050
subst 1024 1025 148 1049 1051
intro 1052
gen 1053
mp 1016 1022 1054
mp 57 1012 1055
intro 1056
* 5 51
= 1058 1
+ 661 1
+ 667 5
= 1061 1
= 1061 13
refl 1060
law 1064
subst 1063 661 0 672 1065
subst 1062 2 1 648 1066
mulS 1 0
law 1068
subst 1059 1060 1 1067 1069
gen 1070
mp 54 1057 1071
intro 1072
* 0 148
= 1074 0
imp 49 1075
all 1076
* 0 0
= 1078 0
ind 49
mul0 0
law 1081
mp 1079 1080 1082
* 0 6
= 1084 1
+ 48 0
+ 896 0
= 1087 1
add0 48
law 1089
subst 1088 48 0 152 1090
mulS 0 1
law 1092
subst 1085 1086 0 1091 1093
intro 1094
gen 1095
mp 1077 1083 1096
mp 50 1073 1097
intro 1098
= 103 25
= 102 17
imp 1100 1101
= 506 8
= 220 5
imp 1103 1104
all 1105
spec 40 17 152
spec 1106 5 1107
spec 1102 1 1108
= 389 1
= 402 1
spec 14 5 346
subst 1111 13 8 1112 152
subst 1110 42 8 1113 447
mp 36 1109 1114
intro 1115
gen 1116
gen 1117
gen 1118
mp 47 1099 1119
intro 1120
+ 17 148
= 1122 253
imp 1123 37
imp 38 1124
all 1125
= 254 257
imp 1127 94
ind 38
= 17 1
subst 638 257 1 353 152
subst 1130 254 1 1131 279
intro 1132
mp 1128 1129 1133
= 397 9
inj 25 8
law 1136
+ 102 6
= 1138 1
subst 1139 253 9 877 152
= 1 1138
addS 17 1
law 1142
refl 1122
law 1144
subst 1141 1122 397 1143 1145
subst 400 1122 9 1140 1146
mp 1135 1137 1147
mp 36 152 1148
intro 1149
intro 1150
gen 1151
mp 1126 1134 1152
gen 1153
gen 1154
mp 41 1121 1155
intro 1156
+ 102 18
= 1158 1
+ 747 5
= 1160 1
+ 585 1
+ 17 102
+ 1163 1
+ 17 103
= 1164 1165
spec 571 17 572
spec 1166 1 1167
= 1160 13
spec 415 5 416
refl 19
law 1171
subst 1169 18 585 1170 1172
subst 1161 1162 31 1168 1173
= 1 1160
+ 747 1
+ 102 25
= 1176 1177
= 543 517
all 1179
spec 23 17 152
spec 1180 5 1181
spec 1178 1 1182
subst 1175 19 20 1183 1172
subst 1159 19 31 1174 1184
gen 1185
gen 1186
gen 1187
mp 35 1157 1188
intro 1189
+ 17 13
+ 389 17
= 1 1192
spec 1180 1 1181
spec 570 5 1194
refl 26
law 1196
subst 1193 26 1191 1195 1197
= 1158 103
refl 20
law 1200
subst 1199 8 13 293 1201
subst 1159 1191 26 1198 1202
subst 1161 20 26 1203 1183
gen 1204
gen 1205
gen 1206
mp 30 1190 1207
intro 1208
+ 18 148
+ 17 253
= 1210 1211
imp 21 1212
all 1213
+ 8 0
+ 5 257
= 1215 1216
ind 21
+ 18 0
= 1219 1
= 18 25
= 1 254
refl 257
law 1223
subst 1222 257 1 353 1224
refl 8
law 1226
subst 1221 1 257 1225 1227
add0 8
law 1229
subst 1220 8 1216 1228 1230
mp 1217 1218 1231
+ 747 6
= 1233 1
s 19
s 1160
= 1236 1
s 20
s 1158
= 1239 1
+ 17 9
+ 102 827
= 1242 103
= 1 269
subst 1244 253 9 877 365
refl 1241
law 1246
subst 1243 9 253 1245 1247
= 1 1242
addS 17 8
law 1250
subst 1249 1241 1238 1251 1247
subst 1240 1241 1211 1248 1252
= 1236 148
refl 1235
law 1255
subst 1254 19 20 152 1256
subst 1237 1238 1211 1253 1257
addS 18 1
law 1259
subst 1234 1235 1211 1258 1260
intro 1261
gen 1262
mp 1214 1232 1263
gen 1264
gen 1265
mp 24 1209 1266
intro 1267
+ 148 5
= 253 1269
imp 14 1270
all 1271
= 257 2
ind 14
+ 0 5
= 1 1275
refl 2
law 1277
subst 1276 2 1 648 1278
subst 636 1 2 1279 353
mp 1273 1274 1280
= 827 1
s 13
+ 6 17
= 1 1284
spec 11 1 152
spec 10 5 1286
refl 1269
law 1288
subst 1285 1269 1283 1287 1289
= 827 148
refl 9
law 1292
subst 1291 8 13 152 1293
subst 1282 1283 1269 1290 1294
subst 270 9 1269 1295 877
intro 1296
gen 1297
mp 1272 1281 1298
gen 1299
mp 16 1268 1300
intro 1301
+ 6 148
s 253
= 1303 1304
imp 10 1305
all 1306
+ 148 0
= 1308 350
ind 10
+ 6 0
= 1311 1
= 6 148
subst 1313 1 257 1225 168
add0 148
law 1315
subst 1312 148 350 1314 1316
mp 1309 1310 1317
+ 117 6
= 1319 1
s 7
s 271
= 1322 1
s 9
s 827
= 1325 148
refl 1324
law 1327
subst 1326 9 253 1245 1328
= 1322 148
refl 1321
law 1331
subst 1330 7 9 152 1332
subst 1323 1324 1304 1329 1333
addS 6 1
law 1335
subst 1320 1321 1304 1334 1336
intro 1337
gen 1338
mp 1307 1318 1339
gen 1340
mp 12 1302 1341
intro 1342
+ 0 148
= 1344 148
imp 3 1345
all 1346
+ 0 0
= 1348 0
ind 3
add0 0
law 1351
mp 1349 1350 1352
+ 0 6
= 1354 1
s 2
s 1275
= 1357 148
refl 1356
law 1359
subst 1358 2 1 152 1360
addS 0 1
law 1362
subst 1355 1356 148 1361 1363
intro 1364
gen 1365
mp 1347 1353 1366
mp 4 1343 1367"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → (n1 = 0)) → ((((n0 = 0) → False) → (n0 = (Nat.succ n1))) → (((((Nat.succ n1) = n0) → ((n0 = 0) → False)) → ((((n0 = 0) → False) → ((Nat.succ n1) = n0)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → (n1 = 0)) → ((((n0 = 0) → False) → (n0 = (Nat.succ n1))) → ((((Nat.succ n1) = n0) → ((n0 = 0) → False)) ∧ (((n0 = 0) → False) → ((Nat.succ n1) = n0))))))) :=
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
