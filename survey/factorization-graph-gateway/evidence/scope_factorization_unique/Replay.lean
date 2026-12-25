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



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace Peanis.ReplayBlock
set_option genInjectivity false
set_option backward.match.sparseCases false

structure State where
  ctx : List Form
  cert : Proof

structure Block where
  rest : State
  passed : Bool

def start (d : Proof) : State := ⟨[],d⟩
def done (m : Theory) (p : Form) (s : State) : Bool := check m s.ctx p s.cert
def allowed (m : Theory) (p : Form) : Bool := p.scoped 0 0 && m.permits p

def take (m : Theory) (s : State) : Nat → Block
  | 0 => ⟨s,true⟩
  | k+1 => match s.cert with
    | .app q (.intro body) arg =>
      let next := take m ⟨q :: s.ctx,body⟩ k
      ⟨next.rest, m.permits q && check m s.ctx q arg && next.passed⟩
    | _ => ⟨s,true⟩

private theorem both {a b : Bool} (h : a) (g : b) : (a && b) = true :=
  h.symm ▸ g.symm ▸ (show (true && true) = true from rfl)

private theorem parts {a b : Bool} (e : (a && b) = true) : a ∧ b := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | contradiction

/-- Exact for every theory, context, proof, target and block length. -/
theorem exactness (m : Theory) (p : Form) (s : State) (k : Nat) :
    done m p s ↔ (take m s k).passed ∧ done m p (take m s k).rest := by
  induction k generalizing s with
  | zero => exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  | succ k ih =>
    obtain ⟨Γ,d⟩ := s
    cases d <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
    case app q f arg =>
      cases f <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
      case intro body =>
        let next : State := ⟨q :: Γ,body⟩
        constructor
        · intro h
          have h₁ := parts (parts h).1
          have h₂ := (ih next).mp (parts h₁.2).2
          exact ⟨both (both h₁.1 (parts h).2) h₂.1,h₂.2⟩
        · intro h
          have hs := parts h.1
          obtain ⟨permitted,argOk⟩ := parts hs.1
          have bodyOk := (ih next).mpr ⟨hs.2,h.2⟩
          exact both (both permitted (both permitted bodyOk)) argOk

theorem link (m : Theory) (p : Form) (s : State) (k : Nat)
    (h : (take m s k).passed) (tail : done m p (take m s k).rest) : done m p s :=
  (exactness m p s k).mpr ⟨h,tail⟩

theorem finish (m : Theory) (p : Form) (d : Proof)
    (goal : allowed m p) (last : done m p (start d)) : accept m p d :=
  both goal last

end Peanis.ReplayBlock


namespace Replay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n3
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n4
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
+ 13 3
= 27 1
imp 28 7
all 29
imp 30 7
v n2
= 32 0
imp 31 33
= 13 0
imp 35 33
* 1 11
s 37
= 4 38
imp 39 7
all 40
imp 41 7
* 3 38
+ 43 1
= 32 44
imp 45 7
all 46
imp 47 7
imp 48 7
imp 42 49
imp 50 7
s 32
+ 52 3
v n8
= 53 54
imp 55 7
all 56
imp 57 7
s 11
+ 59 3
* 52 5
s 61
= 60 62
imp 63 7
all 64
imp 65 7
* 3 62
+ 67 11
= 13 68
imp 69 7
all 70
imp 71 7
imp 72 7
imp 66 73
imp 74 7
v n9
* 11 76
s 77
+ 78 3
s 52
* 80 5
s 81
= 79 82
imp 83 7
all 84
imp 85 7
* 3 82
+ 87 77
= 13 88
imp 89 7
all 90
imp 91 7
imp 92 7
imp 86 93
imp 94 7
imp 75 95
imp 58 96
all 97
all 98
s 5
+ 100 3
v n6
s 102
* 103 11
s 104
= 101 105
imp 106 7
all 107
imp 108 7
* 3 105
+ 110 5
= 32 111
imp 112 7
all 113
imp 114 7
imp 115 7
imp 109 116
imp 117 7
imp 118 7
imp 99 119
imp 120 7
imp 121 7
imp 51 122
imp 123 7
imp 124 7
all 125
imp 126 7
imp 127 7
all 128
imp 129 7
* 3 11
v n5
= 131 132
imp 133 7
imp 130 134
imp 135 7
imp 136 7
all 137
imp 138 7
= 4 13
imp 140 7
all 141
imp 142 7
imp 35 7
* 13 3
= 145 11
imp 146 7
all 147
imp 148 7
imp 149 7
imp 144 150
imp 143 151
imp 152 7
imp 139 153
imp 154 7
imp 155 7
imp 36 156
imp 157 7
imp 158 7
imp 34 159
imp 160 7
imp 161 7
all 162
imp 163 7
imp 26 164
imp 26 7
= 11 0
imp 166 167
imp 168 7
imp 165 169
imp 170 7
imp 31 167
imp 35 167
v n7
= 53 174
imp 175 7
all 176
imp 177 7
imp 178 96
all 179
all 180
s 132
* 182 11
s 183
= 101 184
imp 185 7
all 186
imp 187 7
* 3 184
+ 189 5
= 32 190
imp 191 7
all 192
imp 193 7
imp 194 7
imp 188 195
imp 196 7
imp 197 7
imp 181 198
imp 199 7
imp 200 7
imp 51 201
imp 202 7
imp 203 7
all 204
imp 205 7
imp 206 7
all 207
imp 208 7
imp 209 134
imp 210 7
imp 211 7
all 212
imp 213 7
imp 214 153
imp 215 7
imp 216 7
imp 173 217
imp 218 7
imp 219 7
imp 172 220
imp 221 7
imp 222 7
all 223
imp 224 7
imp 26 225
= 3 0
imp 166 227
imp 228 7
imp 226 229
imp 230 7
= 11 3
imp 231 232
imp 171 233
all 234
all 235
all 236
all 237"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
v n5
* 5 267
s 268
+ 269 1
s 168
* 271 112
s 272
= 270 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 268
= 127 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
imp 266 286
imp 251 287
all 288
all 289
imp 247 89
imp 290 291
imp 292 89
imp 293 89
imp 247 294
imp 295 89
imp 296 89
all 297
imp 298 89
imp 299 89
all 300
imp 301 89
all 302
+ 51 1
= 304 6
imp 305 89
all 306
imp 307 89
all 308
= 304 17
imp 310 89
all 311
imp 312 89
= 304 5
imp 314 89
all 315
imp 316 89
= 304 69
imp 318 89
all 319
imp 320 89
imp 317 321
imp 313 322
all 323
all 324
* 112 1
= 326 17
imp 327 89
all 328
imp 329 89
= 326 69
imp 331 89
all 332
imp 333 89
imp 330 334
all 335
all 336
all 337
imp 173 108
all 339
all 340
= 25 69
imp 342 89
all 343
imp 344 89
imp 317 345
all 346
all 347
= 8 112
imp 349 89
all 350
imp 351 89
= 59 17
imp 353 89
all 354
imp 355 89
imp 352 356
imp 317 357
all 358
imp 121 89
imp 359 360
imp 361 89
imp 362 89
imp 317 363
imp 364 89
imp 365 89
all 366
imp 367 89
all 368
all 369
s 112
= 7 371
imp 372 89
all 373
imp 374 89
* 371 1
+ 376 5
= 377 17
imp 378 89
all 379
imp 380 89
imp 381 89
imp 375 382
imp 383 89
imp 384 89
all 385
imp 386 89
all 387
all 388
* 253 1
+ 390 5
= 391 127
imp 392 89
all 393
imp 394 89
imp 395 89
imp 257 396
imp 397 89
imp 398 266
all 399
all 400
all 401
all 402
imp 266 89
all 404
imp 405 89
all 406
all 407
all 408
imp 317 197
all 410
* 5 5
* 5 412
s 413
= 58 414
imp 415 89
all 416
imp 417 89
imp 317 418
all 419
* 112 17
* 421 59
* 148 70
= 422 423
all 424
all 425
all 426
all 427
= 304 127
imp 429 89
all 430
imp 431 89
= 8 127
imp 433 89
all 434
imp 435 89
= 59 267
imp 437 89
all 438
imp 439 89
imp 436 440
imp 317 441
all 442
= 25 112
imp 444 89
all 445
imp 446 89
= 7 17
imp 448 89
all 449
imp 450 89
* 168 267
s 452
* 453 5
* 371 267
s 455
* 456 1
s 457
= 454 458
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 451 465
imp 447 466
imp 443 467
imp 432 468
all 469
all 470
all 471
all 472
s 70
* 5 474
+ 475 1
* 17 476
s 477
s 69
* 479 474
= 478 480
all 481
all 482
all 483
= 59 112
imp 485 89
all 486
imp 487 89
imp 204 488
imp 317 489
all 490
= 7 112
imp 492 89
all 493
imp 494 89
* 6 127
s 496
* 497 1
* 371 127
s 499
* 500 17
s 501
= 498 502
imp 503 89
all 504
imp 505 89
imp 495 506
all 507
imp 508 89
all 509
imp 510 89
imp 491 511
imp 313 512
all 513
all 514
s 376
+ 421 5
* 516 517
+ 17 518
* 1 517
+ 520 17
* 521 371
+ 522 5
= 519 523
all 524
all 525
all 526
all 527
= 169 500
imp 529 89
all 530
imp 531 89
* 1 500
+ 533 17
= 267 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 532 539
imp 540 89
* 500 1
= 542 5
imp 543 89
all 544
imp 545 89
+ 267 5
= 547 534
imp 548 89
all 549
imp 550 89
imp 551 89
imp 532 552
imp 553 89
imp 546 554
imp 541 555
all 556
all 557
all 558
all 559
all 560
= 304 112
imp 562 89
all 563
imp 564 89
= 59 127
imp 566 89
all 567
imp 568 89
imp 352 569
imp 317 570
all 571
= 5 534
imp 573 89
all 574
imp 575 89
imp 576 89
imp 532 577
imp 578 89
= 169 267
imp 580 89
all 581
imp 582 89
v n6
* 168 584
s 585
= 7 586
imp 587 89
all 588
imp 589 89
v n7
* 1 586
+ 592 5
= 591 593
imp 594 89
all 595
imp 596 89
imp 597 89
imp 590 598
imp 599 89
= 112 593
imp 601 89
all 602
imp 603 89
imp 604 89
imp 590 605
imp 606 89
imp 600 607
imp 583 608
all 609
all 610
imp 611 89
imp 579 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 352 617
imp 572 618
imp 565 619
all 620
all 621
all 622
all 623
imp 266 436
all 625
all 626
all 627
all 628
imp 200 451
all 630
all 631
s 127
+ 633 1
s 267
= 634 635
imp 636 89
all 637
imp 638 89
* 633 5
+ 640 112
= 641 267
* 633 1
+ 643 17
= 644 267
imp 645 204
imp 642 646
imp 639 647
all 648
all 649
all 650
all 651
all 652
all 653
= 169 371
imp 655 89
all 656
imp 657 89
+ 376 17
= 659 127
imp 660 89
all 661
imp 662 89
imp 663 89
imp 658 664
imp 665 89
= 377 127
imp 667 89
all 668
imp 669 89
imp 670 89
imp 375 671
imp 672 89
imp 673 104
imp 666 674
all 675
all 676
all 677
all 678
imp 266 398
all 680
all 681
all 682
all 683
= 7 500
imp 685 89
all 686
imp 687 89
+ 533 5
= 267 689
imp 690 89
all 691
imp 692 89
imp 693 89
imp 688 694
imp 695 89
imp 696 104
imp 541 697
all 698
all 699
all 700
all 701
all 702
= 128 5
imp 704 89
all 705
imp 706 89
* 168 127
s 708
= 7 709
imp 710 89
all 711
imp 712 89
* 1 709
+ 714 5
= 112 715
imp 716 89
all 717
imp 718 89
imp 719 89
imp 713 720
imp 721 89
imp 600 722
imp 583 723
all 724
all 725
imp 726 89
all 727
imp 728 89
imp 707 729
imp 359 730
imp 317 731
all 732
all 733
all 734
all 735
+ 371 1
s 640
= 737 738
imp 739 89
all 740
imp 741 89
* 1 738
+ 743 112
= 17 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
= 169 584
imp 752 89
all 753
imp 754 89
* 168 591
s 756
= 7 757
imp 758 89
all 759
imp 760 89
v n8
* 1 757
+ 763 5
= 762 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 761 769
imp 770 89
imp 771 266
imp 755 772
all 773
all 774
imp 775 89
imp 751 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 781 89
all 782
imp 783 89
all 784
all 785
all 786
all 787
* 168 762
s 789
= 7 790
imp 791 89
all 792
imp 793 89
v n9
* 1 790
+ 796 5
= 795 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 794 802
imp 803 89
imp 804 600
imp 583 805
all 806
all 807
= 169 112
imp 809 89
all 810
imp 811 89
= 267 715
imp 813 89
all 814
imp 815 89
imp 816 89
imp 713 817
imp 818 89
imp 819 600
imp 812 820
imp 808 821
all 822
all 823
all 824
all 825
all 826
all 827
all 828
* 5 591
s 830
+ 831 1
= 832 273
imp 833 89
all 834
imp 835 89
+ 278 830
= 127 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 836 842
imp 843 89
imp 266 844
imp 755 845
all 846
all 847
imp 751 89
imp 848 849
imp 850 89
imp 851 89
imp 247 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 857 89
all 858
imp 859 89
s 584
= 169 861
imp 862 89
all 863
imp 864 89
imp 865 845
all 866
all 867
* 112 267
s 869
+ 870 1
s 633
* 872 5
s 873
= 871 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 869
= 17 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
imp 887 89
imp 868 888
imp 889 89
imp 890 89
imp 247 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 860 899
all 900
all 901
all 902
imp 860 89
all 904
imp 905 89
all 906
all 907
= 70 5
imp 909 89
all 910
imp 911 89
= 326 5
imp 913 89
all 914
imp 915 89
imp 912 916
imp 330 917
all 918
all 919
all 920
* 5 584
s 922
+ 923 1
= 924 273
imp 925 89
all 926
imp 927 89
+ 278 922
= 127 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 928 934
imp 935 89
imp 266 936
imp 251 937
all 938
all 939
= 737 234
imp 941 89
all 942
imp 943 89
+ 239 112
= 17 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 944 950
imp 951 89
imp 952 89
imp 940 953
imp 954 89
imp 955 89
imp 247 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 961 89
all 962
imp 963 89
= 1 51
imp 964 965
all 966
all 967
= 737 874
imp 969 89
all 970
imp 971 89
+ 879 112
= 17 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 972 978
imp 979 89
imp 980 89
imp 868 981
imp 982 89
imp 983 89
imp 247 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
= 169 591
imp 993 89
all 994
imp 995 89
* 5 762
s 997
+ 998 1
= 999 273
imp 1000 89
all 1001
imp 1002 89
+ 278 997
= 127 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1003 1009
imp 1010 89
imp 266 1011
imp 996 1012
all 1013
all 1014
* 635 5
s 1016
= 737 1017
imp 1018 89
all 1019
imp 1020 89
* 1 1017
+ 1022 112
= 17 1023
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 1021 1028
imp 1029 89
imp 1030 89
imp 1015 1031
imp 1032 89
imp 1033 89
imp 247 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
* 1 112
= 5 1043
imp 1044 89
imp 1042 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 992 1050
all 1051
all 1052
all 1053
= 634 1017
imp 1055 89
all 1056
imp 1057 89
+ 1022 127
= 17 1059
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
imp 1058 1064
imp 1065 89
imp 1066 89
imp 1015 1067
imp 1068 89
imp 1069 89
imp 247 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
imp 1042 104
imp 1078 1079
all 1080
all 1081
all 1082
all 1083
* 5 795
s 1085
+ 1086 1
= 1087 273
imp 1088 89
all 1089
imp 1090 89
+ 278 1085
= 127 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1091 1097
imp 1098 89
imp 266 1099
imp 755 1100
all 1101
all 1102
imp 1103 849
imp 1104 89
imp 1105 89
imp 247 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
+ 762 584
= 169 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 1100
all 1120
all 1121
* 267 112
s 1123
+ 1124 1
+ 584 127
s 1126
* 1127 5
s 1128
= 1125 1129
imp 1130 89
all 1131
imp 1132 89
* 1 1129
+ 1134 1123
= 17 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 1133 1140
imp 1141 89
imp 1142 89
imp 1122 1143
imp 1144 89
imp 1145 89
imp 247 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1114 1154
all 1155
all 1156
imp 860 1157
all 1158
all 1159
all 1160
= 169 762
imp 1162 89
all 1163
imp 1164 89
imp 1165 1100
all 1166
all 1167
* 861 5
s 1169
= 634 1170
imp 1171 89
all 1172
imp 1173 89
* 1 1170
+ 1175 127
= 17 1176
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1174 1181
imp 1182 89
imp 1183 89
imp 1168 1184
imp 1185 89
imp 1186 89
imp 247 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 996 1100
all 1196
all 1197
imp 1198 1031
imp 1199 89
imp 1200 89
imp 247 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 912
imp 1195 1210
imp 132 1211
all 1212
all 1213
all 1214
all 1215
all 1216
= 17 0
imp 1218 89
* 421 1
= 1220 148
imp 1221 89
all 1222
imp 1223 89
imp 1224 912
imp 1219 1225
all 1226
all 1227
all 1228
= 232 267
imp 1230 89
all 1231
imp 1232 89
v n10
* 5 1234
s 1235
+ 1236 1
= 1237 273
imp 1238 89
all 1239
imp 1240 89
+ 278 1235
= 127 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1241 1247
imp 1248 89
imp 266 1249
imp 996 1250
all 1251
all 1252
imp 1253 1031
imp 1254 89
imp 1255 89
imp 247 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
= 64 112
imp 1264 1265
all 1266
* 267 1
= 1268 5
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
= 169 795
imp 1274 89
all 1275
imp 1276 89
imp 1277 1250
all 1278
all 1279
s 591
* 1281 5
s 1282
= 737 1283
imp 1284 89
all 1285
imp 1286 89
* 1 1283
+ 1288 112
= 17 1289
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
imp 1287 1294
imp 1295 89
imp 1296 89
imp 1280 1297
imp 1298 89
imp 1299 89
imp 247 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 1308 569
all 1309
= 128 17
imp 1311 89
all 1312
imp 1313 89
imp 1310 1314
imp 1314 1310
imp 1316 89
imp 1315 1317
imp 1318 89
imp 1273 1319
imp 1267 1320
imp 1219 1321
imp 1233 1322
all 1323
all 1324
all 1325
all 1326
all 1327
+ 267 1
= 1329 51
imp 1330 89
all 1331
imp 1332 89
imp 1333 1218
= 112 0
imp 1335 1218
imp 1165 1250
all 1337
all 1338
= 737 1170
imp 1340 89
all 1341
imp 1342 89
+ 1175 112
= 17 1344
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 1343 1349
imp 1350 89
imp 1351 89
imp 1339 1352
imp 1353 89
imp 1354 89
imp 247 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
* 1 17
= 1364 127
imp 1365 89
imp 1363 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1335 89
= 1268 17
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1372 1377
imp 1233 1378
imp 1379 89
imp 1371 1380
imp 1381 89
imp 1382 89
imp 1336 1383
imp 1384 89
imp 1385 89
imp 1334 1386
imp 1387 89
imp 1209 1265
imp 1388 1389
all 1390
all 1391
all 1392
all 1393
all 1394
= 128 51
imp 1396 89
all 1397
imp 1398 89
= 5 0
imp 1399 1400
imp 1218 1400
imp 1265 89
imp 1209 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
= 232 127
imp 1409 89
all 1410
imp 1411 89
* 127 1
= 1413 5
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
imp 1219 1418
imp 1412 1419
imp 1420 89
imp 1408 1421
imp 1422 89
imp 1423 89
imp 1402 1424
imp 1425 89
imp 1426 89
imp 1401 1427
imp 1428 89
all 1389
imp 1429 1430
all 1431
all 1432
all 1433
all 1434
imp 1429 1420
all 1436
all 1437
all 1438
all 1439
imp 1209 569
all 1441
imp 1429 1442
all 1443
all 1444
all 1445
all 1446
= 113 51
imp 1448 89
all 1449
imp 1450 89
imp 1451 1400
= 0 0
imp 1453 1400
= 64 0
imp 1455 89
imp 1042 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
= 232 112
imp 1462 89
all 1463
imp 1464 89
imp 1453 89
imp 916 89
imp 1466 1467
imp 1465 1468
imp 1469 89
imp 1461 1470
imp 1471 89
imp 1472 89
imp 1454 1473
imp 1474 89
imp 1475 89
imp 1452 1476
imp 1477 89
imp 1478 1400
all 1479
all 1480
all 1481
imp 1429 1401
all 1483
all 1484
all 1485
all 1486
+ 584 1
= 1488 51
imp 1489 89
all 1490
imp 1491 89
imp 1492 1335
= 127 0
imp 1494 1335
v n11
* 5 1496
s 1497
+ 1498 1
= 1499 273
imp 1500 89
all 1501
imp 1502 89
+ 278 1497
= 127 1504
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
imp 1503 1509
imp 1510 89
imp 266 1511
imp 1277 1512
all 1513
all 1514
imp 1515 1297
imp 1516 89
imp 1517 89
imp 247 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
= 1043 267
imp 1527 89
imp 1526 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
= 232 584
imp 1534 89
all 1535
imp 1536 89
imp 1494 89
* 584 1
= 1539 112
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
imp 1538 1544
imp 1537 1545
imp 1546 89
imp 1533 1547
imp 1548 89
imp 1549 89
imp 1495 1550
imp 1551 89
imp 1552 89
imp 1493 1553
imp 1554 89
imp 1492 1400
imp 1494 1400
imp 996 1512
all 1558
all 1559
imp 1560 1031
imp 1561 89
imp 1562 89
imp 247 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
= 64 267
imp 1572 89
imp 1571 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
= 1539 5
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1538 1583
imp 1537 1584
imp 1585 89
imp 1578 1586
imp 1587 89
imp 1588 89
imp 1557 1589
imp 1590 89
imp 1591 89
imp 1556 1592
imp 1593 89
= 112 5
imp 1594 1595
imp 1555 1596
all 1597
all 1598
all 1599
all 1600
all 1601
all 1602
= 64 127
imp 1604 89
imp 1363 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1372 1273
imp 1233 1611
imp 1612 89
imp 1610 1613
imp 1614 89
imp 1615 89
imp 1336 1616
imp 1617 89
imp 1618 89
imp 1334 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1333 1400
imp 1335 1400
imp 1264 1605
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
imp 1631 1613
imp 1632 89
imp 1633 89
imp 1626 1634
imp 1635 89
imp 1636 89
imp 1625 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1642 104
imp 1624 1643
all 1644
all 1645
all 1646
all 1647
imp 965 89
= 1 112
imp 1649 1650
imp 569 1651
all 1652
imp 1653 89
imp 1465 1654
imp 1655 89
imp 1656 89
hyp
= 17 1
= 1 5
imp 1209 1573
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 1538 1418
imp 1412 1666
imp 1667 89
imp 1665 1668
imp 1669 89
imp 1670 89
imp 1557 1671
imp 1672 89
imp 1673 89
imp 1401 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1656 1679
imp 1657 191
imp 1681 89
imp 1680 1682
mp 1681 1658 1658
intro 1684
intro 1685
mp 1683 1658 1686
intro 1687
dne 1688
mp 1657 1689 1658
refl 1
law 1691
subst 1660 1 0 1690 1692
imp 1399 1218
imp 1494 1218
imp 1168 1352
imp 1696 89
imp 1697 89
imp 247 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 1573
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 1668
imp 1712 89
imp 1713 89
imp 1695 1714
imp 1715 89
imp 1716 89
imp 1694 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 1656 1722
imp 1657 1400
imp 1724 89
imp 1723 1725
mp 1724 1658 1658
intro 1727
intro 1728
mp 1726 1658 1729
intro 1730
dne 1731
mp 1657 1732 1658
subst 1659 0 1 1693 1733
mp 104 1658 1734
intro 1735
imp 1333 1335
= 267 0
imp 1738 1335
= 64 584
imp 1740 89
imp 1308 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1738 89
imp 1747 1273
imp 1233 1748
imp 1749 89
imp 1746 1750
imp 1751 89
imp 1752 89
imp 1739 1753
imp 1754 89
imp 1755 89
imp 1737 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1738 1400
imp 1264 1741
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 1767 1750
imp 1768 89
imp 1769 89
imp 1762 1770
imp 1771 89
imp 1772 89
imp 1625 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1778 1659
imp 1761 1779
imp 1492 1218
= 584 0
imp 1782 1218
imp 1165 1512
all 1784
all 1785
imp 1786 1352
imp 1787 89
imp 1788 89
imp 247 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
= 64 591
imp 1798 89
imp 1797 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1782 89
imp 1805 1583
imp 1537 1806
imp 1807 89
imp 1804 1808
imp 1809 89
imp 1810 89
imp 1783 1811
imp 1812 89
imp 1813 89
imp 1781 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1782 1400
imp 1571 1799
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 1808
imp 1826 89
imp 1827 89
imp 1820 1828
imp 1829 89
imp 1830 89
imp 1556 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
imp 1836 104
imp 1819 1837
all 1838
+ 591 1
= 1840 51
imp 1841 89
all 1842
imp 1843 89
imp 1844 1218
v n12
* 5 1846
s 1847
+ 1848 1
= 1849 273
imp 1850 89
all 1851
imp 1852 89
+ 278 1847
= 127 1854
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
imp 1853 1859
imp 1860 89
imp 266 1861
imp 1165 1862
all 1863
all 1864
imp 1865 1352
imp 1866 89
imp 1867 89
imp 247 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 1605
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
= 232 591
imp 1882 89
all 1883
imp 1884 89
* 591 1
= 1886 5
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
imp 1372 1891
imp 1885 1892
imp 1893 89
imp 1881 1894
imp 1895 89
imp 1896 89
imp 1336 1897
imp 1898 89
imp 1899 89
imp 1845 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1844 1400
imp 996 1862
all 1907
all 1908
imp 1909 1031
imp 1910 89
imp 1911 89
imp 247 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1920 1605
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1925 1894
imp 1926 89
imp 1927 89
imp 1626 1928
imp 1929 89
imp 1930 89
imp 1906 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 104
imp 1905 1937
all 1938
all 1939
spec 1647 17 1658
spec 1940 112 1941
spec 1839 5 1942
spec 1780 1 1943
mp 1723 1658 1658
intro 1945
intro 1946
mp 1726 1658 1947
intro 1948
dne 1949
mp 1656 1950 1658
mp 1722 1944 1951
mp 1680 1658 1658
intro 1953
intro 1954
mp 1683 1658 1955
intro 1956
dne 1957
mp 1656 1958 1658
mp 1679 1952 1959
mp 104 1658 1960
intro 1961
mp 1657 1736 1962
intro 1963
dne 1964
intro 1965
intro 1966
gen 1967
gen 1968
gen 1969
gen 1970
intro 1971
imp 1797 1573
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1977 1586
imp 1978 89
imp 1979 89
imp 1695 1980
imp 1981 89
imp 1982 89
imp 1781 1983
imp 1984 89
imp 1985 89
all 1986
= 112 17
= 1364 267
imp 1989 89
imp 1526 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
= 1539 17
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
imp 1538 2000
imp 1537 2001
imp 2002 89
imp 1995 2003
imp 2004 89
imp 2005 89
imp 1495 2006
imp 2007 89
imp 2008 89
imp 1493 2009
imp 2010 89
imp 1844 1494
imp 1738 1494
= 169 1234
imp 2014 89
all 2015
imp 2016 89
imp 2017 1862
all 2018
all 2019
s 762
* 2021 5
s 2022
= 737 2023
imp 2024 89
all 2025
imp 2026 89
* 1 2023
+ 2028 112
= 17 2029
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 2027 2034
imp 2035 89
imp 2036 89
imp 2020 2037
imp 2038 89
imp 2039 89
imp 247 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
= 1043 584
imp 2049 89
imp 2048 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
= 1886 112
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
imp 1747 2060
imp 1885 2061
imp 2062 89
imp 2055 2063
imp 2064 89
imp 2065 89
imp 2013 2066
imp 2067 89
imp 2068 89
imp 2012 2069
imp 2070 89
imp 1844 1335
imp 1277 1862
all 2073
all 2074
imp 2075 1297
imp 2076 89
imp 2077 89
imp 247 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
imp 2086 1741
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 1747 1891
imp 1885 2092
imp 2093 89
imp 2091 2094
imp 2095 89
imp 2096 89
imp 1739 2097
imp 2098 89
imp 2099 89
imp 2072 2100
imp 2101 89
= 127 112
imp 2102 2103
imp 2071 2104
+ 762 1
= 2106 51
imp 2107 89
all 2108
imp 2109 89
imp 2110 1738
imp 1782 1738
= 169 1496
imp 2113 89
all 2114
imp 2115 89
v n13
* 5 2117
s 2118
+ 2119 1
= 2120 273
imp 2121 89
all 2122
imp 2123 89
+ 278 2118
= 127 2125
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
imp 2124 2130
imp 2131 89
imp 266 2132
imp 2116 2133
all 2134
all 2135
s 795
* 2137 5
s 2138
= 737 2139
imp 2140 89
all 2141
imp 2142 89
* 1 2139
+ 2144 112
= 17 2145
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 2143 2150
imp 2151 89
imp 2152 89
imp 2136 2153
imp 2154 89
imp 2155 89
imp 247 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
* 1 127
= 2165 591
imp 2166 89
imp 2164 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
= 232 762
imp 2173 89
all 2174
imp 2175 89
* 762 1
= 2177 127
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
imp 1805 2182
imp 2176 2183
imp 2184 89
imp 2172 2185
imp 2186 89
imp 2187 89
imp 2112 2188
imp 2189 89
imp 2190 89
imp 2111 2191
imp 2192 89
imp 2110 1400
imp 996 2133
all 2195
all 2196
imp 2197 1031
imp 2198 89
imp 2199 89
imp 247 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 2208 1799
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
= 2177 5
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
imp 1805 2218
imp 2176 2219
imp 2220 89
imp 2213 2221
imp 2222 89
imp 2223 89
imp 1820 2224
imp 2225 89
imp 2226 89
imp 2194 2227
imp 2228 89
= 267 5
imp 2229 2230
imp 2193 2231
all 2232
+ 795 1
= 2234 51
imp 2235 89
all 2236
imp 2237 89
imp 2238 1782
= 591 0
imp 2240 1782
= 169 1846
imp 2242 89
all 2243
imp 2244 89
v n14
* 5 2246
s 2247
+ 2248 1
= 2249 273
imp 2250 89
all 2251
imp 2252 89
+ 278 2247
= 127 2254
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
imp 2253 2259
imp 2260 89
imp 266 2261
imp 2245 2262
all 2263
all 2264
s 1234
* 2266 5
s 2267
= 737 2268
imp 2269 89
all 2270
imp 2271 89
* 1 2268
+ 2273 112
= 17 2274
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
imp 2272 2279
imp 2280 89
imp 2281 89
imp 2265 2282
imp 2283 89
imp 2284 89
imp 247 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
= 1043 762
imp 2294 89
imp 2293 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
= 232 795
imp 2301 89
all 2302
imp 2303 89
imp 2240 89
* 795 1
= 2306 112
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
imp 2305 2311
imp 2304 2312
imp 2313 89
imp 2300 2314
imp 2315 89
imp 2316 89
imp 2241 2317
imp 2318 89
imp 2319 89
imp 2239 2320
imp 2321 89
imp 2238 1400
imp 2240 1400
imp 996 2262
all 2325
all 2326
imp 2327 1031
imp 2328 89
imp 2329 89
imp 247 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
= 64 762
imp 2339 89
imp 2338 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
= 2306 5
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
imp 2305 2350
imp 2304 2351
imp 2352 89
imp 2345 2353
imp 2354 89
imp 2355 89
imp 2324 2356
imp 2357 89
imp 2358 89
imp 2323 2359
imp 2360 89
= 584 5
imp 2361 2362
imp 2322 2363
all 2364
all 2365
+ 1234 1
= 2367 51
imp 2368 89
all 2369
imp 2370 89
imp 2371 1335
= 762 0
imp 2373 1335
v n15
* 5 2375
s 2376
+ 2377 1
= 2378 273
imp 2379 89
all 2380
imp 2381 89
+ 278 2376
= 127 2383
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
imp 2382 2388
imp 2389 89
imp 266 2390
imp 1277 2391
all 2392
all 2393
imp 2394 1297
imp 2395 89
imp 2396 89
imp 247 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
= 1043 795
imp 2406 89
imp 2405 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
= 232 1234
imp 2413 89
all 2414
imp 2415 89
imp 2373 89
* 1234 1
= 2418 112
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
imp 2417 2423
imp 2416 2424
imp 2425 89
imp 2412 2426
imp 2427 89
imp 2428 89
imp 2374 2429
imp 2430 89
imp 2431 89
imp 2372 2432
imp 2433 89
imp 2371 1400
imp 2373 1400
imp 996 2391
all 2437
all 2438
imp 2439 1031
imp 2440 89
imp 2441 89
imp 247 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
= 64 795
imp 2451 89
imp 2450 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
= 2418 5
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
imp 2417 2462
imp 2416 2463
imp 2464 89
imp 2457 2465
imp 2466 89
imp 2467 89
imp 2436 2468
imp 2469 89
imp 2470 89
imp 2435 2471
imp 2472 89
imp 2473 1595
imp 2434 2474
all 2475
all 2476
all 2477
+ 1496 1
= 2479 51
imp 2480 89
all 2481
imp 2482 89
imp 2483 1335
v n16
* 5 2485
s 2486
+ 2487 1
= 2488 273
imp 2489 89
all 2490
imp 2491 89
+ 278 2486
= 127 2493
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
imp 2492 2498
imp 2499 89
imp 266 2500
imp 1277 2501
all 2502
all 2503
imp 2504 1297
imp 2505 89
imp 2506 89
imp 247 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2515 1528
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
= 232 1496
imp 2521 89
all 2522
imp 2523 89
* 1496 1
= 2525 112
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
imp 1538 2530
imp 2524 2531
imp 2532 89
imp 2520 2533
imp 2534 89
imp 2535 89
imp 1495 2536
imp 2537 89
imp 2538 89
imp 2484 2539
imp 2540 89
imp 2483 1400
imp 996 2501
all 2543
all 2544
imp 2545 1031
imp 2546 89
imp 2547 89
imp 247 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 2556 1573
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
= 2525 5
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
imp 1538 2566
imp 2524 2567
imp 2568 89
imp 2561 2569
imp 2570 89
imp 2571 89
imp 1557 2572
imp 2573 89
imp 2574 89
imp 2542 2575
imp 2576 89
imp 2577 1595
imp 2541 2578
all 2579
all 2580
all 2581
all 2582
spec 1602 267 1658
spec 2583 127 2584
spec 2478 112 2585
spec 2366 5 2586
spec 2233 17 2587
spec 2105 1 2588
mp 2011 2589 1658
mp 1985 2590 1658
mp 1988 1658 2591
intro 2592
gen 2593
mp 1987 1658 2594
intro 2595
dne 2596
mp 37 1658 2597
intro 2598
gen 2599
mp 1623 1658 2600
intro 2601
dne 2602
intro 2603
intro 2604
gen 2605
gen 2606
gen 2607
gen 2608
mp 1648 1972 2609
intro 2610
imp 1492 89
= 25 127
imp 2613 89
all 2614
imp 2615 89
= 1329 5
imp 2617 89
all 2618
imp 2619 89
= 8 267
imp 2621 89
all 2622
imp 2623 89
= 127 1
imp 2624 2625
imp 2620 2626
spec 214 112 1658
spec 2627 5 2628
= 59 584
imp 2630 89
all 2631
imp 2632 89
imp 1526 2633
all 2634
imp 2635 1314
imp 1314 2635
imp 2637 89
imp 2636 2638
imp 1571 1572
all 2640
imp 1876 1740
all 2642
= 59 591
imp 2644 89
all 2645
imp 2646 89
imp 2048 2647
all 2648
= 1329 112
imp 2650 89
all 2651
imp 2652 89
imp 2649 2653
imp 2653 2649
imp 2655 89
imp 2654 2656
imp 2657 89
imp 1891 2658
imp 2643 2659
imp 1747 2660
imp 1885 2661
imp 2208 1798
all 2663
= 59 762
imp 2665 89
all 2666
imp 2667 89
imp 2164 2668
all 2669
= 1488 17
imp 2671 89
all 2672
imp 2673 89
imp 2670 2674
imp 2674 2670
imp 2676 89
imp 2675 2677
imp 2678 89
imp 2218 2679
imp 2664 2680
imp 1805 2681
imp 2176 2682
all 2683
imp 2338 1265
all 2685
imp 2293 569
all 2687
= 1840 17
imp 2689 89
all 2690
imp 2691 89
imp 2688 2692
imp 2692 2688
imp 2694 89
imp 2693 2695
imp 2696 89
imp 2350 2697
imp 2686 2698
imp 1219 2699
imp 2304 2700
all 2701
all 2702
imp 2450 1265
all 2704
imp 2405 569
all 2706
imp 2707 1314
imp 1314 2707
imp 2709 89
imp 2708 2710
imp 2711 89
imp 2462 2712
imp 2705 2713
imp 1219 2714
imp 2416 2715
all 2716
all 2717
all 2718
spec 1327 267 1658
spec 2719 112 2720
spec 2703 127 2721
spec 2684 5 2722
spec 2662 1 2723
= 1840 5
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
= 7 591
imp 2730 89
all 2731
imp 2732 89
imp 2729 2733
spec 631 267 1658
spec 2734 51 2735
mp 2612 2736 1658
mp 1537 2724 2737
mp 1538 2738 1658
imp 1738 1218
imp 1876 1741
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 2094
imp 2746 89
imp 2747 89
imp 2740 2748
imp 2749 89
imp 2750 89
imp 1845 2751
imp 2752 89
imp 2753 2643
imp 2229 2664
all 2755
imp 2338 1403
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 1219 2350
imp 2304 2762
imp 2763 89
imp 2761 2764
imp 2765 89
imp 2766 89
imp 1402 2767
imp 2768 89
imp 2769 89
imp 2323 2770
imp 2771 89
imp 2772 2686
all 2773
all 2774
spec 1434 267 1658
spec 2775 127 2776
spec 2756 5 2777
spec 2754 1 2778
mp 1594 2779 1658
mp 2641 2739 2780
imp 2753 2093
imp 2229 2220
all 2783
imp 2772 2763
all 2785
all 2786
spec 1439 267 1658
spec 2787 127 2788
spec 2784 5 2789
spec 2782 1 2790
mp 1594 2791 1658
mp 1537 2792 2737
mp 1538 2793 1658
mp 1583 2781 2794
mp 2636 1658 1658
intro 2796
intro 2797
mp 2639 2795 2798
intro 2799
dne 2800
imp 2048 1741
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 2094
imp 2807 89
imp 2808 89
imp 2013 2809
imp 2810 89
imp 2811 89
imp 2012 2812
imp 2813 89
imp 2814 2649
imp 2208 2668
all 2816
imp 2229 2817
all 2818
imp 2338 569
all 2820
imp 2772 2821
all 2822
all 2823
spec 1446 267 1658
spec 2824 127 2825
spec 2819 112 2826
spec 2815 17 2827
mp 1555 2828 1658
mp 2635 2801 2829
mp 1314 2629 2830
imp 1571 2633
all 2832
imp 2833 2616
imp 2616 2833
imp 2835 89
imp 2834 2836
imp 1526 1527
all 2838
imp 2048 1740
all 2840
imp 1876 2647
all 2842
= 113 267
imp 2844 89
all 2845
imp 2846 89
imp 2843 2847
imp 2847 2843
imp 2849 89
imp 2848 2850
imp 2851 89
imp 1891 2852
imp 2841 2853
imp 1747 2854
imp 1885 2855
imp 1277 2133
all 2857
all 2858
imp 2859 1297
imp 2860 89
imp 2861 89
imp 247 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 2668
all 2871
imp 2872 1314
imp 1314 2872
imp 2874 89
imp 2873 2875
imp 2876 89
imp 2218 2877
imp 2664 2878
imp 1805 2879
imp 2176 2880
all 2881
imp 2017 2262
all 2883
all 2884
imp 2885 2037
imp 2886 89
imp 2887 89
imp 247 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2896 569
all 2897
= 1329 17
imp 2899 89
all 2900
imp 2901 89
imp 2898 2902
imp 2902 2898
imp 2904 89
imp 2903 2905
imp 2906 89
imp 2350 2907
imp 2686 2908
imp 1219 2909
imp 2304 2910
all 2911
all 2912
spec 2719 5 2720
spec 2913 127 2914
spec 2882 112 2915
spec 2856 17 2916
mp 1537 2917 2737
mp 1538 2918 1658
imp 2814 2841
spec 2756 112 2777
spec 2920 17 2921
mp 1555 2922 1658
mp 2839 2919 2923
imp 2814 2093
spec 2784 112 2789
spec 2925 17 2926
mp 1555 2927 1658
mp 1537 2928 2737
mp 1538 2929 1658
mp 1544 2924 2930
mp 2834 1658 1658
intro 2932
intro 2933
mp 2837 2931 2934
intro 2935
dne 2936
imp 2753 2843
spec 2819 5 2826
spec 2938 1 2939
mp 1594 2940 1658
mp 2833 2937 2941
mp 2616 2831 2942
mp 1595 1658 2943
intro 2944
= 1 17
imp 1571 1456
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 1466 1583
imp 1537 2952
imp 2953 89
imp 2951 2954
imp 2955 89
imp 2956 89
imp 1454 2957
imp 2958 89
imp 2959 89
imp 1556 2960
imp 2961 89
imp 1453 1218
imp 1876 1456
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 1466 1891
imp 1885 2969
imp 2970 89
imp 2968 2971
imp 2972 89
imp 2973 89
imp 2963 2974
imp 2975 89
imp 2976 89
imp 1845 2977
imp 2978 89
imp 2979 1218
imp 2208 1456
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 1466 2218
imp 2176 2986
imp 2987 89
imp 2985 2988
imp 2989 89
imp 2990 89
imp 1454 2991
imp 2992 89
imp 2993 89
imp 2194 2994
imp 2995 89
imp 2996 1400
all 2997
spec 1481 267 1658
spec 2998 5 2999
spec 2980 1 3000
imp 191 1218
= 1364 5
imp 3003 89
imp 1876 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
= 1886 17
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
imp 192 3014
imp 1885 3015
imp 3016 89
imp 3009 3017
imp 3018 89
imp 3019 89
imp 3002 3020
imp 3021 89
imp 3022 89
imp 1845 3023
imp 3024 89
subst 3025 127 0 1658 1658
mp 2962 3001 3026
refl 5
law 3028
subst 2946 5 0 3027 3029
imp 1453 1335
= 1043 0
imp 3032 89
imp 1526 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 1466 1544
imp 1537 3039
imp 3040 89
imp 3038 3041
imp 3042 89
imp 3043 89
imp 3031 3044
imp 3045 89
imp 3046 89
imp 1493 3047
imp 3048 89
imp 1453 1494
imp 2048 1456
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 2971
imp 3056 89
imp 3057 89
imp 3050 3058
imp 3059 89
imp 3060 89
imp 2012 3061
imp 3062 89
imp 3063 1494
spec 2998 112 2999
spec 3064 17 3065
imp 191 1494
= 2165 5
imp 3068 89
imp 2048 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
= 1886 127
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
imp 192 3079
imp 1885 3080
imp 3081 89
imp 3074 3082
imp 3083 89
imp 3084 89
imp 3067 3085
imp 3086 89
imp 3087 89
imp 2012 3088
imp 3089 89
subst 3090 127 0 1658 1658
mp 3049 3066 3091
subst 2625 0 5 3030 3092
mp 1595 1658 3093
intro 3094
mp 1538 2945 3095
intro 3096
dne 3097
mp 1595 1658 3098
intro 3099
imp 2753 1845
imp 2229 2194
all 3102
imp 2772 2323
all 3104
all 3105
spec 1486 267 1658
spec 3106 127 3107
spec 3103 5 3108
spec 3101 1 3109
mp 1594 3110 1658
mp 1492 3111 1658
subst 2946 5 0 3112 3029
imp 2814 2012
spec 3103 112 3108
spec 3114 17 3115
mp 1555 3116 1658
mp 1492 3117 1658
subst 2625 0 5 3113 3118
mp 1595 1658 3119
intro 3120
mp 2612 3100 3121
intro 3122
dne 3123
intro 3124
intro 3125
gen 3126
gen 3127
gen 3128
gen 3129
gen 3130
gen 3131
mp 1603 2611 3132
intro 3133
mp 1399 1658 1658
intro 3135
mp 1420 1658 1658
intro 3137
intro 3138
mp 1422 1658 3139
intro 3140
dne 3141
mp 1420 3136 3142
intro 3143
mp 1408 1658 1658
intro 3145
intro 3146
mp 1422 1658 3147
intro 3148
dne 3149
mp 1408 3144 3150
intro 3151
mp 1423 1658 1658
intro 3153
intro 3154
mp 1425 1658 3155
intro 3156
dne 3157
mp 1423 3152 3158
intro 3159
mp 1402 1658 1658
intro 3161
intro 3162
mp 1425 1658 3163
intro 3164
dne 3165
mp 1402 3160 3166
intro 3167
mp 1426 1658 1658
intro 3169
intro 3170
mp 1428 1658 3171
intro 3172
dne 3173
mp 1426 3168 3174
intro 3175
mp 1401 1658 1658
intro 3177
intro 3178
mp 1428 1658 3179
intro 3180
dne 3181
mp 1401 3176 3182
intro 3183
mp 1429 3184 1658
intro 3185
intro 3186
gen 3187
gen 3188
gen 3189
gen 3190
mp 1487 3134 3191
intro 3192
refl 0
law 3194
mp 1453 1658 3195
intro 3196
mp 1469 1658 1658
intro 3198
intro 3199
mp 1471 1658 3200
intro 3201
dne 3202
mp 1469 3197 3203
intro 3204
mp 1461 1658 1658
intro 3206
intro 3207
mp 1471 1658 3208
intro 3209
dne 3210
mp 1461 3205 3211
intro 3212
mp 1472 1658 1658
intro 3214
intro 3215
mp 1474 1658 3216
intro 3217
dne 3218
mp 1472 3213 3219
intro 3220
mp 1454 1658 1658
intro 3222
intro 3223
mp 1474 1658 3224
intro 3225
dne 3226
mp 1454 3221 3227
intro 3228
mp 1475 1658 1658
intro 3230
intro 3231
mp 1477 1658 3232
intro 3233
dne 3234
mp 1475 3229 3235
intro 3236
mp 1452 1658 1658
intro 3238
intro 3239
mp 1477 1658 3240
intro 3241
dne 3242
mp 1452 3237 3243
intro 3244
mp 1478 3245 1658
intro 3246
gen 3247
gen 3248
gen 3249
mp 1482 3193 3250
intro 3251
spec 567 5 1658
imp 1363 1365
imp 1555 3254
= 1364 584
imp 3256 89
imp 2048 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 1747 3014
imp 1885 3263
imp 3264 89
imp 3262 3265
imp 3266 89
imp 3267 89
imp 2013 3268
imp 3269 89
imp 3270 89
imp 2012 3271
imp 3272 89
imp 1526 1572
imp 3273 3274
all 3275
imp 2110 1218
imp 1165 2133
all 3278
all 3279
imp 3280 1352
imp 3281 89
imp 3282 89
imp 247 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
= 1364 591
imp 3292 89
imp 3291 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
= 2177 17
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
imp 1805 3303
imp 2176 3304
imp 3305 89
imp 3298 3306
imp 3307 89
imp 3308 89
imp 1783 3309
imp 3310 89
imp 3311 89
imp 3277 3312
imp 3313 89
imp 1920 1740
imp 3314 3315
all 3316
all 3317
imp 2238 1218
imp 1165 2262
all 3320
all 3321
imp 3322 1352
imp 3323 89
imp 3324 89
imp 247 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 1366
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
= 2306 17
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
imp 1372 3343
imp 2304 3344
imp 3345 89
imp 3338 3346
imp 3347 89
imp 3348 89
imp 1336 3349
imp 3350 89
imp 3351 89
imp 3319 3352
imp 3353 89
imp 2208 1265
imp 3354 3355
all 3356
all 3357
all 3358
spec 1394 127 1658
spec 3359 112 3360
spec 3318 17 3361
spec 3276 5 3362
spec 3255 1 3363
mp 1388 3364 1658
mp 1209 3365 1658
mp 1265 3253 3366
intro 3367
intro 3368
gen 3369
intro 3370
gen 3371
gen 3372
gen 3373
gen 3374
mp 1447 3252 3375
intro 3376
mp 1412 1658 1658
mp 1219 3378 1658
intro 3379
mp 1420 3380 3142
intro 3381
mp 1408 3382 3150
intro 3383
mp 1423 3384 3158
intro 3385
mp 1402 3386 3166
intro 3387
mp 1426 3388 3174
intro 3389
mp 1401 3390 3182
intro 3391
mp 1429 3392 1658
intro 3393
intro 3394
intro 3395
gen 3396
gen 3397
gen 3398
gen 3399
mp 1440 3377 3400
intro 3401
intro 3366
gen 3403
intro 3404
gen 3405
gen 3406
gen 3407
gen 3408
mp 1435 3402 3409
intro 3410
* 5 17
= 3412 127
imp 1339 1184
imp 3414 89
imp 3415 89
imp 247 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
= 634 1283
imp 3425 89
all 3426
imp 3427 89
+ 1288 127
= 17 3429
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
imp 3428 3434
imp 3435 89
imp 3436 89
imp 1515 3437
imp 3438 89
imp 3439 89
imp 247 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
imp 1526 104
imp 3448 3449
= 634 2023
imp 3451 89
all 3452
imp 3453 89
+ 2028 127
= 17 3455
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
imp 3454 3460
imp 3461 89
imp 3462 89
imp 2020 3463
imp 3464 89
imp 3465 89
imp 247 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 2048 104
imp 3474 3475
all 3476
imp 2197 1067
imp 3478 89
imp 3479 89
imp 247 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 2208 104
imp 3488 3489
all 3490
all 3491
spec 1083 267 1658
spec 3492 112 3493
spec 3477 1 3494
spec 3450 5 3495
mp 1363 3496 1658
mp 3424 3497 1658
subst 1527 1 5 3498 1658
intro 3499
mp 1365 1658 1658
intro 3501
intro 3502
mp 1367 1658 3503
intro 3504
dne 3505
mp 1365 3500 3506
intro 3507
mp 1363 1658 1658
intro 3509
intro 3510
mp 1367 1658 3511
intro 3512
dne 3513
mp 1363 3508 3514
intro 3515
mp 1368 3516 1658
mp 3413 1658 3517
intro 3518
gen 3519
mp 1370 1658 3520
intro 3521
dne 3522
intro 3523
mp 1379 1658 1658
intro 3525
intro 3526
mp 1381 1658 3527
intro 3528
dne 3529
mp 1379 3524 3530
intro 3531
mp 1371 1658 1658
intro 3533
intro 3534
mp 1381 1658 3535
intro 3536
dne 3537
mp 1371 3532 3538
intro 3539
mp 1382 1658 1658
intro 3541
intro 3542
mp 1384 1658 3543
intro 3544
dne 3545
mp 1382 3540 3546
intro 3547
mp 1336 1658 1658
intro 3549
intro 3550
mp 1384 1658 3551
intro 3552
dne 3553
mp 1336 3548 3554
intro 3555
mp 1385 1658 1658
intro 3557
intro 3558
mp 1387 1658 3559
intro 3560
dne 3561
mp 1385 3556 3562
intro 3563
mp 1334 1658 1658
intro 3565
intro 3566
mp 1387 1658 3567
intro 3568
dne 3569
mp 1334 3564 3570
intro 3571
mp 1388 3572 1658
intro 3573
intro 3574
gen 3575
gen 3576
gen 3577
gen 3578
gen 3579
mp 1395 3411 3580
intro 3581
imp 1264 89
all 3583
imp 755 1512
all 3585
all 3586
imp 3587 849
imp 3588 89
imp 3589 89
imp 247 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
spec 907 127 1658
spec 3601 5 3602
imp 2017 1512
all 3604
all 3605
imp 3606 2037
imp 3607 89
imp 3608 89
imp 247 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
all 3618
imp 755 1862
all 3620
all 3621
imp 3622 849
imp 3623 89
imp 3624 89
imp 247 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
spec 907 267 1658
spec 3636 127 3637
* 17 591
* 3639 1
= 3640 267
imp 3641 89
all 3642
imp 3643 89
* 17 112
= 3640 3645
imp 3646 89
all 3647
imp 3648 89
imp 1400 89
* 112 762
* 3651 1
= 3652 148
imp 3653 89
all 3654
imp 3655 89
imp 3656 2217
imp 1219 3657
* 146 1
* 127 5
= 3659 3660
imp 3661 89
all 3662
imp 3663 89
imp 3664 912
imp 1372 3665
all 3666
spec 1228 5 1658
spec 3667 584 3668
spec 3658 17 3669
= 267 1
subst 2946 5 0 1658 3029
spec 49 17 1658
subst 3032 0 5 3672 3673
= 1 3645
refl 3412
law 3676
subst 3675 3412 127 1658 3677
subst 3671 3412 0 3674 3678
mp 1494 1658 3679
intro 3680
mp 3650 3670 3681
= 3652 5
imp 3683 89
all 3684
imp 3685 89
subst 3686 127 3412 3678 1658
mp 3649 3682 3687
mp 2059 1658 3688
intro 3689
= 3640 5
imp 3691 89
all 3692
imp 3693 89
= 3652 17
imp 3695 89
all 3696
imp 3697 89
imp 912 3686
imp 3698 3699
* 127 795
* 3701 1
= 3702 17
imp 3703 89
all 3704
imp 3705 89
= 3702 5
imp 3707 89
all 3708
imp 3709 89
imp 912 3710
imp 3706 3711
all 3712
spec 920 922 1658
spec 3713 1 3714
spec 3700 127 3715
= 169 2021
imp 3717 89
all 3718
imp 3719 89
imp 3720 1512
all 3721
all 3722
s 3701
+ 3724 1
s 861
* 3726 5
s 3727
= 3725 3728
imp 3729 89
all 3730
imp 3731 89
* 1 3728
+ 3733 3701
= 17 3734
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
imp 3732 3739
imp 3740 89
imp 3741 89
imp 3723 3742
imp 3743 89
imp 3744 89
imp 247 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
= 634 584
imp 3754 89
all 3755
imp 3756 89
+ 635 1
= 3758 591
imp 3759 89
all 3760
imp 3761 89
= 169 2137
imp 3763 89
all 3764
imp 3765 89
imp 3766 1862
all 3767
all 3768
* 267 1234
s 3770
+ 3771 1
s 1281
* 3773 5
s 3774
= 3772 3775
imp 3776 89
all 3777
imp 3778 89
* 1 3775
+ 3780 3770
= 17 3781
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
imp 3779 3786
imp 3787 89
imp 3788 89
imp 3769 3789
imp 3790 89
imp 3791 89
imp 247 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 2116 1862
all 3801
all 3802
imp 3803 2153
imp 3804 89
imp 3805 89
imp 247 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3814 3686
imp 3800 3815
imp 3762 3816
+ 861 1
= 3818 762
imp 3819 89
all 3820
imp 3821 89
= 169 2266
imp 3823 89
all 3824
imp 3825 89
imp 3826 2133
all 3827
all 3828
s 2021
* 3830 5
s 3831
= 634 3832
imp 3833 89
all 3834
imp 3835 89
* 1 3832
+ 3837 127
= 17 3838
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
imp 3836 3843
imp 3844 89
imp 3845 89
imp 3829 3846
imp 3847 89
imp 3848 89
imp 247 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 2245 2133
all 3858
all 3859
imp 3860 2282
imp 3861 89
imp 3862 89
imp 247 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3871 912
imp 3857 3872
imp 3822 3873
all 3874
+ 1281 1
= 3876 112
imp 3877 89
all 3878
imp 3879 89
s 1496
= 169 3881
imp 3882 89
all 3883
imp 3884 89
imp 3885 2262
all 3886
all 3887
s 2137
* 3889 5
s 3890
= 634 3891
imp 3892 89
all 3893
imp 3894 89
* 1 3891
+ 3896 127
= 17 3897
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
imp 3895 3902
imp 3903 89
imp 3904 89
imp 3888 3905
imp 3906 89
imp 3907 89
imp 247 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 2338 912
imp 3916 3917
imp 3880 3918
all 3919
all 3920
imp 1165 2391
all 3922
all 3923
imp 3924 1184
imp 3925 89
imp 3926 89
imp 247 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 2450 912
imp 3935 3936
imp 132 3937
all 3938
all 3939
all 3940
spec 1216 584 1658
spec 3941 371 3942
spec 3921 267 3943
spec 3875 922 3944
spec 3817 1 3945
= 1488 127
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
spec 2734 112 2735
mp 3951 3952 1658
mp 3757 3946 3953
imp 1786 1184
imp 3955 89
imp 3956 89
imp 247 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
* 112 1234
s 3966
+ 3967 1
= 3968 3775
imp 3969 89
all 3970
imp 3971 89
+ 3780 3966
= 17 3973
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 3972 3978
imp 3979 89
imp 3980 89
imp 3769 3981
imp 3982 89
imp 3983 89
imp 247 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 2086 3992
imp 755 2133
all 3994
all 3995
imp 3996 849
imp 3997 89
imp 3998 89
imp 247 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 865 2133
all 4008
all 4009
* 112 1496
s 4011
+ 4012 1
= 4013 874
imp 4014 89
all 4015
imp 4016 89
+ 879 4011
= 17 4018
imp 4019 89
all 4020
imp 4021 89
imp 4022 89
imp 4017 4023
imp 4024 89
imp 4025 89
imp 4010 4026
imp 4027 89
imp 4028 89
imp 247 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4007 4037
all 4038
spec 902 584 1658
spec 4039 112 4040
spec 3993 5 4041
mp 3965 4042 1658
mp 3753 3954 4043
mp 3617 4044 1658
mp 3694 3716 4045
imp 3814 2633
spec 4047 1 1658
mp 3617 4048 1658
mp 440 4046 4049
mp 3644 3690 4050
intro 4051
imp 2086 1527
spec 4053 5 1658
mp 3965 4054 1658
mp 3413 4052 4055
mp 89 1658 4056
intro 4057
gen 4058
mp 3619 3638 4059
intro 4060
dne 4061
mp 89 1658 4062
intro 4063
gen 4064
mp 3584 3603 4065
intro 4066
dne 4067
intro 4068
dne 4069
intro 4070
mp 1315 1658 4071
imp 1797 89
all 4073
spec 3636 17 3637
= 70 267
imp 4076 89
all 4077
imp 4078 89
= 1413 17
imp 4080 89
all 4081
imp 4082 89
imp 912 1417
imp 4083 4084
all 4085
spec 920 5 1658
spec 4086 1 4087
spec 918 127 4088
imp 3606 3463
imp 4090 89
imp 4091 89
imp 247 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
= 1840 267
imp 4101 89
all 4102
imp 4103 89
= 3758 2139
imp 4105 89
all 4106
imp 4107 89
+ 2144 267
= 17 4109
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
imp 4108 4114
imp 4115 89
imp 4116 89
imp 3803 4117
imp 4118 89
imp 4119 89
imp 247 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 2086 916
imp 4128 4129
imp 4104 4130
= 2106 584
imp 4132 89
all 4133
imp 4134 89
= 634 2268
imp 4136 89
all 4137
imp 4138 89
+ 2273 127
= 17 4140
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
imp 4139 4145
imp 4146 89
imp 4147 89
imp 3860 4148
imp 4149 89
imp 4150 89
imp 247 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 2017 2133
all 4160
all 4161
imp 4162 2037
imp 4163 89
imp 4164 89
imp 247 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 912
imp 4159 4174
imp 4135 4175
all 4176
= 2234 112
imp 4178 89
all 4179
imp 4180 89
= 169 2117
imp 4182 89
all 4183
imp 4184 89
imp 4185 2262
all 4186
all 4187
* 3881 5
s 4189
= 634 4190
imp 4191 89
all 4192
imp 4193 89
* 1 4190
+ 4195 127
= 17 4196
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
imp 4194 4201
imp 4202 89
imp 4203 89
imp 4188 4204
imp 4205 89
imp 4206 89
imp 247 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 3917
imp 4181 4216
all 4217
all 4218
spec 3941 267 3942
spec 4219 112 4220
spec 4177 5 4221
spec 4131 1 4222
mp 3950 4223 1658
mp 4100 4224 1658
mp 1797 4225 1658
mp 912 4089 4226
spec 438 17 1658
spec 4053 1 1658
mp 1797 4229 1658
mp 1365 4228 4230
intro 4231
mp 440 4227 4232
mp 4079 1658 4233
intro 4234
gen 4235
mp 4074 4075 4236
intro 4237
dne 4238
intro 4239
gen 4240
intro 4241
mp 1316 4072 4242
intro 4243
intro 4244
intro 4245
intro 4246
intro 4247
gen 4248
gen 4249
gen 4250
gen 4251
gen 4252
mp 1328 3582 4253
intro 4254
spec 328 1 1658
= 127 193
imp 4257 89
all 4258
spec 198 112 1658
mp 1372 4260 1658
= 148 17
* 148 193
= 4263 220
* 146 193
* 112 193
= 4265 4266
= 146 112
imp 4267 4268
* 1123 193
= 4270 221
= 1123 5
imp 4271 4272
all 4273
spec 229 148 1658
spec 4274 17 4275
spec 4269 1 4276
= 3659 326
* 146 267
= 4279 1
* 127 112
* 4281 5
* 17 127
* 267 127
* 4284 17
= 4285 1
* 1 267
= 1268 4287
spec 66 127 1658
spec 4288 17 4289
subst 4286 146 4283 4290 1658
* 112 127
* 5 4292
= 1 4285
* 4292 5
* 127 267
* 4296 17
= 4297 1
* 5 127
* 112 4299
* 17 267
* 127 4301
= 4302 1
* 5 112
* 4304 127
* 4283 1
* 17 1413
= 4306 4307
* 148 1
* 112 59
= 4309 4310
all 4311
spec 86 5 1658
spec 4312 112 4313
spec 4308 127 4314
* 148 127
= 4279 4287
= 1413 2165
spec 66 112 1658
spec 4318 5 4319
refl 4316
law 4321
subst 4317 148 4304 4320 4322
= 1 4279
* 127 70
= 3659 4325
* 267 5
* 4327 1
* 267 59
= 4328 4329
all 4330
spec 86 112 1658
spec 4331 5 4332
spec 4326 127 4333
subst 4324 4316 4300 4334 4322
subst 4303 4316 4305 4323 4335
subst 4303 4305 4293 4315 4336
* 112 3660
* 267 17
* 127 4339
= 4340 1413
spec 4288 5 4289
refl 4338
law 4343
subst 4341 3660 4299 4342 4344
* 4296 1
* 127 1268
= 4346 4347
spec 4331 127 4332
spec 4348 5 4349
subst 4298 4338 4300 4345 4350
subst 4298 4300 4293 4337 4351
= 4285 1364
spec 4288 112 4289
refl 4282
law 4355
subst 4353 4281 4292 4354 4356
subst 4286 4295 4293 4352 4357
subst 4294 4282 4293 4358 4356
subst 4280 4305 4293 4315 4323
subst 4280 4293 4282 4359 4360
subst 4280 4282 4283 4291 4361
subst 4278 127 193 1658 4362
mp 4264 4277 4363
mp 4262 1658 4364
intro 4365
gen 4366
mp 4259 4261 4367
intro 4368
dne 4369
mp 909 4256 4370
intro 4371
mp 330 1658 4372
intro 4373
gen 4374
mp 1223 1658 4375
intro 4376
dne 4377
intro 4378
intro 4379
gen 4380
gen 4381
gen 4382
mp 1229 4255 4383
intro 4384
spec 3636 1 3637
= 1413 112
imp 4387 89
all 4388
imp 4389 89
= 3758 1283
imp 4391 89
all 4392
imp 4393 89
+ 1288 267
= 17 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4394 4400
imp 4401 89
imp 4402 89
imp 1515 4403
imp 4404 89
imp 4405 89
imp 247 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
* 584 112
s 4415
+ 4416 1
= 4417 1283
imp 4418 89
all 4419
imp 4420 89
+ 1288 4415
= 17 4422
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
imp 4421 4427
imp 4428 89
imp 4429 89
imp 1515 4430
imp 4431 89
imp 4432 89
imp 247 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
* 591 127
s 4442
+ 4443 1
= 4444 2023
imp 4445 89
all 4446
imp 4447 89
+ 2028 4442
= 17 4449
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
imp 4448 4454
imp 4455 89
imp 4456 89
imp 2020 4457
imp 4458 89
imp 4459 89
imp 247 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
= 3660 1
imp 2048 4469
imp 4468 4470
= 634 2139
imp 4472 89
all 4473
imp 4474 89
+ 2144 127
= 17 4476
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
imp 4475 4481
imp 4482 89
imp 4483 89
imp 2136 4484
imp 4485 89
imp 4486 89
imp 247 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 2164 104
imp 4495 4496
all 4497
imp 2327 1067
imp 4499 89
imp 4500 89
imp 247 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 2338 104
imp 4509 4510
all 4511
all 4512
spec 1083 584 1658
spec 4513 127 4514
spec 4498 326 4515
spec 4471 17 4516
imp 583 1862
all 4518
all 4519
* 371 5
s 4521
= 4444 4522
imp 4523 89
all 4524
imp 4525 89
* 1 4522
+ 4527 4442
= 17 4528
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
imp 4526 4533
imp 4534 89
imp 4535 89
imp 4520 4536
imp 4537 89
imp 4538 89
imp 247 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
+ 1496 591
= 169 4548
imp 4549 89
all 4550
imp 4551 89
imp 4552 1862
all 4553
all 4554
* 591 112
s 4556
+ 4557 1
+ 795 267
s 4559
* 4560 5
s 4561
= 4558 4562
imp 4563 89
all 4564
imp 4565 89
* 1 4562
+ 4567 4556
= 17 4568
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
imp 4566 4573
imp 4574 89
imp 4575 89
imp 4555 4576
imp 4577 89
imp 4578 89
imp 247 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 1920 4587
+ 1846 584
= 169 4589
imp 4590 89
all 4591
imp 4592 89
imp 4593 2133
all 4594
all 4595
* 762 112
s 4597
+ 4598 1
+ 1234 127
s 4600
* 4601 5
s 4602
= 4599 4603
imp 4604 89
all 4605
imp 4606 89
* 1 4603
+ 4608 4597
= 17 4609
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
imp 4607 4614
imp 4615 89
imp 4616 89
imp 4596 4617
imp 4618 89
imp 4619 89
imp 247 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4007 4628
all 4629
= 3818 2023
imp 4631 89
all 4632
imp 4633 89
+ 2028 584
= 17 4635
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
imp 4634 4640
imp 4641 89
imp 4642 89
imp 3606 4643
imp 4644 89
imp 4645 89
imp 247 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 755 2262
all 4655
all 4656
imp 4657 849
imp 4658 89
imp 4659 89
imp 247 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
+ 2117 584
= 169 4669
imp 4670 89
all 4671
imp 4672 89
imp 4673 2262
all 4674
all 4675
+ 1496 127
s 4677
* 4678 5
s 4679
= 1125 4680
imp 4681 89
all 4682
imp 4683 89
* 1 4680
+ 4685 1123
= 17 4686
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
imp 4684 4691
imp 4692 89
imp 4693 89
imp 4676 4694
imp 4695 89
imp 4696 89
imp 247 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 4668 4705
all 4706
all 4707
imp 3814 4708
imp 755 2391
all 4710
all 4711
imp 4712 849
imp 4713 89
imp 4714 89
imp 247 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 1119 2391
all 4724
all 4725
imp 4726 1143
imp 4727 89
imp 4728 89
imp 247 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4723 4737
all 4738
all 4739
imp 4007 4740
all 4741
spec 1160 584 1658
spec 4742 267 4743
spec 4709 112 4744
mp 4654 4745 1658
spec 4630 5 4746
spec 4588 1 4747
mp 3598 4748 1658
subst 4547 547 127 1658 4749
mp 4441 4517 4750
mp 4414 4751 1658
= 326 326
= 1413 3660
imp 4754 89
spec 4755 1 1658
refl 326
law 4757
mp 4753 4756 4758
intro 4759
subst 1272 326 17 4752 4760
mp 4390 1658 4761
intro 4762
gen 4763
mp 3600 4386 4764
intro 4765
dne 4766
mp 330 1658 4767
intro 4768
gen 4769
mp 131 1658 4770
intro 4771
dne 4772
intro 4773
intro 4774
intro 4775
gen 4776
gen 4777
gen 4778
gen 4779
gen 4780
mp 1217 4385 4781
intro 4782
imp 865 1100
all 4784
all 4785
imp 4786 981
imp 4787 89
imp 4788 89
imp 247 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
+ 762 861
= 169 4798
imp 4799 89
all 4800
imp 4801 89
imp 4802 1100
all 4803
all 4804
+ 584 633
s 4806
* 4807 5
s 4808
= 1125 4809
imp 4810 89
all 4811
imp 4812 89
* 1 4809
+ 4814 1123
= 17 4815
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
imp 4813 4820
imp 4821 89
imp 4822 89
imp 4805 4823
imp 4824 89
imp 4825 89
imp 247 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4797 4834
all 4835
imp 1156 4836
all 4837
imp 251 1012
all 4839
all 4840
imp 4841 953
imp 4842 89
imp 4843 89
imp 247 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
+ 591 0
= 169 4853
imp 4854 89
all 4855
imp 4856 89
imp 4857 1012
all 4858
all 4859
s 4281
+ 4861 1
+ 267 0
s 4863
* 4864 5
s 4865
= 4862 4866
imp 4867 89
all 4868
imp 4869 89
* 1 4866
+ 4871 4281
= 17 4872
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
imp 4870 4877
imp 4878 89
imp 4879 89
imp 4860 4880
imp 4881 89
imp 4882 89
imp 247 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
imp 4852 4891
all 4892
ind 1156
+ 762 0
= 169 4895
imp 4896 89
all 4897
imp 4898 89
imp 4899 1100
all 4900
all 4901
+ 584 0
s 4903
* 4904 5
s 4905
= 737 4906
imp 4907 89
all 4908
imp 4909 89
* 1 4906
+ 4911 112
= 17 4912
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
imp 4910 4917
imp 4918 89
imp 4919 89
imp 4902 4920
imp 4921 89
imp 4922 89
imp 247 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
= 1 69
= 70 17
imp 251 1100
all 4934
all 4935
imp 4936 953
imp 4937 89
imp 4938 89
imp 247 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 4947 965
spec 967 112 1658
spec 4948 1 4949
mp 4852 4950 1658
subst 1660 1 51 4951 1692
spec 53 5 1658
subst 4933 51 1 4952 4953
refl 59
law 4955
subst 4932 59 5 4954 4956
imp 583 1100
all 4958
all 4959
= 3758 4522
imp 4961 89
all 4962
imp 4963 89
+ 4527 267
= 17 4965
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
imp 4964 4970
imp 4971 89
imp 4972 89
imp 4960 4973
imp 4974 89
imp 4975 89
imp 247 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
+ 17 0
+ 112 0
= 1 4986
add0 17
law 4988
refl 4985
law 4990
subst 4987 4985 17 4989 4991
subst 4984 17 4985 4992 1658
subst 4931 5 59 4957 4993
intro 4994
gen 4995
mp 4893 4894 4996
= 5 4287
imp 4998 89
imp 1264 4999
imp 5000 89
imp 5001 89
all 5002
= 169 1281
imp 5004 89
all 5005
imp 5006 89
imp 5007 1250
all 5008
all 5009
s 635
* 5011 5
s 5012
= 737 5013
imp 5014 89
all 5015
imp 5016 89
* 1 5013
+ 5018 112
= 17 5019
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
imp 5017 5024
imp 5025 89
imp 5026 89
imp 5010 5027
imp 5028 89
imp 5029 89
imp 247 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
* 1 584
= 5 5039
imp 5040 89
imp 1797 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 5038 5046
imp 865 1512
all 5048
all 5049
imp 5050 981
imp 5051 89
imp 5052 89
imp 247 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
* 1 591
= 5 5062
imp 5063 89
imp 1920 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5061 5069
all 5070
spec 1053 127 1658
spec 5071 5 5072
spec 5047 1 5073
mp 4797 5074 1658
+ 795 1281
= 169 5076
imp 5077 89
all 5078
imp 5079 89
imp 5080 1250
all 5081
all 5082
* 584 127
s 5084
+ 5085 1
+ 591 635
s 5087
* 5088 5
s 5089
= 5086 5090
imp 5091 89
all 5092
imp 5093 89
* 1 5090
+ 5095 5084
= 17 5096
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
imp 5094 5101
imp 5102 89
imp 5103 89
imp 5083 5104
imp 5105 89
imp 5106 89
imp 247 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
+ 1234 2021
= 169 5116
imp 5117 89
all 5118
imp 5119 89
imp 5120 1512
all 5121
all 5122
s 4798
* 5124 5
s 5125
= 737 5126
imp 5127 89
all 5128
imp 5129 89
* 1 5126
+ 5131 112
= 17 5132
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 5130 5137
imp 5138 89
imp 5139 89
imp 5123 5140
imp 5141 89
imp 5142 89
imp 247 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
* 326 267
* 3660 584
= 5153 1
* 112 4287
* 127 922
= 5156 1413
subst 2946 5 4287 1658 3029
refl 5155
law 5159
subst 5157 4287 5 5158 5160
* 1 869
= 1 5156
= 5156 1
* 1043 267
* 4299 1
* 5 1413
= 5166 5167
spec 86 1 1658
spec 85 112 5169
spec 5168 267 5170
= 5153 5039
spec 4318 1 4319
refl 5152
law 5174
subst 5172 326 1043 5173 5175
= 1 5153
* 3660 1
* 127 59
= 5178 5179
spec 4331 1 4332
spec 5180 267 5181
subst 5177 5152 5155 5182 5175
subst 5164 5152 5165 5176 5183
subst 5164 5165 5162 5171 5184
subst 5163 5155 5162 5185 5160
subst 5154 5165 5162 5171 5176
subst 5154 5162 5155 5186 5187
subst 5154 5155 148 5161 5188
imp 583 1512
all 5190
all 5191
* 4442 795
s 5193
+ 5194 1
= 5195 4522
imp 5196 89
all 5197
imp 5198 89
+ 4527 5193
= 17 5200
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 5199 5205
imp 5206 89
imp 5207 89
imp 5192 5208
imp 5209 89
imp 5210 89
imp 247 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
s 133
+ 127 168
+ 267 112
s 5222
= 5223 1
+ 17 127
+ 51 5225
+ 267 371
= 1 5227
= 5227 1
+ 51 17
+ 127 5230
+ 51 112
+ 267 5232
= 5233 1
+ 51 133
+ 51 5222
= 5236 304
+ 1 267
= 1329 5238
spec 15 127 1658
spec 5239 17 5240
refl 5235
law 5242
subst 5237 133 5225 5241 5243
+ 267 304
+ 51 1329
= 5245 5246
+ 584 8
+ 5 1488
= 5248 5249
all 5250
spec 34 127 1658
spec 5251 51 5252
spec 5247 17 5253
subst 5234 5235 5226 5244 5254
= 5227 1329
= 371 1
+ 17 51
+ 1 112
= 113 5259
spec 15 17 1658
spec 5260 51 5261
+ 112 51
= 1 5263
= 5263 1
s 4985
s 4986
= 5267 193
refl 5266
law 5269
subst 5268 4985 17 4989 5270
addS 17 0
law 5272
subst 5265 5266 168 5271 5273
refl 5258
law 5275
subst 5264 5258 168 5274 5276
subst 5257 5258 5230 5262 5277
refl 5221
law 5279
subst 5256 168 5230 5278 5280
subst 5229 5231 5226 5255 5281
subst 5228 5221 5226 5282 5280
+ 5225 51
+ 112 267
+ 5285 51
= 5286 1
+ 51 127
+ 17 5288
+ 112 304
+ 51 113
= 5290 5291
+ 127 8
+ 5 128
= 5293 5294
all 5295
spec 34 17 1658
spec 5296 51 5297
spec 5292 127 5298
+ 127 51
+ 17 5300
+ 267 51
+ 112 5302
= 5303 113
spec 5239 51 5240
refl 5301
law 5306
subst 5304 5300 5288 5305 5307
+ 5285 1
+ 112 1329
= 5309 5310
+ 127 5
+ 5312 1
= 5313 5293
all 5314
spec 23 17 1658
spec 5315 127 5316
spec 5311 51 5317
subst 5287 5301 5289 5308 5318
subst 5287 5289 5226 5299 5319
s 5225
= 1 5286
+ 5225 0
s 5323
+ 5285 0
s 5325
= 5326 193
add0 5225
law 5328
refl 5324
law 5330
subst 5327 5323 5225 5329 5331
addS 5225 0
law 5333
subst 5287 5324 5321 5332 5334
refl 5284
law 5336
subst 5322 5284 5321 5335 5337
= 5223 193
refl 5220
law 5340
subst 5339 133 5225 5241 5341
subst 5224 5321 5284 5338 5342
subst 5224 5284 5226 5320 5343
subst 5224 5226 5221 5283 5344
+ 795 591
= 169 5346
imp 5347 89
all 5348
imp 5349 89
imp 5350 1250
all 5351
all 5352
+ 591 267
s 5354
* 5355 5
s 5356
= 4417 5357
imp 5358 89
all 5359
imp 5360 89
* 1 5357
+ 5362 4415
= 17 5363
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
imp 5361 5368
imp 5369 89
imp 5370 89
imp 5353 5371
imp 5372 89
imp 5373 89
imp 247 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
+ 1234 762
= 169 5383
imp 5384 89
all 5385
imp 5386 89
imp 5387 1512
all 5388
all 5389
s 1115
* 5391 5
s 5392
= 737 5393
imp 5394 89
all 5395
imp 5396 89
* 1 5393
+ 5398 112
= 17 5399
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
imp 5397 5404
imp 5405 89
imp 5406 89
imp 5390 5407
imp 5408 89
imp 5409 89
imp 247 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
s 5383
= 169 5419
imp 5420 89
all 5421
imp 5422 89
imp 5423 1512
all 5424
all 5425
* 112 795
s 5427
+ 5428 1
s 5391
* 5430 5
s 5431
= 5429 5432
imp 5433 89
all 5434
imp 5435 89
* 1 5432
+ 5437 5427
= 17 5438
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
imp 5436 5443
imp 5444 89
imp 5445 89
imp 5426 5446
imp 5447 89
imp 5448 89
imp 247 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 5418 5457
imp 865 1862
all 5459
all 5460
= 3968 874
imp 5462 89
all 5463
imp 5464 89
+ 879 3966
= 17 5466
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
imp 5465 5471
imp 5472 89
imp 5473 89
imp 5461 5474
imp 5475 89
imp 5476 89
imp 247 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
all 5483
imp 5484 89
imp 3633 5485
all 5486
spec 902 267 1658
spec 5487 133 5488
spec 5458 326 5489
= 4558 5393
imp 5491 89
all 5492
imp 5493 89
+ 5398 4556
= 17 5495
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
imp 5494 5500
imp 5501 89
imp 5502 89
imp 5390 5503
imp 5504 89
imp 5505 89
imp 247 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 1797 5514
spec 5515 1 1658
mp 1264 5516 1658
mp 5382 5490 5517
subst 5219 5220 5221 5345 5518
subst 5151 5152 148 5189 5519
intro 5520
mp 4998 1658 1658
intro 5522
intro 5523
mp 5000 1658 5524
intro 5525
dne 5526
mp 4998 5521 5527
intro 5528
mp 1264 1658 1658
intro 5530
intro 5531
mp 5000 1658 5532
intro 5533
dne 5534
mp 1264 5529 5535
intro 5536
mp 5001 5537 1658
mp 5115 1658 5538
intro 5539
gen 5540
mp 5003 5075 5541
intro 5542
dne 5543
intro 5544
gen 5545
intro 5546
gen 5547
mp 4838 4997 5548
intro 5549
gen 5550
gen 5551
gen 5552
mp 1161 4783 5553
intro 5554
imp 5007 1012
all 5556
all 5557
= 634 5013
imp 5559 89
all 5560
imp 5561 89
+ 5018 127
= 17 5563
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
imp 5562 5568
imp 5569 89
imp 5570 89
imp 5558 5571
imp 5572 89
imp 5573 89
imp 247 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
imp 5558 5027
imp 5583 89
imp 5584 89
imp 247 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5593 104
imp 5582 5594
all 5595
all 5596
imp 1082 5597
all 5598
imp 251 845
all 5600
all 5601
= 634 234
imp 5603 89
all 5604
imp 5605 89
+ 239 127
= 17 5607
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
imp 5606 5612
imp 5613 89
imp 5614 89
imp 5602 5615
imp 5616 89
imp 5617 89
imp 247 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 5602 953
imp 5627 89
imp 5628 89
imp 247 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5637 104
imp 5626 5638
all 5639
all 5640
ind 1082
imp 4852 965
spec 967 17 1658
spec 5643 1 5644
mp 5637 5645 1658
subst 1660 1 51 5646 1692
spec 5643 5 5644
mp 5626 5648 1658
subst 1659 51 1 5647 5649
intro 5650
intro 5651
gen 5652
gen 5653
mp 5641 5642 5654
= 17 2165
imp 5656 89
imp 1706 5657
imp 5658 89
imp 5659 89
all 5660
imp 3720 1100
all 5662
all 5663
= 737 3728
imp 5665 89
all 5666
imp 5667 89
+ 3733 112
= 17 5669
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
imp 5668 5674
imp 5675 89
imp 5676 89
imp 5664 5677
imp 5678 89
imp 5679 89
imp 247 5680
imp 5681 89
imp 5682 89
all 5683
imp 5684 89
imp 5685 89
all 5686
imp 5687 89
imp 1308 4999
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
imp 5688 5693
imp 865 1250
all 5695
all 5696
imp 5697 981
imp 5698 89
imp 5699 89
imp 247 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 1571 5041
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
imp 5708 5713
all 5714
spec 1053 112 1658
spec 5715 17 5716
spec 5694 5 5717
mp 5582 5718 1658
= 17 4287
imp 5720 89
imp 1308 5721
imp 5722 89
imp 5723 89
all 5724
= 634 3728
imp 5726 89
all 5727
imp 5728 89
+ 3733 127
= 17 5730
imp 5731 89
all 5732
imp 5733 89
imp 5734 89
imp 5729 5735
imp 5736 89
imp 5737 89
imp 5664 5738
imp 5739 89
imp 5740 89
imp 247 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
imp 3766 1250
all 5750
all 5751
= 737 3775
imp 5753 89
all 5754
imp 5755 89
+ 3780 112
= 17 5757
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
imp 5756 5762
imp 5763 89
imp 5764 89
imp 5752 5765
imp 5766 89
imp 5767 89
imp 247 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 3617 5041
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
imp 5776 5781
spec 5071 112 5072
spec 5782 5 5783
mp 5749 5784 1658
* 17 584
= 5786 1
mp 5720 1658 1658
intro 5788
intro 5789
mp 5722 1658 5790
intro 5791
dne 5792
refl 17
law 5794
subst 1650 17 4287 5793 5795
= 5786 5039
imp 1280 3437
imp 5798 89
imp 5799 89
imp 247 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
= 3758 2023
imp 5809 89
all 5810
imp 5811 89
+ 2028 267
= 17 5813
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
imp 5812 5818
imp 5819 89
imp 5820 89
imp 3606 5821
imp 5822 89
imp 5823 89
imp 247 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 3617 1659
imp 5832 5833
imp 3803 4484
imp 5835 89
imp 5836 89
imp 247 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
imp 3814 104
imp 5845 5846
all 5847
spec 5848 5 1658
spec 5834 1 5849
= 112 268
imp 5851 89
imp 5808 5852
mp 5808 1658 1658
intro 5854
intro 5855
mp 5853 1658 5856
intro 5857
dne 5858
mp 5808 5850 5859
mp 1308 1658 1658
intro 5861
intro 5862
mp 5722 1658 5863
intro 5864
dne 5865
mp 1308 5860 5866
refl 268
law 5868
subst 5797 5 1 5867 5869
subst 5787 4287 17 5796 5870
mp 5851 1658 1658
intro 5872
intro 5873
mp 5853 1658 5874
intro 5875
dne 5876
subst 2625 268 17 5871 5877
mp 1988 1658 5878
intro 5879
gen 5880
mp 5725 5785 5881
intro 5882
dne 5883
mp 37 1658 5884
intro 5885
gen 5886
mp 5661 5719 5887
intro 5888
dne 5889
intro 5890
intro 5891
gen 5892
gen 5893
intro 5894
gen 5895
mp 5599 5655 5896
gen 5897
mp 1084 5555 5898
intro 5899
imp 5661 89
= 112 4287
imp 5902 89
imp 1308 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
* 635 17
s 5909
= 7 5910
imp 5911 89
all 5912
imp 5913 89
* 1 5910
+ 5915 5
= 112 5916
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
imp 5914 5921
imp 5922 89
imp 5923 89
all 5924
= 267 259
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
imp 257 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
all 5935
spec 408 5 1658
spec 5936 1 5937
spec 406 112 5938
= 127 5039
imp 5940 89
imp 3617 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
spec 5944 1 1658
= 127 240
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
imp 238 5952
imp 5953 89
= 584 259
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
imp 257 5959
imp 5960 89
= 584 1092
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
imp 1091 5966
imp 5967 89
imp 5961 5968
imp 1165 5969
all 5970
all 5971
= 169 1170
imp 5973 89
all 5974
imp 5975 89
+ 1175 17
= 127 5977
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
imp 5976 5982
imp 5983 89
imp 5984 89
imp 5972 5985
imp 5986 89
imp 5987 89
imp 5954 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
spec 1306 17 1658
* 51 17
s 5995
= 232 5996
imp 5997 89
all 5998
imp 5999 89
* 1 5996
+ 6001 51
= 112 6002
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
imp 6000 6007
imp 6008 89
* 271 127
s 6010
= 999 6011
imp 6012 89
all 6013
imp 6014 89
* 1 6011
+ 6016 997
= 267 6017
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
imp 6015 6022
imp 6023 89
imp 819 6024
imp 996 6025
all 6026
all 6027
imp 6028 5924
imp 6029 89
imp 6030 89
imp 6009 6031
imp 6032 89
spec 5991 5 1658
mp 6009 1658 1658
= 737 2021
imp 6036 89
all 6037
imp 6038 89
= 7 456
imp 6040 89
all 6041
imp 6042 89
* 1 456
+ 6044 5
= 584 6045
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
imp 6043 6050
imp 6051 89
s 371
* 6053 267
s 6054
= 1087 6055
imp 6056 89
all 6057
imp 6058 89
* 1 6055
+ 6060 1085
= 584 6061
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
imp 6059 6066
imp 6067 89
imp 6052 6068
imp 6039 6069
* 271 584
s 6071
= 1237 6072
imp 6073 89
all 6074
imp 6075 89
* 1 6072
+ 6077 1235
= 591 6078
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
imp 6076 6083
imp 6084 89
imp 600 6085
imp 3766 6086
all 6087
spec 6088 5 1658
spec 6070 1 6089
= 1840 1281
imp 6091 89
all 6092
imp 6093 89
= 737 762
imp 6095 89
all 6096
imp 6097 89
= 2106 5
imp 6099 89
all 6100
imp 6101 89
= 737 5
imp 6103 89
all 6104
imp 6105 89
imp 6102 6106
imp 6098 6107
= 634 17
imp 6109 89
all 6110
imp 6111 89
= 634 5
imp 6113 89
all 6114
imp 6115 89
imp 108 6116
imp 6112 6117
all 6118
spec 125 6 1658
spec 6119 584 6120
spec 6108 861 6121
mp 996 6122 1658
spec 102 584 1658
mp 6094 6123 6124
mp 5007 6090 6125
mp 819 6126 1658
intro 6127
intro 6128
gen 6129
gen 6130
mp 6028 1658 6131
mp 5923 6132 1658
intro 6133
mp 6030 6035 6134
intro 6135
mp 6033 6034 6136
intro 6137
mp 5993 5994 6138
intro 6139
mp 1308 1658 6140
* 5011 17
s 6142
= 924 6143
imp 6144 89
all 6145
imp 6146 89
* 1 6143
+ 6148 922
= 112 6149
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
imp 6147 6154
imp 6155 89
= 634 6143
imp 6157 89
all 6158
imp 6159 89
+ 6148 127
= 112 6161
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
imp 6160 6166
imp 6167 89
* 3726 112
s 6169
= 3758 6170
imp 6171 89
all 6172
imp 6173 89
* 1 6170
+ 6175 267
= 127 6176
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
imp 6174 6181
imp 6182 89
= 7 6170
imp 6184 89
all 6185
imp 6186 89
+ 6175 5
= 127 6188
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
imp 6187 6193
imp 6194 89
imp 6195 2625
imp 6183 6196
* 3773 127
s 6198
= 169 6199
imp 6200 89
all 6201
imp 6202 89
* 1 6199
+ 6204 17
= 267 6205
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
imp 6203 6210
imp 6211 89
= 7 6199
imp 6213 89
all 6214
imp 6215 89
+ 6204 5
= 267 6217
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
imp 6216 6222
imp 6223 89
imp 6224 104
imp 6212 6225
all 6226
= 169 456
imp 6228 89
all 6229
imp 6230 89
+ 6044 17
= 584 6232
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
imp 6231 6237
imp 6238 89
imp 6052 104
imp 6239 6240
all 6241
all 6242
= 591 534
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
imp 532 6248
imp 6249 89
= 591 689
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
imp 688 6255
imp 6256 89
imp 6257 104
imp 6250 6258
all 6259
all 6260
all 6261
spec 702 17 1658
spec 6262 5 6263
spec 6243 633 6264
spec 6227 112 6265
spec 6197 4287 6266
mp 6168 6267 1658
= 3758 635
imp 6269 89
all 6270
imp 6271 89
= 3818 861
imp 6273 89
all 6274
imp 6275 89
* 861 112
s 6277
= 7 6278
imp 6279 89
all 6280
imp 6281 89
* 1 6278
+ 6283 5
= 127 6284
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
imp 6282 6289
imp 6290 89
= 832 6170
imp 6292 89
all 6293
imp 6294 89
+ 6175 830
= 127 6296
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
imp 6295 6301
imp 6302 89
imp 6291 6303
imp 6276 6304
imp 5007 6025
all 6306
spec 6307 127 1658
spec 6305 1 6308
spec 92 633 1658
mp 6272 6309 6310
mp 5923 6311 1658
mp 6156 6268 6312
mp 5902 6141 6313
intro 6314
mp 5905 5947 6315
intro 6316
mp 5946 1658 6317
intro 6318
gen 6319
mp 5925 5939 6320
intro 6321
dne 6322
intro 6323
mp 980 1658 1658
intro 6325
intro 6326
mp 982 1658 6327
intro 6328
dne 6329
mp 980 6324 6330
intro 6331
mp 868 1658 1658
intro 6333
intro 6334
mp 982 1658 6335
intro 6336
dne 6337
mp 868 6332 6338
intro 6339
mp 983 1658 1658
intro 6341
intro 6342
mp 985 1658 6343
intro 6344
dne 6345
mp 983 6340 6346
intro 6347
mp 247 1658 1658
intro 6349
intro 6350
mp 985 1658 6351
intro 6352
dne 6353
mp 247 6348 6354
intro 6355
mp 986 6356 1658
mp 5908 1658 6357
intro 6358
gen 6359
mp 988 1658 6360
intro 6361
dne 6362
mp 5901 1658 6363
intro 6364
gen 6365
mp 991 1658 6366
intro 6367
dne 6368
intro 6369
gen 6370
gen 6371
gen 6372
mp 1054 5900 6373
intro 6374
= 5 51
= 17 51
= 634 5996
imp 6378 89
all 6379
imp 6380 89
+ 6001 127
= 112 6382
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
imp 6381 6387
imp 6388 89
= 7 5996
imp 6390 89
all 6391
imp 6392 89
+ 6001 5
= 112 6394
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
imp 6393 6399
imp 6400 89
= 112 1
imp 6401 6402
imp 6389 6403
* 51 112
s 6405
= 169 6406
imp 6407 89
all 6408
imp 6409 89
* 1 6406
+ 6411 17
= 127 6412
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
imp 6410 6417
imp 6418 89
= 7 6406
imp 6420 89
all 6421
imp 6422 89
+ 6411 5
= 127 6424
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
imp 6423 6429
imp 6430 89
imp 6431 104
imp 6419 6432
all 6433
= 584 534
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
imp 532 6439
imp 6440 89
= 584 689
imp 6442 89
all 6443
imp 6444 89
imp 6445 89
imp 688 6446
imp 6447 89
imp 6448 104
imp 6441 6449
all 6450
all 6451
all 6452
spec 702 5 1658
spec 6453 1 6454
spec 700 0 6455
spec 6434 17 6456
spec 6404 51 6457
mp 952 6458 1658
mp 247 6459 1658
intro 6460
mp 952 1658 1658
intro 6462
intro 6463
mp 954 1658 6464
intro 6465
dne 6466
mp 952 6461 6467
intro 6468
mp 940 1658 1658
intro 6470
intro 6471
mp 954 1658 6472
intro 6473
dne 6474
mp 940 6469 6475
intro 6476
mp 955 1658 1658
intro 6478
intro 6479
mp 957 1658 6480
intro 6481
dne 6482
mp 955 6477 6483
intro 6484
mp 957 1658 6351
intro 6486
dne 6487
mp 247 6485 6488
intro 6489
mp 958 6490 1658
mp 6377 1658 6491
intro 6492
gen 6493
mp 960 1658 6494
intro 6495
dne 6496
mp 6376 1658 6497
intro 6498
gen 6499
mp 963 1658 6500
intro 6501
dne 6502
intro 6503
gen 6504
gen 6505
mp 968 6375 6506
intro 6507
= 1268 112
imp 6509 89
all 6510
imp 6511 89
= 5179 17
spec 6510 59 1658
* 267 69
= 6515 1
* 4339 5
= 6517 1
= 6517 64
refl 5178
law 6520
subst 6519 3660 112 1658 6521
subst 6518 326 17 1658 6522
= 1 6517
* 4339 1
* 267 70
= 6525 6526
* 584 5
* 6528 1
* 584 59
= 6529 6530
all 6531
spec 86 127 1658
spec 6532 5 6533
spec 6527 1 6534
subst 6524 5178 5179 6535 6521
subst 6516 5178 17 6523 6536
mp 6513 6514 6537
intro 6538
mp 6512 1658 6539
intro 6540
gen 6541
mp 329 1658 6542
intro 6543
dne 6544
mp 4083 1658 6545
intro 6546
gen 6547
mp 329 1658 6548
intro 6549
dne 6550
intro 6551
intro 6552
gen 6553
gen 6554
gen 6555
mp 921 6508 6556
intro 6557
imp 992 89
all 6559
imp 6560 89
imp 906 6561
all 6562
imp 964 89
all 6564
imp 6565 89
ind 906
spec 6564 51 1658
spec 302 1 1658
mp 302 6568 6569
intro 6570
mp 6566 6567 6571
imp 5593 89
all 6573
imp 6574 89
spec 6573 1364 1658
* 112 584
s 6577
+ 6578 1
= 6579 5013
imp 6580 89
all 6581
imp 6582 89
+ 5018 6577
= 17 6584
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
imp 6583 6589
imp 6590 89
imp 6591 89
imp 5558 6592
imp 6593 89
imp 6594 89
imp 247 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
all 6601
imp 6602 89
imp 1042 6603
* 112 591
s 6605
+ 6606 1
= 6607 874
imp 6608 89
all 6609
imp 6610 89
+ 879 6605
= 17 6612
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
imp 6611 6617
imp 6618 89
imp 6619 89
imp 4786 6620
imp 6621 89
imp 6622 89
imp 247 6623
imp 6624 89
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 1114 6631
all 6632
spec 902 17 1658
spec 6633 5 6634
spec 6604 1 6635
mp 860 6636 1658
mp 899 6576 6637
intro 6638
mp 6575 1658 6639
intro 6640
gen 6641
mp 905 1658 6642
intro 6643
dne 6644
intro 6645
gen 6646
mp 6563 6572 6647
gen 6648
mp 908 6558 6649
intro 6650
* 127 584
s 6652
+ 6653 1
= 6654 5013
imp 6655 89
all 6656
imp 6657 89
+ 5018 6652
= 17 6659
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
imp 6658 6664
imp 6665 89
imp 6666 89
imp 5558 6667
imp 6668 89
imp 6669 89
imp 247 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
* 267 591
s 6679
+ 6680 1
= 6681 3728
imp 6682 89
all 6683
imp 6684 89
+ 3733 6679
= 17 6686
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
imp 6685 6691
imp 6692 89
imp 6693 89
imp 5664 6694
imp 6695 89
imp 6696 89
imp 247 6697
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
= 7 453
imp 6706 89
all 6707
imp 6708 89
* 1 453
+ 6710 5
= 584 6711
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
imp 6709 6716
imp 6717 89
imp 6718 266
imp 3720 6719
all 6720
all 6721
imp 6722 89
imp 6693 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
all 6729
imp 600 266
imp 3766 6731
all 6732
all 6733
imp 6734 89
imp 5764 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
= 795 764
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
imp 761 6748
imp 6749 89
imp 6750 266
imp 755 6751
all 6752
all 6753
imp 6754 89
imp 751 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
all 6763
all 6764
spec 787 5 1658
spec 6765 1 6766
spec 785 371 6767
spec 6743 4283 6768
* 584 762
s 6770
+ 6771 1
= 6772 3775
imp 6773 89
all 6774
imp 6775 89
+ 3780 6770
= 17 6777
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
imp 6776 6782
imp 6783 89
imp 6784 89
imp 5752 6785
imp 6786 89
imp 6787 89
imp 247 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
all 6794
imp 6795 89
imp 3826 1512
all 6797
all 6798
* 591 795
s 6800
+ 6801 1
= 6802 3832
imp 6803 89
all 6804
imp 6805 89
+ 3837 6800
= 17 6807
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
imp 6806 6812
imp 6813 89
imp 6814 89
imp 6799 6815
imp 6816 89
imp 6817 89
imp 247 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
= 112 240
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
imp 238 6831
imp 6832 89
= 267 1242
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
imp 1241 6838
imp 6839 89
imp 5932 6840
imp 3766 6841
all 6842
all 6843
= 112 6777
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
imp 6776 6849
imp 6850 89
imp 6851 89
imp 6844 6852
imp 6853 89
imp 6854 89
imp 6833 6855
imp 6856 89
imp 6857 89
all 6858
imp 6859 89
spec 6824 5 1658
spec 6858 1 1658
= 232 6406
imp 6863 89
all 6864
imp 6865 89
+ 6411 51
= 127 6867
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
imp 6866 6872
imp 6873 89
= 304 861
imp 6875 89
all 6876
imp 6877 89
= 304 1281
imp 6879 89
all 6880
imp 6881 89
* 51 127
s 6883
= 7 6884
imp 6885 89
all 6886
imp 6887 89
* 1 6884
+ 6889 5
= 267 6890
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
imp 6888 6895
imp 6896 89
imp 6897 6401
imp 6882 6898
spec 6721 0 1658
spec 6899 51 6900
spec 308 267 1658
mp 6878 6901 6902
mp 6874 6903 1658
mp 247 1658 6904
= 5 591
imp 6906 89
* 271 267
s 6908
= 1087 6909
imp 6910 89
all 6911
imp 6912 89
* 1 6909
+ 6914 1085
= 584 6915
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
imp 6913 6920
imp 6921 89
+ 271 1
= 6923 2021
imp 6924 89
all 6925
imp 6926 89
+ 6053 1
= 6928 2137
imp 6929 89
all 6930
imp 6931 89
* 6053 584
s 6933
= 7 6934
imp 6935 89
all 6936
imp 6937 89
* 1 6934
+ 6939 5
= 591 6940
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
imp 6938 6945
imp 6946 89
* 6053 127
s 6948
= 7 6949
imp 6950 89
all 6951
imp 6952 89
* 1 6949
+ 6954 5
= 267 6955
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
imp 6953 6960
imp 6961 89
imp 6947 6962
imp 6932 6963
* 1 762
imp 771 6718
imp 3826 6966
all 6967
spec 6968 6 1658
spec 6964 6965 6969
= 6928 6
imp 6971 89
all 6972
imp 6973 89
imp 6106 6974
spec 175 6 1658
spec 6975 591 6976
mp 1165 6977 1658
mp 6927 6970 6978
= 737 795
imp 6980 89
all 6981
imp 6982 89
* 371 584
s 6984
= 7 6985
imp 6986 89
all 6987
imp 6988 89
* 1 6985
+ 6990 5
= 591 6991
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
imp 6989 6996
imp 6997 89
= 1237 6934
imp 6999 89
all 7000
imp 7001 89
+ 6939 1235
= 591 7003
imp 7004 89
all 7005
imp 7006 89
imp 7007 89
imp 7002 7008
imp 7009 89
imp 6998 7010
imp 6983 7011
* 271 591
s 7013
= 1499 7014
imp 7015 89
all 7016
imp 7017 89
* 1 7014
+ 7019 1497
= 762 7020
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
imp 7018 7025
imp 7026 89
imp 771 7027
imp 2017 7028
all 7029
spec 7030 5 1658
spec 7012 1 7031
mp 1165 7032 1658
all 6968
imp 3885 805
all 7035
all 7036
= 737 2137
imp 7038 89
all 7039
imp 7040 89
imp 696 6998
imp 7041 7042
imp 7037 7043
s 1846
= 169 7045
imp 7046 89
all 7047
imp 7048 89
* 168 795
s 7050
= 7 7051
imp 7052 89
all 7053
imp 7054 89
* 1 7051
+ 7056 5
= 1234 7057
imp 7058 89
all 7059
imp 7060 89
imp 7061 89
imp 7055 7062
imp 7063 89
imp 7064 771
imp 7049 7065
all 7066
all 7067
imp 6718 771
imp 3826 7069
imp 7068 7070
all 7071
* 168 1234
s 7073
= 7 7074
imp 7075 89
all 7076
imp 7077 89
* 1 7074
+ 7079 5
= 1496 7080
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
imp 7078 7085
imp 7086 89
imp 7087 804
imp 583 7088
all 7089
all 7090
imp 600 804
imp 812 7092
imp 7091 7093
all 7094
all 7095
* 168 1496
s 7097
= 7 7098
imp 7099 89
all 7100
imp 7101 89
* 1 7098
+ 7103 5
= 1846 7104
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
imp 7102 7109
imp 7110 89
= 1234 593
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
imp 590 7116
imp 7117 89
imp 7111 7118
imp 583 7119
all 7120
all 7121
= 762 715
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
imp 713 7127
imp 7128 89
imp 7129 7064
imp 812 7130
imp 7122 7131
all 7132
all 7133
all 7134
* 168 1846
s 7136
= 7 7137
imp 7138 89
all 7139
imp 7140 89
* 1 7137
+ 7142 5
= 2117 7143
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
imp 7141 7148
imp 7149 89
imp 7150 600
imp 583 7151
all 7152
all 7153
imp 819 7087
imp 812 7155
imp 7154 7156
all 7157
all 7158
all 7159
all 7160
= 2246 797
imp 7162 89
all 7163
imp 7164 89
imp 7165 89
imp 794 7166
imp 7167 89
imp 7168 600
imp 583 7169
all 7170
all 7171
= 1846 593
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
imp 590 7177
imp 7178 89
imp 819 7179
imp 812 7180
imp 7172 7181
all 7182
all 7183
all 7184
all 7185
all 7186
spec 828 267 1658
spec 7187 127 7188
spec 7161 112 7189
spec 7135 17 7190
spec 7096 1281 7191
spec 7072 5 7192
spec 7044 1 7193
mp 7034 7194 1658
mp 3720 7195 1658
mp 266 7196 1658
mp 6718 7033 7197
mp 6922 6979 7198
intro 7199
= 25 762
imp 7201 89
all 7202
imp 7203 89
imp 1659 89
imp 7205 6106
imp 121 7206
spec 210 5 1658
spec 7207 591 7208
= 737 6
imp 7210 89
all 7211
imp 7212 89
imp 7213 121
spec 340 5 1658
spec 7214 591 7215
mp 3720 7216 1658
mp 7204 7209 7217
mp 6907 7218 1658
mp 1165 7200 7219
mp 1099 1658 7220
intro 7221
* 17 1234
s 7223
+ 7224 1
s 6
* 7226 127
s 7227
= 7225 7228
imp 7229 89
all 7230
imp 7231 89
* 1 7228
+ 7233 7223
= 267 7234
imp 7235 89
all 7236
imp 7237 89
imp 7238 89
imp 7232 7239
imp 7240 89
subst 2946 5 591 1658 3029
* 3889 127
s 7243
= 1237 7244
imp 7245 89
all 7246
imp 7247 89
* 1 7244
+ 7249 1235
= 267 7250
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
imp 7248 7255
imp 7256 89
* 2021 112
s 7258
= 7 7259
imp 7260 89
all 7261
imp 7262 89
* 1 7259
+ 7264 5
= 127 7265
imp 7266 89
all 7267
imp 7268 89
imp 7269 89
imp 7263 7270
imp 7271 89
= 3876 7259
imp 7273 89
all 7274
imp 7275 89
+ 7264 591
= 127 7277
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
imp 7276 7282
imp 7283 89
+ 2021 1
* 2137 127
s 7286
= 7285 7287
imp 7288 89
all 7289
imp 7290 89
* 1 7287
+ 7292 762
= 267 7293
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
imp 7291 7298
imp 7299 89
= 7 7287
imp 7301 89
all 7302
imp 7303 89
+ 7292 5
= 267 7305
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
imp 7304 7310
imp 7311 89
= 591 1
imp 7312 7313
imp 7300 7314
* 2266 267
s 7316
= 169 7317
imp 7318 89
all 7319
imp 7320 89
* 1 7317
+ 7322 17
= 584 7323
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
imp 7321 7328
imp 7329 89
= 7 7317
imp 7331 89
all 7332
imp 7333 89
+ 7322 5
= 584 7335
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
imp 7334 7340
imp 7341 89
imp 7342 104
imp 7330 7343
all 7344
= 169 6985
imp 7346 89
all 7347
imp 7348 89
+ 6990 17
= 591 7350
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
imp 7349 7355
imp 7356 89
imp 6998 104
imp 7357 7358
all 7359
all 7360
= 762 534
imp 7362 89
all 7363
imp 7364 89
imp 7365 89
imp 532 7366
imp 7367 89
= 762 689
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
imp 688 7373
imp 7374 89
imp 7375 104
imp 7368 7376
all 7377
all 7378
all 7379
spec 702 112 1658
spec 7380 17 7381
spec 7361 591 7382
spec 7345 584 7383
spec 7315 1 7384
* 2021 267
s 7386
= 3876 7387
imp 7388 89
all 7389
imp 7390 89
* 1 7387
+ 7392 591
= 584 7393
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
imp 7391 7398
imp 7399 89
= 7285 2021
imp 7401 89
all 7402
imp 7403 89
+ 2137 1
= 7405 2137
imp 7406 89
all 7407
imp 7408 89
* 2137 584
s 7410
= 7 7411
imp 7412 89
all 7413
imp 7414 89
* 1 7411
+ 7416 5
= 591 7417
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
imp 7415 7422
imp 7423 89
imp 7424 7312
imp 7409 7425
spec 6968 591 1658
spec 7426 584 7427
spec 92 1281 1658
mp 7404 7428 7429
mp 7400 7430 1658
mp 7284 7385 7431
= 169 497
imp 7433 89
all 7434
imp 7435 89
* 1 497
+ 7437 17
= 267 7438
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
imp 7436 7443
imp 7444 89
subst 7445 5 591 1658 1658
mp 7272 7432 7446
subst 7257 584 1 7447 1658
subst 7241 591 5 7242 7448
mp 1099 1658 7449
intro 7450
mp 6907 7222 7451
intro 7452
dne 7453
intro 7454
intro 7455
gen 7456
gen 7457
mp 5664 1658 7458
mp 6693 7459 1658
intro 7460
mp 6696 6905 7461
intro 7462
mp 6699 6862 7463
intro 7464
mp 6860 6861 7465
intro 7466
intro 7467
mp 6722 1658 1658
intro 7469
intro 7470
mp 6724 1658 7471
intro 7472
dne 7473
mp 6722 7468 7474
intro 7475
mp 6693 1658 1658
intro 7477
intro 7478
mp 6724 1658 7479
intro 7480
dne 7481
mp 6693 7476 7482
intro 7483
mp 6725 7484 1658
mp 6826 1658 7485
intro 7486
gen 7487
mp 6727 1658 7488
intro 7489
dne 7490
mp 6796 1658 7491
intro 7492
gen 7493
mp 6730 6769 7494
intro 7495
dne 7496
intro 7497
mp 751 1658 1658
intro 7499
intro 7500
mp 850 1658 7501
intro 7502
dne 7503
mp 751 7498 7504
intro 7505
mp 848 1658 1658
intro 7507
intro 7508
mp 850 1658 7509
intro 7510
dne 7511
mp 848 7506 7512
intro 7513
mp 851 1658 1658
intro 7515
intro 7516
mp 853 1658 7517
intro 7518
dne 7519
mp 851 7514 7520
intro 7521
mp 853 1658 6351
intro 7523
dne 7524
mp 247 7522 7525
intro 7526
mp 854 7527 1658
mp 6705 1658 7528
intro 7529
gen 7530
mp 856 1658 7531
intro 7532
dne 7533
mp 6678 1658 7534
intro 7535
gen 7536
mp 859 1658 7537
intro 7538
dne 7539
intro 7540
gen 7541
gen 7542
gen 7543
mp 903 6651 7544
intro 7545
* 371 591
s 7547
= 7 7548
imp 7549 89
all 7550
imp 7551 89
* 1 7548
+ 7553 5
= 762 7554
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
imp 7552 7559
imp 7560 89
imp 7561 89
all 7562
imp 804 89
all 7564
imp 7565 89
= 1234 259
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
imp 257 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
all 7576
spec 408 584 1658
spec 7577 267 7578
spec 7566 5 7579
= 169 7548
imp 7581 89
all 7582
imp 7583 89
+ 7553 17
= 762 7585
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
imp 7584 7590
imp 7591 89
* 633 762
s 7593
= 7 7594
imp 7595 89
all 7596
imp 7597 89
* 1 7594
+ 7599 5
= 795 7600
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
imp 7598 7605
imp 7606 89
* 633 584
s 7608
= 169 7609
imp 7610 89
all 7611
imp 7612 89
* 1 7609
+ 7614 17
= 591 7615
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
imp 7613 7620
imp 7621 89
= 7 7609
imp 7623 89
all 7624
imp 7625 89
+ 7614 5
= 591 7627
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
imp 7626 7632
imp 7633 89
imp 7634 104
imp 7622 7635
* 635 591
s 7637
= 169 7638
imp 7639 89
all 7640
imp 7641 89
* 1 7638
+ 7643 17
= 762 7644
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
imp 7642 7649
imp 7650 89
= 7 7638
imp 7652 89
all 7653
imp 7654 89
+ 7643 5
= 762 7656
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
imp 7655 7661
imp 7662 89
imp 7663 104
imp 7651 7664
all 7665
* 371 762
s 7667
= 169 7668
imp 7669 89
all 7670
imp 7671 89
* 1 7668
+ 7673 17
= 795 7674
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
imp 7672 7679
imp 7680 89
= 7 7668
imp 7682 89
all 7683
imp 7684 89
+ 7673 5
= 795 7686
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
imp 7685 7691
imp 7692 89
imp 7693 104
imp 7681 7694
all 7695
all 7696
= 1234 534
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
imp 532 7702
imp 7703 89
= 1234 689
imp 7705 89
all 7706
imp 7707 89
imp 7708 89
imp 688 7709
imp 7710 89
imp 7711 104
imp 7704 7712
all 7713
all 7714
all 7715
spec 702 267 1658
spec 7716 127 7717
spec 7697 17 7718
spec 7666 1 7719
spec 7636 5 7720
= 737 127
imp 7722 89
all 7723
imp 7724 89
= 634 267
imp 7726 89
all 7727
imp 7728 89
imp 7607 7634
imp 7729 7730
imp 755 7065
all 7732
spec 7733 17 1658
spec 7731 1 7734
mp 7725 7735 1658
mp 7561 7736 1658
mp 6052 7721 7737
mp 6239 7738 1658
subst 7607 1 5 7739 1658
mp 7592 1658 7740
intro 7741
gen 7742
mp 7563 7580 7743
intro 7744
dne 7745
intro 7746
intro 7747
intro 7748
gen 7749
gen 7750
gen 7751
gen 7752
gen 7753
gen 7754
gen 7755
mp 829 7546 7756
intro 7757
imp 436 356
imp 317 7759
all 7760
+ 267 17
+ 7762 1
= 7763 5
imp 7764 89
all 7765
imp 7766 89
imp 7767 89
imp 7761 7768
imp 7769 89
imp 7770 89
imp 317 7771
imp 7772 89
imp 7773 89
all 7774
+ 584 112
+ 7776 1
= 7777 5
imp 7778 89
all 7779
imp 7780 89
imp 7781 89
imp 359 7782
imp 7783 89
imp 7784 89
imp 317 7785
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
spec 369 113 1658
spec 7790 5 7791
imp 804 266
imp 996 7793
all 7794
all 7795
imp 7796 89
imp 1066 7797
imp 7798 89
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 771 722
imp 755 7806
all 7807
all 7808
imp 7809 89
all 7810
imp 2624 356
imp 317 7812
all 7813
= 1488 5
imp 7815 89
all 7816
imp 7817 89
imp 804 722
imp 996 7819
all 7820
all 7821
imp 7822 89
all 7823
imp 7824 89
imp 7818 7825
imp 7814 7826
imp 317 7827
imp 7064 722
imp 583 7829
all 7830
all 7831
imp 7832 89
all 7833
imp 7834 89
imp 2728 7835
imp 359 7836
imp 317 7837
all 7838
= 1496 593
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
imp 590 7844
imp 7845 89
imp 7846 722
imp 583 7847
all 7848
all 7849
imp 7850 89
all 7851
imp 7852 89
imp 6102 7853
imp 359 7854
imp 317 7855
all 7856
all 7857
spec 735 127 1658
spec 7858 112 7859
spec 7839 17 7860
spec 7828 1 7861
mp 317 7862 1658
mp 7761 7863 1658
= 1329 7762
imp 7865 89
all 7866
imp 7867 89
= 1488 7776
imp 7869 89
all 7870
imp 7871 89
imp 7781 7818
imp 7872 7873
imp 108 2728
imp 2692 7875
all 7876
spec 125 127 1658
spec 7877 5312 7878
spec 7874 1 7879
= 5312 5312
spec 7866 5 1658
refl 5312
law 7883
mp 7881 7882 7884
intro 7885
mp 7868 7880 7886
mp 7767 7887 1658
mp 2620 7864 7888
= 3758 1170
imp 7890 89
all 7891
imp 7892 89
+ 1175 267
= 17 7894
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
imp 7893 7899
imp 7900 89
imp 7064 266
imp 1165 7902
all 7903
all 7904
imp 7905 89
imp 7901 7906
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
imp 7911 89
all 7912
imp 7913 89
* 635 112
s 7915
= 634 7916
imp 7917 89
all 7918
imp 7919 89
* 1 7916
+ 7921 127
= 5 7922
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
imp 7920 7927
imp 7928 89
= 127 6711
imp 7930 89
all 7931
imp 7932 89
imp 7933 89
imp 6709 7934
imp 7935 89
= 112 6711
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
imp 6709 7941
imp 7942 89
imp 7936 7943
imp 996 7944
all 7945
all 7946
imp 7947 89
imp 7929 7948
imp 7949 89
imp 7950 89
all 7951
imp 2624 488
imp 317 7953
all 7954
= 8 584
imp 7956 89
all 7957
imp 7958 89
imp 7959 569
imp 317 7960
all 7961
* 861 127
s 7963
= 169 7964
imp 7965 89
all 7966
imp 7967 89
* 1 7964
+ 7969 17
= 5 7970
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
imp 7968 7975
imp 7976 89
= 267 593
imp 7978 89
all 7979
imp 7980 89
imp 7981 89
imp 590 7982
imp 7983 89
imp 7984 607
imp 1165 7985
all 7986
all 7987
imp 7988 89
imp 7977 7989
imp 7990 89
imp 7991 89
all 7992
imp 7993 89
imp 352 7994
imp 7962 7995
imp 565 7996
imp 352 440
imp 317 7998
all 7999
= 5 6232
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
imp 6231 8005
imp 8006 89
= 584 764
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
imp 761 8012
imp 8013 89
= 112 764
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
imp 761 8019
imp 8020 89
imp 8014 8021
imp 583 8022
all 8023
all 8024
imp 8025 89
imp 8007 8026
imp 8027 89
imp 8028 89
all 8029
imp 8030 89
imp 436 8031
imp 8000 8032
imp 432 8033
all 8034
spec 623 1 1658
spec 622 5 8036
spec 8035 112 8037
spec 7997 17 8038
mp 313 8039 1658
mp 7955 8040 1658
= 7777 17
imp 8042 89
all 8043
imp 8044 89
= 113 7776
imp 8046 89
all 8047
imp 8048 89
+ 591 127
= 128 8050
imp 8051 89
all 8052
imp 8053 89
+ 8050 1
= 8055 5
imp 8056 89
all 8057
imp 8058 89
imp 8059 707
imp 8054 8060
imp 108 2620
imp 2902 8062
all 8063
spec 125 17 1658
spec 8064 7762 8065
spec 8061 5 8066
+ 17 267
= 8068 7762
spec 8047 267 1658
spec 5260 267 5261
mp 8069 8070 8071
intro 8072
mp 8049 8067 8073
mp 8045 8074 1658
mp 117 8041 8075
= 3818 1283
imp 8077 89
all 8078
imp 8079 89
+ 1288 584
= 17 8081
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
imp 8080 8086
imp 8087 89
imp 7087 266
imp 1277 8089
all 8090
all 8091
imp 8092 89
imp 8088 8093
imp 8094 89
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
all 8099
imp 8100 89
spec 8099 1 1658
imp 804 7943
imp 996 8103
all 8104
all 8105
imp 8106 89
imp 7929 8107
imp 8108 89
spec 7909 17 1658
mp 7929 1658 1658
= 267 6991
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
imp 6989 8116
imp 8117 89
= 127 6991
imp 8119 89
all 8120
imp 8121 89
imp 8122 89
imp 6989 8123
imp 8124 89
imp 8118 8125
imp 6098 8126
= 267 764
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
imp 761 8132
imp 8133 89
imp 8014 8134
imp 1277 8135
all 8136
spec 8137 5 1658
spec 8127 1 8138
mp 996 8139 1658
* 371 795
s 8141
= 7 8142
imp 8143 89
all 8144
imp 8145 89
* 1 8142
+ 8147 5
= 1234 8148
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
imp 8146 8153
imp 8154 89
imp 8155 8118
imp 6098 8156
imp 7087 8014
imp 1277 8158
all 8159
spec 8160 5 1658
spec 8157 1 8161
mp 996 8162 1658
mp 804 8163 1658
mp 7936 8140 8164
intro 8165
intro 8166
gen 8167
gen 8168
mp 8106 8111 8169
intro 8170
mp 8109 8110 8171
intro 8172
mp 7911 8102 8173
intro 8174
intro 8175
mp 7947 1658 1658
intro 8177
intro 8178
mp 7949 1658 8179
intro 8180
dne 8181
mp 7947 8176 8182
intro 8183
intro 8111
intro 8185
mp 7949 1658 8186
intro 8187
dne 8188
mp 7929 8184 8189
intro 8190
mp 7950 8191 1658
mp 8101 1658 8192
intro 8193
gen 8194
mp 7952 8076 8195
intro 8196
dne 8197
mp 7914 1658 8198
intro 8199
gen 8200
mp 7811 7889 8201
intro 8202
dne 8203
intro 8204
mp 7767 1658 1658
intro 8206
intro 8207
mp 7769 1658 8208
intro 8209
dne 8210
mp 7767 8205 8211
intro 8212
mp 7761 1658 1658
intro 8214
intro 8215
mp 7769 1658 8216
intro 8217
dne 8218
mp 7761 8213 8219
intro 8220
mp 7770 1658 1658
intro 8222
intro 8223
mp 7772 1658 8224
intro 8225
dne 8226
mp 7770 8221 8227
intro 8228
mp 317 1658 1658
intro 8230
intro 8231
mp 7772 1658 8232
intro 8233
dne 8234
mp 317 8229 8235
intro 8236
mp 7773 8237 1658
mp 7805 1658 8238
intro 8239
gen 8240
mp 7775 7792 8241
intro 8242
dne 8243
gen 8244
gen 8245
gen 8246
gen 8247
mp 788 7758 8248
intro 8249
= 169 127
imp 8251 89
all 8252
imp 8253 89
imp 771 7943
imp 8254 8255
all 8256
all 8257
imp 8258 89
all 8259
imp 8260 89
imp 352 8261
all 8262
= 25 17
imp 8264 89
all 8265
imp 8266 89
spec 8262 5 1658
spec 92 5 1658
mp 8267 8268 8269
intro 8270
= 169 633
imp 8272 89
all 8273
imp 8274 89
imp 8275 8255
all 8276
all 8277
imp 8278 89
all 8279
imp 8280 89
imp 495 8281
imp 8262 8282
all 8283
= 2 17
imp 8285 89
all 8286
imp 8287 89
imp 251 723
all 8289
all 8290
imp 8291 89
all 8292
imp 8293 89
imp 8288 8294
ind 8262
= 0 259
imp 8297 89
all 8298
imp 8299 89
imp 8300 89
imp 257 8301
imp 8302 89
imp 6718 8303
imp 251 8304
all 8305
all 8306
spec 8292 0 1658
= 169 17
imp 8309 89
all 8310
imp 8311 89
spec 181 5 1658
= 737 0
imp 8314 89
all 8315
imp 8316 89
imp 97 6106
imp 8317 8318
spec 6119 0 6120
spec 8319 5 8320
mp 251 8321 1658
spec 97 5 1658
mp 8288 8322 8323
mp 8312 8313 8324
intro 8325
dne 8326
intro 8327
intro 8328
gen 8329
gen 8330
mp 8307 8308 8331
intro 8332
intro 8333
mp 8295 8296 8334
mp 352 1658 1658
= 169 635
imp 8337 89
all 8338
imp 8339 89
imp 804 607
imp 8340 8341
all 8342
all 8343
imp 8344 89
all 8345
imp 8346 89
imp 6998 89
all 8348
imp 771 89
all 8350
imp 8351 89
= 795 259
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
imp 257 8357
imp 8358 89
imp 8359 89
all 8360
imp 8361 89
all 8362
spec 408 267 1658
spec 8363 127 8364
spec 8352 5 8365
imp 7064 8021
imp 865 8367
all 8368
all 8369
imp 8370 89
all 8371
imp 8372 89
* 633 267
s 8374
= 169 8375
imp 8376 89
all 8377
imp 8378 89
* 1 8375
+ 8380 17
= 5 8381
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
imp 8379 8386
imp 8387 89
imp 8134 8021
imp 755 8389
all 8390
all 8391
imp 8392 89
imp 8388 8393
imp 8394 89
imp 8395 89
all 8396
= 304 267
imp 8398 89
all 8399
imp 8400 89
imp 2624 2633
imp 317 8402
all 8403
* 635 584
s 8405
= 169 8406
imp 8407 89
all 8408
imp 8409 89
* 1 8406
+ 8411 17
= 5 8412
imp 8413 89
all 8414
imp 8415 89
imp 8416 89
imp 8410 8417
imp 8418 89
= 584 797
imp 8420 89
all 8421
imp 8422 89
imp 8423 89
imp 794 8424
imp 8425 89
= 112 797
imp 8427 89
all 8428
imp 8429 89
imp 8430 89
imp 794 8431
imp 8432 89
imp 8426 8433
imp 996 8434
all 8435
all 8436
imp 8437 89
imp 8419 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
imp 2624 8443
imp 8404 8444
imp 8401 8445
= 304 584
imp 8447 89
all 8448
imp 8449 89
imp 352 2647
imp 317 8451
all 8452
= 5 7585
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
imp 7584 8458
imp 8459 89
= 591 7057
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
imp 7055 8465
imp 8466 89
= 112 7057
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
imp 7055 8472
imp 8473 89
imp 8467 8474
imp 583 8475
all 8476
all 8477
imp 8478 89
imp 8460 8479
imp 8480 89
imp 8481 89
all 8482
imp 8483 89
imp 7959 8484
imp 8453 8485
imp 8450 8486
all 8487
= 762 593
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
imp 590 8493
imp 8494 89
imp 8495 607
imp 583 8496
all 8497
all 8498
imp 8499 89
imp 579 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
imp 352 8505
imp 572 8506
imp 565 8507
all 8508
all 8509
spec 623 5 1658
spec 8510 112 8511
spec 8488 17 8512
spec 8446 1 8513
mp 432 8514 1658
= 8 591
imp 8516 89
all 8517
imp 8518 89
imp 8519 2633
imp 317 8520
spec 8521 1 1658
mp 317 8522 1658
= 128 584
imp 8524 89
all 8525
imp 8526 89
= 25 267
imp 8528 89
all 8529
imp 8530 89
imp 2620 108
imp 8531 8532
spec 125 1 1658
spec 124 112 8534
spec 8533 267 8535
mp 436 8536 1658
mp 8527 8537 1658
mp 7959 8523 8538
intro 8539
intro 8540
gen 8541
mp 443 8515 8542
= 1840 127
imp 8544 89
all 8545
imp 8546 89
imp 6102 108
imp 7204 8548
spec 124 584 8534
spec 8549 112 8550
* 633 591
s 8552
= 7 8553
imp 8554 89
all 8555
imp 8556 89
* 1 8553
+ 8558 5
= 762 8559
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
imp 8557 8564
imp 8565 89
= 8 762
imp 8567 89
all 8568
imp 8569 89
imp 8566 8570
= 8 795
imp 8572 89
all 8573
imp 8574 89
imp 804 8575
all 8576
= 8 1234
imp 8578 89
all 8579
imp 8580 89
imp 7573 8581
all 8582
all 8583
spec 628 584 1658
spec 8584 267 8585
spec 8577 17 8586
spec 8571 1 8587
mp 6998 8588 1658
mp 8519 8551 8589
mp 8547 8590 1658
mp 436 8543 8591
imp 7087 8433
imp 5007 8593
all 8594
all 8595
imp 8596 89
all 8597
imp 8598 89
spec 8597 1 1658
= 5 267
imp 8601 89
= 737 591
imp 8603 89
all 8604
imp 8605 89
= 584 7686
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
imp 7685 8611
imp 8612 89
= 127 7686
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
imp 7685 8618
imp 8619 89
imp 8613 8620
imp 8606 8621
= 267 7057
imp 8623 89
all 8624
imp 8625 89
imp 8626 89
imp 7055 8627
imp 8628 89
imp 8467 8629
imp 1165 8630
all 8631
spec 8632 5 1658
spec 8622 1 8633
mp 755 8634 1658
* 371 1234
s 8636
= 7 8637
imp 8638 89
all 8639
imp 8640 89
* 1 8637
+ 8642 5
= 1496 8643
imp 8644 89
all 8645
imp 8646 89
imp 8647 89
imp 8641 8648
imp 8649 89
imp 8650 8613
imp 8606 8651
imp 7111 8467
imp 1165 8653
all 8654
spec 8655 5 1658
spec 8652 1 8656
mp 755 8657 1658
mp 7064 8658 1658
mp 8134 8635 8659
intro 8660
= 25 584
imp 8662 89
all 8663
imp 8664 89
spec 7207 267 7208
spec 7214 267 7215
mp 865 8667 1658
mp 8665 8666 8668
mp 8602 8669 1658
mp 755 8661 8670
mp 8021 1658 8671
intro 8672
* 6 762
s 8674
= 169 8675
imp 8676 89
all 8677
imp 8678 89
* 1 8675
+ 8680 17
= 127 8681
imp 8682 89
all 8683
imp 8684 89
imp 8685 89
imp 8679 8686
imp 8687 89
subst 2946 5 267 1658 3029
* 861 795
s 8690
= 7 8691
imp 8692 89
all 8693
imp 8694 89
* 1 8691
+ 8696 5
= 1234 8697
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
imp 8695 8702
imp 8703 89
* 1281 762
s 8705
= 7 8706
imp 8707 89
all 8708
imp 8709 89
* 1 8706
+ 8711 5
= 127 8712
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
imp 8710 8717
imp 8718 89
= 634 8691
imp 8720 89
all 8721
imp 8722 89
+ 8696 127
= 1234 8724
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
imp 8723 8729
imp 8730 89
* 1281 1234
s 8732
= 3758 8733
imp 8734 89
all 8735
imp 8736 89
* 1 8733
+ 8738 267
= 1496 8739
imp 8740 89
all 8741
imp 8742 89
imp 8743 89
imp 8737 8744
imp 8745 89
= 7 8733
imp 8747 89
all 8748
imp 8749 89
+ 8738 5
= 1496 8751
imp 8752 89
all 8753
imp 8754 89
imp 8755 89
imp 8750 8756
imp 8757 89
imp 8758 2625
imp 8746 8759
* 2021 1496
s 8761
= 169 8762
imp 8763 89
all 8764
imp 8765 89
* 1 8762
+ 8767 17
= 1846 8768
imp 8769 89
all 8770
imp 8771 89
imp 8772 89
imp 8766 8773
imp 8774 89
= 7 8762
imp 8776 89
all 8777
imp 8778 89
+ 8767 5
= 1846 8780
imp 8781 89
all 8782
imp 8783 89
imp 8784 89
imp 8779 8785
imp 8786 89
imp 8787 104
imp 8775 8788
all 8789
* 371 1846
s 8791
= 169 8792
imp 8793 89
all 8794
imp 8795 89
* 1 8792
+ 8797 17
= 2117 8798
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
imp 8796 8803
imp 8804 89
= 7 8792
imp 8806 89
all 8807
imp 8808 89
+ 8797 5
= 2117 8810
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
imp 8809 8815
imp 8816 89
imp 8817 104
imp 8805 8818
all 8819
all 8820
= 2246 534
imp 8822 89
all 8823
imp 8824 89
imp 8825 89
imp 532 8826
imp 8827 89
= 2246 689
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
imp 688 8833
imp 8834 89
imp 8835 104
imp 8828 8836
all 8837
all 8838
all 8839
spec 702 795 1658
spec 8840 762 8841
spec 8821 267 8842
spec 8790 112 8843
spec 8760 1 8844
mp 8731 8845 1658
mp 8704 8846 1658
subst 8719 112 1 8847 1658
intro 8848
* 6 1234
s 8850
= 169 8851
imp 8852 89
all 8853
imp 8854 89
* 1 8851
+ 8856 17
= 1496 8857
imp 8858 89
all 8859
imp 8860 89
imp 8861 89
imp 8855 8862
imp 8863 89
= 1 584
refl 267
law 8866
subst 8865 267 5 8689 8867
subst 8864 5 267 8868 1658
mp 8704 8849 8869
subst 8688 267 5 8689 8870
mp 8021 1658 8871
intro 8872
mp 8602 8673 8873
intro 8874
dne 8875
intro 8876
intro 8877
gen 8878
gen 8879
mp 8370 8600 8880
intro 8881
intro 8882
mp 8392 1658 1658
intro 8884
intro 8885
mp 8394 1658 8886
intro 8887
dne 8888
mp 8392 8883 8889
intro 8890
mp 8388 1658 1658
intro 8892
intro 8893
mp 8394 1658 8894
intro 8895
dne 8896
mp 8388 8891 8897
intro 8898
mp 8395 8899 1658
mp 8599 1658 8900
intro 8901
gen 8902
mp 8397 8592 8903
intro 8904
dne 8905
mp 8373 1658 8906
intro 8907
gen 8908
mp 8349 8366 8909
intro 8910
dne 8911
mp 8347 1658 8912
intro 8913
gen 8914
mp 8260 8336 8915
intro 8916
dne 8917
intro 8918
= 25 168
imp 8920 89
all 8921
imp 8922 89
imp 186 108
imp 8923 8924
spec 124 193 8534
spec 8925 17 8926
spec 102 1 1658
mp 102 8927 8928
mp 495 8929 1658
mp 352 8919 8930
intro 8931
intro 8932
gen 8933
mp 8284 8335 8934
mp 8263 8271 8935
intro 8936
intro 8937
intro 8938
gen 8939
gen 8940
gen 8941
gen 8942
mp 736 8250 8943
intro 8944
+ 542 5
= 8946 267
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
imp 688 8951
imp 8952 89
+ 542 17
= 8954 267
imp 8955 89
all 8956
imp 8957 89
imp 8958 89
imp 532 8959
imp 8960 89
= 737 8375
imp 8962 89
all 8963
imp 8964 89
* 8375 1
+ 8966 112
= 8967 584
imp 8968 89
all 8969
imp 8970 89
imp 8971 89
imp 8965 8972
imp 8973 89
= 7 8375
imp 8975 89
all 8976
imp 8977 89
+ 8966 5
= 8979 584
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
imp 8978 8984
imp 8985 89
imp 8986 1659
imp 8974 8987
* 8406 1
+ 8989 17
= 8990 591
imp 8991 89
all 8992
imp 8993 89
imp 8994 89
imp 8410 8995
imp 8996 89
= 7 8406
imp 8998 89
all 8999
imp 9000 89
+ 8989 5
= 9002 591
imp 9003 89
all 9004
imp 9005 89
imp 9006 89
imp 9001 9007
imp 9008 89
imp 9009 104
imp 8997 9010
all 9011
= 659 762
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
imp 658 9017
imp 9018 89
= 377 762
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
imp 375 9024
imp 9025 89
imp 9026 104
imp 9019 9027
all 9028
all 9029
spec 678 127 1658
spec 9030 252 9031
spec 9012 5 9032
spec 8988 1 9033
+ 8380 5
= 584 9035
imp 9036 89
all 9037
imp 9038 89
imp 9039 89
imp 8978 9040
imp 9041 89
imp 9042 8986
* 586 1
+ 9044 5
= 9045 591
imp 9046 89
all 9047
imp 9048 89
imp 9049 89
imp 590 9050
imp 9051 89
imp 600 9052
all 9053
= 762 259
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
imp 257 9059
imp 9060 89
= 391 762
imp 9062 89
all 9063
imp 9064 89
imp 9065 89
imp 257 9066
imp 9067 89
imp 9061 9068
all 9069
all 9070
spec 683 127 1658
spec 9071 112 9072
spec 9054 17 9073
spec 9043 5 9074
mp 541 9075 1658
mp 8961 9034 9076
spec 9043 1 9074
mp 696 9078 1658
mp 8953 9077 9079
intro 9080
intro 9081
gen 9082
gen 9083
gen 9084
gen 9085
gen 9086
mp 703 8945 9087
intro 9088
mp 257 1658 1658
intro 9090
intro 9091
mp 265 1658 9092
intro 9093
dne 9094
mp 257 1658 9095
mp 263 1658 1658
intro 9097
intro 9098
mp 265 1658 9099
intro 9100
dne 9101
spec 8956 1 1658
* 500 5
+ 9104 17
= 9105 1
= 1 267
refl 127
law 9108
subst 9107 127 259 1658 9109
= 9105 42
= 542 533
spec 66 253 1658
spec 9112 1 9113
refl 391
law 9115
subst 9111 390 258 9114 9116
subst 9106 259 127 9110 9117
mp 392 9103 9118
intro 9119
mp 8958 1658 9120
intro 9121
gen 9122
mp 262 9102 9123
intro 9124
dne 9125
mp 395 9096 9126
intro 9127
intro 9128
gen 9129
gen 9130
gen 9131
gen 9132
mp 684 9089 9133
intro 9134
imp 645 89
all 9136
+ 640 17
= 641 9138
+ 1 127
= 9140 5259
imp 9141 2103
= 5238 13
imp 9143 2230
all 9144
spec 46 112 1658
spec 9145 17 9146
spec 9142 640 9147
+ 5909 127
= 9149 1
= 584 1
* 635 1
+ 9152 112
+ 5909 112
= 9153 9154
imp 352 1659
imp 121 9156
spec 214 5 1658
spec 9157 1 9158
= 737 635
imp 9160 89
all 9161
imp 9162 89
= 634 861
imp 9164 89
all 9165
imp 9166 89
+ 1016 112
= 9168 584
+ 9152 127
= 9170 584
imp 9171 204
imp 9169 9172
imp 9167 9173
= 3758 1281
imp 9175 89
all 9176
imp 9177 89
+ 1169 127
= 9179 591
* 861 1
+ 9181 267
= 9182 591
imp 9183 204
imp 9180 9184
imp 9178 9185
all 9186
= 3818 2021
imp 9188 89
all 9189
imp 9190 89
+ 1282 267
= 9192 762
* 1281 1
+ 9194 17
= 9195 762
imp 9196 204
imp 9193 9197
imp 9191 9198
all 9199
all 9200
= 634 2137
imp 9202 89
all 9203
imp 9204 89
+ 2022 112
= 9206 795
* 2021 1
+ 9208 17
= 9209 795
imp 9210 204
imp 9207 9211
imp 9205 9212
all 9213
all 9214
all 9215
= 641 1234
= 644 1234
imp 9218 204
imp 9217 9219
imp 639 9220
all 9221
all 9222
all 9223
all 9224
spec 653 267 1658
spec 9225 127 9226
spec 9216 17 9227
spec 9201 112 9228
spec 9187 1 9229
spec 9174 5 9230
mp 9163 9231 1658
mp 645 9232 1658
mp 642 9233 1658
mp 108 9159 9234
= 3758 861
imp 9236 89
all 9237
imp 9238 89
= 9149 584
= 9153 584
imp 9241 352
imp 9240 9242
imp 9239 9243
= 3818 1281
imp 9245 89
all 9246
imp 9247 89
+ 1169 267
= 9249 591
+ 9181 127
= 9251 591
imp 9252 204
imp 9250 9253
imp 9248 9254
all 9255
= 3876 2021
imp 9257 89
all 9258
imp 9259 89
+ 1282 584
= 9261 762
imp 9262 9197
imp 9260 9263
all 9264
all 9265
spec 9216 112 9227
spec 9266 17 9267
spec 9256 5 9268
spec 9244 1 9269
mp 639 9270 1658
mp 642 9271 1658
mp 645 9272 1658
mp 204 9235 9273
subst 2946 5 1 9274 3029
subst 1660 1 5 9275 1692
refl 9138
law 9277
subst 9155 5 1 9276 9278
= 1 9168
refl 644
law 9281
subst 9280 644 267 1658 9282
subst 9151 644 9138 9279 9283
subst 9150 267 9138 9284 1658
mp 9139 9148 9285
mp 1988 1658 9286
intro 9287
gen 9288
mp 9137 1658 9289
intro 9290
dne 9291
mp 37 1658 9292
intro 9293
gen 9294
mp 662 1658 9295
intro 9296
dne 9297
intro 9298
mp 670 1658 1658
intro 9300
intro 9301
mp 672 1658 9302
intro 9303
dne 9304
mp 670 9299 9305
intro 9306
mp 375 1658 1658
intro 9308
intro 9309
mp 672 1658 9310
intro 9311
dne 9312
mp 375 9307 9313
intro 9314
mp 673 9315 1658
intro 9316
mp 663 1658 1658
intro 9318
intro 9319
mp 665 1658 9320
intro 9321
dne 9322
mp 663 9317 9323
intro 9324
mp 658 1658 1658
intro 9326
intro 9327
mp 665 1658 9328
intro 9329
dne 9330
mp 658 9325 9331
intro 9332
mp 666 9333 1658
intro 9334
intro 9335
gen 9336
gen 9337
gen 9338
gen 9339
mp 679 9135 9340
intro 9341
s 9149
+ 9343 1
= 9344 9149
imp 9345 89
all 9346
imp 9347 89
spec 181 641 1658
+ 9168 1
= 9350 9149
imp 9351 89
all 9352
imp 9353 89
= 9344 9168
imp 9355 89
all 9356
imp 9357 89
+ 6277 267
s 9359
+ 9360 1
* 861 17
+ 9362 127
= 9361 9363
imp 9364 89
all 9365
imp 9366 89
+ 9363 1
= 9368 5
imp 9369 89
all 9370
imp 9371 89
= 9361 5
imp 9373 89
all 9374
imp 9375 89
imp 9372 9376
imp 9367 9377
* 1281 127
+ 9379 584
s 9380
+ 9381 1
= 9382 17
imp 9383 89
all 9384
imp 9385 89
= 9382 5
imp 9387 89
all 9388
imp 9389 89
imp 108 9390
imp 9386 9391
all 9392
s 641
spec 125 9394 1658
spec 9393 644 9395
spec 9378 641 9396
+ 5909 635
+ 9398 1
= 9399 9168
imp 9400 89
all 9401
imp 9402 89
= 9344 9398
imp 9404 89
all 9405
imp 9406 89
+ 6277 861
= 9361 9408
imp 9409 89
all 9410
imp 9411 89
+ 9408 1
= 9413 5
imp 9414 89
all 9415
imp 9416 89
imp 9417 9376
imp 9412 9418
+ 640 633
spec 9393 9420 9395
spec 9419 644 9421
+ 5909 633
+ 9423 1
= 9424 9398
imp 9425 89
all 9426
imp 9427 89
= 9344 9423
imp 9429 89
all 9430
imp 9431 89
+ 6277 635
= 9361 9433
imp 9434 89
all 9435
imp 9436 89
+ 9433 1
= 9438 5
imp 9439 89
all 9440
imp 9441 89
imp 9442 9376
imp 9437 9443
+ 640 371
spec 9393 9445 9395
spec 9444 9420 9446
= 9394 9445
= 9343 1
imp 9449 9376
spec 110 9394 1658
spec 9450 9445 9451
= 1 9423
addS 640 112
law 9454
refl 9445
law 9456
subst 9453 9445 9394 9455 9457
mp 9448 9452 9458
mp 9432 9447 9459
+ 5909 1
= 9461 5909
imp 9462 89
all 9463
imp 9464 89
+ 6277 1
= 9466 6277
imp 9467 89
all 9468
imp 9469 89
= 3758 5
imp 9471 89
all 9472
imp 9473 89
+ 6277 5
= 9438 9475
imp 9476 89
all 9477
imp 9478 89
imp 9474 9479
imp 9470 9480
+ 9379 1
= 9482 9379
imp 9483 89
all 9484
imp 9485 89
+ 9379 17
+ 9487 1
+ 9379 5
= 9488 9489
imp 9490 89
all 9491
imp 9492 89
imp 108 9493
imp 9486 9494
all 9495
+ 7386 1
= 9497 112
imp 9498 89
all 9499
imp 9500 89
+ 7386 17
+ 9502 1
= 9503 135
imp 9504 89
all 9505
imp 9506 89
imp 108 9507
imp 9501 9508
all 9509
all 9510
spec 144 640 1658
spec 9511 640 9512
spec 9496 371 9513
spec 9481 633 9514
spec 92 640 1658
mp 9465 9515 9516
mp 639 9517 1658
mp 9428 9460 9518
mp 9407 9422 9519
+ 1016 1
= 9521 9168
imp 9522 89
all 9523
imp 9524 89
= 9399 1016
imp 9526 89
all 9527
imp 9528 89
= 9413 9362
imp 9530 89
all 9531
imp 9532 89
+ 9362 1
= 9534 5
imp 9535 89
all 9536
imp 9537 89
imp 9538 9417
imp 9533 9539
+ 9379 1281
+ 9541 1
= 9542 17
imp 9543 89
all 9544
imp 9545 89
= 9542 5
imp 9547 89
all 9548
imp 9549 89
imp 108 9550
imp 9546 9551
all 9552
spec 125 9420 1658
spec 9553 643 9554
spec 9540 644 9555
* 635 168
+ 9557 1
= 9558 1016
imp 9559 89
all 9560
imp 9561 89
= 9399 9557
imp 9563 89
all 9564
imp 9565 89
* 861 371
= 9413 9567
imp 9568 89
all 9569
imp 9570 89
+ 9567 1
= 9572 5
imp 9573 89
all 9574
imp 9575 89
imp 9576 9417
imp 9571 9577
* 633 6
spec 9553 9579 9554
spec 9578 643 9580
= 9420 9579
= 9398 1
imp 9583 9417
spec 110 9420 1658
spec 9584 9579 9585
= 1 9557
mulS 633 5
law 9588
refl 9579
law 9590
subst 9587 9579 9420 9589 9591
mp 9582 9586 9592
mp 9566 9581 9593
= 9572 1169
imp 9595 89
all 9596
imp 9597 89
imp 6106 9598
imp 6276 9599
= 3876 1281
imp 9601 89
all 9602
imp 9603 89
* 1281 17
+ 9605 1
= 9606 1282
imp 9607 89
all 9608
imp 9609 89
imp 108 9610
imp 9604 9611
all 9612
= 7285 112
imp 9614 89
all 9615
imp 9616 89
* 2021 17
+ 9618 1
= 9619 148
imp 9620 89
all 9621
imp 9622 89
imp 108 9623
imp 9617 9624
all 9625
all 9626
spec 157 633 1658
spec 9627 633 9628
spec 9613 6 9629
spec 9600 1 9630
mp 6272 9631 6310
mp 186 9632 1658
mp 9562 9594 9633
mp 9529 9556 9634
= 644 644
spec 9523 17 1658
mp 9636 9637 9282
intro 9638
mp 9525 9635 9639
mp 9403 9520 9640
mp 9358 9397 9641
= 644 641
= 9168 1
imp 9644 9372
spec 110 644 1658
spec 9645 641 9646
= 1 9149
refl 641
law 9649
subst 9648 641 267 1658 9650
subst 9644 267 641 9651 1658
mp 9643 9647 9652
mp 9354 9642 9653
mp 9348 9349 9654
intro 9655
imp 204 89
spec 631 1 1658
spec 630 5 9658
mp 9657 9659 1658
mp 186 9656 9660
intro 9661
dne 9662
intro 9663
intro 9664
intro 9665
gen 9666
gen 9667
gen 9668
gen 9669
gen 9670
gen 9671
mp 654 9342 9672
intro 9673
imp 1660 89
spec 210 1 1658
spec 209 5 9676
imp 360 352
spec 206 5 1658
spec 9678 1 9679
mp 200 9680 1658
mp 204 9677 9681
imp 1659 121
spec 110 5 1658
spec 9683 1 9684
subst 1660 1 5 1658 1692
mp 104 9685 9686
mp 108 1658 9687
intro 9688
mp 9675 9682 9689
intro 9690
gen 9691
gen 9692
mp 632 9674 9693
intro 9694
+ 5 258
= 9696 127
spec 8529 258 1658
* 5 500
+ 17 9699
= 9700 1
= 25 42
spec 15 5 1658
spec 9702 258 9703
subst 9701 259 127 9110 9704
mp 9697 9698 9705
intro 9706
mp 8531 1658 9707
intro 9708
gen 9709
mp 262 9102 9710
intro 9711
dne 9712
intro 9713
gen 9714
gen 9715
gen 9716
gen 9717
mp 629 9695 9718
intro 9719
= 7 127
imp 9721 89
all 9722
imp 9723 89
* 6 267
s 9725
* 9726 1
* 8375 17
s 9728
= 9727 9729
imp 9730 89
all 9731
imp 9732 89
imp 9724 9733
all 9734
imp 9735 89
all 9736
imp 204 440
imp 317 9738
all 9739
* 6 584
s 9741
* 9742 1
* 6985 17
s 9744
= 9743 9745
imp 9746 89
all 9747
imp 9748 89
imp 495 9749
all 9750
imp 9751 89
all 9752
imp 9753 89
imp 9740 9754
imp 432 9755
spec 514 17 1658
spec 9756 5 9757
mp 565 9758 1658
mp 572 9759 1658
+ 8380 112
= 5 9761
imp 9762 89
all 9763
imp 9764 89
imp 9765 89
imp 8965 9766
imp 9767 89
imp 771 8021
imp 755 9769
all 9770
all 9771
imp 9772 89
imp 9768 9773
imp 9774 89
imp 9775 89
all 9776
imp 9777 89
s 9104
* 499 267
+ 9780 17
* 9779 9781
+ 267 9782
= 9783 534
imp 9784 89
all 9785
imp 9786 89
imp 9787 89
imp 532 9788
imp 9789 89
* 8406 112
s 9791
* 8405 591
+ 9793 127
* 9792 9794
+ 591 9795
= 9796 593
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
imp 590 9801
imp 9802 89
imp 600 9803
imp 583 9804
all 9805
all 9806
imp 9807 89
imp 9790 9808
imp 9809 89
s 390
* 252 127
+ 9812 5
* 9811 9813
+ 127 9814
spec 9776 9815 1658
= 25 499
imp 9817 89
all 9818
imp 9819 89
imp 121 7213
spec 175 5 1658
spec 9821 252 9822
= 128 499
imp 9824 89
all 9825
imp 9826 89
imp 2620 121
imp 2847 9828
imp 108 707
imp 1314 9830
all 9831
spec 125 5 1658
spec 9832 112 9833
spec 9829 252 9834
mp 2616 9835 1658
+ 6883 1
= 9837 499
imp 9838 89
all 9839
imp 9840 89
= 128 6883
imp 9842 89
all 9843
imp 9844 89
* 51 267
= 1329 9846
imp 9847 89
all 9848
imp 9849 89
+ 9846 1
= 9851 5
imp 9852 89
all 9853
imp 9854 89
imp 9855 2620
imp 9850 9856
imp 108 7818
imp 2674 9858
all 9859
spec 125 112 1658
spec 9860 6405 9861
spec 9857 252 9862
= 112 6405
imp 2625 2620
spec 110 112 1658
spec 9865 6405 9866
= 1 6883
spec 56 112 1658
refl 6405
law 9870
subst 9868 6405 112 9869 9871
mp 9864 9867 9872
mp 9845 9863 9873
= 128 127
imp 9875 89
all 9876
imp 9877 89
= 304 371
imp 9879 89
all 9880
imp 9881 89
= 304 633
imp 9883 89
all 9884
imp 9885 89
= 9851 640
imp 9887 89
all 9888
imp 9889 89
imp 2620 9890
imp 9886 9891
= 304 635
imp 9893 89
all 9894
imp 9895 89
+ 5995 1
= 9897 1016
imp 9898 89
all 9899
imp 9900 89
imp 108 9901
imp 9896 9902
all 9903
= 9897 148
imp 9905 89
all 9906
imp 9907 89
imp 108 9908
imp 565 9909
all 9910
all 9911
spec 157 51 1658
spec 9912 168 9913
spec 9904 112 9914
spec 9892 112 9915
spec 308 17 1658
mp 9882 9916 9917
spec 92 112 1658
mp 9878 9918 9919
mp 9841 9874 9920
mp 9827 9836 9921
mp 9820 9823 9922
mp 532 1658 9923
* 1 9813
+ 9925 127
* 9926 253
+ 9927 5
= 9815 9928
spec 9785 9926 1658
s 542
* 9931 9781
+ 267 9932
* 1 9781
+ 9934 267
* 9935 500
+ 9936 17
= 9933 9937
s 8966
* 8374 584
+ 9940 5
* 9939 9941
+ 584 9942
* 1 9941
+ 9944 584
* 9945 8375
+ 9946 5
= 9943 9947
all 9948
s 8989
* 8405 17
+ 9951 5
* 9950 9952
+ 17 9953
* 1 9952
+ 9955 17
* 9956 8406
+ 9957 5
= 9954 9958
all 9959
all 9960
spec 527 252 1658
spec 9961 127 9962
spec 9949 5 9963
spec 9938 1 9964
mp 9929 9930 9965
intro 9966
mp 9787 9924 9967
intro 9968
mp 9790 1658 9969
= 9044 9795
imp 9971 89
all 9972
imp 9973 89
* 7548 1
= 9975 5
imp 9976 89
all 9977
imp 9978 89
+ 762 5
= 9980 7585
imp 9981 89
all 9982
imp 9983 89
imp 9984 89
imp 7584 9985
imp 9986 89
imp 9979 9987
imp 7592 9988
+ 9940 112
* 9729 9990
= 169 7594
imp 9992 89
all 9993
imp 9994 89
+ 7599 17
= 795 9996
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
imp 9995 10001
imp 10002 89
* 7594 1
= 10004 5
imp 10005 89
all 10006
imp 10007 89
+ 795 5
= 10009 9996
imp 10010 89
all 10011
imp 10012 89
imp 10013 89
imp 9995 10014
imp 10015 89
imp 10008 10016
imp 10003 10017
all 10018
= 169 8142
imp 10020 89
all 10021
imp 10022 89
+ 8147 17
= 1234 10024
imp 10025 89
all 10026
imp 10027 89
imp 10028 89
imp 10023 10029
imp 10030 89
* 8142 1
= 10032 5
imp 10033 89
all 10034
imp 10035 89
+ 1234 5
= 10037 10024
imp 10038 89
all 10039
imp 10040 89
imp 10041 89
imp 10023 10042
imp 10043 89
imp 10036 10044
imp 10031 10045
all 10046
all 10047
= 1496 534
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
imp 532 10053
imp 10054 89
+ 1496 5
= 10056 534
imp 10057 89
all 10058
imp 10059 89
imp 10060 89
imp 532 10061
imp 10062 89
imp 546 10063
imp 10055 10064
all 10065
all 10066
all 10067
spec 560 584 1658
spec 10068 267 10069
spec 10048 5 10070
spec 10019 1 10071
spec 9989 9991 10072
mp 600 10073 1658
= 9044 9792
imp 10075 89
all 10076
imp 10077 89
* 861 591
s 10079
* 10080 127
s 10081
= 9975 10082
imp 10083 89
all 10084
imp 10085 89
* 10082 5
= 9975 10087
imp 10088 89
all 10089
imp 10090 89
imp 10086 10091
= 10004 17
imp 10093 89
all 10094
imp 10095 89
= 10004 69
imp 10097 89
all 10098
imp 10099 89
imp 10096 10100
all 10101
spec 337 9726 1658
spec 10102 9729 10103
spec 10092 9990 10104
= 7 584
imp 10106 89
all 10107
imp 10108 89
* 6 591
s 10110
* 10111 1
= 10112 10082
imp 10113 89
all 10114
imp 10115 89
imp 10109 10116
spec 10117 5 1658
mp 583 10118 1658
mp 10078 10105 10119
mp 9974 10074 10120
intro 10121
intro 10122
gen 10123
gen 10124
mp 9807 9970 10125
intro 10126
mp 9810 9816 10127
intro 10128
mp 9778 1658 10129
intro 10130
gen 10131
mp 9737 9760 10132
intro 10133
dne 10134
intro 10135
intro 10136
intro 10137
gen 10138
gen 10139
gen 10140
gen 10141
mp 624 9720 10142
intro 10143
mp 532 1658 1658
intro 10145
intro 10146
mp 540 1658 10147
intro 10148
dne 10149
mp 532 1658 10150
mp 538 1658 1658
intro 10152
intro 10153
mp 540 1658 10154
intro 10155
dne 10156
+ 584 17
= 10158 9761
imp 10159 89
all 10160
imp 10161 89
= 8966 17
imp 10163 89
all 10164
+ 591 112
+ 8411 127
= 10166 10167
imp 10168 89
all 10169
imp 10170 89
* 8 8375
+ 10172 112
= 10158 10173
spec 10169 8 1658
* 18 8406
+ 10176 127
= 5259 10177
* 5 8375
+ 10179 112
= 1 591
refl 584
law 10182
subst 10181 584 10180 1658 10183
* 17 8406
+ 10185 127
+ 10186 1
= 10187 10177
* 8406 5
= 1 10189
refl 8966
law 10191
subst 10190 8966 17 1658 10192
subst 1650 17 8966 10193 5795
+ 10186 10189
= 10195 1
* 1 4296
* 5 4296
+ 268 112
+ 10198 10199
+ 5 10200
+ 4287 10201
+ 10197 10202
+ 1 10203
= 1 10177
= 10177 1
+ 10198 268
+ 5 10207
+ 4287 10208
+ 10197 10209
+ 1 10210
+ 10211 112
* 267 584
* 5 10213
* 17 10213
+ 10215 5786
+ 17 10216
+ 922 10217
+ 10214 10218
+ 5 10219
+ 10220 127
= 10221 1
+ 10210 112
+ 1 10223
+ 10219 127
+ 5 10225
= 10226 8
= 10225 1
+ 10209 112
+ 10197 10229
+ 10218 127
+ 10214 10231
+ 10214 1
= 10232 10233
= 10231 1
+ 10208 112
+ 4287 10236
+ 10217 127
+ 922 10238
+ 922 1
= 10239 10240
= 10238 1
+ 10207 112
+ 5 10243
+ 10216 127
+ 17 10245
= 10246 25
+ 10216 1
+ 5786 1
+ 10215 10249
= 10248 10250
* 584 591
* 112 10252
+ 10253 5
+ 10254 1
+ 10253 8
= 10255 10256
all 10257
spec 23 10198 1658
spec 10258 268 10259
spec 10251 112 10260
refl 10244
law 10262
subst 10247 10243 10200 10261 10263
+ 10217 1
+ 17 10248
= 10265 10266
+ 112 8
= 159 10268
all 10269
spec 23 5 1658
spec 10270 10207 10271
spec 10267 112 10272
subst 10242 10244 10201 10264 10273
refl 10237
law 10275
subst 10241 10236 10201 10274 10276
+ 10218 1
+ 922 10265
= 10278 10279
+ 3639 5
+ 10281 1
+ 3639 8
= 10282 10283
all 10284
spec 23 4287 1658
spec 10285 10208 10286
spec 10280 112 10287
subst 10235 10237 10202 10277 10288
refl 10230
law 10290
subst 10234 10229 10202 10289 10291
+ 10219 1
+ 10214 10278
= 10293 10294
* 17 10252
+ 10296 5
+ 10297 1
+ 10296 8
= 10298 10299
all 10300
spec 23 10197 1658
spec 10301 10209 10302
spec 10295 112 10303
subst 10228 10230 10203 10292 10304
refl 10224
law 10306
subst 10227 10223 10203 10305 10307
+ 10220 1
+ 5 10293
= 10309 10310
spec 23 1 1658
spec 22 10210 10312
spec 10311 112 10313
subst 10222 10224 10204 10308 10314
= 10177 9140
= 10176 1
+ 4296 267
+ 51 10318
* 13 10319
+ 5 17
+ 10213 584
+ 51 10322
* 10321 10323
= 10324 1
+ 10197 4287
+ 1 10326
+ 10327 10208
+ 10214 922
+ 5 10329
+ 10330 10217
= 10331 1
+ 10326 10208
+ 1 10333
+ 10329 10217
+ 5 10335
= 10336 8
+ 10329 1
+ 10214 10240
= 10338 10339
spec 10301 4287 10302
spec 10340 10208 10341
refl 10334
law 10343
subst 10337 10333 10210 10342 10344
+ 10330 1
+ 5 10338
= 10346 10347
spec 22 10326 10312
spec 10348 10208 10349
subst 10332 10334 10211 10345 10350
* 1 10319
* 5 10319
+ 10352 10353
* 5 10323
* 17 10323
+ 10355 10356
= 10357 1
+ 10327 10353
+ 10330 10356
= 10360 10346
= 10356 1
* 5 51
* 5 10318
+ 10363 10364
* 17 51
* 17 10322
+ 10366 10367
= 10368 1
+ 5 10364
+ 17 10367
= 10371 25
+ 10213 1
* 17 10373
+ 10215 70
= 10374 10375
* 112 8
+ 148 326
= 10377 10378
all 10379
spec 74 5 1658
spec 10380 4296 10381
spec 10376 267 10382
refl 10370
law 10384
subst 10372 10364 10207 10383 10385
+ 1 10367
= 10368 10387
refl 10365
law 10389
subst 10388 10363 5 4953 10390
subst 10369 10370 10208 10386 10391
* 17 304
+ 10366 70
= 10393 10394
spec 10380 51 10381
spec 10395 10318 10396
subst 10362 10365 10208 10392 10397
refl 10359
law 10399
subst 10361 10353 10208 10398 10400
+ 1 10356
= 10357 10402
= 10355 1
* 1 10318
+ 52 10405
* 5 10322
+ 10363 10407
= 10408 1
+ 1 10405
+ 5 10407
= 10411 8
* 5 10373
+ 10214 59
= 10413 10414
spec 74 1 1658
spec 73 4296 10416
spec 10415 267 10417
refl 10410
law 10419
subst 10412 10405 10326 10418 10420
+ 1 10407
= 10408 10422
spec 53 1 1658
refl 10406
law 10425
subst 10423 52 1 10424 10426
subst 10409 10410 10327 10421 10427
* 5 304
+ 10363 59
= 10429 10430
spec 73 51 10416
spec 10431 10318 10432
subst 10404 10406 10327 10428 10433
refl 10354
law 10435
subst 10403 10352 10327 10434 10436
subst 10358 10359 10328 10401 10437
* 10321 1
+ 59 70
= 10439 10440
spec 80 1 1658
spec 79 5 10442
spec 10441 10319 10443
subst 10325 10354 10328 10438 10444
subst 10325 10328 10211 10351 10445
* 13 8375
* 10321 8406
= 10448 10439
= 8406 1
+ 10318 51
+ 10322 51
= 10452 1
+ 51 267
+ 4296 10454
+ 10213 304
+ 51 10373
= 10456 10457
+ 10252 8
+ 10252 1
+ 5 10460
= 10459 10461
all 10462
spec 34 4296 1658
spec 10463 51 10464
spec 10458 267 10465
+ 4296 5302
+ 584 51
+ 10213 10468
= 10469 10373
+ 1 584
= 1488 10471
spec 15 267 1658
spec 10472 51 10473
refl 10467
law 10475
subst 10470 5302 10454 10474 10476
+ 10322 1
+ 10213 1488
= 10478 10479
+ 10252 5
+ 10481 1
= 10482 10459
all 10483
spec 23 4296 1658
spec 10484 267 10485
spec 10480 51 10486
subst 10453 10467 10455 10477 10487
subst 10453 10455 10319 10466 10488
s 10318
= 1 10452
+ 10318 0
s 10492
+ 10322 0
s 10494
= 10495 193
add0 10318
law 10497
refl 10493
law 10499
subst 10496 10492 10318 10498 10500
addS 10318 0
law 10502
subst 10453 10493 10490 10501 10503
refl 10451
law 10505
subst 10491 10451 10490 10504 10506
= 8406 193
= 8405 1
* 5288 267
* 10454 584
= 10511 1
+ 267 4296
spec 10472 4296 10473
+ 9846 4296
* 51 584
+ 10516 10213
+ 1 10213
= 10517 10518
spec 56 267 1658
refl 10515
law 10521
subst 10519 9846 267 10520 10522
* 10454 1
+ 55 1268
= 10524 10525
+ 51 5
* 10527 1
+ 55 59
= 10528 10529
all 10530
spec 80 51 1658
spec 10531 127 10532
spec 10526 267 10533
subst 10512 10515 10513 10523 10534
subst 10512 10513 10318 10514 10535
= 8405 5039
= 635 1
= 1 5302
= 5302 1
+ 127 0
s 10541
= 4864 193
add0 127
law 10544
refl 10542
law 10546
subst 10543 10541 127 10545 10547
addS 127 0
law 10549
subst 10540 10542 633 10548 10550
refl 5300
law 10552
subst 10539 5300 633 10551 10553
subst 10538 5300 5288 5305 10554
refl 8374
law 10556
subst 10537 633 5288 10555 10557
subst 10509 10510 10318 10536 10558
refl 8375
law 10560
subst 10508 8374 10318 10559 10561
subst 10450 10490 10451 10507 10562
subst 10450 10451 10319 10489 10563
refl 10447
law 10565
subst 10449 8375 10319 10564 10566
= 10176 8411
spec 9702 1 9703
refl 10172
law 10570
subst 10568 8 13 10569 10571
subst 10317 10447 10320 10567 10572
subst 10317 10320 10211 10446 10573
refl 10173
law 10575
subst 10316 10172 10211 10574 10576
subst 10206 10212 10204 10315 10577
subst 10205 10173 10204 10578 10576
+ 10201 10327
+ 5786 127
+ 10215 10581
+ 17 10582
+ 10583 10330
= 10584 1
+ 4287 10200
+ 10197 10586
+ 1 10587
+ 5 10588
+ 922 10582
+ 10214 10590
+ 5 10591
+ 17 10592
= 10593 1
+ 5 10587
+ 1 10595
+ 17 10591
+ 5 10597
= 10598 8
= 10597 1
+ 5 10586
+ 10197 10601
+ 17 10590
+ 10214 10603
= 10604 10233
+ 17 10240
+ 922 25
= 10606 10607
+ 5 113
= 10268 10609
all 10610
spec 34 5 1658
spec 10611 4287 10612
spec 10608 10200 10613
refl 10602
law 10615
subst 10605 10601 10202 10614 10616
+ 17 10233
+ 10214 25
= 10618 10619
spec 10611 10197 10612
spec 10620 10586 10621
subst 10600 10602 10203 10617 10622
refl 10596
law 10624
subst 10599 10595 10203 10623 10625
spec 10611 1 10612
spec 32 10587 10627
subst 10594 10596 10204 10626 10628
+ 10200 10327
+ 5 10630
+ 10582 10330
+ 17 10632
= 10633 25
= 10632 1
+ 4287 10199
+ 10197 10636
+ 1 10637
+ 10198 10638
+ 922 10581
+ 10214 10640
+ 5 10641
+ 10215 10642
= 10643 1
+ 10198 10637
+ 1 10645
+ 10215 10641
+ 5 10647
= 10648 8
= 10647 1
+ 10198 10636
+ 10197 10651
+ 10215 10640
+ 10214 10653
= 10654 10233
+ 10215 10240
+ 10215 1
+ 922 10657
= 10656 10658
+ 10253 1
+ 5 10660
= 10256 10661
all 10662
spec 34 10198 1658
spec 10663 4287 10664
spec 10659 10199 10665
refl 10652
law 10667
subst 10655 10651 10586 10666 10668
+ 10215 10233
+ 10214 10657
= 10670 10671
spec 10663 10197 10664
spec 10672 10636 10673
subst 10650 10652 10587 10669 10674
refl 10646
law 10676
subst 10649 10645 10587 10675 10677
+ 10215 8
+ 5 10657
= 10679 10680
spec 10663 1 10664
spec 10681 10637 10682
subst 10644 10646 10588 10678 10683
+ 10199 10327
+ 10198 10685
+ 10581 10330
+ 10215 10687
= 10688 10657
= 10687 1
+ 4287 112
+ 10197 10691
+ 1 10692
+ 268 10693
+ 922 127
+ 10214 10695
+ 5 10696
+ 5786 10697
= 10698 1
+ 268 10692
+ 1 10700
+ 5786 10696
+ 5 10702
= 10703 8
= 10702 1
+ 268 10691
+ 10197 10706
+ 5786 10695
+ 10214 10708
= 10709 10233
+ 5786 10240
+ 922 10249
= 10711 10712
+ 6605 8
+ 6605 1
+ 5 10715
= 10714 10716
all 10717
spec 34 268 1658
spec 10718 4287 10719
spec 10713 112 10720
refl 10707
law 10722
subst 10710 10706 10636 10721 10723
+ 5786 10233
+ 10214 10249
= 10725 10726
spec 10718 10197 10719
spec 10727 10691 10728
subst 10705 10707 10637 10724 10729
refl 10701
law 10731
subst 10704 10700 10637 10730 10732
+ 5786 8
+ 5 10249
= 10734 10735
spec 10718 1 10719
spec 10736 10692 10737
subst 10699 10701 10638 10733 10738
+ 112 10327
+ 268 10740
+ 127 10330
+ 5786 10742
= 10743 10249
= 10742 1
+ 112 10326
+ 1 10746
+ 127 10329
+ 5 10748
= 10749 8
= 10748 1
+ 112 4287
+ 10197 10752
+ 127 922
+ 10214 10754
= 10755 10233
= 128 9140
spec 15 112 1658
spec 10757 4287 10758
refl 10753
law 10760
subst 10756 10752 10691 10759 10761
+ 127 10233
+ 10214 128
= 10763 10764
+ 267 8
+ 5 1329
= 10766 10767
all 10768
spec 34 112 1658
spec 10769 10197 10770
spec 10765 4287 10771
subst 10751 10753 10692 10762 10772
refl 10747
law 10774
subst 10750 10746 10692 10773 10775
spec 10769 1 10770
spec 5295 10326 10777
subst 10745 10747 10693 10776 10778
refl 10741
law 10780
subst 10744 10740 10693 10779 10781
+ 10581 1
+ 5786 128
= 10783 10784
+ 6605 5
+ 10786 1
= 10787 10714
all 10788
spec 23 268 1658
spec 10789 112 10790
spec 10785 10327 10791
subst 10690 10741 10694 10782 10792
subst 10690 10694 10638 10739 10793
refl 10686
law 10795
subst 10689 10685 10638 10794 10796
+ 10582 1
+ 10215 10783
= 10798 10799
spec 10258 10199 10259
spec 10800 10327 10801
subst 10635 10686 10639 10797 10802
subst 10635 10639 10588 10684 10803
refl 10631
law 10805
subst 10634 10630 10588 10804 10806
+ 10583 1
+ 17 10798
= 10808 10809
spec 10270 10200 10271
spec 10810 10327 10811
subst 10585 10631 10589 10807 10812
subst 10585 10589 10204 10629 10813
+ 10201 8966
+ 10583 10189
= 10816 10808
= 10189 1
* 10319 1
* 10323 5
= 10820 1
* 10318 1
+ 55 10822
* 10322 5
+ 233 10824
= 10825 1
+ 1 10822
+ 5 10824
= 10828 8
= 10824 1
+ 4346 1268
* 10213 5
+ 10832 6528
= 10833 1
+ 10197 1268
+ 10214 6528
= 10836 10233
= 1539 5039
spec 66 267 1658
spec 10838 1 10839
refl 10835
law 10841
subst 10837 1268 4287 10840 10842
+ 1 6528
= 10833 10844
= 10832 1
* 127 4287
* 267 922
= 10848 1
* 2165 267
* 268 1
* 5 1268
= 10851 10852
spec 85 127 5169
spec 10853 267 10854
* 1413 267
* 4327 584
= 10857 5039
spec 4288 1 4289
refl 10856
law 10860
subst 10858 1413 2165 10859 10861
= 1 10857
spec 6532 1 6533
spec 4330 267 10864
subst 10863 10856 10847 10865 10861
subst 10849 10856 10850 10862 10866
subst 10849 10850 10197 10855 10867
* 267 6528
= 10869 1268
refl 4347
law 10871
subst 10870 1268 4287 10840 10872
* 10213 1
* 267 1539
= 10874 10875
spec 6532 267 6533
spec 10876 1 10877
subst 10846 4347 10847 10873 10878
subst 10846 10847 10197 10868 10879
refl 10831
law 10881
subst 10845 4346 10197 10880 10882
subst 10834 10835 10326 10843 10883
* 10322 1
+ 10874 1539
= 10885 10886
* 10481 1
* 10252 1
+ 10889 59
= 10888 10890
all 10891
spec 80 4296 1658
spec 10892 267 10893
spec 10887 1 10894
subst 10830 10831 10326 10884 10895
refl 10827
law 10897
subst 10829 10822 10326 10896 10898
+ 1 10824
= 10825 10900
spec 56 1 1658
refl 10823
law 10903
subst 10901 55 1 10902 10904
subst 10826 10827 10327 10899 10905
* 10323 1
+ 55 10885
= 10907 10908
spec 10531 10318 10532
spec 10909 1 10910
subst 10821 10823 10327 10906 10911
= 10189 64
subst 10913 8375 10319 10564 10192
subst 10818 10819 10327 10912 10914
refl 10815
law 10916
subst 10817 8966 10327 10915 10917
+ 1 10189
= 10195 10919
= 10186 1
= 10186 9140
= 10185 1
= 10185 70
refl 10179
law 10925
subst 10924 8375 10319 10564 10926
subst 10923 10353 10208 10398 10927
refl 10180
law 10929
subst 10922 10179 10208 10928 10930
subst 10921 10236 10201 10274 10931
+ 10180 8966
refl 10933
law 10934
subst 10920 10180 10201 10932 10935
subst 10196 10815 10580 10918 10936
subst 10196 10580 10204 10814 10937
subst 10196 10204 10173 10579 10938
subst 10188 8966 17 10194 10939
subst 10178 10180 584 10184 10940
mp 10174 10175 10941
intro 10942
mp 10171 1658 10943
intro 10944
gen 10945
mp 10165 1658 10946
intro 10947
dne 10948
mp 10162 1658 10949
intro 10950
gen 10951
mp 537 10157 10952
intro 10953
dne 10954
mp 551 10151 10955
intro 10956
intro 10957
intro 10958
gen 10959
gen 10960
gen 10961
gen 10962
gen 10963
mp 561 10144 10964
intro 10965
+ 4281 17
* 738 10967
+ 112 10968
= 10969 1
* 1 4304
* 1 3645
* 112 112
* 17 10973
* 1 10974
+ 17 3645
+ 5 10976
+ 10975 10977
+ 10972 10978
+ 10971 10979
+ 64 10980
* 5 10967
+ 10982 112
* 10983 633
+ 10984 17
= 1 10985
= 10985 1
+ 10975 10976
+ 10972 10988
+ 10971 10989
+ 64 10990
+ 10991 5
* 5 4283
* 127 127
* 112 10994
* 5 10995
+ 112 4292
+ 10996 10997
+ 4293 10998
+ 10993 10999
+ 3412 11000
+ 11001 17
= 11002 1
+ 10990 5
+ 64 11004
+ 11000 17
+ 3412 11006
+ 3412 1
= 11007 11008
= 11006 1
+ 10989 5
+ 10971 11011
+ 10999 17
+ 10993 11013
+ 10993 1
= 11014 11015
= 11013 1
+ 10988 5
+ 10972 11018
+ 10998 17
+ 4293 11020
+ 4293 1
= 11021 11022
= 11020 1
+ 10976 5
+ 10975 11025
+ 10997 17
+ 10996 11027
+ 10996 1
= 11028 11029
= 11027 1
+ 5 3645
+ 17 11032
+ 112 25
+ 17 113
= 11034 11035
spec 5296 5 5297
spec 11036 3645 11037
+ 3645 5
+ 17 11039
+ 4292 17
+ 112 11041
= 11042 113
+ 4292 1
+ 1 4292
= 11044 11045
spec 15 3645 1658
spec 11046 5 11047
refl 11040
law 11049
subst 11043 11039 11032 11048 11050
+ 10997 1
+ 112 11044
= 11052 11053
spec 5315 3645 5316
spec 11054 5 11055
subst 11031 11040 11033 11051 11056
subst 11031 11033 10977 11038 11057
refl 11026
law 11059
subst 11030 11025 10977 11058 11060
+ 10998 1
+ 10996 11052
= 11062 11063
* 267 267
* 127 11065
* 17 11066
+ 11067 5
+ 11068 1
+ 11067 8
= 11069 11070
all 11071
spec 23 10975 1658
spec 11072 10976 11073
spec 11064 5 11074
subst 11024 11026 10978 11061 11075
refl 11019
law 11077
subst 11023 11018 10978 11076 11078
+ 10999 1
+ 4293 11062
= 11080 11081
* 17 4296
+ 11083 5
+ 11084 1
+ 11083 8
= 11085 11086
all 11087
spec 23 10972 1658
spec 11088 10988 11089
spec 11082 5 11090
subst 11017 11019 10979 11079 11091
refl 11012
law 11093
subst 11016 11011 10979 11092 11094
+ 11000 1
+ 10993 11080
= 11096 11097
* 17 869
+ 11099 5
+ 11100 1
+ 11099 8
= 11101 11102
all 11103
spec 23 10971 1658
spec 11104 10989 11105
spec 11098 5 11106
subst 11010 11012 10980 11095 11107
refl 11005
law 11109
subst 11009 11004 10980 11108 11110
+ 11001 1
+ 3412 11096
= 11112 11113
+ 11039 1
+ 3645 8
= 11115 11116
all 11117
spec 23 64 1658
spec 11118 10990 11119
spec 11114 5 11120
subst 11003 11005 10981 11111 11121
= 10985 42
= 10984 1
+ 10972 17
+ 64 11125
* 11126 5232
+ 4293 112
+ 3412 11128
* 11129 5288
= 11130 1
+ 64 10971
+ 11132 10989
+ 3412 10993
+ 11134 1
+ 3412 11015
= 11135 11136
spec 11118 10971 11119
spec 11137 10989 11138
* 64 5232
* 11125 5232
+ 11140 11141
* 3412 5288
* 11128 5288
+ 11143 11144
= 11145 1
+ 11132 11141
+ 11134 11144
= 11148 11135
= 11144 1
+ 10972 10975
+ 11151 10976
+ 4293 10996
+ 11153 1
+ 4293 11029
= 11154 11155
spec 11088 10975 11089
spec 11156 10976 11157
* 10972 5232
* 17 5232
+ 11159 11160
* 4293 5288
* 112 5288
+ 11162 11163
= 11164 1
+ 11151 11160
+ 11153 11163
= 11167 11154
= 11163 1
+ 10366 3645
* 112 51
+ 11171 4292
= 11172 11045
spec 53 17 1658
refl 11170
law 11175
subst 11173 10366 17 11174 11176
* 112 304
+ 11171 326
= 11178 11179
* 127 8
+ 3660 1413
= 11181 11182
all 11183
spec 74 17 1658
spec 11184 51 11185
spec 11180 112 11186
subst 11169 11170 10976 11177 11187
refl 11166
law 11189
subst 11168 11160 10976 11188 11190
+ 1 11163
= 11164 11192
= 11162 1
* 10972 51
* 10972 112
+ 11195 11196
* 4293 51
* 4293 127
+ 11198 11199
= 11200 1
+ 10972 11196
+ 4293 11199
= 11203 11022
= 11199 1
* 3645 112
* 1 11206
* 4292 127
* 5 11208
= 11209 59
* 4292 1
* 112 1413
= 11211 11212
all 5180
spec 86 17 1658
spec 11214 112 11215
spec 11213 112 11216
refl 11207
law 11218
subst 11210 11206 10974 11217 11219
* 4293 1
* 5 11211
= 11221 11222
spec 85 3645 5169
spec 11223 112 11224
subst 11205 11207 10975 11220 11225
refl 11202
law 11227
subst 11204 11196 10975 11226 11228
+ 1 11199
= 11200 11230
spec 53 10972 1658
refl 11197
law 11233
subst 11231 11195 10972 11232 11234
subst 11201 11202 11151 11229 11235
* 4293 304
+ 11198 11221
= 11237 11238
* 11083 8
* 11083 5
* 11083 1
+ 11241 11242
= 11240 11243
all 11244
spec 74 10972 1658
spec 11245 51 11246
spec 11239 112 11247
subst 11194 11197 11151 11236 11248
refl 11161
law 11250
subst 11193 11159 11151 11249 11251
subst 11165 11166 11152 11191 11252
* 11128 1
+ 11221 326
= 11254 11255
* 11084 1
+ 11242 59
= 11257 11258
all 11259
spec 80 10972 1658
spec 11260 17 11261
spec 11256 5232 11262
subst 11150 11161 11152 11253 11263
subst 11150 11152 10989 11158 11264
refl 11147
law 11266
subst 11149 11141 10989 11265 11267
+ 1 11144
= 11145 11269
= 11143 1
* 64 51
* 64 112
+ 11272 11273
* 3412 51
* 3412 127
+ 11275 11276
= 11277 1
+ 64 11273
+ 3412 11276
= 11280 11008
* 3412 1
* 5 70
= 11282 11283
spec 85 5 5169
spec 11284 112 11285
refl 11279
law 11287
subst 11281 11273 10971 11286 11288
+ 1 11276
= 11277 11290
spec 53 64 1658
refl 11274
law 11293
subst 11291 11272 64 11292 11294
subst 11278 11279 11132 11289 11295
* 3412 304
+ 11275 11282
= 11297 11298
* 3645 8
* 3645 5
* 3645 1
+ 11301 11302
= 11300 11303
all 11304
spec 74 64 1658
spec 11305 51 11306
spec 11299 112 11307
subst 11271 11274 11132 11296 11308
refl 11142
law 11310
subst 11270 11140 11132 11309 11311
subst 11146 11147 11133 11268 11312
* 11129 1
+ 11282 11254
= 11314 11315
* 11039 1
+ 11302 59
= 11317 11318
all 11319
spec 80 64 1658
spec 11320 11125 11321
spec 11316 5232 11322
subst 11131 11142 11133 11313 11323
subst 11131 11133 10991 11139 11324
* 11126 371
* 11129 633
= 11327 11314
= 633 1
spec 10757 51 10758
= 1 5300
= 5300 1
= 10542 193
add0 112
law 11334
refl 5267
law 11336
subst 11333 4986 112 11335 11337
addS 112 0
law 11339
subst 11332 5267 371 11338 11340
refl 5263
law 11342
subst 11331 5263 371 11341 11343
subst 11329 5263 5232 11330 11344
refl 11326
law 11346
subst 11328 371 5232 11345 11347
* 1 633
= 10984 11349
= 10983 1
+ 64 10972
+ 11352 17
+ 3412 4293
+ 11354 1
+ 3412 11022
= 11355 11356
spec 11118 10972 11119
spec 11357 17 11358
= 10983 5259
= 10982 1
* 1 11032
* 5 25
+ 3412 59
= 11363 11364
spec 73 5 10416
spec 11365 3645 11366
= 10982 59
= 10967 1
= 10967 42
spec 4318 17 4319
refl 517
law 11372
subst 11370 421 3645 11371 11373
subst 11369 11039 11032 11048 11374
refl 520
law 11376
subst 11368 517 11032 11375 11377
subst 11361 11362 11352 11367 11378
refl 521
law 11380
subst 11360 520 11352 11379 11381
subst 11351 11353 11126 11359 11382
refl 522
law 11384
subst 11350 521 11126 11383 11385
subst 11124 11326 11127 11348 11386
subst 11124 11127 10991 11325 11387
refl 523
law 11389
subst 11123 522 10991 11388 11390
subst 10987 10992 10981 11122 11391
subst 10986 523 10981 11392 11390
+ 10975 11032
+ 10972 11394
+ 10971 11395
+ 64 11396
+ 17 11397
+ 17 4292
+ 10996 11399
+ 4293 11400
+ 10993 11401
+ 3412 11402
+ 112 11403
= 11404 1
+ 17 11396
+ 64 11406
+ 112 11402
+ 3412 11408
= 11409 11008
= 11408 1
+ 17 11395
+ 10971 11412
+ 112 11401
+ 10993 11414
= 11415 11015
= 11414 1
+ 17 11394
+ 10972 11418
+ 112 11400
+ 4293 11420
= 11421 11022
= 11420 1
+ 10975 11033
+ 112 11399
+ 10996 11425
= 11426 11029
refl 11424
law 11428
subst 11427 11033 10977 11038 11429
+ 112 11029
+ 10996 113
= 11431 11432
spec 5296 10975 5297
spec 11433 11032 11434
subst 11423 11424 10978 11430 11435
refl 11419
law 11437
subst 11422 11418 10978 11436 11438
+ 112 11022
+ 4293 113
= 11440 11441
spec 5296 10972 5297
spec 11442 11394 11443
subst 11417 11419 10979 11439 11444
refl 11413
law 11446
subst 11416 11412 10979 11445 11447
+ 112 11015
+ 10993 113
= 11449 11450
spec 5296 10971 5297
spec 11451 11395 11452
subst 11411 11413 10980 11448 11453
refl 11407
law 11455
subst 11410 11406 10980 11454 11456
+ 112 11008
+ 3412 113
= 11458 11459
spec 5296 64 5297
spec 11460 11396 11461
subst 11405 11407 10981 11457 11462
= 10969 113
= 10968 1
+ 1 1043
+ 51 11466
* 11467 11032
+ 5 4299
+ 51 11469
* 11470 11399
= 11471 1
+ 10971 11151
+ 64 11473
+ 11032 11474
+ 10993 11153
+ 3412 11476
+ 11399 11477
= 11478 1
+ 10975 3645
+ 10972 11480
+ 10971 11481
+ 64 11482
+ 5 11483
+ 10996 4292
+ 4293 11485
+ 10993 11486
+ 3412 11487
+ 17 11488
= 11489 1
+ 5 11482
+ 64 11491
+ 17 11487
+ 3412 11493
= 11494 11008
= 11493 1
+ 5 11481
+ 10971 11497
+ 17 11486
+ 10993 11499
= 11500 11015
= 11499 1
+ 5 11480
+ 10972 11503
+ 17 11485
+ 4293 11505
= 11506 11022
+ 17 11029
+ 10996 25
= 11508 11509
spec 10611 10975 10612
spec 11510 3645 11511
refl 11504
law 11513
subst 11507 11503 11394 11512 11514
+ 17 11022
+ 4293 25
= 11516 11517
spec 10611 10972 10612
spec 11518 11480 11519
subst 11502 11504 11395 11515 11520
refl 11498
law 11522
subst 11501 11497 11395 11521 11523
+ 17 11015
+ 10993 25
= 11525 11526
spec 10611 10971 10612
spec 11527 11481 11528
subst 11496 11498 11396 11524 11529
refl 11492
law 11531
subst 11495 11491 11396 11530 11532
+ 17 11008
+ 3412 25
= 11534 11535
spec 10611 64 10612
spec 11536 11482 11537
subst 11490 11492 11397 11533 11538
+ 3645 11474
+ 5 11540
+ 4292 11477
+ 17 11542
= 11543 25
= 11542 1
+ 3645 11473
+ 64 11546
+ 4292 11476
+ 3412 11548
= 11549 11008
= 11548 1
+ 3645 11151
+ 10971 11552
+ 4292 11153
+ 10993 11554
= 11555 11015
= 11554 1
+ 3645 10975
+ 10972 11558
+ 4292 10996
+ 4293 11560
= 11561 11022
spec 11046 10975 11047
refl 11559
law 11564
subst 11562 11558 11480 11563 11565
+ 4292 11022
+ 4293 11044
= 11567 11568
+ 4296 8
+ 4296 1
+ 5 11571
= 11570 11572
all 11573
spec 34 3645 1658
spec 11574 10972 11575
spec 11569 10975 11576
subst 11557 11559 11481 11566 11577
refl 11553
law 11579
subst 11556 11552 11481 11578 11580
+ 4292 11015
+ 10993 11044
= 11582 11583
spec 11574 10971 11575
spec 11584 11151 11585
subst 11551 11553 11482 11581 11586
refl 11547
law 11588
subst 11550 11546 11482 11587 11589
+ 4292 11008
+ 3412 11044
= 11591 11592
spec 11574 64 11575
spec 11593 11473 11594
subst 11545 11547 11483 11590 11595
refl 11541
law 11597
subst 11544 11540 11483 11596 11598
+ 11399 1
+ 17 11044
= 11600 11601
spec 10270 3645 10271
spec 11602 11474 11603
subst 11479 11541 11484 11599 11604
subst 11479 11484 11397 11539 11605
* 51 11032
* 11466 11032
+ 11607 11608
* 51 11399
* 11469 11399
+ 11610 11611
= 11612 1
+ 11032 11608
+ 11399 11611
= 11615 11600
= 11611 1
+ 10971 10975
+ 11352 11618
+ 10993 10996
+ 11354 11620
= 11621 1
+ 10972 11618
+ 64 11623
+ 4293 11620
+ 3412 11625
= 11626 11008
+ 4293 11015
+ 10993 11022
= 11628 11629
+ 11083 1
+ 5 11631
= 11086 11632
all 11633
spec 34 10972 1658
spec 11634 10971 11635
spec 11630 10975 11636
refl 11624
law 11638
subst 11627 11623 11473 11637 11639
spec 11357 11618 11358
subst 11622 11624 11474 11640 11641
* 1043 11032
+ 11362 11643
* 5 11399
* 4299 11399
+ 11645 11646
= 11647 1
+ 11352 11643
+ 11354 11646
= 11650 11355
= 11646 1
* 1043 5
* 1043 3645
+ 11653 11654
* 4299 17
* 4299 4292
+ 11656 11657
= 11658 1
+ 10971 11654
+ 10993 11657
= 11661 11015
= 11657 1
* 112 3645
* 1 11664
* 127 4292
* 5 11666
= 11667 59
= 11666 1
* 421 112
* 4281 127
= 11671 2165
refl 11670
law 11673
subst 11672 421 3645 11371 11674
= 1 11671
* 4281 1
* 127 326
= 11677 11678
spec 4331 17 4332
spec 11679 112 11680
subst 11676 11670 11664 11681 11674
subst 11669 11670 11206 11675 11682
subst 11669 11206 10974 11217 11683
refl 11665
law 11685
subst 11668 11664 10974 11684 11686
spec 5168 3645 5170
subst 11663 11665 10975 11687 11688
refl 11660
law 11690
subst 11662 11654 10975 11689 11691
+ 1 11657
= 11658 11693
= 11656 1
* 1 148
* 5 146
= 11697 59
refl 11696
law 11699
subst 11698 148 4304 4320 11700
spec 5168 5 5170
subst 11695 11696 10971 11701 11702
refl 11655
law 11704
subst 11694 11653 10971 11703 11705
subst 11659 11660 11618 11692 11706
* 4299 25
+ 11656 5166
= 11708 11709
* 4301 8
* 4301 5
* 4301 1
+ 11712 11713
= 11711 11714
all 11715
spec 74 1043 1658
spec 11716 5 11717
spec 11710 3645 11718
subst 11652 11655 11618 11707 11719
refl 11649
law 11721
subst 11651 11643 11618 11720 11722
+ 1 11646
= 11647 11724
refl 11644
law 11726
subst 11725 11362 11352 11367 11727
subst 11648 11649 11619 11723 11728
* 11469 1
+ 59 5166
= 11730 11731
spec 79 1043 10442
spec 11732 11032 11733
subst 11617 11644 11619 11729 11734
subst 11617 11619 11474 11642 11735
refl 11614
law 11737
subst 11616 11608 11474 11736 11738
+ 1 11611
= 11612 11740
= 11610 1
* 51 3645
+ 233 11743
* 51 4292
+ 5995 11745
= 11746 1
+ 5 11743
+ 17 11745
= 11749 25
spec 56 3645 1658
refl 11748
law 11752
subst 11750 11743 3645 11751 11753
+ 1 11745
= 11746 11755
spec 56 5 1658
refl 11744
law 11758
subst 11756 233 5 11757 11759
subst 11747 11748 11032 11754 11760
* 51 25
+ 5995 55
= 11762 11763
* 51 8
+ 233 55
= 11765 11766
all 11767
spec 74 51 1658
spec 11768 5 11769
spec 11764 3645 11770
subst 11742 11744 11032 11761 11771
refl 11609
law 11773
subst 11741 11607 11032 11772 11774
subst 11613 11614 11475 11739 11775
* 11470 1
+ 55 11730
= 11777 11778
spec 10531 11466 10532
spec 11779 11032 11780
subst 11472 11609 11475 11776 11781
subst 11472 11475 11397 11606 11782
* 11467 517
* 11470 10967
= 11785 11777
refl 11784
law 11787
subst 11786 517 11032 11375 11788
* 1 10967
= 10968 11790
= 738 1
+ 11466 51
+ 11469 51
= 11794 1
+ 51 1043
+ 1 11796
+ 5 304
+ 51 8
= 11798 11799
spec 34 1 1658
spec 33 51 11801
spec 11800 1043 11802
+ 1043 51
+ 1 11804
+ 4299 51
+ 5 11806
= 11807 8
+ 4299 1
+ 1 4299
= 11809 11810
spec 15 1043 1658
spec 11811 51 11812
refl 11805
law 11814
subst 11808 11804 11796 11813 11815
+ 11469 1
+ 5 11809
= 11817 11818
spec 22 1043 10312
spec 11819 51 11820
subst 11795 11805 11797 11816 11821
subst 11795 11797 11467 11803 11822
s 11466
= 1 11794
+ 11466 0
s 11826
+ 11469 0
s 11828
= 11829 193
add0 11466
law 11831
refl 11827
law 11833
subst 11830 11826 11466 11832 11834
addS 11466 0
law 11836
subst 11795 11827 11824 11835 11837
refl 11793
law 11839
subst 11825 11793 11824 11838 11840
= 738 193
= 640 1
* 5232 1
* 5288 5
= 11845 1
+ 55 326
+ 233 3660
= 11848 1
+ 1 326
+ 5 3660
= 11851 8
refl 11850
law 11853
subst 11852 326 1043 5173 11854
+ 1 3660
= 11848 11856
refl 11847
law 11858
subst 11857 55 1 10902 11859
subst 11849 11850 11466 11855 11860
* 5288 1
+ 55 1413
= 11862 11863
spec 10531 112 10532
spec 11864 1 11865
subst 11846 11847 11466 11861 11866
= 640 64
refl 376
law 11869
subst 11868 371 5232 11345 11870
subst 11843 11844 11466 11867 11871
refl 516
law 11873
subst 11842 376 11466 11872 11874
subst 11792 11824 11793 11841 11875
subst 11792 11793 11467 11823 11876
refl 518
law 11878
subst 11791 516 11467 11877 11879
subst 11465 11784 11468 11789 11880
subst 11465 11468 11397 11783 11881
refl 519
law 11883
subst 11464 518 11397 11882 11884
subst 10970 11398 10981 11463 11885
subst 10970 10981 523 11393 11886
gen 11887
gen 11888
gen 11889
gen 11890
mp 528 10966 11891
intro 11892
imp 495 9733
all 11894
imp 11895 89
all 11896
imp 11897 89
imp 204 11898
all 11899
spec 11899 1 1658
spec 92 1 1658
mp 92 11901 11902
intro 11903
imp 375 9733
all 11905
imp 11906 89
all 11907
imp 11908 89
imp 451 11909
imp 11899 11910
all 11911
= 7 0
imp 11913 89
all 11914
imp 11915 89
imp 11916 506
all 11917
imp 11918 89
all 11919
imp 11920 89
imp 97 11921
ind 11899
* 6 112
s 11924
* 11925 1
* 253 0
s 11927
= 11926 11928
imp 11929 89
all 11930
imp 11931 89
imp 11916 11932
all 11933
spec 11919 0 1658
spec 181 1 1658
imp 97 186
imp 251 11937
= 737 17
imp 11939 89
all 11940
imp 11941 89
imp 108 6106
imp 11942 11943
all 11944
spec 125 193 1658
spec 11945 0 11946
spec 11938 1 11947
mp 11916 11948 1658
spec 97 1 1658
mp 97 11949 11950
mp 180 11936 11951
intro 11952
dne 11953
intro 11954
gen 11955
mp 11934 11935 11956
intro 11957
intro 11958
mp 11922 11923 11959
spec 8925 5 8926
mp 102 11961 8928
mp 451 11962 1658
mp 204 1658 11963
= 7 633
imp 11965 89
all 11966
imp 11967 89
* 8406 17
s 11969
= 9743 11970
imp 11971 89
all 11972
imp 11973 89
imp 11968 11974
all 11975
imp 11976 89
all 11977
imp 11978 89
* 456 5
= 11980 9939
imp 11981 89
all 11982
imp 11983 89
imp 11984 89
all 11985
= 113 112
imp 11987 89
all 11988
imp 11989 89
* 586 5
= 11991 9950
imp 11992 89
all 11993
imp 11994 89
imp 11995 89
all 11996
imp 11997 89
imp 9724 11998
imp 9878 11999
imp 8404 12000
imp 8401 12001
imp 7959 2647
imp 317 12003
all 12004
* 757 5
s 9975
= 12006 12007
imp 12008 89
all 12009
imp 12010 89
imp 12011 89
all 12012
imp 12013 89
imp 451 12014
imp 8531 12015
imp 12005 12016
imp 8450 12017
all 12018
= 304 591
imp 12020 89
all 12021
imp 12022 89
imp 436 2668
imp 317 12024
all 12025
* 790 5
* 7668 1
s 12028
= 12027 12029
imp 12030 89
all 12031
imp 12032 89
imp 12033 89
all 12034
imp 12035 89
imp 451 12036
imp 447 12037
imp 12026 12038
imp 12023 12039
all 12040
all 12041
spec 472 112 1658
spec 12042 17 12043
spec 12019 17 12044
spec 12002 5 12045
mp 432 12046 1658
mp 443 12047 1658
spec 92 17 1658
mp 11990 12048 12049
mp 812 12050 1658
= 7 635
imp 12052 89
all 12053
imp 12054 89
* 10080 17
s 12056
= 10112 12057
imp 12058 89
all 12059
imp 12060 89
imp 12055 12061
all 12062
imp 12063 89
all 12064
imp 12065 89
= 7 861
imp 12067 89
all 12068
imp 12069 89
* 8675 1
* 8706 17
s 12072
= 12071 12073
imp 12074 89
all 12075
imp 12076 89
imp 12070 12077
all 12078
imp 12079 89
all 12080
imp 12081 89
* 127 12057
+ 12083 17
* 10080 12084
s 12085
= 10112 12086
imp 12087 89
all 12088
imp 12089 89
imp 12055 12090
all 12091
* 17 9939
+ 12093 1
spec 12080 12094 1658
* 790 1
= 12096 5
imp 12097 89
all 12098
imp 12099 89
s 10189
* 9792 12101
* 112 12101
+ 12103 5
* 8406 12104
s 12105
= 1 12086
* 10080 1
s 12108
* 127 12109
+ 12110 1
* 10080 12111
s 12112
* 10082 12109
= 12113 12114
* 8706 1
s 12116
* 5 12117
+ 12118 1
* 8706 12119
s 12120
* 8706 5
s 12122
* 12123 12117
= 12121 12124
all 12125
spec 483 8406 1658
spec 12126 112 12127
spec 12115 5 12128
refl 12106
law 12130
subst 12107 12106 12102 12129 12131
= 1 127
imp 12133 89
* 10082 12057
= 10112 12135
imp 12136 89
all 12137
imp 12138 89
* 8706 267
s 12140
= 12096 12141
imp 12142 89
all 12143
imp 12144 89
* 12141 5
= 12096 12146
imp 12147 89
all 12148
imp 12149 89
imp 12145 12150
= 10032 17
imp 12152 89
all 12153
imp 12154 89
= 10032 69
imp 12156 89
all 12157
imp 12158 89
imp 12155 12159
all 12160
* 193 584
s 12162
spec 337 12163 1658
spec 12161 9792 12164
spec 12151 12101 12165
= 7 267
imp 12167 89
all 12168
imp 12169 89
= 12071 12141
imp 12171 89
all 12172
imp 12173 89
imp 10109 12174
spec 12175 1 1658
spec 209 127 9676
spec 340 1 1658
spec 339 127 12178
mp 12055 12179 1658
mp 2624 12177 12180
mp 12134 12181 1658
mp 12170 12176 12182
mp 10116 12166 12183
mp 12139 1658 12184
intro 12185
* 8706 112
s 12187
* 12141 12188
= 12071 12189
imp 12190 89
all 12191
imp 12192 89
subst 1660 1 127 1658 1692
* 861 762
s 12195
* 12196 1
= 12197 5
imp 12198 89
all 12199
imp 12200 89
* 12101 9792
= 1 12135
* 10082 1
* 1 10082
= 12204 12205
spec 66 9792 1658
spec 12206 12101 12207
refl 12102
law 12209
subst 12203 12102 12202 12208 12210
* 7638 1
= 12212 12057
imp 12213 89
all 12214
imp 12215 89
= 12197 12188
imp 12217 89
all 12218
imp 12219 89
* 12188 5
= 12197 12221
imp 12222 89
all 12223
imp 12224 89
imp 12220 12225
* 1281 795
s 12227
* 12228 1
= 12229 17
imp 12230 89
all 12231
imp 12232 89
= 12229 69
imp 12234 89
all 12235
imp 12236 89
imp 12233 12237
all 12238
spec 337 7609 1658
spec 12239 12101 12240
spec 12226 9792 12241
* 7609 17
= 12243 12101
spec 12214 17 1658
mp 12244 12245 1658
intro 12246
mp 12216 12242 12247
subst 12201 12202 12102 12211 12248
subst 12193 127 1 12194 12249
mp 12139 1658 12250
intro 12251
mp 12134 12186 12252
intro 12253
dne 12254
subst 12100 12102 12106 12132 12255
intro 12256
gen 12257
mp 12092 12095 12258
intro 12259
mp 12082 1658 12260
intro 12261
gen 12262
mp 11983 1658 12263
intro 12264
dne 12265
mp 12066 1658 12266
intro 12267
gen 12268
mp 11986 12051 12269
intro 12270
dne 12271
mp 11979 1658 12272
intro 12273
gen 12274
mp 11897 11964 12275
intro 12276
dne 12277
intro 12278
intro 12279
gen 12280
mp 11912 11960 12281
mp 11900 11904 12282
intro 12283
intro 12284
gen 12285
gen 12286
mp 515 11893 12287
intro 12288
s 148
* 17 12290
+ 12291 5
* 112 12292
s 12293
= 12294 1
* 17 17
* 5 12296
* 1 12297
+ 1364 3412
+ 12298 12299
+ 51 12300
s 421
* 12302 12290
= 1 12303
= 12303 1
+ 51 3412
+ 51 1364
* 12306 12307
+ 51 3645
+ 51 4304
* 12309 12310
= 12311 1
+ 12298 3412
+ 12307 12313
* 5 10974
+ 12315 3645
+ 12310 12316
= 12317 1
+ 1364 12313
+ 51 12319
+ 4304 12316
+ 51 12321
= 12322 304
+ 12315 1
+ 4304 12324
+ 4304 1
+ 12315 12326
= 12325 12327
+ 4283 8
+ 4283 1
+ 5 12330
= 12329 12331
all 12332
spec 34 1364 1658
spec 12333 12298 12334
spec 12328 3412 12335
refl 12320
law 12337
subst 12323 12319 12300 12336 12338
+ 12310 1
+ 51 12326
= 12340 12341
+ 10527 1
= 12343 11799
all 12344
spec 23 51 1658
spec 12345 1364 12346
spec 12342 12313 12347
subst 12318 12320 12301 12339 12348
* 51 12307
* 3412 12307
+ 12350 12351
* 51 12310
* 3645 12310
+ 12353 12354
= 12355 1
+ 12307 12351
+ 12310 12354
= 12358 12340
= 12354 1
+ 3412 12298
+ 3645 1
+ 1 3645
= 12362 12363
spec 15 3412 1658
spec 12364 12298 12365
* 3412 1364
+ 11275 12367
* 3645 51
* 3645 4304
+ 12369 12370
= 12371 1
+ 3412 12367
+ 3645 12370
= 12374 12362
= 12370 1
* 1 12296
* 5 12377
* 5 10973
* 17 12379
= 12380 1
* 64 12296
spec 11284 12296 11285
* 59 12296
* 69 10973
* 1 10973
= 12385 12386
= 70 1364
spec 66 5 1658
spec 12388 1 12389
refl 12384
law 12391
subst 12387 59 64 12390 12392
= 1 12385
spec 4312 1 4313
spec 84 12296 12395
subst 12394 12384 12378 12396 12392
subst 12381 12384 12382 12393 12397
subst 12381 12382 12298 12383 12398
* 17 1364
* 5 12400
* 112 4304
* 17 12402
= 12403 70
= 12402 1
* 1364 17
* 4304 1
* 5 326
= 12407 12408
spec 85 17 5169
spec 12409 17 12410
* 70 17
* 148 112
= 12413 1043
= 326 1043
spec 66 17 1658
spec 12415 1 12416
refl 12412
law 12418
subst 12414 70 1364 12417 12419
= 1 12413
spec 11214 1 11215
spec 4311 17 12422
subst 12421 12412 12400 12423 12419
subst 12405 12412 12406 12420 12424
subst 12405 12406 12377 12411 12425
refl 12401
law 12427
subst 12404 12400 12377 12426 12428
* 17 326
= 11302 12430
spec 4312 17 4313
spec 12431 1364 12432
subst 12376 12401 12378 12429 12433
subst 12376 12378 12298 12399 12434
refl 12373
law 12436
subst 12375 12367 12298 12435 12437
+ 1 12370
= 12371 12439
spec 53 3412 1658
refl 12368
law 12442
subst 12440 11275 3412 12441 12443
subst 12372 12373 12361 12438 12444
* 3645 304
+ 12369 11302
= 12446 12447
* 4292 8
+ 4295 11211
= 12449 12450
all 12451
spec 74 3412 1658
spec 12452 51 12453
spec 12448 1364 12454
subst 12360 12368 12361 12445 12455
subst 12360 12361 12313 12366 12456
refl 12357
law 12458
subst 12359 12351 12313 12457 12459
+ 1 12354
= 12355 12461
= 12353 1
* 51 51
* 51 1364
+ 12464 12465
* 51 4304
+ 12464 12467
= 12468 1
+ 51 12465
+ 51 12467
= 12471 304
spec 56 1364 1658
refl 12470
law 12474
subst 12472 12465 1364 12473 12475
+ 1 12467
= 12468 12477
spec 56 51 1658
refl 12466
law 12480
subst 12478 12464 51 12479 12481
subst 12469 12470 12307 12476 12482
* 51 304
+ 12464 55
= 12484 12485
spec 11768 51 11769
spec 12486 1364 12487
subst 12463 12466 12307 12483 12488
refl 12352
law 12490
subst 12462 12350 12307 12489 12491
subst 12356 12357 12314 12460 12492
* 12309 1
+ 55 11302
= 12494 12495
spec 10531 3412 10532
spec 12496 12307 12497
subst 12312 12352 12314 12493 12498
subst 12312 12314 12301 12349 12499
* 12306 474
* 12309 12290
= 12502 12494
= 12290 1
+ 1364 51
+ 1 4304
= 12326 12506
spec 15 1364 1658
spec 12507 51 12508
s 1364
+ 4304 51
= 1 12511
= 12511 1
+ 1364 0
s 12514
+ 4304 0
s 12516
= 12517 193
add0 1364
law 12519
refl 12515
law 12521
subst 12518 12514 1364 12520 12522
addS 1364 0
law 12524
subst 12513 12515 12510 12523 12525
refl 12505
law 12527
subst 12512 12505 12510 12526 12528
= 12290 193
refl 474
law 12531
subst 12530 70 1364 12417 12532
subst 12504 12510 12505 12529 12533
subst 12504 12505 12307 12509 12534
refl 12501
law 12536
subst 12503 474 12307 12535 12537
* 1 12290
= 12303 12539
= 12302 1
+ 3412 51
spec 12364 51 12365
s 3412
+ 3645 51
= 1 12545
= 12545 1
+ 3412 0
s 12548
+ 3645 0
s 12550
= 12551 193
add0 3412
law 12553
refl 12549
law 12555
subst 12552 12548 3412 12554 12556
addS 3412 0
law 12558
subst 12547 12549 12544 12557 12559
refl 12542
law 12561
subst 12546 12542 12544 12560 12562
= 12302 193
spec 12415 5 12416
refl 479
law 12566
subst 12564 69 3412 12565 12567
subst 12541 12544 12542 12563 12568
subst 12541 12542 12306 12543 12569
refl 480
law 12571
subst 12540 479 12306 12570 12572
subst 12305 12501 12308 12538 12573
subst 12305 12308 12301 12500 12574
subst 12304 480 12301 12575 12572
+ 12300 51
+ 4304 3645
+ 12315 12578
+ 12579 51
= 12580 1
+ 51 12299
+ 12298 12582
+ 12315 304
+ 51 12324
= 12584 12585
* 17 10995
+ 12587 8
+ 12587 1
+ 5 12589
= 12588 12590
all 12591
spec 34 12298 1658
spec 12592 51 12593
spec 12586 12299 12594
+ 12299 51
+ 12298 12596
+ 12578 51
+ 12315 12598
= 12599 12324
= 12598 1
+ 1364 12306
+ 4304 304
= 12603 12341
spec 12333 51 12334
spec 12604 3412 12605
+ 1364 12542
+ 4304 12545
= 12608 12326
refl 12607
law 12610
subst 12609 12542 12306 12543 12611
+ 12578 1
+ 4304 12362
= 12613 12614
+ 4283 5
+ 12616 1
= 12617 12329
all 12618
spec 23 1364 1658
spec 12619 3412 12620
spec 12615 51 12621
subst 12601 12607 12602 12612 12622
subst 12601 12602 12582 12606 12623
refl 12597
law 12625
subst 12600 12596 12582 12624 12626
+ 12579 1
+ 12315 12613
= 12628 12629
+ 12587 5
+ 12631 1
= 12632 12588
all 12633
spec 23 12298 1658
spec 12634 12299 12635
spec 12630 51 12636
subst 12581 12597 12583 12627 12637
subst 12581 12583 12301 12595 12638
s 12300
= 1 12580
+ 12300 0
s 12642
+ 12579 0
s 12644
= 12645 193
add0 12300
law 12647
refl 12643
law 12649
subst 12646 12642 12300 12648 12650
addS 12300 0
law 12652
subst 12581 12643 12640 12651 12653
refl 12577
law 12655
subst 12641 12577 12640 12654 12656
= 12294 193
= 12293 1
* 1 3412
+ 12660 5
+ 1 12661
* 17 12662
* 5 3645
+ 12664 17
+ 5 12665
* 112 12666
= 12667 1
* 17 12661
+ 70 12669
* 112 12665
+ 148 12671
= 12672 1
+ 1364 12669
+ 4304 12671
= 12675 12326
= 12671 1
* 17 12660
+ 12678 69
* 112 12664
+ 12680 421
= 12681 1
+ 12298 69
+ 12315 421
= 12684 12324
refl 12683
law 12686
subst 12685 69 3412 12565 12687
+ 1 421
= 12681 12689
= 12680 1
* 17 3412
* 1 12692
* 5 11664
= 12694 59
= 11664 1
* 3412 17
spec 12431 17 12432
* 69 17
= 11670 1043
refl 12699
law 12701
subst 12700 69 3412 12565 12702
= 1 11670
* 112 70
= 1220 12705
spec 11214 5 11215
spec 12706 17 12707
subst 12704 12699 12692 12708 12702
subst 12696 12699 12697 12703 12709
subst 12696 12697 12297 12698 12710
refl 12693
law 12712
subst 12695 12692 12297 12711 12713
* 1364 3412
spec 12409 3412 12410
* 70 3412
* 148 3645
= 12718 10972
refl 12717
law 12720
subst 12719 70 1364 12417 12721
= 1 12718
spec 4311 3412 12422
subst 12723 12717 12678 12724 12721
subst 12691 12717 12715 12722 12725
subst 12691 12715 12693 12716 12726
subst 12691 12693 12298 12714 12727
refl 12679
law 12729
subst 12690 12678 12298 12728 12730
subst 12682 12683 12313 12688 12731
+ 12664 1
* 112 12733
+ 12680 326
= 12734 12735
spec 11184 12660 11185
spec 12736 5 12737
subst 12677 12679 12313 12732 12738
refl 12674
law 12740
subst 12676 12669 12313 12739 12741
+ 1 12671
= 12672 12743
refl 12670
law 12745
subst 12744 70 1364 12417 12746
subst 12673 12674 12319 12742 12747
spec 11184 1 11185
spec 10379 12661 12749
subst 12668 12670 12319 12748 12750
subst 12668 12319 12300 12336 12751
= 12293 326
= 12292 1
+ 12661 1
+ 12665 5
= 12756 1
+ 12660 13
+ 12664 8
+ 5 12733
= 12759 12760
* 17 4292
+ 12762 8
+ 12762 1
+ 5 12764
= 12763 12765
all 12766
spec 34 12660 1658
spec 12767 1 12768
spec 12761 5 12769
+ 12660 8
+ 12664 18
= 12772 12733
refl 12771
law 12774
subst 12773 8 13 10569 12775
+ 12665 1
+ 12664 25
= 12777 12778
+ 12762 5
+ 12780 1
= 12781 12763
all 12782
spec 23 12660 1658
spec 12783 5 12784
spec 12779 1 12785
subst 12757 12771 12758 12776 12786
subst 12757 12758 12662 12770 12787
= 12292 13
= 12291 1
* 5 12307
* 17 12310
= 12792 1
+ 5 12660
spec 9702 12660 9703
* 5 1364
+ 10363 12796
* 17 4304
+ 10366 12798
= 12799 1
+ 5 12796
+ 17 12798
= 12802 25
= 12798 1
* 64 17
spec 11284 17 11285
* 59 17
* 69 112
= 12808 1043
refl 12807
law 12810
subst 12809 59 64 12390 12811
= 1 12808
spec 84 17 12395
subst 12813 12807 12796 12814 12811
subst 12804 12807 12805 12812 12815
subst 12804 12805 12660 12806 12816
refl 12801
law 12818
subst 12803 12796 12660 12817 12819
+ 1 12798
= 12799 12821
refl 12797
law 12823
subst 12822 10363 5 4953 12824
subst 12800 12801 12794 12820 12825
spec 10395 1364 10396
subst 12793 12797 12794 12826 12827
subst 12793 12794 12661 12795 12828
= 12291 70
refl 475
law 12831
subst 12830 474 12307 12535 12832
subst 12790 12791 12661 12829 12833
refl 476
law 12835
subst 12789 475 12661 12834 12836
subst 12754 12755 12662 12788 12837
refl 477
law 12839
subst 12753 476 12662 12838 12840
subst 12659 12663 12300 12752 12841
refl 478
law 12843
subst 12658 477 12300 12842 12844
subst 12295 12640 12577 12657 12845
subst 12295 12577 12301 12639 12846
subst 12295 12301 480 12576 12847
gen 12848
gen 12849
gen 12850
mp 484 12289 12851
intro 12852
* 6985 5
* 7609 1
s 12855
= 12854 12856
imp 12857 89
all 12858
imp 12859 89
imp 12860 89
all 12861
imp 12862 89
= 58 267
imp 12864 89
all 12865
spec 8403 193 1658
spec 308 1 1658
mp 308 12867 12868
= 113 127
imp 12870 89
all 12871
imp 12872 89
imp 707 186
imp 8254 12874
spec 11945 17 11946
spec 12875 112 12876
+ 193 5
= 12878 17
spec 493 5 1658
+ 6 17
= 12881 1
+ 51 13
+ 168 5
= 1 12884
= 12884 1
+ 5230 5
= 12887 1
+ 51 18
= 12889 304
refl 11799
law 12891
subst 12890 8 13 10569 12892
+ 5230 1
+ 51 25
= 12894 12895
spec 12345 5 12346
spec 12896 1 12897
subst 12888 11799 12883 12893 12898
= 12884 13
= 168 1
+ 5 51
spec 9702 51 9703
= 1 5258
= 5258 1
+ 5 0
s 12906
= 5266 193
add0 5
law 12909
refl 12907
law 12911
subst 12908 12906 5 12910 12912
addS 5 0
law 12914
subst 12905 12907 6 12913 12915
refl 12902
law 12917
subst 12904 12902 6 12916 12918
subst 12901 12902 10527 12903 12919
refl 7
law 12921
subst 12900 6 10527 12920 12922
subst 12886 12343 12883 12899 12923
subst 12885 7 12883 12924 12922
+ 304 5
spec 12345 1 12346
spec 12344 5 12927
= 12881 42
= 6 1
+ 1 51
spec 15 1 1658
spec 14 51 12932
= 1 12902
= 12902 1
+ 1 0
s 12936
= 12907 193
add0 1
law 12939
refl 12937
law 12941
subst 12938 12936 1 12940 12942
addS 1 0
law 12944
subst 12935 12937 193 12943 12945
refl 12931
law 12947
subst 12934 12931 193 12946 12948
subst 12930 12931 304 12933 12949
refl 12878
law 12951
subst 12929 193 304 12950 12952
subst 12882 12926 12883 12928 12953
subst 12882 12883 7 12925 12954
subst 12882 7 17 1658 12955
mp 12879 12880 12956
intro 12957
mp 495 12877 12958
mp 12873 12959 1658
mp 9724 12869 12960
* 8553 5
s 12212
= 12962 12963
imp 12964 89
all 12965
imp 12966 89
imp 12967 89
all 12968
imp 12969 89
* 6985 1
* 6984 6984
* 6984 12972
s 12973
= 12971 12974
imp 12975 89
all 12976
= 304 6984
imp 12978 89
all 12979
imp 12980 89
spec 419 452 1658
= 304 640
imp 12983 89
all 12984
imp 12985 89
imp 317 12986
imp 9886 12987
spec 324 168 1658
spec 12988 267 12989
mp 9882 12990 9917
mp 8450 12991 1658
mp 12981 12982 12992
* 635 762
s 12994
* 12995 5
s 12197
= 12996 12997
imp 12998 89
all 12999
imp 13000 89
imp 13001 89
all 13002
imp 13003 89
* 633 17
* 633 8552
* 13005 13006
+ 13007 5
* 8553 13008
= 13009 12963
imp 13010 89
all 13011
imp 13012 89
* 371 6984
* 4521 13014
+ 13015 1
spec 13002 13016 1658
* 6985 13016
* 7609 13015
s 13019
= 13018 13020
spec 13011 13015 1658
= 13009 1
* 6985 13015
+ 13024 12971
* 8553 13007
+ 13026 12962
= 13027 1
+ 13024 12974
* 8552 8552
* 8552 13030
s 13031
+ 13026 13032
= 13033 1
* 585 13015
s 13035
+ 13024 13036
* 7547 13007
s 13038
+ 13026 13039
= 13040 1
+ 6985 585
* 13042 13015
s 13043
+ 8553 7547
* 13045 13007
s 13046
* 1 13007
s 13048
= 13047 13049
= 1 7638
= 7638 1
+ 371 168
* 13053 584
s 13054
+ 633 371
* 13056 591
s 13057
= 13058 1
+ 6984 585
s 13060
= 1 13045
+ 8553 1
+ 8552 1
s 13064
= 13063 13065
spec 11 6984 1658
spec 13066 585 13067
refl 13042
law 13069
subst 13062 13042 13061 13068 13070
= 13058 193
* 13056 1
+ 643 376
= 13073 13074
+ 635 5
* 13076 1
+ 9152 59
= 13077 13078
all 13079
spec 80 371 1658
spec 13080 168 13081
spec 13075 584 13082
refl 13055
law 13084
subst 13072 13054 13060 13083 13085
subst 13059 13061 13042 13071 13086
s 5062
= 7638 13088
+ 371 17
s 13090
= 1 13056
addS 371 17
law 13093
refl 13053
law 13095
subst 13092 13053 13091 13094 13096
= 635 193
+ 633 112
= 1 13099
refl 13090
law 13101
subst 13100 13090 127 1658 13102
refl 633
law 13104
subst 13098 127 13090 13103 13105
subst 10538 13091 13053 13097 13106
refl 7609
law 13108
subst 13089 633 13053 13107 13109
subst 13052 13055 13042 13087 13110
subst 13051 7609 13042 13111 13109
refl 13044
law 13113
subst 13050 13042 7609 13112 13114
+ 13024 13035
s 13116
+ 13026 13038
s 13118
= 13119 193
= 1 13046
* 13045 1
* 8553 1
* 7547 1
+ 13123 13124
= 13122 13125
+ 12995 5
* 13127 1
* 12995 1
+ 13129 59
= 13128 13130
all 13131
spec 80 6985 1658
spec 13132 585 13133
spec 13126 13015 13134
refl 13043
law 13136
subst 13121 13043 13116 13135 13137
refl 13117
law 13139
subst 13120 13116 13043 13138 13140
addS 13024 13035
law 13142
subst 13041 13117 13044 13141 13143
subst 13041 13044 13020 13115 13144
+ 13026 193
= 13033 13146
= 1 13038
= 13038 1
* 168 4521
* 584 13014
* 13150 13151
* 591 13006
* 1 13153
= 13154 13031
* 371 13005
= 1 13156
= 13156 1
* 168 5
* 371 13159
* 371 17
* 633 13161
= 13162 643
refl 13160
law 13164
subst 13163 13159 584 1658 13165
+ 12664 4304
+ 3412 13167
+ 5 13168
= 1 13162
= 13162 1
+ 5 3412
* 5232 13172
* 5288 10976
= 13174 1
+ 13172 13167
+ 10976 1
+ 17 12362
= 13177 13178
spec 10270 3412 10271
spec 13179 13167 13180
* 51 13172
* 112 13172
+ 13182 13183
* 51 10976
* 127 10976
+ 13185 13186
= 13187 1
+ 13172 13183
+ 10976 13186
= 13190 13177
= 13186 1
+ 4304 12664
+ 1 4283
= 12330 13194
spec 15 4304 1658
spec 13195 12664 13196
* 112 3412
+ 148 13198
* 127 3645
+ 146 13200
= 13201 1
+ 4304 13198
+ 4283 13200
= 13204 12330
= 13200 1
* 5 421
* 17 4281
= 13208 70
refl 13207
law 13210
subst 13209 421 3645 11371 13211
* 4304 17
spec 4308 17 4314
* 148 17
* 146 112
= 13216 1043
refl 13215
law 13218
subst 13217 148 4304 4320 13219
= 1 13216
spec 4326 17 4333
subst 13221 13215 13198 13222 13219
subst 13206 13215 13213 13220 13223
subst 13206 13213 13207 13214 13224
subst 13206 13207 12664 13212 13225
refl 13203
law 13227
subst 13205 13198 12664 13226 13228
+ 1 13200
= 13201 13230
refl 13199
law 13232
subst 13231 148 4304 4320 13233
subst 13202 13203 13193 13229 13234
* 127 25
+ 146 1413
= 13236 13237
* 267 8
+ 4327 1268
= 13239 13240
all 13241
spec 74 112 1658
spec 13242 5 13243
spec 13238 3412 13244
subst 13192 13199 13193 13235 13245
subst 13192 13193 13167 13197 13246
refl 13189
law 13248
subst 13191 13183 13167 13247 13249
+ 1 13186
= 13187 13251
= 13185 1
* 51 3412
+ 233 13254
+ 5995 11743
= 13256 1
+ 5 13254
+ 17 11743
= 13259 25
spec 56 3412 1658
refl 13258
law 13262
subst 13260 13254 3412 13261 13263
+ 1 11743
= 13256 13265
refl 13255
law 13267
subst 13266 233 5 11757 13268
subst 13257 13258 13172 13264 13269
spec 11764 3412 11770
subst 13253 13255 13172 13270 13271
refl 13184
law 13273
subst 13252 13182 13172 13272 13274
subst 13188 13189 13176 13250 13275
spec 11864 13172 11865
subst 13175 13184 13176 13276 13277
subst 13175 13176 13169 13181 13278
* 5232 13159
* 5288 13161
= 13281 11862
= 13161 1
* 5230 5
* 5232 17
= 13285 1
+ 233 69
+ 5995 421
= 13288 1
+ 5 69
+ 17 421
= 13291 25
refl 13290
law 13293
subst 13292 69 3412 12565 13294
= 13288 12689
refl 13287
law 13297
subst 13296 233 5 11757 13298
subst 13289 13290 13172 13295 13299
= 11844 11847
spec 10531 17 10532
spec 13301 5 13302
subst 13286 13287 13172 13300 13303
= 13161 1364
refl 13159
law 13306
subst 13305 168 5230 5278 13307
subst 13283 13284 13172 13304 13308
refl 13280
law 13310
subst 13282 13159 13172 13309 13311
* 1 13161
= 13162 13313
subst 13314 371 5232 11345 13165
subst 13171 13280 13173 13312 13315
subst 13171 13173 13169 13279 13316
subst 13170 13160 13169 13317 13165
+ 5 4304
* 5230 13319
+ 17 4283
* 5232 13321
= 13322 1
+ 3412 12664
+ 13319 13324
+ 3645 12762
+ 13321 13326
= 13327 1
+ 4304 13324
+ 5 13329
+ 4283 13326
+ 17 13331
= 13332 25
= 13331 1
+ 3412 13193
+ 4283 12762
+ 3645 13336
= 13337 12362
refl 13335
law 13339
subst 13338 13193 13167 13197 13340
+ 4283 12362
+ 3645 12330
= 13342 13343
+ 869 8
+ 869 1
+ 5 13346
= 13345 13347
all 13348
spec 34 4304 1658
spec 13349 3412 13350
spec 13344 12664 13351
subst 13334 13335 13168 13341 13352
refl 13330
law 13354
subst 13333 13329 13168 13353 13355
+ 13321 1
+ 17 12330
= 13357 13358
spec 10270 4304 10271
spec 13359 13324 13360
subst 13328 13330 13169 13356 13361
* 51 13319
* 17 13319
+ 13363 13364
* 51 13321
* 112 13321
+ 13366 13367
= 13368 1
+ 13319 13364
+ 13321 13367
= 13371 13357
= 13367 1
+ 69 12798
* 112 4283
+ 421 13375
= 13376 1
+ 3412 12798
+ 3645 13375
= 13379 12362
= 13375 1
* 3412 112
spec 12431 112 12432
* 421 127
= 13384 2165
refl 12808
law 13386
subst 13385 69 3412 12565 13387
= 1 13384
spec 12706 112 12707
subst 13389 12808 12798 13390 13387
subst 13381 12808 13382 13388 13391
subst 13381 13382 12664 13383 13392
refl 13378
law 13394
subst 13380 12798 12664 13393 13395
+ 1 13375
= 13376 13397
refl 13374
law 13399
subst 13398 69 3412 12565 13400
subst 13377 13378 13324 13396 13401
* 112 25
+ 421 326
= 13403 13404
spec 11184 5 11185
spec 13405 4304 13406
subst 13373 13374 13324 13402 13407
refl 13370
law 13409
subst 13372 13364 13324 13408 13410
+ 1 13367
= 13368 13412
= 13366 1
+ 233 12467
* 51 4283
+ 5995 13416
= 13417 1
+ 5 12467
+ 17 13416
= 13420 25
spec 56 4304 1658
refl 13419
law 13423
subst 13421 12467 4304 13422 13424
+ 1 13416
= 13417 13426
refl 13415
law 13428
subst 13427 233 5 11757 13429
subst 13418 13419 13319 13425 13430
spec 11764 4304 11770
subst 13414 13415 13319 13431 13432
refl 13365
law 13434
subst 13413 13363 13319 13433 13435
subst 13369 13370 13325 13411 13436
spec 13301 13319 13302
subst 13323 13365 13325 13437 13438
subst 13323 13325 13169 13362 13439
* 5230 4521
* 5232 13005
= 13442 11844
= 13005 1
* 5232 5
* 5288 17
= 13446 1
+ 233 148
+ 5995 146
= 13449 1
+ 5 148
+ 17 146
= 13452 25
refl 13451
law 13454
subst 13453 148 4304 4320 13455
+ 1 146
= 13449 13457
refl 13448
law 13459
subst 13458 233 5 11757 13460
subst 13450 13451 13319 13456 13461
spec 11864 5 11865
subst 13447 13448 13319 13462 13463
= 13005 1364
refl 4521
law 13466
subst 13465 371 5232 11345 13467
subst 13444 13445 13319 13464 13468
refl 13441
law 13470
subst 13443 4521 13319 13469 13471
* 1 13005
= 13156 13473
refl 13150
law 13475
subst 13474 168 5230 5278 13476
subst 13158 13441 13320 13472 13477
subst 13158 13320 13169 13440 13478
subst 13158 13169 13160 13318 13479
subst 13158 13160 6984 13166 13480
subst 13157 13150 6984 13481 13476
* 8552 1
= 13483 13031
= 1 13153
= 13153 1
* 584 371
* 13487 6984
* 591 633
* 13489 8552
* 1 8552
= 13490 13491
= 1886 5062
spec 66 584 1658
spec 13493 371 13494
refl 13488
law 13496
subst 13492 13487 6984 13495 13497
= 1 13490
* 13489 1
* 591 643
= 13500 13501
* 762 5
* 13503 1
* 762 59
= 13504 13505
all 13506
spec 86 584 1658
spec 13507 371 13508
spec 13502 6984 13509
subst 13499 13488 13151 13510 13497
subst 13486 13488 12972 13498 13511
refl 13151
law 13513
subst 13485 13151 12972 13512 13514
refl 12973
law 13516
subst 13484 12972 13151 13515 13517
subst 13155 6984 13150 13482 13518
* 13005 1
* 7547 13520
* 13156 1886
= 13521 13522
* 7593 59
* 640 2177
= 13524 13525
all 13526
* 5909 59
* 1016 70
= 13528 13529
all 13530
all 13531
spec 427 168 1658
spec 13532 584 13533
spec 13527 4521 13534
spec 13523 13014 13535
subst 13149 13152 12973 13519 13536
refl 13035
law 13538
subst 13148 13035 12973 13537 13539
refl 13029
law 13541
subst 13147 12973 13035 13540 13542
subst 13034 13037 13020 13145 13543
+ 13026 1
= 13027 13545
refl 13025
law 13547
subst 13546 12971 12974 1658 13548
subst 13028 13029 13020 13544 13549
+ 13007 1
* 8553 13551
+ 13026 13123
= 13552 13553
* 12995 8
+ 12996 13129
= 13555 13556
all 13557
spec 74 6985 1658
spec 13558 13015 13559
spec 13554 1 13560
subst 13023 13025 13020 13550 13561
mp 13021 13022 13562
intro 13563
mp 13013 13017 13564
intro 13565
mp 13004 1658 13566
intro 13567
gen 13568
mp 12977 12993 13569
intro 13570
dne 13571
mp 12970 1658 13572
intro 13573
gen 13574
mp 12866 12961 13575
intro 13576
dne 13577
mp 12863 1658 13578
intro 13579
gen 13580
mp 450 1658 13581
intro 13582
dne 13583
intro 13584
intro 13585
intro 13586
intro 13587
gen 13588
gen 13589
gen 13590
gen 13591
mp 473 12853 13592
intro 13593
* 4281 69
= 13595 1
* 112 83
* 112 69
* 127 13598
= 13599 1
* 112 11283
* 146 148
= 1 13602
spec 4326 70 4333
refl 423
law 13605
subst 13603 423 13601 13604 13606
= 13599 1413
= 13598 1
* 17 148
= 1 13610
= 13610 1
= 13610 70
refl 11283
law 13614
subst 13613 70 1364 12417 13615
subst 13612 12796 12660 12817 13616
subst 13611 11283 12660 13617 13615
* 17 64
= 13198 1
* 1 69
= 13207 59
refl 13621
law 13623
subst 13622 69 3412 12565 13624
* 1364 5
spec 12409 5 12410
* 70 5
= 13215 1364
refl 13628
law 13630
subst 13629 70 1364 12417 13631
= 1 13215
spec 4311 5 12422
subst 13633 13628 13619 13634 13631
subst 13620 13628 13626 13632 13635
subst 13620 13626 13621 13627 13636
subst 13620 13621 12660 13625 13637
= 13598 326
refl 83
law 13640
subst 13639 59 64 12390 13641
subst 13609 13619 12660 13638 13642
subst 13609 12660 11283 13618 13643
refl 13597
law 13645
subst 13608 83 11283 13644 13646
subst 13600 13601 423 13607 13647
spec 11679 59 11680
subst 13596 13597 423 13648 13649
gen 13650
gen 13651
gen 13652
gen 13653
mp 428 13594 13654
intro 13655
spec 410 1 1658
mp 317 13657 1658
* 168 1
* 17 12296
s 13660
= 13659 13661
imp 13662 89
all 13663
imp 13664 89
s 59
* 6 13666
= 13667 414
spec 13663 13666 1658
s 64
* 193 13670
* 1 1
* 1 13672
s 13673
= 13671 13674
subst 2946 5 193 1658 3029
* 6 5
s 13677
* 7226 13678
= 13679 1
+ 13672 13673
+ 13672 13681
+ 13672 13682
+ 1 13683
+ 1 13684
+ 1 13685
+ 51 13686
+ 51 13687
* 193 193
* 193 13689
s 13690
* 6 6
* 6 13692
s 13693
= 1 13694
= 13694 1
+ 13687 51
+ 412 413
+ 412 13698
+ 412 13699
+ 5 13700
+ 5 13701
+ 5 13702
+ 51 13703
+ 13704 51
= 13705 1
+ 13686 51
+ 51 13707
+ 13703 51
+ 51 13709
= 13710 304
= 13709 1
+ 51 13685
+ 1 13713
spec 11800 13685 11802
+ 13685 51
+ 1 13716
+ 13702 51
+ 5 13718
= 13719 8
= 13718 1
+ 51 13684
+ 1 13722
spec 11800 13684 11802
+ 13684 51
+ 1 13725
+ 13701 51
+ 5 13727
= 13728 8
= 13727 1
+ 51 13683
+ 1 13731
spec 11800 13683 11802
+ 13683 51
+ 1 13734
+ 13700 51
+ 5 13736
= 13737 8
= 13736 1
+ 51 13682
+ 13672 13740
+ 412 304
+ 412 1
+ 51 13743
= 13742 13744
+ 12296 8
+ 12296 1
+ 5 13747
= 13746 13748
all 13749
spec 34 13672 1658
spec 13750 51 13751
spec 13745 13682 13752
+ 13682 51
+ 13672 13754
+ 13699 51
+ 412 13756
= 13757 13743
= 13756 1
+ 51 13681
+ 13672 13760
spec 13745 13681 13752
+ 13681 51
+ 13672 13763
+ 13698 51
+ 412 13765
= 13766 13743
= 13765 1
+ 51 13673
+ 13672 13769
spec 13745 13673 13752
+ 13673 51
+ 13672 13772
+ 413 51
+ 412 13774
= 13775 13743
+ 413 1
+ 1 413
= 13777 13778
spec 15 13673 1658
spec 13779 51 13780
refl 13773
law 13782
subst 13776 13772 13769 13781 13783
+ 13698 1
+ 412 13777
= 13785 13786
+ 12296 5
+ 13788 1
= 13789 13746
all 13790
spec 23 13672 1658
spec 13791 13673 13792
spec 13787 51 13793
subst 13768 13773 13770 13784 13794
subst 13768 13770 13760 13771 13795
refl 13764
law 13797
subst 13767 13763 13760 13796 13798
+ 13699 1
+ 412 13785
= 13800 13801
spec 13791 13681 13792
spec 13802 51 13803
subst 13759 13764 13761 13799 13804
subst 13759 13761 13740 13762 13805
refl 13755
law 13807
subst 13758 13754 13740 13806 13808
+ 13700 1
+ 412 13800
= 13810 13811
spec 13791 13682 13792
spec 13812 51 13813
subst 13739 13755 13741 13809 13814
subst 13739 13741 13731 13753 13815
refl 13735
law 13817
subst 13738 13734 13731 13816 13818
+ 13701 1
+ 5 13810
= 13820 13821
spec 22 13683 10312
spec 13822 51 13823
subst 13730 13735 13732 13819 13824
subst 13730 13732 13722 13733 13825
refl 13726
law 13827
subst 13729 13725 13722 13826 13828
+ 13702 1
+ 5 13820
= 13830 13831
spec 22 13684 10312
spec 13832 51 13833
subst 13721 13726 13723 13829 13834
subst 13721 13723 13713 13724 13835
refl 13717
law 13837
subst 13720 13716 13713 13836 13838
+ 13703 1
+ 5 13830
= 13840 13841
spec 22 13685 10312
spec 13842 51 13843
subst 13712 13717 13714 13839 13844
subst 13712 13714 13687 13715 13845
refl 13708
law 13847
subst 13711 13707 13687 13846 13848
+ 13704 1
+ 51 13840
= 13850 13851
spec 12345 13686 12346
spec 13852 51 13853
subst 13706 13708 13688 13849 13854
s 13687
= 1 13705
+ 13687 0
s 13858
+ 13704 0
s 13860
= 13861 193
add0 13687
law 13863
refl 13859
law 13865
subst 13862 13858 13687 13864 13866
addS 13687 0
law 13868
subst 13706 13859 13856 13867 13869
refl 13697
law 13871
subst 13857 13697 13856 13870 13872
= 13694 193
= 13693 1
+ 1 13672
+ 1 13876
+ 51 13877
* 304 13878
+ 5 412
+ 5 13880
+ 51 13881
* 10527 13882
= 13883 1
+ 1 13682
+ 13878 13885
+ 5 13699
+ 13882 13887
= 13888 1
+ 13877 13885
+ 51 13890
+ 13881 13887
+ 51 13892
= 13893 304
= 13892 1
+ 13876 13885
+ 1 13896
+ 13880 13887
+ 5 13898
= 13899 8
= 13898 1
+ 13672 13885
+ 1 13902
+ 412 13887
+ 5 13904
= 13905 8
+ 412 8
+ 5 13743
= 13907 13908
spec 13750 1 13751
spec 13909 13682 13910
refl 13903
law 13912
subst 13906 13902 13684 13911 13913
+ 13880 1
= 13915 13908
spec 22 13672 10312
spec 13916 13885 13917
subst 13901 13903 13685 13914 13918
refl 13897
law 13920
subst 13900 13896 13685 13919 13921
+ 13881 1
+ 5 13915
= 13923 13924
spec 22 13876 10312
spec 13925 13885 13926
subst 13895 13897 13686 13922 13927
refl 13891
law 13929
subst 13894 13890 13686 13928 13930
+ 13882 1
+ 51 13923
= 13932 13933
spec 12345 13877 12346
spec 13934 13885 13935
subst 13889 13891 13687 13931 13936
* 51 13878
* 1 13878
+ 13938 13939
* 51 13882
* 5 13882
+ 13941 13942
= 13943 1
+ 13878 13939
+ 13882 13942
= 13946 13932
= 13942 1
* 1 13877
+ 52 13949
* 5 13881
+ 10363 13951
= 13952 1
+ 1 13949
+ 5 13951
= 13955 8
= 13951 1
* 1 13876
+ 13672 13958
* 5 13880
+ 412 13960
= 13961 13743
* 5 8
+ 412 59
= 13963 13964
spec 73 1 10416
spec 13965 13672 13966
refl 13959
law 13968
subst 13962 13958 13681 13967 13969
spec 13965 13876 13966
subst 13957 13959 13682 13970 13971
refl 13954
law 13973
subst 13956 13949 13682 13972 13974
+ 1 13951
= 13952 13976
refl 13950
law 13978
subst 13977 52 1 10424 13979
subst 13953 13954 13885 13975 13980
spec 10431 13877 10432
subst 13948 13950 13885 13981 13982
refl 13945
law 13984
subst 13947 13939 13885 13983 13985
+ 1 13942
= 13943 13987
= 13941 1
* 51 13877
+ 12464 13990
* 51 13881
+ 12464 13992
= 13993 1
+ 51 13990
+ 51 13992
= 13996 304
= 13992 1
* 51 13876
+ 55 13999
* 51 13880
+ 233 14001
= 14002 1
+ 1 13999
+ 5 14001
= 14005 8
= 14001 1
* 51 13672
+ 55 14008
* 51 412
+ 233 14010
= 14011 1
+ 1 14008
+ 5 14010
= 14014 8
spec 56 13672 1658
refl 14013
law 14017
subst 14015 14008 13672 14016 14018
+ 1 14010
= 14011 14020
refl 14009
law 14022
subst 14021 55 1 10902 14023
subst 14012 14013 13876 14019 14024
spec 11768 1 11769
spec 11767 13672 14026
subst 14007 14009 13876 14025 14027
refl 14004
law 14029
subst 14006 13999 13876 14028 14030
+ 1 14001
= 14002 14032
refl 14000
law 14034
subst 14033 55 1 10902 14035
subst 14003 14004 13877 14031 14036
spec 11767 13876 14026
subst 13998 14000 13877 14037 14038
refl 13995
law 14040
subst 13997 13990 13877 14039 14041
+ 1 13992
= 13993 14043
refl 13991
law 14045
subst 14044 12464 51 12479 14046
subst 13994 13995 13878 14042 14047
spec 12486 13877 12487
subst 13989 13991 13878 14048 14049
refl 13940
law 14051
subst 13988 13938 13878 14050 14052
subst 13944 13945 13886 13986 14053
spec 10531 1 10532
spec 10530 13878 14055
subst 13884 13940 13886 14054 14056
subst 13884 13886 13687 13937 14057
* 304 13689
* 10527 13692
= 14060 10528
= 13692 1
* 304 304
* 10527 10527
= 14064 1
+ 304 13876
spec 12344 13876 12927
* 1 304
+ 12484 14068
* 51 10527
* 5 10527
+ 14070 14071
= 14072 1
+ 304 14068
+ 10527 14071
= 14075 12343
= 14071 1
+ 52 13672
+ 10363 412
+ 1 412
= 14079 14080
refl 14078
law 14082
subst 14081 52 1 10424 14083
spec 10431 1 10432
subst 14077 14078 13876 14084 14085
refl 14074
law 14087
subst 14076 14068 13876 14086 14088
+ 1 14071
= 14072 14090
= 14070 1
+ 12464 233
= 14093 1
+ 51 55
+ 51 233
= 14096 304
refl 14095
law 14098
subst 14097 55 1 10902 14099
+ 1 233
= 14093 14101
refl 12485
law 14103
subst 14102 12464 51 12479 14104
subst 14094 14095 304 14100 14105
spec 12486 1 12487
subst 14092 12485 304 14106 14107
refl 14069
law 14109
subst 14091 12484 304 14108 14110
subst 14073 14074 14066 14089 14111
spec 10530 304 14055
subst 14065 14069 14066 14112 14113
subst 14065 14066 13878 14067 14114
* 304 193
* 10527 6
= 14117 10528
refl 14116
law 14119
subst 14118 193 304 12950 14120
* 1 6
= 13692 14122
refl 13689
law 14124
subst 14123 193 304 12950 14125
subst 14062 14116 14063 14121 14126
subst 14062 14063 13878 14115 14127
refl 14059
law 14129
subst 14061 13689 13878 14128 14130
* 1 13692
= 13693 14132
refl 13690
law 14134
subst 14133 193 304 12950 14135
subst 13875 14059 13879 14131 14136
subst 13875 13879 13687 14058 14137
refl 13691
law 14139
subst 13874 13690 13687 14138 14140
subst 13696 13856 13697 13873 14141
subst 13696 13697 13688 13855 14142
subst 13695 13691 13688 14143 14140
+ 51 304
+ 51 13876
* 14145 14146
+ 51 10527
+ 51 13880
* 14148 14149
= 14150 1
+ 1 13885
+ 51 14152
+ 14146 14153
+ 5 13887
+ 51 14155
+ 14149 14156
= 14157 1
+ 13876 14153
+ 51 14159
+ 13880 14156
+ 51 14161
= 14162 304
= 14161 1
+ 13672 14153
+ 1 14165
+ 412 14156
+ 5 14167
= 14168 8
= 14167 1
+ 13672 14152
+ 51 14171
+ 412 14155
+ 51 14173
= 14174 304
= 14173 1
spec 13909 13885 13910
subst 14176 13903 13685 13914 14177
refl 14172
law 14179
subst 14175 14171 13685 14178 14180
spec 13745 14152 13752
subst 14170 14172 13713 14181 14182
refl 14166
law 14184
subst 14169 14165 13713 14183 14185
spec 13916 14153 13917
subst 14164 14166 13714 14186 14187
subst 14164 13714 13687 13715 14188
refl 14160
law 14190
subst 14163 14159 13687 14189 14191
+ 14149 1
+ 51 13915
= 14193 14194
spec 12345 13876 12346
spec 14195 14153 14196
subst 14158 14160 13688 14192 14197
* 51 14146
* 304 14146
+ 14199 14200
* 51 14149
* 10527 14149
+ 14202 14203
= 14204 1
+ 14146 14200
+ 14149 14203
= 14207 14193
= 14203 1
+ 1 13681
+ 14146 14210
+ 5 13698
+ 14149 14212
= 14213 1
+ 13876 14210
+ 51 14215
+ 13880 14212
+ 51 14217
= 14218 304
= 14217 1
+ 13672 14210
+ 1 14221
+ 412 14212
+ 5 14223
= 14224 8
spec 13909 13681 13910
refl 14222
law 14227
subst 14225 14221 13885 14226 14228
spec 13916 14210 13917
subst 14220 14222 14152 14229 14230
refl 14216
law 14232
subst 14219 14215 14152 14231 14233
spec 14195 14210 14196
subst 14214 14216 14153 14234 14235
* 1 14146
+ 14199 14237
* 5 14149
+ 14202 14239
= 14240 1
+ 14146 14237
+ 14149 14239
= 14243 14193
= 14239 1
+ 52 13958
+ 10363 13960
= 14247 1
+ 1 13958
+ 5 13960
= 14250 8
refl 14249
law 14252
subst 14251 13958 13681 13967 14253
+ 1 13960
= 14247 14255
refl 14246
law 14257
subst 14256 52 1 10424 14258
subst 14248 14249 14210 14254 14259
spec 10431 13876 10432
subst 14245 14246 14210 14260 14261
refl 14242
law 14263
subst 14244 14237 14210 14262 14264
+ 1 14239
= 14240 14266
= 14202 1
+ 12464 13999
+ 12464 14001
= 14270 1
+ 51 13999
+ 51 14001
= 14273 304
refl 14272
law 14275
subst 14274 13999 13876 14028 14276
= 14270 14032
refl 14269
law 14279
subst 14278 12464 51 12479 14280
subst 14271 14272 14146 14277 14281
spec 12486 13876 12487
subst 14268 14269 14146 14282 14283
refl 14238
law 14285
subst 14267 14199 14146 14284 14286
subst 14241 14242 14211 14265 14287
spec 10530 14146 14055
subst 14209 14238 14211 14288 14289
subst 14209 14211 14153 14236 14290
refl 14206
law 14292
subst 14208 14200 14153 14291 14293
+ 1 14203
= 14204 14295
refl 14201
law 14297
subst 14296 14199 14146 14284 14298
subst 14205 14206 14154 14294 14299
* 14148 1
+ 55 10528
= 14301 14302
spec 10531 304 10532
spec 14303 14146 14304
subst 14151 14201 14154 14300 14305
subst 14151 14154 13688 14198 14306
* 193 1
s 14308
* 14145 14309
* 14148 13678
= 14311 14301
= 13678 1
+ 13876 51
+ 13880 51
= 14315 1
+ 51 13672
+ 1 14317
spec 11800 13672 11802
+ 13672 51
+ 1 14320
+ 412 51
+ 5 14322
= 14323 8
= 13743 14080
spec 15 13672 1658
spec 14325 51 14326
refl 14321
law 14328
subst 14324 14320 14317 14327 14329
spec 13916 51 13917
subst 14316 14321 14318 14330 14331
subst 14316 14318 14146 14319 14332
s 13876
= 1 14315
+ 13876 0
s 14336
+ 13880 0
s 14338
= 14339 193
add0 13876
law 14341
refl 14337
law 14343
subst 14340 14336 13876 14342 14344
addS 13876 0
law 14346
subst 14316 14337 14334 14345 14347
refl 14314
law 14349
subst 14335 14314 14334 14348 14350
= 13678 193
= 13677 1
* 304 1
* 10527 5
= 14355 1
+ 55 13672
+ 233 412
= 14358 14080
refl 14357
law 14360
subst 14359 55 1 10902 14361
spec 10530 1 14055
subst 14356 14357 13876 14362 14363
= 13677 64
refl 14308
law 14366
subst 14365 193 304 12950 14367
subst 14353 14354 13876 14364 14368
refl 14309
law 14370
subst 14352 14308 13876 14369 14371
subst 14313 14334 14314 14351 14372
subst 14313 14314 14146 14333 14373
refl 14310
law 14375
subst 14312 14309 14146 14374 14376
* 1 13678
= 13679 14378
s 193
= 7226 1
+ 304 51
+ 10527 51
= 14383 1
+ 51 12931
+ 51 12902
= 14386 304
refl 14385
law 14388
subst 14387 12931 304 12933 14389
spec 12344 51 12927
subst 14384 14385 14145 14390 14391
s 304
= 1 14383
+ 304 0
s 14395
+ 10527 0
s 14397
= 14398 193
add0 304
law 14400
refl 14396
law 14402
subst 14399 14395 304 14401 14403
addS 304 0
law 14405
subst 14384 14396 14393 14404 14406
refl 14382
law 14408
subst 14394 14382 14393 14407 14409
= 7226 193
refl 14380
law 14412
subst 14411 193 304 12950 14413
subst 14381 14393 14382 14410 14414
subst 14381 14382 14145 14392 14415
* 14380 14309
refl 14417
law 14418
subst 14379 14380 14145 14416 14419
subst 13680 14310 14147 14377 14420
subst 13680 14147 13688 14307 14421
subst 13680 13688 13691 14144 14422
subst 13675 193 5 13676 14423
mp 13668 13669 14424
intro 14425
mp 13665 1658 14426
intro 14427
gen 14428
mp 196 13658 14429
intro 14430
dne 14431
intro 14432
gen 14433
mp 420 13656 14434
intro 14435
spec 198 1 1658
= 0 1
imp 14438 89
imp 317 14439
spec 189 0 1658
spec 14440 1 14441
mp 317 14442 1658
subst 1660 1 0 1658 1692
mp 14438 14443 14444
intro 14445
mp 192 14437 14446
intro 14447
gen 14448
mp 411 14436 14449
intro 14450
imp 398 89
all 14452
= 8946 17
imp 14454 89
all 14455
imp 14456 89
imp 14457 89
imp 688 14458
imp 14459 89
imp 14460 89
all 14461
imp 14462 89
* 193 5
spec 388 14464 1658
spec 14463 17 14465
imp 696 89
all 14467
imp 14468 89
spec 14467 1 1658
imp 8953 696
* 453 1
+ 14472 5
= 14473 584
imp 14474 89
all 14475
imp 14476 89
imp 14477 89
imp 6709 14478
imp 14479 89
imp 14480 6718
all 14481
= 391 591
imp 14483 89
all 14484
imp 14485 89
imp 14486 89
imp 257 14487
imp 14488 89
= 591 259
imp 14490 89
all 14491
imp 14492 89
imp 14493 89
imp 257 14494
imp 14495 89
imp 14489 14496
all 14497
all 14498
spec 402 112 1658
spec 14499 17 14500
spec 14482 5 14501
spec 14471 1 14502
mp 398 14503 1658
mp 266 14470 14504
intro 14505
mp 14469 1658 14506
intro 14507
gen 14508
mp 14453 14466 14509
intro 14510
dne 14511
gen 14512
gen 14513
gen 14514
mp 409 14451 14515
intro 14516
mp 397 1658 9092
intro 14518
dne 14519
mp 257 1658 14520
mp 395 1658 1658
intro 14522
intro 14523
mp 397 1658 14524
intro 14525
dne 14526
spec 536 1 1658
= 1 9105
subst 14529 391 127 1658 9116
subst 3671 391 259 9117 14530
mp 260 14528 14531
intro 14532
mp 538 1658 14533
intro 14534
gen 14535
mp 394 14527 14536
intro 14537
dne 14538
mp 263 14521 14539
intro 14540
intro 14541
gen 14542
gen 14543
gen 14544
gen 14545
mp 403 14517 14546
intro 14547
= 377 168
imp 14549 89
all 14550
imp 14551 89
imp 14552 89
imp 375 14553
imp 14554 89
imp 14555 89
all 14556
imp 14557 89
imp 387 14558
all 14559
= 7 168
imp 14561 89
all 14562
imp 14563 89
+ 13659 5
= 14565 0
imp 14566 89
all 14567
imp 14568 89
imp 14569 89
imp 14564 14570
imp 14571 89
imp 14572 89
all 14573
imp 14574 89
ind 387
+ 58 0
= 14577 0
imp 14578 89
all 14579
imp 14580 89
imp 14581 89
imp 308 14582
imp 14583 89
spec 14573 0 1658
mp 308 1658 12868
* 193 0
+ 14587 0
= 14588 0
spec 14579 0 1658
* 6 0
+ 14591 0
= 14592 1
mul0 193
law 14594
add0 14587
law 14596
subst 14593 14587 0 14595 14597
mp 14589 14590 14598
intro 14599
mp 14581 14586 14600
intro 14601
mp 14584 14585 14602
intro 14603
mp 14575 14576 14604
+ 643 5
= 14606 371
imp 14607 89
all 14608
imp 14609 89
imp 14610 89
imp 11968 14611
imp 14612 89
imp 14613 89
all 14614
imp 14615 89
mp 381 1658 1658
intro 14617
intro 14618
mp 383 1658 14619
intro 14620
dne 14621
+ 9152 5
= 14623 633
imp 14624 89
all 14625
imp 14626 89
imp 14627 89
imp 12055 14628
imp 14629 89
imp 14630 89
all 14631
imp 14632 89
= 6 371
imp 14634 89
= 6923 633
imp 14636 89
all 14637
imp 14638 89
+ 643 168
= 14640 371
imp 14641 89
all 14642
imp 14643 89
imp 14644 89
imp 14639 14645
imp 14646 89
spec 14631 6 1658
imp 12901 89
= 6928 5
imp 14650 89
all 14651
imp 14652 89
imp 14649 14653
imp 6106 14654
spec 210 6 1658
spec 14655 371 14656
mp 8275 14657 1658
mp 14635 14658 1658
mp 14639 1658 14659
+ 376 6
= 14661 168
spec 14642 1 1658
+ 640 168
= 14664 1
s 377
s 9138
= 14667 193
refl 14666
law 14669
subst 14668 377 17 1658 14670
addS 376 5
law 14672
subst 14665 14666 168 14671 14673
mp 14662 14663 14674
intro 14675
mp 14644 14660 14676
intro 14677
mp 14647 14648 14678
intro 14679
mp 14633 1658 14680
intro 14681
+ 643 0
= 14683 371
imp 14684 89
all 14685
imp 14686 89
imp 14687 89
imp 9886 14688
imp 14689 89
spec 14631 0 1658
spec 308 112 1658
mp 9886 1658 14692
* 371 193
+ 14694 0
= 14695 168
spec 14685 193 1658
+ 9579 0
= 14698 1
+ 376 371
= 9420 1
+ 64 1
+ 64 168
= 14702 14703
= 1 633
= 1 168
refl 6
law 14707
subst 14706 6 371 1658 14708
refl 371
law 14710
subst 14705 371 6 14709 14711
+ 58 6
refl 14713
law 14714
subst 14704 6 371 14712 14715
subst 14701 14661 168 14674 14716
mulS 371 1
law 14718
add0 14694
law 14720
subst 14699 14694 14700 14719 14721
subst 14699 14700 168 14717 14722
mp 14696 14697 14723
intro 14724
mp 14687 14693 14725
intro 14726
mp 14690 14691 14727
intro 14728
mp 14633 1658 14729
intro 14730
mp 14635 14682 14731
intro 14732
dne 14733
mp 14633 1658 14734
intro 14735
gen 14736
mp 380 14622 14737
intro 14738
dne 14739
intro 14740
mp 383 1658 9310
intro 14742
dne 14743
mp 375 14741 14744
mp 14616 1658 14745
intro 14746
gen 14747
mp 386 1658 14748
intro 14749
dne 14750
intro 14751
gen 14752
mp 14560 14605 14753
gen 14754
mp 389 14548 14755
intro 14756
= 8 371
imp 14758 89
all 14759
imp 14760 89
imp 14761 356
imp 317 14762
all 14763
imp 14764 360
imp 14765 89
imp 14766 89
imp 317 14767
imp 14768 89
imp 14769 89
all 14770
imp 14771 89
imp 368 14772
all 14773
imp 216 89
all 14775
imp 14776 89
imp 14777 356
imp 317 14778
all 14779
imp 14780 200
imp 14781 89
imp 14782 89
imp 317 14783
imp 14784 89
imp 14785 89
all 14786
imp 14787 89
ind 368
= 59 168
imp 14790 89
all 14791
imp 14792 89
imp 14777 14793
imp 317 14794
all 14795
imp 102 89
imp 14796 14797
imp 14798 89
imp 14799 89
imp 308 14800
imp 14801 89
spec 14786 193 1658
= 304 0
imp 14804 89
all 14805
imp 14806 89
spec 181 0 1658
imp 108 317
imp 313 14809
all 14810
spec 125 51 1658
spec 14811 1 14812
spec 14810 0 14813
mp 317 14814 1658
mp 14777 14815 1658
mp 14807 14808 14816
intro 14817
dne 14818
intro 14819
intro 14820
gen 14821
mp 14796 1658 14822
mp 102 14823 8928
intro 14824
mp 14799 14586 14825
intro 14826
mp 14802 14803 14827
intro 14828
mp 14788 14789 14829
= 8 633
imp 14831 89
all 14832
imp 14833 89
imp 14834 356
imp 317 14835
all 14836
imp 707 89
imp 14837 14838
imp 14839 89
imp 14840 89
imp 317 14841
imp 14842 89
imp 14843 89
all 14844
imp 14845 89
* 5 168
= 304 14847
imp 14848 89
all 14849
imp 14850 89
* 17 371
= 59 14852
imp 14853 89
all 14854
imp 14855 89
imp 14761 14856
imp 317 14857
all 14858
= 113 14847
imp 14860 89
all 14861
imp 14862 89
imp 14863 89
imp 14859 14864
imp 14865 89
imp 14866 89
imp 14851 14867
imp 14868 89
spec 14844 14122 1658
= 304 168
imp 14871 89
all 14872
imp 14873 89
spec 324 1 1658
spec 323 6 14875
mp 317 14876 1658
spec 308 5 1658
mp 14874 14877 14878
mp 14851 1658 14879
imp 14706 89
= 70 112
imp 14882 89
all 14883
imp 14884 89
= 70 148
imp 14886 89
all 14887
imp 14888 89
imp 14885 14889
spec 337 1 1658
spec 336 5 14891
spec 14890 168 14892
imp 436 488
imp 317 14894
spec 14895 1 1658
mp 317 14896 1658
spec 339 17 12178
spec 209 168 9676
mp 14761 14899 1658
mp 14881 14900 1658
mp 375 14898 14901
mp 352 14897 14902
mp 356 14893 14903
mp 14856 1658 14904
intro 14905
= 64 14847
spec 14854 5 1658
= 1364 14852
subst 1660 1 168 1658 1692
* 1 371
= 376 14911
spec 66 168 1658
spec 14912 5 14913
subst 14909 168 1 14910 14914
mp 14907 14908 14915
intro 14916
mp 14856 1658 14917
intro 14918
mp 14881 14906 14919
intro 14920
dne 14921
intro 14922
intro 14923
gen 14924
mp 14859 1658 14925
= 8 14847
imp 14927 89
all 14928
imp 14929 89
spec 8064 1 8065
spec 9831 14122 14931
mp 121 14932 1658
spec 347 1 1658
spec 346 6 14934
mp 14874 14935 14878
mp 14930 14933 14936
mp 14863 14926 14937
intro 14938
mp 14866 14880 14939
intro 14940
mp 14869 14870 14941
intro 14942
intro 14943
mp 121 1658 1658
intro 14945
intro 14946
mp 361 1658 14947
intro 14948
dne 14949
mp 121 14944 14950
intro 14951
mp 359 1658 1658
intro 14953
intro 14954
mp 361 1658 14955
intro 14956
dne 14957
mp 359 14952 14958
intro 14959
mp 362 1658 1658
intro 14961
intro 14962
mp 364 1658 14963
intro 14964
dne 14965
mp 362 14960 14966
intro 14967
mp 364 1658 8232
intro 14969
dne 14970
mp 317 14968 14971
intro 14972
mp 365 14973 1658
mp 14846 1658 14974
intro 14975
gen 14976
mp 367 1658 14977
intro 14978
dne 14979
intro 14980
gen 14981
mp 14774 14830 14982
gen 14983
mp 370 14757 14984
intro 14985
+ 10366 1
= 14987 69
imp 14988 89
all 14989
imp 14990 89
= 25 10366
imp 14992 89
all 14993
imp 14994 89
= 113 11171
imp 14996 89
all 14997
imp 14998 89
+ 11171 1
= 15000 5
imp 15001 89
all 15002
imp 15003 89
imp 15004 121
imp 14999 15005
spec 9832 10363 9833
spec 15006 59 15007
= 5 10363
spec 9683 10363 9684
= 1 10366
refl 10363
law 15012
subst 15011 10363 5 4953 15013
mp 15009 15010 15014
mp 14995 15008 15015
= 15000 148
imp 15017 89
all 15018
imp 15019 89
imp 317 15020
imp 11990 15021
= 147 3660
imp 15023 89
all 15024
imp 15025 89
imp 108 15026
imp 9878 15027
all 15028
+ 4339 1
= 15030 148
imp 15031 89
all 15032
imp 15033 89
imp 108 15034
imp 2653 15035
all 15036
all 15037
spec 157 5 1658
spec 15038 5 15039
spec 15029 51 15040
spec 15022 1 15041
mp 8267 15042 8269
mp 317 15043 1658
mp 14991 15016 15044
intro 15045
gen 15046
gen 15047
mp 348 14986 15048
intro 15049
+ 5258 1
= 15051 12902
imp 15052 89
all 15053
imp 15054 89
= 5313 18
imp 15056 89
all 15057
imp 15058 89
imp 15059 1314
all 15060
spec 166 5 1658
spec 15061 1 15062
spec 164 51 15063
= 169 12902
imp 15065 89
all 15066
imp 15067 89
= 15051 168
imp 15069 89
all 15070
imp 15071 89
+ 5263 1
= 15073 371
imp 15074 89
all 15075
imp 15076 89
= 15073 5
imp 15078 89
all 15079
imp 15080 89
imp 6106 15081
imp 15077 15082
+ 5300 1
= 15084 17
imp 15085 89
all 15086
imp 15087 89
= 15084 5
imp 15089 89
all 15090
imp 15091 89
imp 108 15092
imp 15088 15093
all 15094
spec 125 12902 1658
spec 15095 6 15096
spec 15083 12931 15097
= 12902 6
imp 12905 15081
spec 110 12902 1658
spec 15100 6 15101
subst 14706 6 10527 12920 14708
subst 12905 10527 6 15103 12903
mp 15099 15102 15104
mp 15072 15098 15105
= 7 12902
imp 15107 89
all 15108
imp 15109 89
= 737 168
imp 15111 89
all 15112
imp 15113 89
imp 186 6106
imp 15114 15115
spec 6119 193 6120
spec 15116 12931 15117
mp 173 15118 1658
= 193 12931
imp 12930 186
spec 110 193 1658
spec 15121 12931 15122
subst 12934 12931 304 12933 12948
subst 12930 304 12931 15124 12950
mp 15120 15123 15125
mp 15110 15119 15126
mp 15068 15106 15127
mp 15055 15064 15128
intro 15129
gen 15130
gen 15131
mp 341 15050 15132
intro 15133
= 1413 421
imp 15135 89
all 15136
imp 15137 89
* 112 64
= 15139 69
spec 15136 64 1658
* 127 3412
= 15142 1
* 326 5
* 3660 17
= 15145 1364
refl 15144
law 15147
subst 15146 326 17 1658 15148
= 1 15145
spec 5180 5 5181
subst 15150 15144 15139 15151 15148
subst 15143 15144 69 15149 15152
mp 15140 15141 15153
intro 15154
mp 15138 1658 15155
intro 15156
gen 15157
mp 329 1658 15158
intro 15159
dne 15160
intro 15161
gen 15162
gen 15163
gen 15164
mp 338 15134 15165
intro 15166
+ 12464 1
= 15168 69
imp 15169 89
all 15170
imp 15171 89
= 304 12464
imp 15173 89
all 15174
imp 15175 89
= 15168 5
imp 15177 89
all 15178
imp 15179 89
imp 15180 317
imp 15176 15181
spec 14811 12464 14812
spec 15182 59 15183
= 51 12464
= 51 1
imp 15186 317
spec 110 51 1658
spec 15187 12464 15188
= 1 12464
refl 12464
law 15191
subst 15190 12464 51 12479 15192
mp 15185 15189 15193
mp 15176 15184 15194
= 15168 148
imp 15196 89
all 15197
imp 15198 89
imp 317 15199
imp 565 15200
= 9897 3660
imp 15202 89
all 15203
imp 15204 89
imp 108 15205
imp 432 15206
all 15207
spec 9912 5 9913
spec 15208 51 15209
spec 15201 1 15210
mp 313 15211 1658
mp 317 15212 1658
mp 15172 15195 15213
intro 15214
intro 15215
gen 15216
gen 15217
mp 325 15167 15218
intro 15219
imp 97 308
spec 175 0 1658
spec 15221 1 15222
mp 97 15223 11950
gen 15224
mp 309 15220 15225
intro 15226
= 51 240
imp 15228 89
all 15229
imp 15230 89
imp 15231 89
imp 238 15232
imp 15233 89
= 51 259
imp 15235 89
all 15236
imp 15237 89
imp 15238 89
imp 257 15239
imp 15240 89
s 4299
+ 15242 1
= 15243 273
imp 15244 89
all 15245
imp 15246 89
+ 278 4299
= 51 15248
imp 15249 89
all 15250
imp 15251 89
imp 15252 89
imp 15247 15253
imp 15254 89
imp 15241 15255
imp 251 15256
all 15257
all 15258
imp 15234 89
imp 15259 15260
imp 15261 89
imp 15262 89
imp 15234 15263
imp 15264 89
imp 15265 89
all 15266
imp 15267 89
spec 300 51 1658
s 12464
= 232 15270
imp 15271 89
all 15272
imp 15273 89
* 1 15270
+ 15275 51
= 51 15276
imp 15277 89
all 15278
imp 15279 89
imp 15280 89
imp 15274 15281
imp 15282 89
* 168 51
s 15284
= 7 15285
imp 15286 89
all 15287
imp 15288 89
* 1 15285
+ 15290 5
= 51 15291
imp 15292 89
all 15293
imp 15294 89
imp 15295 89
imp 15289 15296
imp 15297 89
s 4304
+ 15299 1
* 271 51
s 15301
= 15300 15302
imp 15303 89
all 15304
imp 15305 89
* 1 15302
+ 15307 4304
= 51 15308
imp 15309 89
all 15310
imp 15311 89
imp 15312 89
imp 15306 15313
imp 15314 89
imp 15298 15315
imp 251 15316
all 15317
all 15318
imp 15283 89
imp 15319 15320
imp 15321 89
imp 15322 89
imp 15283 15323
imp 15324 89
spec 15266 51 1658
+ 231 0
= 15327 15270
spec 15272 0 1658
= 15327 1
+ 51 51
= 1 15270
= 15270 1
= 1 15331
= 15331 1
+ 51 0
s 15336
= 15337 193
add0 51
law 15339
refl 15337
law 15341
subst 15338 15336 51 15340 15342
addS 51 0
law 15344
subst 15335 15337 231 15343 15345
refl 15331
law 15347
subst 15334 15331 231 15346 15348
= 15270 193
refl 15270
law 15351
subst 15350 12464 51 12479 15352
subst 15333 231 15331 15349 15353
subst 15332 15270 15331 15354 15352
+ 15331 0
add0 15331
law 15357
= 15327 12936
refl 15327
law 15360
subst 15359 231 15331 15349 15361
subst 15330 15356 15331 15358 15362
subst 15330 15331 15270 15355 15363
mp 15328 15329 15364
intro 15365
mp 15274 1658 15366
* 0 15270
+ 15368 51
= 51 15369
spec 15278 0 1658
= 1 15369
= 15369 1
+ 0 51
spec 3 51 1658
= 15369 12931
= 15368 1
* 0 15331
spec 49 15331 1658
= 15368 48
refl 15368
law 15381
subst 15380 15270 15331 15354 15382
subst 15377 15378 0 15379 15383
refl 15369
law 15385
subst 15376 15368 0 15384 15386
subst 15373 15374 51 15375 15387
subst 15372 15369 51 15388 15386
mp 15370 15371 15389
intro 15390
mp 15280 15367 15391
intro 15392
mp 15283 1658 15393
mp 15319 1658 8331
mp 15283 15395 15393
intro 15396
mp 15322 15394 15397
intro 15398
mp 15325 15326 15399
intro 15400
mp 15268 15269 15401
intro 15402
gen 15403
mp 303 15227 15404
intro 15405
imp 117 89
= 221 220
= 220 4266
= 17 112
imp 15409 15410
imp 12873 15411
= 4266 221
imp 15413 1595
imp 1314 15414
all 15415
spec 226 5 1658
spec 15416 17 15417
spec 15412 1 15418
imp 14838 436
spec 206 17 1658
spec 15420 5 15421
mp 15407 15422 1658
mp 447 15419 15423
* 112 6
= 1 15425
refl 220
law 15427
subst 15426 220 221 1658 15428
mp 15408 15424 15429
subst 2946 5 17 15430 3029
mp 37 1658 15431
intro 15432
= 4266 220
imp 15434 1988
imp 132 15435
* 127 193
= 15437 221
= 127 5
imp 15438 15439
imp 2902 15440
all 15441
spec 226 17 1658
spec 15442 5 15443
spec 15436 1 15444
mp 117 15445 1658
mp 222 15446 1658
mp 37 1658 15447
intro 15448
mp 15407 15433 15449
intro 15450
dne 15451
intro 15452
gen 15453
gen 15454
gen 15455
mp 230 15406 15456
intro 15457
= 14122 0
= 127 128
= 1 10541
refl 4986
law 15462
subst 15461 4986 112 11335 15463
subst 15460 0 1 14444 15464
subst 2625 113 17 1658 15465
intro 15466
= 14702 0
= 11008 0
imp 15469 191
spec 218 64 1658
spec 15470 1 15471
+ 3412 5
= 15473 1
= 1 14847
mulS 1 5
law 15476
refl 14122
law 15478
subst 15475 14122 14702 15477 15479
subst 15474 14122 0 1658 15480
mp 15468 15472 15481
mp 191 15467 15482
intro 15483
+ 15425 14122
+ 15425 0
= 15485 15486
+ 1 14847
= 15488 12936
= 14847 0
imp 15489 15490
+ 1 14852
= 15492 13
= 14852 5
imp 15493 15494
all 15495
spec 46 14122 1658
spec 15496 0 15497
spec 15491 15425 15498
* 127 168
+ 15500 14847
= 15501 1
* 113 6
* 5312 168
= 15504 1
* 17 6
* 112 168
= 15507 1
+ 15500 0
= 1 15509
add0 15425
law 15511
refl 15486
law 15513
subst 15510 15486 15425 15512 15514
= 1 15500
refl 15425
law 15517
subst 15516 15425 15506 1658 15518
subst 15508 15425 15486 15515 15519
* 1 168
= 15504 15521
refl 15503
law 15523
subst 15522 113 17 1658 15524
subst 15505 15506 15486 15520 15525
+ 4304 112
+ 64 15527
+ 1 15528
= 1 15504
* 5259 10527
+ 5 127
* 15532 5230
= 15533 1
+ 1 64
+ 15535 15527
+ 13172 1
+ 5 11008
= 15537 15538
spec 22 64 10312
spec 15539 15527 15540
* 1 10527
* 112 10527
+ 15542 15543
* 5 5230
* 127 5230
+ 15545 15546
= 15547 1
+ 15535 15543
+ 13172 15546
= 15550 15537
= 15546 1
+ 112 4304
spec 10757 4304 10758
+ 11171 148
* 127 51
+ 15556 146
= 15557 1
+ 112 148
+ 127 146
= 15560 128
refl 15559
law 15562
subst 15561 148 4304 4320 15563
= 15557 13457
spec 53 112 1658
refl 15555
law 15567
subst 15565 11171 112 15566 15568
subst 15558 15559 15553 15564 15569
* 127 304
+ 15556 1413
= 15571 15572
spec 13242 51 13243
spec 15573 5 15574
subst 15552 15555 15553 15570 15575
subst 15552 15553 15527 15554 15576
refl 15549
law 15578
subst 15551 15543 15527 15577 15579
+ 1 15546
= 15547 15581
= 15545 1
+ 52 64
+ 10363 3412
+ 1 3412
= 15585 15586
refl 15584
law 15588
subst 15587 52 1 10424 15589
spec 10431 5 10432
subst 15583 15584 15535 15590 15591
refl 15544
law 15593
subst 15582 15542 15535 15592 15594
subst 15548 15549 15536 15580 15595
* 15532 1
+ 59 1413
= 15597 15598
spec 79 112 10442
spec 15599 10527 15600
subst 15534 15544 15536 15596 15601
subst 15534 15536 15529 15541 15602
* 5259 6
* 15532 168
= 15605 15597
refl 15604
law 15607
subst 15606 6 10527 12920 15608
spec 10757 1 10758
subst 15522 113 5259 15610 15524
subst 15505 15604 15531 15609 15611
subst 15505 15531 15529 15603 15612
subst 15530 15503 15529 15613 15524
+ 15527 15535
+ 4283 127
+ 15616 13172
= 15617 1
+ 64 112
+ 1 15619
+ 4304 15620
+ 3412 127
+ 5 15622
+ 4283 15623
= 15624 1
+ 4304 15619
+ 1 15626
+ 4283 15622
+ 5 15628
= 15629 8
+ 4283 11008
+ 3412 12330
= 15631 15632
spec 13349 64 13350
spec 15633 112 15634
refl 15627
law 15636
subst 15630 15626 15528 15635 15637
spec 13349 1 13350
spec 12332 15619 15639
subst 15625 15627 15529 15638 15640
+ 112 15535
+ 4304 15642
+ 127 13172
+ 4283 15644
= 15645 12330
= 15644 1
+ 112 64
+ 1 15648
+ 127 3412
+ 5 15650
= 15651 8
spec 10757 64 10758
refl 15649
law 15654
subst 15652 15648 15619 15653 15655
spec 5295 64 10777
subst 15647 15649 15620 15656 15657
refl 15643
law 15659
subst 15646 15642 15620 15658 15660
+ 15616 1
+ 4283 128
= 15662 15663
+ 869 5
+ 15665 1
= 15666 13345
all 15667
spec 23 4304 1658
spec 15668 112 15669
spec 15664 15535 15670
subst 15618 15643 15621 15661 15671
subst 15618 15621 15529 15641 15672
+ 15527 14122
+ 15616 14847
= 15675 15662
= 14847 1
= 14847 59
subst 15678 6 10527 12920 15479
subst 15677 15542 15535 15592 15679
refl 15674
law 15681
subst 15676 14122 15535 15680 15682
= 15501 15488
= 15500 1
= 15500 1413
subst 15686 6 10527 12920 15518
subst 15685 15543 15527 15577 15687
refl 15485
law 15689
subst 15684 15425 15527 15688 15690
subst 15502 15674 15615 15683 15691
subst 15502 15615 15529 15673 15692
subst 15502 15529 15503 15614 15693
subst 15502 15503 15486 15526 15694
mp 15487 15499 15695
mp 15459 15484 15696
mp 1988 1658 15697
intro 15698
gen 15699
mp 116 1658 15700
intro 15701
dne 15702
intro 15703
intro 15704
gen 15705
gen 15706
gen 15707
mp 227 15458 15708
intro 15709
+ 5 193
= 15711 0
= 193 0
imp 15712 15713
imp 217 15714
all 15715
= 12936 0
imp 15717 1453
ind 217
intro 3195
mp 15718 15719 15720
= 9 0
nz 8
law 15723
s 18
= 15725 1
+ 17 6
= 1 15727
addS 5 1
law 15729
refl 15711
law 15731
subst 15728 15711 9 15730 15732
subst 15726 15711 0 1658 15733
mp 15722 15724 15734
intro 15735
dne 15736
intro 15737
intro 15738
gen 15739
mp 15716 15721 15740
gen 15741
mp 219 15710 15742
intro 15743
spec 6119 1 6120
spec 11944 5 15745
spec 7207 1 7208
mp 108 15747 1658
mp 187 15748 1658
mp 186 15746 15749
mp 204 15750 1658
mp 8312 8313 15751
intro 15752
dne 15753
intro 15754
intro 15755
gen 15756
gen 15757
mp 215 15744 15758
intro 15759
mp 192 14437 1658
= 634 112
imp 15762 89
all 15763
imp 15764 89
spec 15763 1 1658
+ 633 5
= 15767 1
= 1 133
refl 135
law 15770
subst 15769 135 17 1658 15771
subst 1650 17 135 15772 5795
= 15767 128
+ 51 5259
+ 112 193
+ 127 6
= 1 15777
= 15777 1
+ 127 10527
= 15780 1
+ 51 5312
= 15782 304
refl 5291
law 15784
subst 15783 113 5259 15610 15785
+ 127 304
+ 51 128
= 15787 15788
spec 10769 51 10770
spec 15789 1 15790
subst 15781 5291 15775 15786 15791
= 15777 128
refl 15776
law 15794
subst 15793 193 304 12950 15795
subst 15779 5290 15775 15792 15796
subst 15778 15776 15775 15797 15795
+ 5232 1
+ 5288 5
= 15800 1
+ 5288 1
= 15802 15788
spec 12345 112 12346
spec 15803 1 15804
subst 15801 5291 15775 15786 15805
= 15767 13
refl 737
law 15808
subst 15807 371 5232 11345 15809
subst 15768 15799 15775 15806 15810
subst 15768 15775 15776 15798 15811
subst 15774 193 5 13676 15812
subst 15768 135 17 15773 15813
mp 11939 15766 15814
intro 15815
mp 15765 1658 15816
intro 15817
gen 15818
mp 196 15761 15819
intro 15820
dne 15821
mp 11942 1658 15822
intro 15823
= 112 113
subst 15825 0 1 14444 4992
subst 6402 25 5 1658 15826
mp 37 1658 15827
intro 15828
dne 15829
mp 11942 1658 15830
intro 15831
mp 192 15824 15832
intro 15833
dne 15834
mp 11942 1658 15835
intro 15836
gen 15837
mp 107 1658 15838
intro 15839
dne 15840
intro 15841
intro 15842
gen 15843
gen 15844
mp 211 15760 15845
intro 15846
imp 186 89
= 8 168
imp 15849 89
all 15850
imp 15851 89
imp 15848 15852
all 15853
imp 206 15854
all 15855
imp 97 89
imp 15857 14777
all 15858
ind 206
mp 97 1658 11950
intro 15861
dne 15862
intro 15863
gen 15864
mp 15859 15860 15865
= 25 371
imp 15867 89
all 15868
imp 15869 89
spec 175 1 1658
spec 174 17 15871
spec 15420 1 1658
= 634 6
imp 15874 89
all 15875
imp 15876 89
imp 707 15877
spec 175 17 1658
spec 15878 1 15879
mp 121 15880 1658
subst 6116 193 5 13676 15881
mp 11942 1658 15882
intro 15883
mp 360 15873 15884
mp 352 15872 15885
subst 14834 193 5 13676 15886
mp 15870 1658 15887
intro 15888
gen 15889
mp 196 15761 15890
intro 15891
dne 15892
mp 15852 1658 15893
intro 15894
spec 97 6 1658
subst 14761 0 1 14444 15896
mp 15852 1658 15897
intro 15898
mp 192 15895 15899
intro 15900
dne 15901
intro 15902
gen 15903
intro 15904
gen 15905
mp 15856 15866 15906
mp 207 15847 15907
intro 15908
imp 15713 89
= 6 193
imp 15911 89
all 15912
imp 15913 89
imp 15910 15914
imp 198 15915
all 15916
= 0 193
imp 15918 89
all 15919
imp 15920 89
imp 1466 15921
ind 198
dne 3197
intro 15924
mp 15922 15923 15925
= 193 193
spec 15912 1 1658
refl 193
law 15929
mp 15927 15928 15930
intro 15931
intro 15932
intro 15933
gen 15934
mp 15917 15926 15935
mp 199 15909 15936
intro 15937
mp 186 15746 1658
spec 110 1 1658
spec 109 5 15940
subst 2946 5 1 1658 3029
mp 1660 15941 15942
mp 204 15939 15943
mp 8312 8313 15944
intro 15945
intro 15946
gen 15947
gen 15948
mp 190 15938 15949
intro 15950
nz 1
law 15952
= 15711 12906
+ 1 6
= 15955 12936
= 6 0
imp 15956 15957
+ 1 168
= 15959 13
= 168 5
imp 15960 15961
all 15962
spec 46 193 1658
spec 15963 0 15964
spec 15958 5 15965
= 15727 1
= 1 4985
refl 12906
law 15969
subst 15968 12906 5 12910 15970
subst 12886 5 12906 15971 1658
+ 17 10527
= 15973 1
+ 17 304
= 15975 12895
spec 10611 51 10612
spec 15976 1 15977
subst 15974 11799 12883 12893 15978
= 15727 25
subst 15980 193 304 12950 15732
subst 15967 11798 12883 15979 15981
subst 15967 12883 7 12925 15982
subst 15967 7 12906 15972 15983
mp 15954 15966 15984
mp 15713 15953 15985
mp 89 1658 15986
intro 15987
gen 15988
mp 179 1658 15989
intro 15990
dne 15991
intro 15992
gen 15993
mp 182 15951 15994
intro 15995
spec 15112 1 1658
+ 371 5
= 15998 193
= 1 135
refl 25
law 16001
subst 16000 25 5 1658 16002
subst 2946 5 25 16003 3029
= 15998 1
+ 51 42
s 25
s 135
= 1 16008
= 16008 1
+ 42 51
+ 5 112
+ 16012 51
= 16013 1
+ 1 5230
spec 11800 17 11802
+ 1 5258
+ 5 5263
= 16018 8
refl 16017
law 16020
subst 16019 5258 5230 5262 16021
+ 16012 1
= 16023 10609
spec 22 17 10312
spec 16024 51 16025
subst 16014 16017 16015 16022 16026
subst 16014 16015 16006 16016 16027
s 42
= 1 16013
+ 42 0
s 16031
+ 16012 0
s 16033
= 16034 193
add0 42
law 16036
refl 16032
law 16038
subst 16035 16031 42 16037 16039
addS 42 0
law 16041
subst 16014 16032 16029 16040 16042
refl 16011
law 16044
subst 16030 16011 16029 16043 16045
= 16008 193
spec 5260 1 5261
refl 16007
law 16049
subst 16047 25 42 16048 16050
subst 16010 16029 16011 16046 16051
subst 16010 16011 16006 16028 16052
subst 16009 16007 16006 16053 16050
+ 5232 5
= 16055 1
+ 51 135
= 16057 304
refl 12895
law 16059
subst 16058 25 42 16048 16060
= 15799 5291
spec 12345 17 12346
spec 16062 1 16063
subst 16056 12895 16006 16061 16064
= 15998 13
refl 169
law 16067
subst 16066 168 5230 5278 16068
subst 16005 12894 16006 16065 16069
subst 16005 16006 16007 16054 16070
subst 15999 25 5 16004 16071
mp 170 15997 16072
intro 16073
mp 15114 1658 16074
intro 16075
gen 16076
mp 107 1658 16077
intro 16078
dne 16079
intro 16080
gen 16081
gen 16082
mp 176 15996 16083
intro 16084
spec 130 1 1658
+ 113 5
= 16087 18
= 5313 113
= 5312 112
imp 16089 16090
= 7763 8
= 7762 5
imp 16092 16093
all 16094
spec 40 113 1658
spec 16095 17 16096
spec 16091 5 16097
+ 5312 17
= 16099 1
+ 1 16012
+ 133 5
= 1 16102
= 16102 1
+ 5225 5
= 16105 1
+ 5 5259
spec 32 112 10627
+ 17 5312
= 16109 25
refl 10609
law 16111
subst 16110 113 5259 15610 16112
+ 5225 1
+ 17 128
= 16114 16115
spec 10270 112 10271
spec 16116 1 16117
subst 16106 10609 16107 16113 16118
subst 16106 16107 16101 16108 16119
= 16102 13
spec 10757 5 10758
refl 159
law 16123
subst 16121 135 16012 16122 16124
subst 16104 16023 16101 16120 16125
subst 16103 159 16101 16126 16124
+ 5259 5
+ 15532 17
= 16129 1
+ 1 135
+ 5 133
= 16132 8
refl 16131
law 16134
subst 16133 135 16012 16122 16135
+ 15532 1
= 16137 5294
spec 22 112 10312
spec 16138 5 16139
subst 16130 16131 16101 16136 16140
= 16099 42
refl 16087
law 16143
subst 16142 113 5259 15610 16144
subst 16100 16128 16101 16141 16145
subst 16100 16101 159 16127 16146
subst 16100 159 18 1658 16147
mp 16088 16098 16148
mp 114 16086 16149
intro 16150
mp 132 1658 16151
intro 16152
gen 16153
mp 162 1658 16154
intro 16155
dne 16156
intro 16157
gen 16158
gen 16159
gen 16160
mp 167 16085 16161
intro 16162
+ 1123 1
= 16164 146
imp 16165 89
all 16166
imp 16167 89
+ 5084 1
= 16169 1123
imp 16170 89
all 16171
imp 16172 89
+ 4304 1413
+ 1123 16174
= 16175 146
spec 16171 16174 1658
+ 4283 64
+ 5084 16178
= 16179 1043
= 1 10158
refl 547
law 16182
subst 16181 547 127 1658 16183
subst 9107 127 547 16184 9109
* 10158 5
+ 4283 16186
+ 5084 16187
* 10158 1
= 16188 16189
= 1 5312
refl 113
law 16192
subst 16191 113 17 1658 16193
subst 1650 17 113 16194 5795
= 16188 1
+ 4304 869
+ 4287 16197
+ 64 16198
* 547 113
* 10158 5312
= 1 16201
= 16201 1
+ 5 267
* 16204 5259
+ 17 584
* 16206 15532
= 16207 1
+ 64 4304
+ 4287 869
+ 16209 16210
+ 3412 4283
+ 922 6652
+ 16212 16213
= 16214 1
+ 4304 16210
+ 64 16216
+ 4283 16213
+ 3412 16218
= 16219 11008
+ 4283 10240
+ 922 12330
= 16221 16222
spec 13349 4287 13350
spec 16223 869 16224
refl 16217
law 16226
subst 16220 16216 16198 16225 16227
+ 16212 1
= 16229 15632
spec 11118 4304 11119
spec 16230 16210 16231
subst 16215 16217 16199 16228 16232
* 5 5259
* 267 5259
+ 16234 16235
* 17 15532
* 584 15532
+ 16237 16238
= 16239 1
+ 16209 16235
+ 16212 16238
= 16242 16229
= 16238 1
+ 1268 1123
+ 6528 5084
= 16246 1
+ 4287 1123
+ 922 5084
= 16249 10240
spec 10838 112 10839
refl 16248
law 16252
subst 16250 1123 869 16251 16253
+ 1 5084
= 16246 16255
refl 16245
law 16257
subst 16256 1268 4287 10840 16258
subst 16247 16248 16210 16254 16259
* 584 8
+ 6528 1539
= 16261 16262
* 591 8
* 591 5
+ 16265 1886
= 16264 16266
all 16267
spec 74 267 1658
spec 16268 1 16269
spec 16263 112 16270
subst 16244 16245 16210 16260 16271
refl 16241
law 16273
subst 16243 16235 16210 16272 16274
+ 1 16238
= 16239 16276
= 16237 1
+ 59 4304
+ 69 4283
= 16280 13194
refl 16279
law 16282
subst 16281 59 64 12390 16283
spec 10380 1 10381
spec 72 112 16285
subst 16278 16279 16209 16284 16286
refl 16236
law 16288
subst 16277 16234 16209 16287 16289
subst 16240 16241 16211 16275 16290
* 16206 1
+ 70 1539
= 16292 16293
* 135 1
+ 326 59
= 16295 16296
all 16297
spec 80 5 1658
spec 16298 267 16299
spec 16294 5259 16300
subst 16208 16236 16211 16291 16301
subst 16208 16211 16199 16233 16302
* 16204 113
* 16206 5312
= 16305 16292
refl 16304
law 16307
subst 16306 113 5259 15610 16308
* 1 5312
= 16201 16310
spec 10472 5 10473
refl 16200
law 16313
subst 16311 547 16204 16312 16314
subst 16203 16304 16205 16309 16315
subst 16203 16205 16199 16303 16316
subst 16202 16200 16199 16317 16314
+ 4287 4304
+ 64 16319
+ 869 16320
+ 922 4283
+ 3412 16322
+ 6652 16323
= 16324 1
+ 869 16319
+ 64 16326
+ 6652 16322
+ 3412 16328
= 16329 11008
= 16328 1
+ 869 4304
+ 4287 16332
+ 6652 4283
+ 922 16334
= 16335 10240
+ 6652 1
+ 1 6652
= 16337 16338
spec 15 869 1658
spec 16339 4304 16340
refl 16333
law 16342
subst 16336 16332 16197 16341 16343
+ 6652 10240
+ 922 16337
= 16345 16346
+ 6679 8
+ 6679 1
+ 5 16349
= 16348 16350
all 16351
spec 34 869 1658
spec 16352 4287 16353
spec 16347 4304 16354
subst 16331 16333 16198 16344 16355
refl 16327
law 16357
subst 16330 16326 16198 16356 16358
+ 6652 11008
+ 3412 16337
= 16360 16361
spec 16352 64 16353
spec 16362 16319 16363
subst 16325 16327 16199 16359 16364
* 547 1
+ 4304 16366
+ 869 16367
+ 6652 16187
= 16369 16337
= 16187 1
+ 64 4287
+ 4304 16372
+ 3412 922
+ 4283 16374
= 16375 1
+ 4304 4287
+ 64 16377
+ 4283 922
+ 3412 16379
= 16380 11008
spec 13195 4287 13196
refl 16378
law 16383
subst 16381 16377 16319 16382 16384
spec 15633 4287 15634
subst 16376 16378 16320 16385 16386
= 16187 12330
= 16186 1
* 16204 1
* 16206 5
= 16391 1
+ 59 1268
+ 69 6528
= 16394 1
+ 64 1268
+ 3412 6528
= 16397 11008
refl 16396
law 16399
subst 16398 1268 4287 10840 16400
= 16394 10844
refl 16393
law 16403
subst 16402 59 64 12390 16404
subst 16395 16396 16372 16401 16405
spec 16294 1 16300
subst 16392 16393 16372 16406 16407
= 16186 64
refl 16366
law 16410
subst 16409 547 16204 16312 16411
subst 16389 16390 16372 16408 16412
refl 16367
law 16414
subst 16388 16366 16372 16413 16415
subst 16371 16373 16320 16387 16416
refl 16368
law 16418
subst 16370 16367 16320 16417 16419
+ 1 16187
= 16188 16421
+ 1123 16367
refl 16423
law 16424
subst 16422 1123 869 16251 16425
subst 16196 16368 16321 16420 16426
subst 16196 16321 16199 16365 16427
subst 16196 16199 16200 16318 16428
subst 16190 113 17 16195 16429
subst 16180 547 127 16185 16430
mp 16176 16177 16431
intro 16432
mp 16173 1658 16433
intro 16434
gen 16435
mp 116 1658 16436
intro 16437
dne 16438
mp 16168 1658 16439
intro 16440
gen 16441
mp 131 1658 16442
intro 16443
dne 16444
intro 16445
intro 16446
gen 16447
gen 16448
gen 16449
gen 16450
mp 158 16163 16451
intro 16452
+ 5222 1
= 16454 133
imp 16455 89
all 16456
imp 16457 89
+ 1126 1
= 16459 5222
imp 16460 89
all 16461
imp 16462 89
+ 5222 8
= 16464 133
spec 16461 8 1658
+ 1126 18
= 16467 5259
+ 10158 1
= 16467 16469
= 16467 1
+ 5 5285
+ 1 16472
+ 547 113
+ 10158 5312
= 1 16475
= 16475 1
+ 16204 5259
+ 16206 15532
= 16479 1
+ 1 5285
+ 5 16481
spec 32 5285 10627
+ 267 5259
+ 5 16484
+ 584 15532
+ 17 16486
= 16487 25
= 16486 1
+ 1 5222
+ 5 1126
= 16491 8
spec 10472 112 10473
refl 16490
law 16494
subst 16492 5222 5285 16493 16495
+ 591 8
+ 5 1840
= 16497 16498
all 16499
spec 34 267 1658
spec 16500 1 16501
spec 5250 112 16502
subst 16489 16490 16481 16496 16503
refl 16485
law 16505
subst 16488 16484 16481 16504 16506
+ 16206 1
+ 17 1488
= 16508 16509
spec 10270 267 10271
spec 16510 5259 16511
subst 16480 16485 16482 16507 16512
subst 16480 16482 16473 16483 16513
+ 16204 113
+ 16206 5312
= 16516 16508
refl 16515
law 16518
subst 16517 113 5259 15610 16519
+ 1 5312
= 16475 16521
refl 16474
law 16523
subst 16522 547 16204 16312 16524
subst 16477 16515 16478 16520 16525
subst 16477 16478 16473 16514 16526
subst 16476 16474 16473 16527 16524
+ 5285 13
+ 127 584
+ 16530 10321
= 16531 1
+ 1 16204
+ 112 16533
+ 5 16206
+ 127 16535
= 16536 1
+ 112 16204
+ 1 16538
+ 127 16206
+ 5 16540
= 16541 8
+ 127 25
= 16543 16115
spec 10769 5 10770
spec 16544 267 16545
refl 16539
law 16547
subst 16542 16538 16472 16546 16548
spec 5295 16204 10777
subst 16537 16539 16473 16549 16550
+ 267 13
+ 112 16552
+ 584 10321
+ 127 16554
= 16555 128
= 16554 1
+ 1 547
+ 5 10158
= 16559 8
refl 16558
law 16561
subst 16560 547 16204 16312 16562
spec 5250 5 16502
subst 16557 16558 16533 16563 16564
refl 16553
law 16566
subst 16556 16552 16533 16565 16567
+ 16530 1
+ 127 1488
= 16569 16570
+ 547 1
= 16572 10766
all 16573
spec 23 112 1658
spec 16574 267 16575
spec 16571 13 16576
subst 16532 16553 16534 16568 16577
subst 16532 16534 16473 16551 16578
+ 5285 8
+ 16530 18
= 16581 16569
refl 16580
law 16583
subst 16582 8 13 10569 16584
+ 1 18
= 16467 16586
refl 16464
law 16588
subst 16587 5222 5285 16493 16589
subst 16471 16580 16529 16585 16590
subst 16471 16529 16473 16579 16591
subst 16471 16473 16474 16528 16592
subst 16470 113 17 16195 16593
subst 16468 547 127 16185 16594
mp 16465 16466 16595
intro 16596
mp 16463 1658 16597
intro 16598
gen 16599
mp 116 1658 16600
intro 16601
dne 16602
mp 16458 1658 16603
intro 16604
gen 16605
mp 131 1658 16606
intro 16607
dne 16608
intro 16609
intro 16610
gen 16611
gen 16612
gen 16613
gen 16614
mp 145 16453 16615
intro 16616
= 5293 17
spec 2651 8 1658
+ 267 18
= 16620 1
= 16620 13
= 1 7762
subst 16623 5312 112 1658 7884
refl 112
law 16625
subst 12133 112 5312 16624 16626
+ 1 15532
+ 7762 5
= 1 16629
= 16629 1
+ 8068 5
= 16632 1
+ 5 9140
spec 32 127 10627
+ 17 547
= 16636 25
spec 5239 1 5240
refl 5294
law 16639
subst 16637 128 9140 16638 16640
+ 8068 1
+ 17 1329
= 16642 16643
spec 10270 127 10271
spec 16644 1 16645
subst 16633 5294 16634 16641 16646
subst 16633 16634 16628 16635 16647
= 16629 13
spec 5239 5 5240
refl 5313
law 16651
subst 16649 5312 15532 16650 16652
subst 16631 16137 16628 16648 16653
subst 16630 5313 16628 16654 16652
+ 127 13
+ 267 10321
= 16657 1
+ 5 7762
= 16659 8
refl 16521
law 16661
subst 16660 5312 15532 16650 16662
spec 5251 1 5252
spec 10768 5 16664
subst 16658 16521 16628 16663 16665
= 16620 1329
refl 5293
law 16668
subst 16667 8 13 10569 16669
subst 16621 16656 16628 16666 16670
subst 16621 16628 5313 16655 16671
subst 16622 5312 112 16627 16672
subst 16621 113 17 16195 16673
mp 16618 16619 16674
intro 16675
mp 2653 1658 16676
intro 16677
gen 16678
mp 116 1658 16679
intro 16680
dne 16681
mp 1314 1658 16682
intro 16683
gen 16684
mp 116 1658 16685
intro 16686
dne 16687
intro 16688
intro 16689
gen 16690
gen 16691
gen 16692
mp 126 16617 16693
intro 16694
= 12906 1
spec 106 0 1658
= 4985 1
subst 16698 5 1 1658 12910
mp 16696 16697 16699
intro 16700
intro 16701
gen 16702
gen 16703
mp 111 16695 16704
intro 16705
= 12931 193
spec 100 51 1658
= 1 6
subst 16709 193 304 12950 15930
subst 12935 304 193 16710 12933
mp 16707 16708 16711
intro 16712
gen 16713
mp 103 16706 16714
intro 16715
spec 95 1 1658
spec 3 1 1658
mp 3 16717 16718
intro 16719
gen 16720
mp 98 16716 16721
intro 16722
= 12936 1
spec 90 0 1658
mp 16724 16725 12940
intro 16726
gen 16727
mp 93 16723 16728
intro 16729
* 69 193
* 17 221
= 16731 16732
imp 84 16733
all 16734
* 59 0
* 1 0
* 5 16737
= 16736 16738
ind 84
* 69 0
= 16741 1
* 5 0
* 17 0
= 16744 70
= 1 16743
mul0 1
law 16747
refl 16737
law 16749
subst 16746 16737 0 16748 16750
refl 16743
law 16752
subst 16745 0 16737 16751 16753
= 1 16744
mul0 5
law 16756
subst 16755 16743 0 16757 16753
subst 14438 16743 16738 16754 16758
mul0 59
law 16760
subst 16742 0 16738 16759 16761
mp 16739 16740 16762
* 421 6
= 16764 1
+ 82 69
* 421 5
+ 16767 421
= 16768 1
+ 83 69
+ 13598 421
= 16771 1
+ 59 5
* 17 16773
+ 69 17
* 112 16775
= 16776 326
= 1 15506
mulS 5 1
law 16779
refl 221
law 16781
subst 16778 221 16773 16780 16782
refl 16774
law 16784
subst 16777 16773 221 16783 16785
= 1 16776
+ 69 1
* 112 16788
+ 13598 326
= 16789 16790
spec 11184 59 11185
spec 16791 5 16792
subst 16787 16774 16770 16793 16785
subst 16772 16774 16732 16786 16794
= 16768 12689
refl 16766
law 16797
subst 16796 82 83 1658 16798
subst 16769 16770 16732 16795 16799
mulS 69 1
law 16801
subst 16765 16766 16732 16800 16802
intro 16803
gen 16804
mp 16735 16763 16805
gen 16806
gen 16807
mp 87 16730 16808
intro 16809
+ 112 17
* 16811 5
= 16812 1
* 1 18
* 5 16811
= 16815 1
+ 1364 64
+ 4304 3412
= 16818 1
+ 70 64
+ 148 3412
+ 148 1
= 16821 16822
spec 66 1 1658
spec 65 5 16824
refl 16820
law 16826
subst 16823 64 59 16825 16827
= 16818 15586
spec 65 17 16824
refl 16817
law 16831
subst 16829 1364 70 16830 16832
subst 16819 16820 77 16828 16833
* 5 113
+ 4304 59
= 16835 16836
spec 73 17 10416
spec 16837 5 16838
subst 16816 16817 77 16834 16839
* 16811 1
* 1 16811
= 16841 16842
spec 66 18 1658
spec 16843 1 16844
subst 16813 16814 77 16840 16845
gen 16846
gen 16847
gen 16848
mp 81 16810 16849
intro 16850
* 17 15711
+ 69 220
= 16852 16853
imp 72 16854
all 16855
* 5 12936
+ 59 16743
= 16857 16858
ind 72
* 17 12906
= 16861 1
= 69 1
+ 59 0
+ 69 0
= 16865 16788
refl 16864
law 16867
subst 16866 0 16743 16758 16868
= 1 16865
add0 59
law 16871
subst 16870 16864 59 16872 16868
subst 16863 16864 16858 16869 16873
= 16861 70
refl 16857
law 16876
subst 16875 12936 1 12940 16877
subst 16862 59 16858 16874 16878
mp 16859 16860 16879
* 112 15727
= 16881 1
* 17 9
* 112 15725
= 16884 1
+ 68 17
* 112 18
+ 16887 112
= 16888 1
+ 71 17
+ 421 148
+ 16891 112
= 16892 1
+ 70 17
+ 69 16894
+ 148 112
+ 421 16896
+ 421 1
= 16897 16898
mulS 17 1
law 16900
subst 15426 220 16894 16901 15428
refl 16895
law 16903
subst 16899 16894 220 16902 16904
+ 16891 1
+ 421 16822
= 16906 16907
+ 4281 5
+ 16909 1
+ 4281 8
= 16910 16911
all 16912
spec 23 69 1658
spec 16913 70 16914
spec 16908 17 16915
subst 16893 16895 16853 16905 16916
= 16888 5259
refl 16886
law 16919
subst 16918 68 71 1658 16920
subst 16889 16890 16853 16917 16921
mulS 17 8
law 16923
subst 16885 16886 16853 16922 16924
= 16881 326
refl 16852
law 16927
subst 16926 15711 9 15730 16928
subst 16882 16883 16853 16925 16929
intro 16930
gen 16931
mp 16856 16880 16932
gen 16933
gen 16934
mp 75 16851 16935
intro 16936
= 221 14464
imp 65 16938
all 16939
= 16737 48
ind 65
= 16743 1
* 0 5
= 1 16944
spec 49 1 1658
refl 48
law 16947
subst 16945 48 0 16946 16948
subst 16943 0 48 16949 16748
mp 16941 16942 16950
= 15506 1
= 16775 1
+ 64 5
* 6 17
= 1 16955
spec 62 1 1658
spec 61 5 16957
refl 14464
law 16959
subst 16956 14464 16954 16958 16960
= 16775 42
refl 16773
law 16963
subst 16962 59 64 1658 16964
subst 16953 16954 14464 16961 16965
subst 16952 16773 14464 16966 16780
intro 16967
gen 16968
mp 16940 16951 16969
gen 16970
mp 67 16937 16971
intro 16972
* 6 193
+ 221 193
= 16974 16975
imp 61 16976
all 16977
+ 16737 0
= 14587 16979
ind 61
= 14591 1
+ 16743 0
= 1 16983
add0 16737
law 16985
refl 16979
law 16987
subst 16984 16979 16737 16986 16988
subst 14438 16737 16979 16989 16751
subst 16982 0 16979 16990 14595
mp 16980 16981 16991
* 168 6
= 16993 1
+ 13159 168
= 16995 1
+ 60 6
+ 69 5
+ 16998 168
= 16999 1
+ 60 5
s 17001
+ 16998 17
s 17003
= 17004 1
+ 16773 1
s 17006
+ 16775 5
s 17008
= 17009 1
+ 16773 193
+ 16775 6
= 17012 15955
refl 17011
law 17014
subst 17013 16773 221 16783 17015
= 1 17012
addS 16773 1
law 17018
subst 17017 17011 17007 17019 17015
subst 17010 17011 16975 17016 17020
= 17004 193
+ 16998 1
+ 16788 5
= 17023 17024
+ 517 1
+ 16898 5
= 17026 17027
all 17028
spec 29 59 1658
spec 17029 1 17030
spec 17025 5 17031
refl 17002
law 17033
subst 17022 17001 17006 17032 17034
subst 17005 17007 16975 17021 17035
addS 60 5
law 17037
subst 17000 17002 16975 17036 17038
= 16995 15959
subst 17040 58 60 1658 14715
subst 16996 16997 16975 17039 17041
mulS 6 1
law 17043
subst 16994 14713 16975 17042 17044
intro 17045
gen 17046
mp 16978 16992 17047
gen 17048
mp 63 16973 17049
intro 17050
* 51 193
= 17052 193
imp 56 17053
all 17054
* 51 0
= 17056 0
ind 56
mul0 51
law 17059
mp 17057 17058 17060
* 51 6
= 17062 1
+ 55 51
+ 233 51
= 17065 1
+ 55 0
s 17067
+ 233 0
s 17069
= 17070 1
s 55
= 234 193
refl 17072
law 17074
subst 17073 55 1 1658 17075
= 17070 193
add0 55
law 17078
refl 17068
law 17080
subst 17077 17067 55 17079 17081
subst 17071 17072 193 17076 17082
addS 55 0
law 17084
subst 17066 17068 193 17083 17085
mulS 51 1
law 17087
subst 17063 17064 193 17086 17088
intro 17089
gen 17090
mp 17055 17061 17091
mp 57 17051 17092
intro 17093
= 10363 1
+ 16737 1
+ 16743 5
= 17097 1
= 17097 13
refl 17096
law 17100
subst 17099 16737 0 16748 17101
subst 17098 2 1 16718 17102
mulS 1 0
law 17104
subst 17095 17096 1 17103 17105
gen 17106
mp 54 17094 17107
intro 17108
* 0 193
= 17110 0
imp 49 17111
all 17112
* 0 0
= 17114 0
ind 49
mul0 0
law 17117
mp 17115 17116 17118
* 0 6
= 17120 1
+ 48 0
+ 16944 0
= 17123 1
add0 48
law 17125
subst 17124 48 0 1658 17126
mulS 0 1
law 17128
subst 17121 17122 0 17127 17129
intro 17130
gen 17131
mp 17113 17119 17132
mp 50 17109 17133
intro 17134
= 113 25
imp 17136 1988
= 128 8
imp 17138 15439
all 17139
spec 40 17 1658
spec 17140 5 17141
spec 17137 1 17142
= 135 1
= 16012 1
spec 14 5 12932
subst 17145 13 8 17146 1658
subst 17144 42 8 17147 16048
mp 36 17143 17148
intro 17149
gen 17150
gen 17151
gen 17152
mp 47 17135 17153
intro 17154
+ 17 193
= 17156 15711
imp 17157 37
imp 38 17158
all 17159
= 12906 12936
imp 17161 104
ind 38
subst 16698 12936 1 12940 1658
subst 1659 12906 1 17164 15971
intro 17165
mp 17162 17163 17166
= 16007 9
inj 25 8
law 17169
+ 112 6
= 17171 1
subst 17172 15711 9 15730 1658
= 1 17171
addS 17 1
law 17175
refl 17156
law 17177
subst 17174 17156 16007 17176 17178
subst 16010 17156 9 17173 17179
mp 17168 17170 17180
mp 36 1658 17181
intro 17182
intro 17183
gen 17184
mp 17160 17167 17185
gen 17186
gen 17187
mp 41 17155 17188
intro 17189
+ 112 18
= 17191 1
+ 16811 5
= 17193 1
+ 10321 1
+ 17 112
+ 17196 1
= 17197 11035
spec 10270 17 10271
spec 17198 1 17199
= 17193 13
spec 5260 5 5261
refl 19
law 17203
subst 17201 18 10321 17202 17204
subst 17194 17195 31 17200 17205
= 1 17193
+ 16811 1
= 17208 11034
spec 5315 5 5316
spec 17209 1 17210
subst 17207 19 20 17211 17204
subst 17192 19 31 17206 17212
gen 17213
gen 17214
gen 17215
mp 35 17190 17216
intro 17217
+ 17 13
+ 135 17
= 1 17220
spec 5315 1 5316
spec 10269 5 17222
refl 26
law 17224
subst 17221 26 17219 17223 17225
= 17191 113
refl 20
law 17228
subst 17227 8 13 10569 17229
subst 17192 17219 26 17226 17230
subst 17194 20 26 17231 17211
gen 17232
gen 17233
gen 17234
mp 30 17218 17235
intro 17236
+ 18 193
+ 17 15711
= 17238 17239
imp 21 17240
all 17241
+ 8 0
+ 5 12936
= 17243 17244
ind 21
+ 18 0
= 17247 1
= 18 25
= 1 12906
refl 12936
law 17251
subst 17250 12936 1 12940 17252
refl 8
law 17254
subst 17249 1 12936 17253 17255
add0 8
law 17257
subst 17248 8 17244 17256 17258
mp 17245 17246 17259
+ 16811 6
= 17261 1
s 19
s 17193
= 17264 1
s 20
s 17191
= 17267 1
+ 17 9
+ 112 15725
= 17270 113
refl 17269
law 17272
subst 17271 9 15711 15733 17273
= 1 17270
addS 17 8
law 17276
subst 17275 17269 17266 17277 17273
subst 17268 17269 17239 17274 17278
= 17264 193
refl 17263
law 17281
subst 17280 19 20 1658 17282
subst 17265 17266 17239 17279 17283
addS 18 1
law 17285
subst 17262 17263 17239 17284 17286
intro 17287
gen 17288
mp 17242 17260 17289
gen 17290
gen 17291
mp 24 17237 17292
intro 17293
= 15711 12878
imp 14 17295
all 17296
= 12936 2
ind 14
+ 0 5
= 1 17300
refl 2
law 17302
subst 17301 2 1 16718 17303
subst 16696 1 2 17304 12940
mp 17298 17299 17305
s 13
= 1 12881
spec 11 1 1658
spec 10 5 17309
subst 17308 12878 17307 17310 12952
= 15725 193
refl 9
law 17313
subst 17312 8 13 1658 17314
subst 15726 17307 12878 17311 17315
subst 15967 9 12878 17316 15730
intro 17317
gen 17318
mp 17297 17306 17319
gen 17320
mp 16 17294 17321
intro 17322
+ 6 193
s 15711
= 17324 17325
imp 10 17326
all 17327
+ 193 0
= 17329 12937
ind 10
+ 6 0
= 17332 1
subst 15911 1 12936 17253 15930
add0 193
law 17335
subst 17333 193 12937 17334 17336
mp 17330 17331 17337
+ 168 6
= 17339 1
s 7
s 12884
= 17342 1
s 9
s 15725
= 17345 193
refl 17344
law 17347
subst 17346 9 15711 15733 17348
= 17342 193
refl 17341
law 17351
subst 17350 7 9 1658 17352
subst 17343 17344 17325 17349 17353
addS 6 1
law 17355
subst 17340 17341 17325 17354 17356
intro 17357
gen 17358
mp 17328 17338 17359
gen 17360
mp 12 17323 17361
intro 17362
+ 0 193
= 17364 193
imp 3 17365
all 17366
+ 0 0
= 17368 0
ind 3
add0 0
law 17371
mp 17369 17370 17372
+ 0 6
= 17374 1
s 2
s 17300
= 17377 193
refl 17376
law 17379
subst 17378 2 1 1658 17380
addS 0 1
law 17382
subst 17375 17376 193 17381 17383
intro 17384
gen 17385
mp 17367 17373 17386
mp 4 17363 17387"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 2
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 2 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → ((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n0) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n5 : Nat, (((n1 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → ((((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → ((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n0 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n0) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n5 : Nat, (((n1 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → (n2 = n3))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (∃ n4 : Nat, (((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ ((n5 * n4) = n0))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → (((n0 = 0) → False) → ((∃ n5 : Nat, ((n1 * n5) = n4)) → False)))))))) ∧ ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → False) → (n2 = 0))) → (((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (∃ n4 : Nat, (((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n0 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n0))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → (((n0 = 0) → False) → ((∃ n5 : Nat, ((n1 * n5) = n4)) → False)))))))) ∧ ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → False) → (n3 = 0))) → (n2 = n3))))))) :=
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
