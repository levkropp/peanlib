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
  peanis_table% "v n2
z
s 1
s 2
+ 0 3
= 4 1
v n0
= 6 2
imp 5 7
+ 2 6
v n3
+ 10 3
= 9 11
bot
imp 12 13
all 14
imp 15 13
v n1
s 17
+ 18 6
= 19 11
imp 20 13
all 21
imp 22 13
* 11 6
+ 24 17
= 25 2
imp 26 13
all 27
imp 28 13
imp 29 13
imp 23 30
imp 31 13
imp 16 32
imp 33 13
imp 8 34
imp 35 13
s 0
+ 37 6
= 38 11
imp 39 13
all 40
imp 41 13
= 6 17
= 17 2
imp 43 44
imp 44 43
imp 46 13
imp 45 47
imp 48 13
imp 42 49
imp 36 50
all 51
all 52
all 53"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 1 0
= 51 1
all 52
s 1
* 54 0
= 55 0
all 56
* 9 0
* 8 0
+ 59 0
= 58 60
all 61
all 62
* 0 8
= 59 64
all 65
all 66
* 20 11
* 20 8
* 20 0
+ 69 70
= 68 71
all 72
all 73
all 74
* 21 0
+ 70 59
= 76 77
all 78
all 79
all 80
= 11 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 5 8
imp 88 83
all 89
imp 90 83
all 91
= 8 0
= 28 8
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 0
= 102 20
imp 103 83
all 104
imp 105 83
= 102 8
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
v n4
+ 116 0
= 117 101
imp 118 83
all 119
imp 120 83
+ 116 20
+ 122 0
+ 101 8
= 123 124
imp 125 83
all 126
imp 127 83
imp 97 128
imp 121 129
all 130
all 131
all 132
all 133
* 116 20
+ 135 0
* 101 8
= 136 137
imp 138 83
all 139
imp 140 83
imp 97 141
imp 121 142
all 143
all 144
all 145
all 146
s 20
+ 148 0
= 149 9
imp 150 83
all 151
imp 152 83
imp 97 153
all 154
all 155
= 10 8
imp 157 83
all 158
imp 159 83
imp 160 83
all 161
= 149 8
imp 163 83
all 164
imp 165 83
imp 93 83
imp 166 167
all 168
all 169
= 0 1
imp 171 83
s 0
= 8 173
imp 174 83
all 175
imp 176 83
imp 172 177
all 178
imp 97 83
= 11 20
imp 181 83
all 182
imp 183 83
imp 180 184
all 185
all 186
imp 167 166
imp 97 188
all 189
all 190
imp 184 93
imp 97 192
all 193
all 194
+ 54 0
= 196 8
imp 197 83
all 198
imp 199 83
imp 200 177
all 201
= 196 9
imp 203 83
all 204
imp 205 83
all 206
s 101
= 10 208
imp 209 83
all 210
imp 211 83
* 208 0
+ 213 8
= 214 20
imp 215 83
all 216
imp 217 83
imp 218 83
imp 212 219
imp 220 83
imp 221 83
all 222
imp 223 83
all 224
all 225
= 10 101
imp 227 83
all 228
imp 229 83
+ 69 0
= 231 101
imp 232 83
imp 230 233
imp 234 83
imp 235 83
all 236
imp 237 83
imp 238 83
all 239
imp 240 83
imp 200 241
all 242
all 243
= 20 1
= 8 1
imp 245 246
= 196 101
imp 248 83
all 249
imp 250 83
= 10 116
imp 252 83
all 253
imp 254 83
* 101 20
+ 256 0
= 257 116
imp 258 83
imp 255 259
imp 260 83
imp 261 83
all 262
imp 263 83
imp 251 264
imp 265 83
imp 247 266
imp 267 83
imp 235 268
all 269
all 270
all 271
all 272
imp 246 171
= 196 20
imp 275 83
all 276
imp 277 83
imp 278 238
imp 279 83
imp 274 280
imp 281 83
imp 282 83
all 283
imp 284 83
all 285
all 286
= 10 20
imp 288 83
all 289
imp 290 83
imp 180 291
all 292
all 293
s 116
+ 295 0
v n5
s 297
= 296 298
imp 299 83
all 300
imp 301 83
* 295 8
+ 303 101
= 304 297
* 295 0
+ 306 20
= 307 297
imp 308 184
imp 305 309
imp 302 310
all 311
all 312
all 313
all 314
all 315
all 316
+ 208 0
= 318 297
imp 319 83
all 320
imp 321 83
* 116 101
+ 323 20
= 324 297
imp 325 83
imp 322 326
imp 327 83
= 10 297
imp 329 83
all 330
imp 331 83
* 116 8
+ 333 0
= 334 297
imp 335 83
imp 332 336
imp 337 83
= 101 8
= 20 0
imp 340 83
imp 339 341
imp 342 83
imp 338 343
imp 328 344
all 345
all 346
all 347
all 348
all 349
all 350
= 0 101
imp 245 352
* 101 0
+ 354 8
= 355 116
imp 356 83
all 357
imp 358 83
imp 359 83
imp 230 360
imp 361 83
imp 251 362
imp 363 83
imp 353 364
imp 365 83
imp 366 235
imp 268 367
imp 251 368
all 369
all 370
all 371
all 372
imp 366 232
imp 268 374
all 375
all 376
all 377
all 378
= 0 20
imp 246 380
+ 70 8
= 382 101
imp 383 83
all 384
imp 385 83
imp 386 83
imp 291 387
imp 388 83
imp 278 389
imp 390 83
imp 381 391
imp 392 83
= 11 101
imp 394 83
all 395
imp 396 83
imp 393 397
all 398
all 399
all 400
= 8 101
imp 245 402
= 149 101
imp 404 83
all 405
imp 406 83
+ 354 20
= 408 116
imp 409 83
all 410
imp 411 83
imp 412 83
imp 407 413
imp 414 83
imp 251 415
imp 416 83
imp 403 417
imp 418 83
imp 366 93
imp 419 420
all 421
all 422
all 423
all 424
= 5 20
imp 426 83
all 427
imp 428 83
imp 429 88
= 28 1
imp 431 83
all 432
imp 433 83
imp 434 171
imp 435 83
imp 430 436
imp 437 83
= 0 8
imp 438 439
all 440
all 441
+ 101 20
= 443 11
imp 340 444
imp 339 445
all 446
all 447
all 448
all 449
= 173 196
all 451
* 1 20
+ 453 0
= 8 454
imp 93 455
all 456
all 457
all 458
v n6
+ 460 297
= 461 20
+ 116 101
= 463 8
* 460 0
+ 465 116
* 297 0
+ 467 101
+ 466 468
= 469 382
imp 464 470
imp 462 471
all 472
all 473
all 474
all 475
all 476
all 477
all 478
imp 166 83
imp 480 184
all 481
all 482
= 11 54
imp 484 83
all 485
imp 486 83
s 54
+ 488 0
+ 101 488
= 489 490
imp 491 83
all 492
imp 493 83
= 0 54
imp 494 495
= 8 54
imp 497 439
imp 439 497
hyp
= 5 54
imp 501 83
all 502
imp 503 83
+ 1 8
= 505 54
imp 504 506
= 196 1
imp 508 83
all 509
imp 510 83
imp 511 246
imp 512 83
imp 507 513
imp 514 83
imp 504 501
imp 511 171
imp 517 83
imp 516 518
imp 519 83
imp 520 495
spec 441 54 500
spec 521 8 522
+ 20 488
= 524 1
imp 525 495
= 196 490
imp 527 83
all 528
imp 529 83
= 10 490
imp 531 83
all 532
imp 533 83
* 490 0
+ 535 8
= 536 54
imp 537 83
all 538
imp 539 83
imp 540 83
imp 534 541
imp 542 83
imp 530 543
+ 1 20
= 196 545
imp 546 83
all 547
imp 548 83
+ 545 0
= 550 54
imp 551 83
all 552
imp 553 83
+ 1 101
+ 555 0
= 556 8
imp 557 83
all 558
imp 559 83
= 11 555
imp 561 83
all 562
imp 563 83
= 545 0
imp 564 565
imp 560 566
spec 194 505 500
spec 567 54 568
= 489 545
imp 570 83
all 571
imp 572 83
imp 573 83
= 489 8
imp 575 83
all 576
imp 577 83
imp 578 83
imp 579 487
spec 482 54 500
spec 580 505 581
+ 54 8
+ 583 545
s 584
+ 585 0
= 586 584
imp 587 83
all 588
imp 589 83
+ 196 505
spec 161 591 500
+ 8 20
+ 593 488
+ 594 0
= 595 584
imp 596 83
all 597
imp 598 83
= 586 594
imp 600 83
all 601
imp 602 83
+ 54 20
+ 604 555
s 605
+ 606 0
+ 20 101
+ 608 488
= 607 609
imp 610 83
all 611
imp 612 83
+ 609 0
= 614 8
imp 615 83
all 616
imp 617 83
= 607 8
imp 619 83
all 620
imp 621 83
imp 618 622
imp 613 623
+ 54 101
+ 1 116
+ 625 626
s 627
+ 628 0
= 629 20
imp 630 83
all 631
imp 632 83
= 629 8
imp 634 83
all 635
imp 636 83
imp 97 637
imp 633 638
all 639
+ 16 488
s 591
spec 114 642 500
spec 640 641 643
spec 624 591 644
+ 642 1
= 646 641
spec 601 1 500
+ 585 1
= 649 0
* 54 8
+ 453 488
+ 651 652
+ 55 653
= 0 594
= 594 0
+ 453 1
+ 651 657
+ 55 658
* 1 8
+ 660 652
+ 51 661
+ 659 662
+ 658 661
= 664 653
+ 54 1
= 666 54
* 54 20
* 1 101
+ 669 1
+ 668 670
+ 669 488
+ 453 672
+ 671 673
+ 668 672
= 674 675
+ 55 671
+ 51 673
+ 677 678
+ 55 675
= 679 680
imp 676 681
imp 667 682
* 54 101
* 1 116
+ 685 1
+ 684 686
+ 685 488
+ 669 688
+ 687 689
= 690 8
+ 55 687
+ 51 689
+ 692 693
+ 55 8
= 694 695
imp 691 696
imp 667 697
all 698
= 666 20
* 54 116
* 1 297
+ 702 1
+ 701 703
+ 702 488
+ 685 705
+ 704 706
= 707 8
+ 55 704
+ 51 706
+ 709 710
= 711 382
imp 708 712
imp 700 713
all 714
all 715
* 54 297
* 1 460
+ 718 1
+ 717 719
+ 720 101
= 721 8
+ 55 720
+ 51 101
+ 723 724
= 725 382
imp 722 726
imp 700 727
all 728
all 729
all 730
+ 55 116
+ 732 724
= 733 382
imp 464 734
imp 700 735
all 736
all 737
all 738
all 739
+ 54 297
= 741 20
+ 732 468
= 743 382
imp 464 744
imp 742 745
all 746
all 747
all 748
all 749
all 750
spec 478 54 500
spec 751 1 752
spec 740 658 753
spec 731 661 754
spec 716 54 755
spec 699 653 756
spec 683 0 757
spec 3 54 500
mp 667 758 759
+ 657 652
= 761 652
+ 670 672
= 763 672
+ 55 670
+ 51 672
+ 765 766
+ 55 672
= 767 768
imp 764 769
imp 667 770
+ 686 688
= 772 8
+ 55 686
+ 51 688
+ 774 775
= 776 695
imp 773 777
imp 667 778
all 779
+ 703 705
= 781 8
+ 55 703
+ 51 705
+ 783 784
= 785 382
imp 782 786
imp 700 787
all 788
all 789
+ 719 101
= 791 8
+ 55 719
+ 793 724
= 794 382
imp 792 795
imp 700 796
all 797
all 798
all 799
spec 740 657 753
spec 800 652 801
spec 790 54 802
spec 780 652 803
spec 771 8 804
mp 667 805 759
+ 1 488
= 807 488
+ 1 1
= 809 1
+ 51 1
+ 51 488
+ 811 812
= 813 812
imp 808 814
imp 810 815
= 807 8
+ 51 8
= 813 818
imp 817 819
imp 810 820
all 821
= 809 20
= 813 382
imp 817 824
imp 823 825
all 826
all 827
= 555 8
+ 811 724
= 830 382
imp 829 831
imp 823 832
all 833
all 834
all 835
+ 51 116
+ 837 724
= 838 382
imp 464 839
imp 823 840
all 841
all 842
all 843
all 844
+ 1 297
= 846 20
+ 837 468
= 848 382
imp 464 849
imp 847 850
all 851
all 852
all 853
all 854
all 855
spec 478 1 500
spec 856 1 857
spec 845 1 858
spec 836 488 859
spec 828 1 860
spec 822 488 861
spec 816 20 862
spec 3 1 500
mp 810 863 864
spec 6 488 500
mp 808 865 866
mp 762 806 867
mp 665 760 868
= 488 662
= 16 659
+ 651 671
= 593 872
= 488 0
+ 872 0
= 594 875
imp 874 876
imp 873 877
= 608 8
= 609 11
imp 874 880
imp 879 881
all 882
+ 101 116
= 884 8
+ 884 20
= 886 11
imp 340 887
imp 885 888
all 889
all 890
spec 449 16 500
spec 891 488 892
spec 883 659 893
spec 878 662 894
= 593 0
+ 660 657
+ 55 897
+ 51 658
+ 898 899
+ 897 658
= 901 658
+ 453 670
+ 903 671
= 904 671
+ 55 903
+ 51 671
+ 906 907
= 908 677
imp 905 909
imp 667 910
+ 669 686
+ 912 687
= 913 8
+ 55 912
+ 51 687
+ 915 916
= 917 695
imp 914 918
imp 667 919
all 920
+ 685 703
+ 922 704
= 923 8
+ 55 922
+ 51 704
+ 925 926
= 927 382
imp 924 928
imp 700 929
all 930
all 931
+ 702 719
+ 933 101
= 934 8
+ 55 933
+ 936 724
= 937 382
imp 935 938
imp 700 939
all 940
all 941
all 942
spec 740 897 753
spec 943 658 944
spec 932 54 945
spec 921 658 946
spec 911 0 947
mp 667 948 759
+ 657 657
= 950 657
+ 1 54
= 952 54
+ 670 670
= 954 670
+ 51 670
+ 956 765
= 957 765
imp 955 958
imp 953 959
+ 686 686
= 961 8
+ 51 686
+ 963 774
= 964 695
imp 962 965
imp 953 966
all 967
= 952 20
+ 703 703
= 970 8
+ 51 703
+ 972 783
= 973 382
imp 971 974
imp 969 975
all 976
all 977
+ 51 719
+ 55 101
+ 979 980
= 981 382
imp 792 982
imp 969 983
all 984
all 985
all 986
+ 837 980
= 988 382
imp 464 989
imp 969 990
all 991
all 992
all 993
all 994
spec 856 54 857
spec 995 657 996
spec 987 657 997
spec 978 54 998
spec 968 657 999
spec 960 8 1000
spec 6 54 500
mp 953 1001 1002
+ 811 811
= 1004 811
imp 810 1005
imp 810 1006
= 809 8
= 1004 818
imp 1008 1009
imp 810 1010
all 1011
= 1004 382
imp 1008 1013
imp 823 1014
all 1015
all 1016
spec 836 1 859
spec 1017 1 1018
spec 1012 1 1019
spec 1007 20 1020
mp 810 1021 864
mp 810 1022 864
mp 951 1003 1023
mp 902 949 1024
= 8 899
= 0 898
+ 651 903
= 8 1028
+ 1028 0
= 593 1030
imp 340 1031
imp 1029 1032
= 101 0
= 608 11
imp 1034 1035
imp 40 1036
all 1037
spec 449 0 500
spec 448 8 1039
spec 1038 898 1040
spec 1033 899 1041
= 0 1028
= 1028 0
add0 0
law 1045
+ 0 897
+ 8 903
= 1048 11
= 903 0
add0 1
law 1051
+ 1 657
+ 1 670
= 1054 5
= 670 0
= 670 2
spec 52 20 500
refl 657
law 1059
subst 1057 453 1 1058 1060
subst 1056 809 1 1052 1061
refl 1053
law 1063
subst 1055 657 1 1062 1064
+ 0 670
= 903 1066
spec 52 8 500
refl 897
law 1069
subst 1067 660 1 1068 1070
subst 1050 1053 809 1065 1071
subst 1050 809 1 1052 1072
refl 1047
law 1074
subst 1049 897 1 1073 1075
+ 0 903
= 1028 1077
spec 56 0 500
refl 898
law 1080
subst 1078 55 0 1079 1081
subst 1044 1047 2 1076 1082
subst 1044 2 0 1046 1083
subst 1043 898 0 1084 1081
mp 1027 1042 1085
+ 660 671
= 0 1087
= 1087 0
spec 6 8 500
+ 1 658
+ 1 671
= 1092 5
= 671 0
+ 8 1
add0 8
law 1096
+ 8 657
+ 20 670
= 1099 28
refl 1098
law 1101
subst 1100 657 1 1062 1102
= 671 1066
spec 56 8 500
refl 658
law 1106
subst 1104 651 8 1105 1107
subst 1094 1098 1095 1103 1108
subst 1094 1095 8 1097 1109
refl 1091
law 1111
subst 1093 658 8 1110 1112
+ 0 671
= 1087 1114
spec 52 0 500
refl 899
law 1117
subst 1115 51 1 1116 1118
subst 1089 1091 505 1113 1119
subst 1089 505 8 1090 1120
subst 1088 899 8 1121 1118
mp 1026 1086 1122
subst 896 900 659 1025 1123
mp 871 895 1124
+ 54 54
= 1126 0
+ 453 54
+ 660 1128
+ 51 1129
+ 1130 1130
+ 1129 1129
= 1132 661
+ 669 54
+ 453 1134
+ 1135 1135
= 1136 673
+ 51 1135
+ 1138 1138
= 1139 678
imp 1137 1140
imp 810 1141
+ 685 54
+ 669 1143
+ 1144 1144
= 1145 8
+ 51 1144
+ 1147 1147
= 1148 818
imp 1146 1149
imp 810 1150
all 1151
+ 702 54
+ 685 1153
+ 1154 1154
= 1155 8
+ 51 1154
+ 1157 1157
= 1158 382
imp 1156 1159
imp 823 1160
all 1161
all 1162
+ 718 54
+ 702 1164
+ 1165 101
= 1166 8
+ 51 1165
+ 1168 724
= 1169 382
imp 1167 1170
imp 823 1171
all 1172
all 1173
all 1174
spec 845 1129 858
spec 1175 1129 1176
spec 1163 1 1177
spec 1152 661 1178
spec 1142 0 1179
mp 810 1180 864
+ 1128 1128
= 1182 652
+ 1134 1134
= 1184 672
+ 51 1134
+ 1186 1186
= 1187 766
imp 1185 1188
imp 810 1189
+ 1143 1143
= 1191 8
+ 51 1143
+ 1193 1193
= 1194 818
imp 1192 1195
imp 810 1196
all 1197
+ 1153 1153
= 1199 8
+ 51 1153
+ 1201 1201
= 1202 382
imp 1200 1203
imp 823 1204
all 1205
all 1206
+ 1164 101
= 1208 8
+ 51 1164
+ 1210 724
= 1211 382
imp 1209 1212
imp 823 1213
all 1214
all 1215
all 1216
spec 845 1128 858
spec 1217 1128 1218
spec 1207 1 1219
spec 1198 652 1220
spec 1190 8 1221
mp 810 1222 864
= 1126 488
+ 51 54
+ 1225 1225
= 1226 812
imp 1224 1227
imp 810 1228
= 1126 8
= 1226 818
imp 1230 1231
imp 810 1232
all 1233
= 1226 382
imp 1230 1235
imp 823 1236
all 1237
all 1238
= 625 8
+ 1225 724
= 1241 382
imp 1240 1242
imp 823 1243
all 1244
all 1245
all 1246
spec 845 54 858
spec 1247 54 1248
spec 1239 1 1249
spec 1234 488 1250
spec 1229 20 1251
mp 810 1252 864
s 666
= 1254 173
refl 1254
law 1256
subst 1255 666 54 759 1257
addS 54 1
law 1259
subst 1127 1254 488 1258 1260
mp 1224 1253 1261
mp 1183 1223 1262
mp 1133 1181 1263
= 54 1130
+ 660 1135
= 54 1266
= 54 0
+ 1266 0
= 1126 1269
imp 1268 1270
imp 1267 1271
= 54 8
= 1126 11
imp 1268 1274
imp 1273 1275
all 1276
= 604 11
imp 340 1278
imp 1273 1279
all 1280
all 1281
spec 449 54 500
spec 1282 54 1283
spec 1277 1130 1284
spec 1272 1130 1285
= 54 1129
+ 660 0
= 54 1288
imp 1268 1289
spec 458 0 500
spec 457 54 1291
spec 1290 1129 1292
= 54 1128
= 54 454
imp 1268 1295
+ 669 0
= 8 1297
imp 93 1298
all 1299
spec 458 8 500
spec 1300 54 1301
spec 1296 1128 1302
= 54 54
= 54 1297
imp 1268 1305
+ 685 0
= 8 1307
imp 93 1308
all 1309
spec 458 20 500
spec 1310 54 1311
spec 1306 54 1312
refl 54
law 1314
mp 1304 1313 1315
mp 1294 1303 1316
mp 1287 1293 1317
mp 1265 1286 1318
mp 1265 1319 1318
subst 1127 1131 662 1264 1320
spec 451 54 500
subst 874 1126 662 1321 1322
mp 870 1125 1323
subst 656 663 654 869 1324
refl 641
law 1326
subst 655 641 654 1325 1327
+ 51 897
+ 654 1329
+ 653 897
= 1331 653
+ 675 903
= 1333 675
+ 51 903
+ 680 1335
= 1336 680
imp 1334 1337
imp 667 1338
+ 684 688
+ 1340 912
= 1341 8
+ 55 1340
+ 51 912
+ 1343 1344
= 1345 695
imp 1342 1346
imp 667 1347
all 1348
+ 701 705
+ 1350 922
= 1351 8
+ 55 1350
+ 51 922
+ 1353 1354
= 1355 382
imp 1352 1356
imp 700 1357
all 1358
all 1359
+ 718 488
+ 717 1361
+ 1362 101
= 1363 8
+ 55 1362
+ 1365 724
= 1366 382
imp 1364 1367
imp 700 1368
all 1369
all 1370
all 1371
spec 740 653 753
spec 1372 897 1373
spec 1360 54 1374
spec 1349 653 1375
spec 1339 0 1376
mp 667 1377 759
+ 652 657
= 1379 652
+ 672 670
= 1381 672
+ 768 956
= 1383 768
imp 1382 1384
imp 667 1385
+ 688 686
= 1387 8
+ 55 688
+ 1389 963
= 1390 695
imp 1388 1391
imp 667 1392
all 1393
+ 705 703
= 1395 8
+ 55 705
+ 1397 972
= 1398 382
imp 1396 1399
imp 700 1400
all 1401
all 1402
+ 1361 101
= 1404 8
+ 55 1361
+ 1406 724
= 1407 382
imp 1405 1408
imp 700 1409
all 1410
all 1411
all 1412
spec 740 652 753
spec 1413 657 1414
spec 1403 54 1415
spec 1394 652 1416
spec 1386 8 1417
mp 667 1418 759
+ 488 1
= 1420 488
+ 812 811
= 1422 812
imp 1421 1423
imp 810 1424
= 1420 8
= 1422 818
imp 1426 1427
imp 810 1428
all 1429
= 1422 382
imp 1426 1431
imp 823 1432
all 1433
all 1434
+ 488 101
= 1436 8
+ 812 724
= 1438 382
imp 1437 1439
imp 823 1440
all 1441
all 1442
all 1443
spec 845 488 858
spec 1444 1 1445
spec 1435 1 1446
spec 1430 488 1447
spec 1425 20 1448
mp 810 1449 864
spec 3 488 500
mp 1421 1450 1451
mp 1380 1419 1452
mp 1332 1378 1453
= 1 1329
= 642 654
+ 651 675
= 585 1457
= 1 0
+ 1457 0
= 649 1460
imp 1459 1461
imp 1458 1462
= 606 8
+ 606 1
= 1465 11
imp 1459 1466
imp 1464 1467
all 1468
= 628 8
+ 628 20
= 1471 11
imp 340 1472
imp 1470 1473
all 1474
all 1475
spec 449 642 500
spec 1476 1 1477
spec 1469 654 1478
spec 1463 1329 1479
= 585 0
+ 54 591
+ 54 584
= 1483 0
+ 651 1128
+ 55 1485
+ 1130 1486
+ 1129 1485
= 1488 653
+ 668 1134
+ 1135 1490
= 1491 675
+ 55 1490
+ 1138 1493
= 1494 680
imp 1492 1495
imp 953 1496
+ 684 1143
+ 1144 1498
= 1499 8
+ 55 1498
+ 1147 1501
= 1502 695
imp 1500 1503
imp 953 1504
all 1505
+ 701 1153
+ 1154 1507
= 1508 8
+ 55 1507
+ 1157 1510
= 1511 382
imp 1509 1512
imp 969 1513
all 1514
all 1515
+ 1168 980
= 1517 382
imp 1167 1518
imp 969 1519
all 1520
all 1521
all 1522
spec 995 1129 996
spec 1523 1485 1524
spec 1516 54 1525
spec 1506 653 1526
spec 1497 0 1527
mp 953 1528 1002
+ 55 1134
+ 1186 1530
= 1531 768
imp 1185 1532
imp 953 1533
+ 55 1143
+ 1193 1535
= 1536 695
imp 1192 1537
imp 953 1538
all 1539
+ 55 1153
+ 1201 1541
= 1542 382
imp 1200 1543
imp 969 1544
all 1545
all 1546
+ 1210 980
= 1548 382
imp 1209 1549
imp 969 1550
all 1551
all 1552
all 1553
spec 995 1128 996
spec 1554 1128 1555
spec 1547 54 1556
spec 1540 652 1557
spec 1534 8 1558
mp 953 1559 1002
mp 1183 1560 1262
mp 1489 1529 1561
= 591 1486
= 584 0
= 1483 1269
imp 1564 1565
imp 1267 1566
= 605 0
+ 54 605
= 1569 11
imp 1568 1570
imp 1273 1571
all 1572
spec 1282 591 1283
spec 1573 1130 1574
spec 1567 1486 1575
mp 1265 1576 1318
+ 55 1129
+ 1578 899
+ 1129 658
= 1580 1485
+ 1135 671
= 1582 1490
+ 55 1135
+ 1584 907
= 1585 1493
imp 1583 1586
imp 667 1587
+ 1144 687
= 1589 8
+ 55 1144
+ 1591 916
= 1592 695
imp 1590 1593
imp 667 1594
all 1595
+ 1154 704
= 1597 8
+ 55 1154
+ 1599 926
= 1600 382
imp 1598 1601
imp 700 1602
all 1603
all 1604
+ 55 1165
+ 1606 724
= 1607 382
imp 1167 1608
imp 700 1609
all 1610
all 1611
all 1612
spec 740 1129 753
spec 1613 658 1614
spec 1605 54 1615
spec 1596 1485 1616
spec 1588 0 1617
mp 667 1618 759
+ 1128 657
= 1620 1128
+ 1134 670
= 1622 1134
+ 1186 765
= 1624 1530
imp 1623 1625
imp 953 1626
+ 1143 686
= 1628 8
+ 1193 774
= 1630 695
imp 1629 1631
imp 953 1632
all 1633
+ 1153 703
= 1635 8
+ 1201 783
= 1637 382
imp 1636 1638
imp 969 1639
all 1640
all 1641
spec 1554 657 1555
spec 1642 54 1643
spec 1634 1128 1644
spec 1627 8 1645
mp 953 1646 1002
+ 1225 811
= 1648 1225
imp 667 1649
imp 810 1650
= 666 8
= 1648 818
imp 1652 1653
imp 810 1654
all 1655
= 1648 382
imp 1652 1657
imp 823 1658
all 1659
all 1660
spec 1247 1 1248
spec 1661 1 1662
spec 1656 54 1663
spec 1651 20 1664
mp 810 1665 864
mp 667 1666 759
mp 1621 1647 1667
mp 1581 1619 1668
= 505 899
= 196 1578
+ 651 1135
= 583 1672
+ 1672 0
= 584 1674
imp 565 1675
imp 1673 1676
= 604 8
= 555 0
= 605 11
imp 1679 1680
imp 1678 1681
all 1682
+ 625 20
= 1684 11
imp 340 1685
imp 1240 1686
all 1687
all 1688
spec 449 196 500
spec 1689 505 1690
spec 1683 1578 1691
spec 1677 899 1692
= 583 0
+ 1130 898
+ 1129 897
= 1696 1129
+ 1135 903
= 1698 1135
+ 1138 906
= 1700 1584
imp 1699 1701
imp 953 1702
+ 1144 912
= 1704 8
+ 1147 915
= 1706 695
imp 1705 1707
imp 953 1708
all 1709
+ 1154 922
= 1711 8
+ 1157 925
= 1713 382
imp 1712 1714
imp 969 1715
all 1716
all 1717
spec 1523 897 1524
spec 1718 54 1719
spec 1710 1129 1720
spec 1703 0 1721
mp 953 1722 1002
+ 1186 956
= 1724 1186
imp 1623 1725
imp 810 1726
+ 1193 963
= 1728 818
imp 1629 1729
imp 810 1730
all 1731
+ 1201 972
= 1733 382
imp 1636 1734
imp 823 1735
all 1736
all 1737
spec 1217 657 1218
spec 1738 1 1739
spec 1732 1128 1740
spec 1727 8 1741
mp 810 1742 864
mp 1621 1743 1667
mp 1697 1723 1744
= 583 1269
imp 93 1746
imp 1267 1747
spec 1282 0 1283
spec 1281 1130 1749
spec 1748 898 1750
mp 1265 1751 1318
mp 1027 1752 1085
subst 1694 1695 1578 1745 1753
mp 1671 1693 1754
+ 1329 899
+ 1335 907
= 1757 907
imp 905 1758
imp 810 1759
+ 1344 916
= 1761 818
imp 914 1762
imp 810 1763
all 1764
+ 1354 926
= 1766 382
imp 924 1767
imp 823 1768
all 1769
all 1770
+ 51 933
+ 1772 724
= 1773 382
imp 935 1774
imp 823 1775
all 1776
all 1777
all 1778
spec 845 897 858
spec 1779 658 1780
spec 1771 1 1781
spec 1765 658 1782
spec 1760 0 1783
mp 810 1784 864
mp 902 1785 1024
+ 660 903
= 1 1787
+ 1787 0
= 545 1789
imp 340 1790
imp 1788 1791
= 1 8
= 555 11
imp 1034 1794
imp 1793 1795
all 1796
= 545 11
imp 340 1798
imp 1793 1799
all 1800
all 1801
spec 449 1 500
spec 1802 8 1803
spec 1797 1329 1804
spec 1792 899 1805
= 1 897
= 1 1288
imp 1459 1808
spec 457 1 1291
spec 1809 897 1810
= 1 657
= 1 454
imp 1459 1813
spec 1300 1 1301
spec 1814 657 1815
= 1 1
= 1 1297
imp 1459 1818
spec 1310 1 1311
spec 1819 1 1820
refl 1
law 1822
mp 1817 1821 1823
mp 1812 1816 1824
mp 1807 1811 1825
mp 1455 1806 1826
mp 1026 1827 1122
subst 565 1756 899 1786 1828
mp 1670 1755 1829
subst 1564 1579 1486 1669 1830
mp 1563 1577 1831
subst 1484 1487 654 1562 1832
spec 451 591 500
subst 1481 1482 654 1833 1834
mp 1456 1480 1835
mp 1455 1836 1826
subst 650 1330 654 1454 1837
subst 650 654 641 1328 1838
mp 647 648 1839
intro 1840
mp 603 645 1841
+ 593 0
= 1843 583
imp 1844 83
all 1845
imp 1846 83
+ 608 0
= 1848 604
imp 1849 83
all 1850
imp 1851 83
+ 604 8
= 614 1853
imp 1854 83
all 1855
imp 1856 83
imp 578 1857
imp 1852 1858
+ 884 0
= 1860 625
imp 1861 83
all 1862
imp 1863 83
+ 886 0
+ 625 8
= 1865 1866
imp 1867 83
all 1868
imp 1869 83
imp 97 1870
imp 1864 1871
all 1872
+ 116 297
+ 1874 0
= 1875 101
imp 1876 83
all 1877
imp 1878 83
+ 1874 20
+ 1880 0
= 1881 124
imp 1882 83
all 1883
imp 1884 83
imp 97 1885
imp 1879 1886
all 1887
all 1888
spec 133 16 500
spec 1889 196 1890
spec 1873 488 1891
spec 1859 505 1892
= 28 54
imp 1894 83
all 1895
imp 1896 83
= 1848 583
imp 1898 83
all 1899
imp 1900 83
imp 110 1901
imp 1897 1902
= 102 54
imp 1904 83
all 1905
imp 1906 83
+ 443 0
= 1908 583
imp 1909 83
all 1910
imp 1911 83
imp 97 1912
imp 1907 1913
all 1914
spec 133 0 500
spec 132 54 1916
spec 1915 8 1917
spec 1903 0 1918
mp 487 1919 500
imp 340 110
spec 99 8 500
spec 1921 0 1922
refl 0
law 1924
subst 439 0 8 500 1925
mp 93 1923 1926
mp 97 1920 1927
mp 1847 1893 1928
mp 573 1929 500
mp 599 1842 1930
mp 590 592 1931
intro 1932
mp 574 582 1933
mp 554 569 1934
s 545
+ 1936 0
= 1937 54
imp 1938 83
all 1939
imp 1940 83
imp 1941 83
s 555
+ 1943 0
= 1944 8
imp 1945 83
all 1946
imp 1947 83
imp 1948 83
imp 1949 564
spec 482 505 500
spec 1950 54 1951
+ 21 54
s 1953
+ 1954 0
= 1955 1953
imp 1956 83
all 1957
imp 1958 83
+ 11 54
spec 161 1960 500
+ 8 54
+ 1962 1936
+ 1963 0
= 1964 1953
imp 1965 83
all 1966
imp 1967 83
= 1955 1963
imp 1969 83
all 1970
imp 1971 83
+ 443 54
s 1973
+ 1974 0
+ 20 54
+ 1976 1943
= 1975 1977
imp 1978 83
all 1979
imp 1980 83
+ 1977 0
= 1982 8
imp 1983 83
all 1984
imp 1985 83
= 1975 8
imp 1987 83
all 1988
imp 1989 83
imp 1986 1990
imp 1981 1991
+ 463 54
s 1993
+ 1994 0
= 1995 20
imp 1996 83
all 1997
imp 1998 83
= 1995 8
imp 2000 83
all 2001
imp 2002 83
imp 97 2003
imp 1999 2004
all 2005
+ 0 54
s 505
+ 2007 2008
s 1960
spec 114 2010 500
spec 2006 2009 2011
spec 1992 1960 2012
+ 2010 1
= 2014 2009
spec 1970 1 500
+ 1954 1
= 2017 0
= 0 1963
= 1963 0
+ 51 1485
+ 1578 2021
+ 51 1490
+ 1584 2023
= 2024 680
imp 1492 2025
imp 667 2026
+ 51 1498
+ 1591 2028
= 2029 695
imp 1500 2030
imp 667 2031
all 2032
+ 51 1507
+ 1599 2034
= 2035 382
imp 1509 2036
imp 700 2037
all 2038
all 2039
spec 1613 1485 1614
spec 2040 54 2041
spec 2033 653 2042
spec 2027 0 2043
mp 667 2044 759
mp 1489 2045 1561
= 2008 2021
= 2007 1578
= 1962 1672
= 1936 0
= 1963 1674
imp 2050 2051
imp 2049 2052
= 1976 8
= 1943 0
= 1977 11
imp 2055 2056
imp 2054 2057
all 2058
+ 101 54
= 2060 8
+ 2060 20
= 2062 11
imp 340 2063
imp 2061 2064
all 2065
all 2066
spec 449 2007 500
spec 2067 2008 2068
spec 2059 1578 2069
spec 2053 2021 2070
= 1962 0
+ 898 1130
+ 897 1129
= 2074 1129
+ 903 1135
= 2076 1135
+ 906 1138
= 2078 1584
imp 2077 2079
imp 667 2080
+ 912 1144
= 2082 8
+ 915 1147
= 2084 695
imp 2083 2085
imp 667 2086
all 2087
+ 922 1154
= 2089 8
+ 925 1157
= 2091 382
imp 2090 2092
imp 700 2093
all 2094
all 2095
spec 943 1129 944
spec 2096 54 2097
spec 2088 1129 2098
spec 2081 0 2099
mp 667 2100 759
+ 657 1128
= 2102 1128
+ 670 1134
= 2104 1134
+ 956 1186
= 2106 1186
imp 2105 2107
imp 810 2108
+ 686 1143
= 2110 8
+ 963 1193
= 2112 818
imp 2111 2113
imp 810 2114
all 2115
+ 703 1153
= 2117 8
+ 972 1201
= 2119 382
imp 2118 2120
imp 823 2121
all 2122
all 2123
+ 979 724
= 2125 382
imp 792 2126
imp 823 2127
all 2128
all 2129
all 2130
spec 845 657 858
spec 2131 1128 2132
spec 2124 1 2133
spec 2116 1128 2134
spec 2109 8 2135
mp 810 2136 864
+ 811 1225
= 2138 1225
imp 953 2139
imp 810 2140
= 952 8
= 2138 818
imp 2142 2143
imp 810 2144
all 2145
= 2138 382
imp 2142 2147
imp 823 2148
all 2149
all 2150
spec 836 54 859
spec 2151 1 2152
spec 2146 54 2153
spec 2141 20 2154
mp 810 2155 864
mp 953 2156 1002
mp 2103 2137 2157
mp 2075 2101 2158
= 1962 1030
imp 1268 2160
imp 1029 2161
= 1976 11
imp 1268 2163
imp 40 2164
all 2165
spec 448 54 1039
spec 2166 898 2167
spec 2162 1130 2168
mp 1027 2169 1085
mp 1265 2170 1318
subst 2072 2073 1578 2159 2171
mp 2048 2071 2172
+ 54 505
+ 54 545
= 2175 0
+ 1130 899
+ 1138 907
= 2178 2023
imp 1583 2179
imp 810 2180
+ 1147 916
= 2182 818
imp 1590 2183
imp 810 2184
all 2185
+ 1157 926
= 2187 382
imp 1598 2188
imp 823 2189
all 2190
all 2191
spec 1175 658 1176
spec 2192 1 2193
spec 2186 1485 2194
spec 2181 0 2195
mp 810 2196 864
mp 1581 2197 1668
= 2175 1269
imp 565 2199
imp 1267 2200
+ 54 555
= 2202 11
imp 1679 2203
imp 1273 2204
all 2205
spec 1282 505 1283
spec 2206 1130 2207
spec 2201 899 2208
mp 1265 2209 1318
mp 1670 2210 1829
subst 2176 2177 2021 2198 2211
spec 451 505 500
subst 2050 2174 2021 2212 2213
mp 2047 2173 2214
subst 2020 2022 654 2046 2215
refl 2009
law 2217
subst 2019 2009 654 2216 2218
= 2010 654
= 1954 1457
= 2017 1460
imp 1459 2222
imp 2221 2223
= 1974 8
+ 1974 1
= 2226 11
imp 1459 2227
imp 2225 2228
all 2229
= 1994 8
+ 1994 20
= 2232 11
imp 340 2233
imp 2231 2234
all 2235
all 2236
spec 449 2010 500
spec 2237 1 2238
spec 2230 654 2239
spec 2224 1329 2240
= 1954 0
+ 54 1960
+ 54 1953
= 2244 0
= 1960 1486
= 1953 0
= 2244 1269
imp 2247 2248
imp 1267 2249
= 1973 0
+ 54 1973
= 2252 11
imp 2251 2253
imp 1273 2254
all 2255
spec 1282 1960 1283
spec 2256 1130 2257
spec 2250 1486 2258
mp 1265 2259 1318
+ 659 1130
+ 658 1129
= 2262 1485
+ 671 1135
= 2264 1490
+ 677 1138
= 2266 1493
imp 2265 2267
imp 667 2268
+ 687 1144
= 2270 8
+ 692 1147
= 2272 695
imp 2271 2273
imp 667 2274
all 2275
+ 704 1154
= 2277 8
+ 709 1157
= 2279 382
imp 2278 2280
imp 700 2281
all 2282
all 2283
spec 731 1129 754
spec 2284 54 2285
spec 2276 1485 2286
spec 2269 0 2287
mp 667 2288 759
+ 765 1186
= 2290 1530
imp 2105 2291
imp 667 2292
+ 774 1193
= 2294 695
imp 2111 2295
imp 667 2296
all 2297
+ 783 1201
= 2299 382
imp 2118 2300
imp 700 2301
all 2302
all 2303
spec 800 1128 801
spec 2304 54 2305
spec 2298 1128 2306
spec 2293 8 2307
mp 667 2308 759
mp 2103 2309 2157
mp 2263 2289 2310
= 11 659
= 21 872
= 1953 875
imp 1268 2314
imp 2313 2315
= 443 8
= 1973 11
imp 1268 2318
imp 2317 2319
all 2320
+ 463 20
= 2322 11
imp 340 2323
imp 464 2324
all 2325
all 2326
spec 449 11 500
spec 2327 54 2328
spec 2321 659 2329
spec 2316 1130 2330
= 21 0
+ 899 898
+ 658 897
= 2334 658
+ 671 903
= 2336 671
+ 907 906
= 2338 677
imp 2337 2339
imp 953 2340
+ 687 912
= 2342 8
+ 916 915
= 2344 695
imp 2343 2345
imp 953 2346
all 2347
+ 704 922
= 2349 8
+ 926 925
= 2351 382
imp 2350 2352
imp 969 2353
all 2354
all 2355
+ 51 720
+ 2357 980
= 2358 382
imp 722 2359
imp 969 2360
all 2361
all 2362
all 2363
spec 995 658 996
spec 2364 897 2365
spec 2356 54 2366
spec 2348 658 2367
spec 2341 0 2368
mp 953 2369 1002
+ 765 956
= 2371 765
imp 955 2372
imp 667 2373
+ 774 963
= 2375 695
imp 962 2376
imp 667 2377
all 2378
+ 783 972
= 2380 382
imp 971 2381
imp 700 2382
all 2383
all 2384
spec 800 657 801
spec 2385 54 2386
spec 2379 657 2387
spec 2374 8 2388
mp 667 2389 759
mp 951 2390 1023
mp 2335 2370 2391
= 20 1087
+ 1087 0
= 21 2394
imp 93 2395
imp 2393 2396
= 116 8
= 122 11
imp 340 2399
imp 2398 2400
all 2401
all 2402
spec 449 8 500
spec 2403 0 2404
spec 447 899 2405
spec 2397 898 2406
mp 1026 2407 1122
mp 1027 2408 1085
subst 2332 2333 659 2392 2409
mp 2312 2331 2410
mp 1265 2411 1318
subst 2247 2261 1486 2311 2412
mp 2246 2260 2413
subst 2245 1487 654 1562 2414
spec 451 1960 500
subst 2242 2243 654 2415 2416
mp 2220 2241 2417
mp 1455 2418 1826
subst 2018 1330 654 1454 2419
subst 2018 654 2009 2219 2420
mp 2015 2016 2421
intro 2422
mp 1972 2013 2423
+ 1962 0
= 2425 21
imp 2426 83
all 2427
imp 2428 83
+ 1976 0
= 2430 443
imp 2431 83
all 2432
imp 2433 83
+ 443 8
= 1982 2435
imp 2436 83
all 2437
imp 2438 83
imp 1948 2439
imp 2434 2440
+ 2060 0
= 2442 463
imp 2443 83
all 2444
imp 2445 83
+ 2062 0
+ 463 8
= 2447 2448
imp 2449 83
all 2450
imp 2451 83
imp 97 2452
imp 2446 2453
all 2454
+ 116 54
+ 2456 0
= 2457 101
imp 2458 83
all 2459
imp 2460 83
+ 2456 20
+ 2462 0
= 2463 124
imp 2464 83
all 2465
imp 2466 83
imp 97 2467
imp 2461 2468
all 2469
all 2470
spec 133 2007 500
spec 2471 11 2472
spec 2455 2008 2473
spec 2441 54 2474
= 28 101
imp 2476 83
all 2477
imp 2478 83
= 2430 124
imp 2480 83
all 2481
imp 2482 83
imp 200 2483
imp 2479 2484
= 102 116
imp 2486 83
all 2487
imp 2488 83
+ 116 8
= 1908 2490
imp 2491 83
all 2492
imp 2493 83
imp 97 2494
imp 2489 2495
all 2496
spec 132 8 1916
spec 2497 54 2498
spec 2485 0 2499
spec 99 0 500
spec 98 8 2501
mp 439 2502 500
mp 184 2500 2503
imp 1268 200
spec 99 54 500
spec 2505 0 2506
subst 439 0 54 500 1925
mp 1268 2507 2508
mp 200 2504 2509
mp 2429 2475 2510
mp 1941 2511 500
mp 1968 2424 2512
mp 1959 1961 2513
intro 2514
mp 1942 1952 2515
mp 549 1935 2516
intro 2517
+ 490 0
= 2519 54
imp 2520 83
all 2521
imp 2522 83
imp 2523 83
+ 116 488
+ 2525 0
= 2526 8
imp 2527 83
all 2528
imp 2529 83
imp 2530 83
= 10 2525
imp 2532 83
all 2533
imp 2534 83
imp 2531 2535
spec 293 524 500
spec 2536 54 2537
= 489 54
imp 2539 83
all 2540
imp 2541 83
spec 161 54 500
= 489 2525
imp 2544 83
all 2545
imp 2546 83
imp 2530 578
imp 2547 2548
= 489 20
imp 2550 83
all 2551
imp 2552 83
imp 97 578
imp 2553 2554
all 2555
spec 114 488 500
spec 2556 524 2557
spec 2549 54 2558
+ 488 20
= 2560 524
spec 492 20 500
= 1436 0
+ 668 488
+ 660 2564
+ 51 2565
= 0 490
= 490 0
+ 668 1
+ 660 2569
+ 51 2570
+ 2571 662
+ 2570 661
= 2573 2565
+ 684 1
+ 453 2575
+ 2576 673
+ 684 488
+ 453 2578
= 2577 2579
+ 51 2576
+ 2581 678
+ 51 2579
= 2582 2583
imp 2580 2584
imp 810 2585
+ 701 1
+ 669 2587
+ 2588 689
= 2589 8
+ 51 2588
+ 2591 693
= 2592 818
imp 2590 2593
imp 810 2594
all 2595
+ 717 1
+ 685 2597
+ 2598 706
= 2599 8
+ 51 2598
+ 2601 710
= 2602 382
imp 2600 2603
imp 823 2604
all 2605
all 2606
* 54 460
+ 2608 1
+ 702 2609
+ 2610 101
= 2611 8
+ 51 2610
+ 2613 724
= 2614 382
imp 2612 2615
imp 823 2616
all 2617
all 2618
all 2619
spec 845 2570 858
spec 2620 661 2621
spec 2607 1 2622
spec 2596 2565 2623
spec 2586 0 2624
mp 810 2625 864
+ 2569 652
= 2627 2564
+ 2575 672
= 2629 2578
+ 51 2575
+ 2631 766
+ 51 2578
= 2632 2633
imp 2630 2634
imp 810 2635
+ 2587 688
= 2637 8
+ 51 2587
+ 2639 775
= 2640 818
imp 2638 2641
imp 810 2642
all 2643
+ 2597 705
= 2645 8
+ 51 2597
+ 2647 784
= 2648 382
imp 2646 2649
imp 823 2650
all 2651
all 2652
+ 2609 101
= 2654 8
+ 51 2609
+ 2656 724
= 2657 382
imp 2655 2658
imp 823 2659
all 2660
all 2661
all 2662
spec 845 2569 858
spec 2663 652 2664
spec 2653 1 2665
spec 2644 2564 2666
spec 2636 8 2667
mp 810 2668 864
+ 55 1
+ 2670 812
+ 55 488
= 2671 2672
imp 808 2673
imp 667 2674
= 2671 695
imp 817 2676
imp 667 2677
all 2678
= 2671 382
imp 817 2680
imp 700 2681
all 2682
all 2683
+ 2670 724
= 2685 382
imp 829 2686
imp 700 2687
all 2688
all 2689
all 2690
spec 740 1 753
spec 2691 488 2692
spec 2684 54 2693
spec 2679 488 2694
spec 2675 20 2695
mp 667 2696 759
mp 808 2697 866
mp 2628 2669 2698
mp 2574 2626 2699
= 20 2571
+ 660 2576
= 101 2702
+ 2702 0
= 490 2704
imp 874 2705
imp 2703 2706
= 2525 11
imp 874 2708
imp 2398 2709
all 2710
= 297 8
+ 297 20
= 2713 11
imp 340 2714
imp 2712 2715
all 2716
all 2717
spec 449 20 500
spec 2718 488 2719
spec 2711 2571 2720
spec 2707 662 2721
= 0 2702
= 2702 0
spec 6 20 500
+ 1 2570
+ 1 2576
= 2727 5
= 2576 0
+ 1 2569
+ 1 2575
= 2731 5
= 2575 0
+ 20 1
add0 20
law 2735
= 2575 2
spec 56 20 500
refl 2569
law 2739
subst 2737 668 20 2738 2740
subst 2733 2734 20 2736 2741
refl 2730
law 2743
subst 2732 2569 20 2742 2744
+ 0 2575
= 2576 2746
refl 2570
law 2748
subst 2747 660 1 1068 2749
subst 2729 2730 545 2745 2750
subst 2729 545 20 2725 2751
refl 2726
law 2753
subst 2728 2570 20 2752 2754
+ 0 2576
= 2702 2756
refl 2571
law 2758
subst 2757 51 1 1116 2759
subst 2724 2726 545 2755 2760
subst 2724 545 20 2725 2761
subst 2723 2571 20 2762 2759
mp 2701 2722 2763
= 488 661
= 488 1288
imp 874 2766
spec 457 488 1291
spec 2767 661 2768
= 488 652
= 488 454
imp 874 2771
spec 1300 488 1301
spec 2772 652 2773
= 488 488
= 488 1297
imp 874 2776
spec 1310 488 1311
spec 2777 488 2778
refl 488
law 2780
mp 2775 2779 2781
mp 2770 2774 2782
mp 2765 2769 2783
mp 870 2764 2784
subst 2568 2572 2566 2700 2785
refl 524
law 2787
subst 2567 524 2566 2786 2788
+ 662 2571
+ 661 2570
= 2791 2565
+ 673 2576
= 2793 2579
+ 678 2581
= 2795 2583
imp 2794 2796
imp 810 2797
+ 689 2588
= 2799 8
+ 693 2591
= 2801 818
imp 2800 2802
imp 810 2803
all 2804
+ 706 2598
= 2806 8
+ 710 2601
= 2808 382
imp 2807 2809
imp 823 2810
all 2811
all 2812
+ 702 1361
+ 2814 101
= 2815 8
+ 51 2814
+ 2817 724
= 2818 382
imp 2816 2819
imp 823 2820
all 2821
all 2822
all 2823
spec 845 661 858
spec 2824 2570 2825
spec 2813 1 2826
spec 2805 2565 2827
spec 2798 0 2828
mp 810 2829 864
+ 652 2569
= 2831 2564
+ 672 2575
= 2833 2578
+ 766 2631
= 2835 2633
imp 2834 2836
imp 810 2837
+ 688 2587
= 2839 8
+ 775 2639
= 2841 818
imp 2840 2842
imp 810 2843
all 2844
+ 705 2597
= 2846 8
+ 784 2647
= 2848 382
imp 2847 2849
imp 823 2850
all 2851
all 2852
+ 51 1361
+ 2854 724
= 2855 382
imp 1405 2856
imp 823 2857
all 2858
all 2859
all 2860
spec 845 652 858
spec 2861 2569 2862
spec 2853 1 2863
spec 2845 2564 2864
spec 2838 8 2865
mp 810 2866 864
+ 812 2670
= 2868 2672
imp 1421 2869
imp 953 2870
= 2868 695
imp 1426 2872
imp 953 2873
all 2874
= 2868 382
imp 1426 2876
imp 969 2877
all 2878
all 2879
+ 812 980
= 2881 382
imp 1437 2882
imp 969 2883
all 2884
all 2885
all 2886
spec 995 488 996
spec 2887 1 2888
spec 2880 54 2889
spec 2875 488 2890
spec 2871 20 2891
mp 953 2892 1002
mp 1421 2893 1451
mp 2832 2867 2894
mp 2792 2830 2895
+ 660 673
= 488 2897
+ 2897 0
= 1436 2899
imp 1034 2900
imp 2898 2901
= 488 8
= 116 0
+ 488 116
= 2905 11
imp 2904 2906
imp 2903 2907
all 2908
= 2560 11
imp 340 2910
imp 2903 2911
all 2912
all 2913
spec 449 488 500
spec 2914 20 2915
spec 2909 662 2916
spec 2902 2571 2917
mp 870 2918 1323
mp 2701 2919 2763
subst 2563 2790 2566 2896 2920
subst 2563 2566 524 2789 2921
mp 2561 2562 2922
intro 2923
mp 494 2559 2924
mp 2523 2925 500
mp 2542 2543 2926
intro 2927
mp 2524 2538 2928
mp 494 500 2929
mp 495 2518 2930
intro 2931
imp 544 83
imp 526 2933
mp 544 500 500
intro 2935
intro 2936
mp 2934 500 2937
intro 2938
dne 2939
mp 544 2932 2940
intro 2941
mp 526 500 500
intro 2943
intro 2944
mp 2934 500 2945
intro 2946
dne 2947
mp 526 2942 2948
intro 2949
mp 507 500 2950
imp 397 340
imp 110 2952
spec 194 8 500
spec 2953 1 2954
imp 278 83
imp 200 83
= 11 1
imp 2958 83
all 2959
imp 2960 83
imp 2957 2961
spec 482 1 500
spec 2962 8 2963
spec 161 1 500
= 196 54
imp 2966 83
all 2967
imp 2968 83
imp 200 200
imp 2969 2970
imp 97 200
imp 278 2972
all 2973
spec 114 54 500
spec 2974 54 2975
spec 2971 1 2976
spec 2967 1 500
= 666 0
subst 495 54 1130 1318 1315
+ 1130 1329
+ 1138 1335
= 2982 1138
imp 1699 2983
imp 810 2984
+ 1147 1344
= 2986 818
imp 1705 2987
imp 810 2988
all 2989
+ 1157 1354
= 2991 382
imp 1712 2992
imp 823 2993
all 2994
all 2995
spec 1175 897 1176
spec 2996 1 2997
spec 2990 1129 2998
spec 2985 0 2999
mp 810 3000 864
mp 1697 3001 1744
= 666 1269
imp 1459 3003
imp 1267 3004
= 666 11
imp 1459 3006
imp 1273 3007
all 3008
spec 1282 1 1283
spec 3009 1130 3010
spec 3005 1329 3011
mp 1265 3012 1318
mp 1455 3013 1826
subst 2979 2981 1130 3002 3014
spec 451 1 500
subst 1268 666 1130 3015 3016
mp 1265 3012 3017
mp 1455 3018 1826
subst 2979 2981 1130 3002 3019
subst 2979 1130 54 2980 3020
mp 667 2978 3021
intro 3022
mp 2969 2977 3023
mp 511 3024 500
mp 511 2965 3025
intro 3026
mp 2956 2964 3027
mp 434 2955 3028
= 149 1
imp 3030 83
all 3031
imp 3032 83
imp 3033 83
= 318 8
imp 3035 83
all 3036
imp 3037 83
imp 3038 83
imp 3039 397
spec 482 8 500
spec 3040 1 3041
mp 3034 3042 3027
mp 429 3029 3043
intro 3044
mp 512 2951 3045
intro 3046
mp 515 523 3047
intro 3048
mp 499 500 3049
= 5 101
imp 3051 83
all 3052
imp 3053 83
imp 3054 426
= 102 1
imp 3056 83
all 3057
imp 3058 83
imp 3059 171
imp 3060 83
imp 3055 3061
imp 3062 83
imp 3063 380
spec 441 8 500
spec 3064 0 3065
= 28 505
imp 3067 83
all 3068
imp 3069 83
+ 505 0
= 3071 20
imp 3072 83
all 3073
imp 3074 83
= 550 8
imp 3076 83
all 3077
imp 3078 83
= 11 545
imp 3080 83
all 3081
imp 3082 83
= 505 0
imp 3083 3084
imp 3079 3085
spec 194 5 500
spec 3086 8 3087
= 149 505
imp 3089 83
all 3090
imp 3091 83
imp 3092 83
spec 3040 5 3041
+ 604 505
s 3095
+ 3096 0
= 3097 3095
imp 3098 83
all 3099
imp 3100 83
+ 583 5
spec 161 3102 500
+ 1962 148
+ 3104 0
= 3105 3095
imp 3106 83
all 3107
imp 3108 83
= 3097 3104
imp 3110 83
all 3111
imp 3112 83
+ 625 545
s 3114
+ 3115 0
+ 1976 208
= 3116 3117
imp 3118 83
all 3119
imp 3120 83
+ 3117 0
= 3122 8
imp 3123 83
all 3124
imp 3125 83
= 3116 8
imp 3127 83
all 3128
imp 3129 83
imp 3126 3130
imp 3121 3131
+ 54 116
+ 3133 555
s 3134
+ 3135 0
= 3136 20
imp 3137 83
all 3138
imp 3139 83
= 3136 8
imp 3141 83
all 3142
imp 3143 83
imp 97 3144
imp 3140 3145
all 3146
+ 2007 9
s 3102
spec 114 3149 500
spec 3147 3148 3150
spec 3132 3102 3151
+ 3149 1
= 3153 3148
spec 3111 1 500
+ 3096 1
= 3156 0
= 0 3104
= 3104 0
= 9 2021
= 148 0
= 3104 1674
imp 3161 3162
imp 2049 3163
= 208 0
= 3117 11
imp 3165 3166
imp 2054 3167
all 3168
spec 2067 9 2068
spec 3169 1578 3170
spec 3164 2021 3171
mp 2048 3172 2172
= 604 0
= 604 1269
imp 340 3175
imp 1267 3176
= 625 11
imp 1034 3178
imp 1273 3179
all 3180
spec 1282 8 1283
spec 3181 1130 3182
spec 3177 899 3183
mp 1265 3184 1318
mp 1026 3185 1122
subst 3174 2177 2021 2198 3186
spec 451 8 500
subst 3161 583 2021 3187 3188
mp 3160 3173 3189
subst 3159 2022 654 2046 3190
refl 3148
law 3192
subst 3158 3148 654 3191 3193
= 3149 654
= 3096 1457
= 3156 1460
imp 1459 3197
imp 3196 3198
= 3115 8
+ 3115 1
= 3201 11
imp 1459 3202
imp 3200 3203
all 3204
= 3135 8
+ 3135 20
= 3207 11
imp 340 3208
imp 3206 3209
all 3210
all 3211
spec 449 3149 500
spec 3212 1 3213
spec 3205 654 3214
spec 3199 1329 3215
= 3096 0
+ 54 3102
+ 54 3095
= 3219 0
= 3102 1486
= 3095 0
= 3219 1269
imp 3222 3223
imp 1267 3224
= 3114 0
+ 54 3114
= 3227 11
imp 3226 3228
imp 1273 3229
all 3230
spec 1282 3102 1283
spec 3231 1130 3232
spec 3225 1486 3233
mp 1265 3234 1318
+ 2021 898
+ 1485 897
= 3237 1485
+ 1490 903
= 3239 1490
+ 2023 906
= 3241 1493
imp 3240 3242
imp 953 3243
+ 1498 912
= 3245 8
+ 2028 915
= 3247 695
imp 3246 3248
imp 953 3249
all 3250
+ 1507 922
= 3252 8
+ 2034 925
= 3254 382
imp 3253 3255
imp 969 3256
all 3257
all 3258
+ 717 1164
+ 3260 101
= 3261 8
+ 51 3260
+ 3263 980
= 3264 382
imp 3262 3265
imp 969 3266
all 3267
all 3268
all 3269
spec 995 1485 996
spec 3270 897 3271
spec 3259 54 3272
spec 3251 1485 3273
spec 3244 0 3274
mp 953 3275 1002
+ 1530 956
= 3277 1530
imp 1623 3278
imp 667 3279
+ 1535 963
= 3281 695
imp 1629 3282
imp 667 3283
all 3284
+ 1541 972
= 3286 382
imp 1636 3287
imp 700 3288
all 3289
all 3290
+ 55 1164
+ 3292 724
= 3293 382
imp 1209 3294
imp 700 3295
all 3296
all 3297
all 3298
spec 740 1128 753
spec 3299 657 3300
spec 3291 54 3301
spec 3285 1128 3302
spec 3280 8 3303
mp 667 3304 759
mp 1621 3305 1667
mp 3238 3276 3306
= 5 898
= 583 2021
+ 660 1490
= 604 3310
+ 3310 0
= 3095 3312
imp 3084 3313
imp 3311 3314
= 3114 11
imp 565 3316
imp 1240 3317
all 3318
= 3133 8
+ 3133 20
= 3321 11
imp 340 3322
imp 3320 3323
all 3324
all 3325
spec 449 583 500
spec 3326 5 3327
spec 3319 2021 3328
spec 3315 898 3329
mp 3309 3330 3187
+ 1329 898
+ 897 897
= 3333 897
+ 903 903
= 3335 903
+ 1335 906
= 3337 906
imp 3336 3338
imp 953 3339
+ 912 912
= 3341 8
+ 1344 915
= 3343 695
imp 3342 3344
imp 953 3345
all 3346
+ 922 922
= 3348 8
+ 1354 925
= 3350 382
imp 3349 3351
imp 969 3352
all 3353
all 3354
+ 1772 980
= 3356 382
imp 935 3357
imp 969 3358
all 3359
all 3360
all 3361
spec 995 897 996
spec 3362 897 3363
spec 3355 54 3364
spec 3347 897 3365
spec 3340 0 3366
mp 953 3367 1002
+ 956 956
= 3369 956
imp 955 3370
imp 810 3371
+ 963 963
= 3373 818
imp 962 3374
imp 810 3375
all 3376
+ 972 972
= 3378 382
imp 971 3379
imp 823 3380
all 3381
all 3382
spec 2131 657 2132
spec 3383 1 3384
spec 3377 657 3385
spec 3372 8 3386
mp 810 3387 864
mp 951 3388 1023
mp 3334 3368 3389
= 505 1789
imp 93 3391
imp 1788 3392
spec 1802 0 1803
spec 1801 1329 3394
spec 3393 898 3395
mp 1455 3396 1826
mp 1027 3397 1085
subst 3084 3332 898 3390 3398
mp 3308 3331 3399
subst 3222 3236 1486 3307 3400
mp 3221 3235 3401
subst 3220 1487 654 1562 3402
spec 451 3102 500
subst 3217 3218 654 3403 3404
mp 3195 3216 3405
mp 1455 3406 1826
subst 3157 1330 654 1454 3407
subst 3157 654 3148 3194 3408
mp 3154 3155 3409
intro 3410
mp 3113 3152 3411
= 2425 604
imp 3413 83
all 3414
imp 3415 83
= 2430 625
imp 3417 83
all 3418
imp 3419 83
= 3122 1866
imp 3421 83
all 3422
imp 3423 83
imp 3038 3424
imp 3420 3425
= 2442 3133
imp 3427 83
all 3428
imp 3429 83
+ 3133 8
= 2447 3431
imp 3432 83
all 3433
imp 3434 83
imp 97 3435
imp 3430 3436
all 3437
spec 2471 583 2472
spec 3438 9 3439
spec 3426 5 3440
= 2430 583
imp 3442 83
all 3443
imp 3444 83
imp 200 3445
imp 1897 3446
spec 1915 54 1917
spec 3447 8 3448
mp 487 3449 500
spec 2505 8 2506
refl 8
law 3452
subst 380 8 54 500 3453
mp 1273 3451 3454
mp 278 3450 3455
mp 3416 3441 3456
mp 3092 3457 500
mp 3109 3412 3458
mp 3101 3103 3459
intro 3460
mp 3093 3094 3461
mp 3075 3088 3462
+ 2008 0
= 3464 20
imp 3465 83
all 3466
imp 3467 83
imp 3468 83
= 1937 8
imp 3470 83
all 3471
imp 3472 83
imp 3473 83
imp 3474 3083
spec 482 5 500
spec 3475 8 3476
+ 583 20
s 3478
+ 3479 0
= 3480 3478
imp 3481 83
all 3482
imp 3483 83
+ 196 8
spec 161 3485 500
+ 1976 2008
+ 3487 0
= 3488 3478
imp 3489 83
all 3490
imp 3491 83
= 3480 3487
imp 3493 83
all 3494
imp 3495 83
+ 604 101
s 3497
+ 3498 0
+ 2060 1936
= 3499 3500
imp 3501 83
all 3502
imp 3503 83
+ 3500 0
= 3505 8
imp 3506 83
all 3507
imp 3508 83
= 3499 8
imp 3510 83
all 3511
imp 3512 83
imp 3509 3513
imp 3504 3514
+ 625 116
s 3516
+ 3517 0
= 3518 20
imp 3519 83
all 3520
imp 3521 83
= 3518 8
imp 3523 83
all 3524
imp 3525 83
imp 97 3526
imp 3522 3527
all 3528
s 5
+ 1962 3530
s 3485
spec 114 3532 500
spec 3529 3531 3533
spec 3515 3485 3534
+ 3532 1
= 3536 3531
spec 3494 1 500
+ 3479 1
= 3539 0
= 0 3487
= 3487 0
+ 2021 1578
+ 1485 1129
= 3544 653
+ 1490 1135
= 3546 675
+ 2023 1584
= 3548 680
imp 3547 3549
imp 953 3550
+ 1498 1144
= 3552 8
+ 2028 1591
= 3554 695
imp 3553 3555
imp 953 3556
all 3557
+ 1507 1154
= 3559 8
+ 2034 1599
= 3561 382
imp 3560 3562
imp 969 3563
all 3564
all 3565
spec 3270 1129 3271
spec 3566 54 3567
spec 3558 653 3568
spec 3551 0 3569
mp 953 3570 1002
+ 1530 1186
= 3572 768
imp 1185 3573
imp 667 3574
+ 1535 1193
= 3576 695
imp 1192 3577
imp 667 3578
all 3579
+ 1541 1201
= 3581 382
imp 1200 3582
imp 700 3583
all 3584
all 3585
spec 3299 1128 3300
spec 3586 54 3587
spec 3580 652 3588
spec 3575 8 3589
mp 667 3590 759
mp 1183 3591 1262
mp 3545 3571 3592
= 3530 1578
= 1962 2021
= 1976 3310
= 2008 0
= 3487 3312
imp 3597 3598
imp 3596 3599
= 3500 11
imp 2050 3601
imp 2061 3602
all 3603
= 2456 8
= 2462 11
imp 340 3606
imp 3605 3607
all 3608
all 3609
spec 449 1962 500
spec 3610 3530 3611
spec 3604 2021 3612
spec 3600 1578 3613
= 1976 0
+ 899 1130
+ 907 1138
= 3617 2023
imp 2265 3618
imp 810 3619
+ 916 1147
= 3621 818
imp 2271 3622
imp 810 3623
all 3624
+ 926 1157
= 3626 382
imp 2278 3627
imp 823 3628
all 3629
all 3630
+ 2357 724
= 3632 382
imp 722 3633
imp 823 3634
all 3635
all 3636
all 3637
spec 845 658 858
spec 3638 1129 3639
spec 3631 1 3640
spec 3625 1485 3641
spec 3620 0 3642
mp 810 3643 864
mp 2263 3644 2310
= 1976 2394
imp 1268 3646
imp 2393 3647
= 2060 11
imp 1268 3649
imp 339 3650
all 3651
spec 2403 54 2404
spec 3652 899 3653
spec 3648 1130 3654
mp 1026 3655 1122
mp 1265 3656 1318
subst 3615 3616 2021 3645 3657
mp 3595 3614 3658
+ 54 5
= 2174 0
= 2174 1269
imp 3084 3662
imp 1267 3663
= 2175 11
imp 565 3665
imp 1273 3666
all 3667
spec 1282 5 1283
spec 3668 1130 3669
spec 3664 898 3670
mp 1265 3671 1318
mp 3308 3672 3399
subst 3661 1695 1578 1745 3673
spec 451 5 500
subst 3597 3660 1578 3674 3675
mp 3594 3659 3676
subst 3542 3543 654 3593 3677
refl 3531
law 3679
subst 3541 3531 654 3678 3680
= 3532 654
= 3479 1457
= 3539 1460
imp 1459 3684
imp 3683 3685
= 3498 8
+ 3498 1
= 3688 11
imp 1459 3689
imp 3687 3690
all 3691
= 3517 8
+ 3517 20
= 3694 11
imp 340 3695
imp 3693 3696
all 3697
all 3698
spec 449 3532 500
spec 3699 1 3700
spec 3692 654 3701
spec 3686 1329 3702
= 3479 0
+ 54 3485
+ 54 3478
= 3706 0
= 3485 1486
= 3478 0
= 3706 1269
imp 3709 3710
imp 1267 3711
= 3497 0
+ 54 3497
= 3714 11
imp 3713 3715
imp 1273 3716
all 3717
spec 1282 3485 1283
spec 3718 1130 3719
spec 3712 1486 3720
mp 1265 3721 1318
= 3478 1674
imp 340 3723
imp 1673 3724
= 3497 11
imp 1034 3726
imp 1678 3727
all 3728
spec 1689 8 1690
spec 3729 1578 3730
spec 3725 899 3731
mp 1671 3732 1754
mp 1026 3733 1122
subst 3709 1579 1486 1669 3734
mp 3708 3722 3735
subst 3707 1487 654 1562 3736
spec 451 3485 500
subst 3704 3705 654 3737 3738
mp 3682 3703 3739
mp 1455 3740 1826
subst 3540 1330 654 1454 3741
subst 3540 654 3531 3681 3742
mp 3537 3538 3743
intro 3744
mp 3496 3535 3745
= 2442 604
imp 3747 83
all 3748
imp 3749 83
= 3505 1853
imp 3751 83
all 3752
imp 3753 83
imp 3473 3754
imp 3750 3755
= 2457 625
imp 3757 83
all 3758
imp 3759 83
= 2463 1866
imp 3761 83
all 3762
imp 3763 83
imp 97 3764
imp 3760 3765
all 3766
+ 297 54
+ 3768 0
= 3769 101
imp 3770 83
all 3771
imp 3772 83
+ 3768 20
+ 3774 0
= 3775 124
imp 3776 83
all 3777
imp 3778 83
imp 97 3779
imp 3773 3780
all 3781
all 3782
spec 133 1962 500
spec 3783 196 3784
spec 3767 3530 3785
spec 3756 8 3786
= 2442 583
imp 3788 83
all 3789
imp 3790 83
imp 200 3791
imp 1907 3792
= 117 54
imp 3794 83
all 3795
imp 3796 83
= 123 583
imp 3798 83
all 3799
imp 3800 83
imp 97 3801
imp 3797 3802
all 3803
+ 297 0
= 3805 101
imp 3806 83
all 3807
imp 3808 83
+ 2713 0
= 3810 124
imp 3811 83
all 3812
imp 3813 83
imp 97 3814
imp 3809 3815
all 3816
all 3817
spec 133 8 500
spec 3818 54 3819
spec 3804 54 3820
spec 3793 0 3821
spec 1921 54 1922
mp 497 3823 500
mp 1897 3822 3824
mp 200 3825 2509
mp 3445 3787 3826
mp 3468 3827 500
mp 3492 3746 3828
mp 3484 3486 3829
intro 3830
mp 3469 3477 3831
mp 3070 3463 3832
intro 3833
mp 495 3834 2930
intro 3835
mp 544 3836 2940
intro 3837
mp 526 3838 2948
intro 3839
mp 430 500 3840
spec 194 0 500
spec 193 1 3842
spec 2962 0 2963
s 2734
+ 3845 0
= 3846 2734
imp 3847 83
all 3848
imp 3849 83
spec 161 1095 500
+ 604 0
= 3852 2734
imp 3853 83
all 3854
imp 3855 83
= 3846 604
imp 3857 83
all 3858
imp 3859 83
+ 101 1
s 3861
+ 3862 0
= 3863 625
imp 3864 83
all 3865
imp 3866 83
+ 625 0
= 3868 8
imp 3869 83
all 3870
imp 3871 83
= 3863 8
imp 3873 83
all 3874
imp 3875 83
imp 3872 3876
imp 3867 3877
+ 116 1
s 3879
+ 3880 0
= 3881 20
imp 3882 83
all 3883
imp 3884 83
= 3881 8
imp 3886 83
all 3887
imp 3888 83
imp 97 3889
imp 3885 3890
all 3891
s 1095
spec 114 3893 500
spec 3892 583 3894
spec 3878 1095 3895
+ 3893 1
= 3897 583
spec 3858 1 500
+ 3845 1
= 3900 0
= 0 604
refl 583
law 3903
subst 3902 583 2021 3187 3904
+ 2021 1329
+ 2023 1335
= 3907 2023
imp 3240 3908
imp 810 3909
+ 2028 1344
= 3911 818
imp 3246 3912
imp 810 3913
all 3914
+ 2034 1354
= 3916 382
imp 3253 3917
imp 823 3918
all 3919
all 3920
+ 3263 724
= 3922 382
imp 3262 3923
imp 823 3924
all 3925
all 3926
all 3927
spec 845 1485 858
spec 3928 897 3929
spec 3921 1 3930
spec 3915 1485 3931
spec 3910 0 3932
mp 810 3933 864
mp 3238 3934 3306
= 3893 2021
= 3845 3310
= 3900 3312
imp 1459 3938
imp 3937 3939
= 3862 8
+ 3862 1
= 3942 11
imp 1459 3943
imp 3941 3944
all 3945
= 3880 8
+ 3880 20
= 3948 11
imp 340 3949
imp 3947 3950
all 3951
all 3952
spec 449 3893 500
spec 3953 1 3954
spec 3946 2021 3955
spec 3940 1329 3956
= 3845 0
+ 54 1095
+ 54 2734
= 3960 0
= 1095 899
= 2734 0
= 3960 1269
imp 3963 3964
imp 1267 3965
= 3861 0
+ 54 3861
= 3968 11
imp 3967 3969
imp 1273 3970
all 3971
spec 1282 1095 1283
spec 3972 1130 3973
spec 3966 899 3974
mp 1265 3975 1318
+ 899 1329
+ 907 1335
= 3978 907
imp 2337 3979
imp 810 3980
+ 916 1344
= 3982 818
imp 2343 3983
imp 810 3984
all 3985
+ 926 1354
= 3987 382
imp 2350 3988
imp 823 3989
all 3990
all 3991
spec 3638 897 3639
spec 3992 1 3993
spec 3986 658 3994
spec 3981 0 3995
mp 810 3996 864
mp 2335 3997 2391
= 2734 2394
imp 1459 3999
imp 2393 4000
= 3861 11
imp 1459 4002
imp 339 4003
all 4004
spec 2403 1 2404
spec 4005 899 4006
spec 4001 1329 4007
mp 1026 4008 1122
mp 1455 4009 1826
subst 3963 3977 899 3998 4010
mp 3962 3976 4011
subst 3961 2177 2021 2198 4012
spec 451 1095 500
subst 3958 3959 2021 4013 4014
mp 3936 3957 4015
mp 1455 4016 1826
subst 3901 3906 2021 3935 4017
subst 3901 2021 583 3905 4018
mp 3898 3899 4019
intro 4020
mp 3860 3896 4021
= 3868 124
imp 4023 83
all 4024
imp 4025 83
imp 110 4026
imp 251 4027
= 196 116
imp 4029 83
all 4030
imp 4031 83
= 3852 2490
imp 4033 83
all 4034
imp 4035 83
imp 97 4036
imp 4032 4037
all 4038
= 3852 124
imp 4040 83
all 4041
imp 4042 83
imp 97 4043
imp 251 4044
all 4045
all 4046
spec 133 54 500
spec 4047 8 4048
spec 4039 8 4049
spec 4028 1 4050
mp 278 4051 3455
mp 434 4052 500
mp 3856 4022 4053
mp 3850 3851 4054
intro 4055
mp 2957 3844 4056
mp 2961 3843 4057
= 10 1
imp 4059 83
all 4060
imp 4061 83
imp 4062 83
spec 482 0 500
spec 481 1 4064
= 196 148
imp 4066 83
all 4067
imp 4068 83
imp 166 200
imp 4069 4070
spec 2974 173 2975
spec 4071 1 4072
= 196 173
spec 204 0 500
= 0 9
= 9 0
spec 451 0 500
subst 4077 196 1578 1754 4078
refl 173
law 4080
subst 4076 173 1578 4079 4081
mp 1265 1751 3017
mp 1027 4083 1085
subst 1694 1695 1578 1745 4084
subst 1694 1578 173 4082 4085
mp 4074 4075 4086
intro 4087
mp 206 4073 4088
mp 4062 4089 500
mp 511 2965 4090
intro 4091
mp 4063 4065 4092
mp 91 4058 4093
intro 4094
mp 435 3841 4095
intro 4096
mp 438 3066 4097
intro 4098
mp 498 3050 4099
intro 4100
intro 4101
imp 525 1304
+ 535 54
= 4104 54
imp 4105 83
all 4106
imp 4107 83
imp 4108 83
imp 494 4109
imp 4110 83
imp 530 4111
imp 4112 83
imp 4103 4113
imp 4114 83
imp 2934 83
= 490 1
imp 4117 497
= 196 2525
imp 4119 83
all 4120
imp 4121 83
= 149 2525
imp 4123 83
all 4124
imp 4125 83
* 2525 0
+ 4127 20
= 4128 54
imp 4129 83
all 4130
imp 4131 83
imp 4132 83
imp 4126 4133
imp 4134 83
imp 4122 4135
imp 4136 83
imp 4118 4137
imp 4138 83
imp 4117 495
+ 4127 8
= 4141 54
imp 4142 83
all 4143
imp 4144 83
imp 4145 83
imp 2535 4146
imp 4147 83
imp 4122 4148
imp 4149 83
imp 4140 4150
imp 4151 83
imp 4152 93
imp 4139 4153
= 2525 1
imp 4155 497
+ 297 488
= 196 4157
imp 4158 83
all 4159
imp 4160 83
= 149 4157
imp 4162 83
all 4163
imp 4164 83
* 4157 0
+ 4166 20
= 4167 54
imp 4168 83
all 4169
imp 4170 83
imp 4171 83
imp 4165 4172
imp 4173 83
imp 4161 4174
imp 4175 83
imp 4156 4176
imp 4177 83
imp 4155 495
= 10 4157
imp 4180 83
all 4181
imp 4182 83
+ 4166 8
= 4184 54
imp 4185 83
all 4186
imp 4187 83
imp 4188 83
imp 4183 4189
imp 4190 83
imp 4161 4191
imp 4192 83
imp 4179 4193
imp 4194 83
imp 4195 93
imp 4178 4196
all 4197
imp 245 497
= 408 54
imp 4200 83
all 4201
imp 4202 83
imp 4203 83
imp 407 4204
imp 4205 83
imp 251 4206
imp 4207 83
imp 4199 4208
imp 4209 83
imp 245 495
= 355 54
imp 4212 83
all 4213
imp 4214 83
imp 4215 83
imp 230 4216
imp 4217 83
imp 251 4218
imp 4219 83
imp 4211 4220
imp 4221 83
imp 4222 93
imp 4210 4223
all 4224
all 4225
spec 424 54 500
spec 4226 524 4227
spec 4198 0 4228
spec 4154 54 4229
mp 4116 4230 500
intro 1315
mp 4103 500 4232
mp 494 500 500
* 524 1
+ 4235 54
= 4236 54
spec 4106 1 500
* 490 1
+ 4239 54
= 4240 0
= 4240 2007
= 4239 0
+ 54 604
* 4244 1
mul0 4244
law 4246
* 0 1
= 4239 4248
+ 20 1126
+ 101 1126
= 4251 0
+ 54 1976
+ 54 2060
= 4254 196
+ 0 101
= 102 4256
spec 18 20 500
spec 4257 54 4258
refl 4253
law 4260
subst 4255 1976 604 4259 4261
+ 101 196
+ 54 102
= 4263 4264
+ 116 11
+ 8 117
= 4266 4267
all 4268
spec 37 20 500
spec 4269 54 4270
spec 4265 54 4271
subst 4252 4253 4244 4262 4272
= 490 102
= 0 1126
add0 54
law 4276
subst 1255 666 54 4277 1257
subst 1127 1254 488 4278 1260
refl 1126
law 4280
subst 4275 1126 488 4279 4281
subst 4274 488 1126 4282 2788
subst 2568 4250 4244 4273 4283
refl 4235
law 4285
subst 4249 524 4244 4284 4286
subst 4243 4245 1 4247 4287
refl 4236
law 4289
subst 4242 4235 1 4288 4290
subst 4241 952 54 1002 4291
mp 4237 4238 4292
intro 4293
mp 4108 4234 4294
intro 4295
intro 4296
mp 4112 4233 4297
intro 4298
mp 4115 4231 4299
intro 4300
mp 496 4102 4301
intro 4302
imp 4152 487
imp 246 495
= 382 54
imp 4306 83
all 4307
imp 4308 83
imp 4309 83
imp 291 4310
imp 4311 83
imp 278 4312
imp 4313 83
imp 4305 4314
imp 4315 83
imp 4316 487
all 4317
spec 400 54 500
spec 4318 524 4319
spec 4304 0 4320
mp 4116 4321 500
mp 487 4303 4322
intro 4323
intro 4324
gen 4325
gen 4326
gen 4327
intro 4328
imp 184 83
spec 293 0 500
spec 292 8 4331
mp 4330 4332 500
mp 166 500 4333
intro 4334
dne 4335
intro 4336
gen 4337
gen 4338
mp 483 4329 4339
intro 4340
v n7
* 4342 8
+ 4343 297
* 460 8
+ 4345 116
+ 4344 4346
= 4347 0
* 461 0
+ 4349 463
+ 4342 460
* 4351 8
+ 297 116
+ 4352 4353
= 4354 0
+ 70 463
+ 137 4353
+ 137 0
= 4357 4358
refl 4356
law 4360
subst 4359 463 8 500 4361
+ 64 4353
= 4354 4363
refl 4350
law 4365
subst 4364 461 20 500 4366
subst 4355 4356 382 4362 4367
* 0 297
* 0 460
+ 4370 884
+ 4369 4371
= 0 4354
+ 4369 4370
+ 4374 884
* 8 460
* 8 4342
+ 4376 4377
+ 4378 0
+ 4377 0
+ 4376 4380
= 4379 4381
* 20 4342
+ 4383 8
+ 4384 0
+ 4383 11
= 4385 4386
all 4387
spec 26 4369 500
spec 4388 4370 4389
spec 4382 884 4390
+ 4374 463
+ 4378 4353
= 4393 4379
+ 0 297
= 3805 4395
spec 18 116 500
spec 4396 101 4397
refl 4392
law 4399
subst 4394 463 884 4398 4400
+ 0 4353
= 4354 4402
= 4352 0
+ 297 460
* 4405 0
+ 460 4342
* 4407 8
= 4408 0
+ 467 465
+ 4345 4343
= 4411 0
+ 4369 465
+ 4376 4343
+ 4376 0
= 4414 4415
* 4342 0
* 0 4342
= 4417 4418
spec 66 460 500
spec 4419 0 4420
refl 4413
law 4422
subst 4416 465 4370 4421 4423
+ 0 4343
= 4411 4425
= 465 4370
spec 66 297 500
spec 4427 0 4428
refl 4410
law 4430
subst 4426 467 4369 4429 4431
subst 4412 4413 4374 4424 4432
* 4407 0
+ 465 4417
= 4434 4435
+ 4342 8
* 4437 0
+ 4417 59
= 4438 4439
all 4440
spec 80 297 500
spec 4441 460 4442
spec 4436 0 4443
subst 4409 4410 4374 4433 4444
= 4352 64
+ 4342 0
+ 0 4342
= 4447 4448
spec 18 460 500
spec 4449 297 4450
refl 4349
law 4452
subst 4446 461 4405 4451 4453
subst 4404 4406 4374 4445 4454
subst 4403 4349 4374 4455 4366
subst 4355 4392 4375 4401 4456
subst 4355 4375 4372 4391 4457
subst 4373 4350 4372 4458 4366
+ 4370 116
+ 4369 101
+ 4460 4461
+ 4377 297
+ 4376 116
+ 4463 4464
= 4465 0
+ 4369 884
+ 4370 4467
+ 4377 4415
= 4469 4381
v n8
* 20 4471
+ 4472 11
+ 4472 0
+ 8 4474
= 4473 4475
all 4476
spec 37 4370 500
spec 4477 4369 4478
spec 4470 884 4479
+ 116 4461
+ 4370 4481
+ 297 4464
+ 4377 4483
= 4484 4380
= 4483 0
+ 4369 463
+ 4376 4353
= 4488 4415
refl 4487
law 4490
subst 4489 463 884 4398 4491
+ 297 4415
+ 4376 3805
= 4493 4494
+ 460 11
+ 460 0
+ 8 4497
= 4496 4498
all 4499
spec 37 116 500
spec 4500 4369 4501
spec 4495 101 4502
subst 4486 4487 4467 4492 4503
refl 4482
law 4505
subst 4485 4481 4467 4504 4506
+ 4463 0
+ 4377 3805
= 4508 4509
+ 4472 8
+ 4511 0
= 4512 4473
all 4513
spec 26 4370 500
spec 4514 116 4515
spec 4510 4461 4516
subst 4466 4482 4468 4507 4517
subst 4466 4468 4372 4480 4518
+ 4460 468
+ 4463 4346
= 4521 4508
+ 0 116
= 4346 4523
refl 468
law 4525
subst 4524 467 4369 4429 4526
refl 4520
law 4528
subst 4522 468 4461 4527 4529
+ 0 4346
= 4347 4531
= 4344 4395
refl 466
law 4534
subst 4533 465 4370 4421 4535
refl 469
law 4537
subst 4532 466 4460 4536 4538
subst 4348 4520 4462 4530 4539
subst 4348 4462 4372 4519 4540
subst 4348 4372 4350 4459 4541
subst 4348 4350 382 4368 4542
intro 4543
intro 4544
gen 4545
gen 4546
gen 4547
gen 4548
gen 4549
gen 4550
gen 4551
mp 479 4341 4552
intro 4553
+ 669 8
= 0 4555
= 4555 0
spec 6 0 500
= 4555 16
refl 454
law 4560
subst 4559 453 1 1058 4561
subst 4557 5 0 4558 4562
subst 4556 454 0 4563 4561
subst 340 0 454 4564 500
intro 4565
gen 4566
gen 4567
gen 4568
mp 459 4554 4569
intro 4570
spec 18 0 500
spec 17 54 4572
= 0 1962
s 2
= 3893 173
refl 4575
law 4577
subst 4576 2 0 1046 4578
addS 0 1
law 4580
subst 2072 4575 173 4579 4581
refl 2007
law 4583
subst 4574 2007 173 4582 4584
subst 4077 2007 196 4573 4585
gen 4586
mp 452 4571 4587
intro 4588
= 463 0
= 608 28
refl 593
law 4592
subst 4591 20 0 500 4593
= 463 4256
refl 443
law 4596
subst 4595 101 8 500 4597
subst 4590 593 11 4594 4598
intro 4599
intro 4600
gen 4601
gen 4602
gen 4603
gen 4604
mp 450 4589 4605
intro 4606
mp 430 500 500
intro 4608
intro 4609
mp 437 500 4610
intro 4611
dne 4612
spec 91 8 500
mp 429 4613 4614
= 0 505
refl 5
law 4617
subst 4616 5 0 4558 4618
subst 93 5 8 4615 4619
intro 4620
gen 4621
gen 4622
mp 442 4607 4623
intro 4624
imp 245 83
= 318 116
imp 4627 83
all 4628
imp 4629 83
imp 4630 410
imp 4631 83
= 149 116
imp 4633 83
all 4634
imp 4635 83
* 116 0
+ 4637 20
= 4638 297
imp 4639 83
all 4640
imp 4641 83
imp 4642 83
imp 4636 4643
imp 4644 83
= 101 20
imp 322 4640
imp 4647 83
imp 4646 83
imp 93 4649
= 296 297
imp 4651 83
all 4652
imp 4653 83
+ 333 101
= 4655 297
imp 4656 83
imp 4654 4657
imp 4658 83
+ 298 0
= 4660 460
imp 4661 83
all 4662
imp 4663 83
* 297 20
+ 4665 116
= 4666 460
imp 4667 83
imp 4664 4668
imp 4669 83
= 10 460
imp 4671 83
all 4672
imp 4673 83
* 297 8
+ 4675 0
= 4676 460
imp 4677 83
imp 4674 4678
imp 4679 83
imp 2904 83
imp 40 4681
imp 4682 83
imp 4680 4683
imp 4670 4684
s 460
+ 4686 0
= 4687 4342
imp 4688 83
all 4689
imp 4690 83
* 460 101
+ 4692 297
= 4693 4342
imp 4694 83
imp 4691 4695
imp 4696 83
= 10 4342
imp 4698 83
all 4699
imp 4700 83
+ 4345 0
= 4702 4342
imp 4703 83
imp 4701 4704
imp 4705 83
= 297 0
imp 4707 83
imp 339 4708
imp 4709 83
imp 4706 4710
imp 4697 4711
all 4712
= 318 4471
imp 4714 83
all 4715
imp 4716 83
* 4342 116
+ 4718 20
= 4719 4471
imp 4720 83
imp 4717 4721
imp 4722 83
= 10 4471
imp 4724 83
all 4725
imp 4726 83
+ 4343 0
= 4728 4471
imp 4729 83
imp 4727 4730
imp 4731 83
imp 2398 341
imp 4733 83
imp 4732 4734
imp 4723 4735
all 4736
all 4737
v n9
= 318 4739
imp 4740 83
all 4741
imp 4742 83
* 4471 101
+ 4744 20
= 4745 4739
imp 4746 83
imp 4743 4747
imp 4748 83
= 10 4739
imp 4750 83
all 4751
imp 4752 83
* 4471 8
+ 4754 0
= 4755 4739
imp 4756 83
imp 4753 4757
imp 4758 83
imp 4759 343
imp 4749 4760
all 4761
all 4762
all 4763
v n10
= 324 4765
imp 4766 83
imp 322 4767
imp 4768 83
= 334 4765
imp 4770 83
imp 332 4771
imp 4772 83
imp 4773 343
imp 4769 4774
all 4775
all 4776
all 4777
all 4778
spec 350 297 500
spec 4779 116 4780
spec 4764 8 4781
spec 4738 101 4782
spec 4713 0 4783
spec 4685 20 4784
mp 4659 4785 500
mp 4648 4786 500
mp 4646 500 500
intro 4788
intro 4789
mp 4650 4787 4790
intro 4791
dne 4792
intro 4793
mp 322 500 500
mp 4639 4795 500
intro 4796
mp 4648 4794 4797
mp 4646 500 4798
intro 4799
gen 4800
mp 4641 500 4801
intro 4802
dne 4803
intro 4804
mp 4642 500 500
intro 4806
intro 4807
mp 4644 500 4808
intro 4809
dne 4810
mp 4642 4805 4811
intro 4812
mp 4636 500 500
intro 4814
intro 4815
mp 4644 500 4816
intro 4817
dne 4818
mp 4636 4813 4819
intro 4820
= 101 1
= 8 116
imp 4822 4823
imp 4032 4645
imp 4825 83
imp 4824 4826
mp 4825 500 500
intro 4828
intro 4829
mp 4827 500 4830
intro 4831
dne 4832
= 1 101
imp 4834 83
= 5 116
imp 4836 83
all 4837
imp 4838 83
imp 1459 83
imp 4840 200
imp 91 4841
spec 190 1 500
spec 4842 101 4843
spec 91 101 500
mp 4839 4844 4845
subst 171 1 101 500 1823
mp 4822 500 4847
intro 4848
mp 4835 4846 4849
mp 4032 4833 4850
mp 4645 4821 4851
intro 4852
mp 4630 500 500
mp 409 4854 500
intro 4855
mp 4632 4853 4856
mp 40 500 4857
intro 4858
gen 4859
mp 411 500 4860
intro 4861
dne 4862
intro 4863
mp 412 500 500
intro 4865
intro 4866
mp 414 500 4867
intro 4868
dne 4869
mp 412 4864 4870
intro 4871
mp 407 500 500
intro 4873
intro 4874
mp 414 500 4875
intro 4876
dne 4877
mp 407 4872 4878
intro 4879
mp 416 500 500
intro 4881
intro 4882
mp 418 500 4883
intro 4884
dne 4885
= 1 20
imp 4887 83
spec 4842 20 4843
spec 91 20 500
mp 3054 4889 4890
subst 171 1 20 500 1823
mp 245 500 4892
intro 4893
mp 4888 4891 4894
mp 251 4886 4895
mp 415 4880 4896
mp 93 500 4897
intro 4898
mp 353 500 500
intro 4900
intro 4901
mp 365 500 4902
intro 4903
dne 4904
mp 245 4905 500
subst 439 0 101 4906 1925
mp 403 500 500
intro 4908
intro 4909
mp 418 500 4910
intro 4911
dne 4912
mp 245 4913 500
subst 340 101 0 4907 4914
mp 93 500 4915
intro 4916
mp 4626 4899 4917
intro 4918
dne 4919
intro 4920
intro 4921
gen 4922
gen 4923
gen 4924
gen 4925
mp 425 4625 4926
intro 4927
imp 245 171
= 4358 116
imp 4930 83
imp 255 4931
imp 4932 83
imp 4933 83
all 4934
imp 4935 83
imp 251 4936
imp 4937 83
imp 4929 4938
imp 4939 83
imp 4940 83
all 4941
= 231 297
imp 4943 83
imp 230 4944
imp 4945 83
imp 4946 83
all 4947
imp 4948 83
imp 278 4949
imp 4950 83
imp 274 4951
imp 4952 83
imp 4953 83
all 4954
imp 4955 83
spec 286 20 500
spec 4956 8 4957
= 28 116
imp 4959 83
all 4960
imp 4961 83
+ 8 70
= 4963 101
spec 4960 70 500
+ 20 137
= 4966 0
imp 4822 246
= 136 297
imp 4969 83
imp 332 4970
imp 4971 83
imp 4972 83
all 4973
imp 4974 83
imp 4032 4975
imp 4976 83
imp 4968 4977
imp 4978 83
= 0 116
imp 4822 4980
+ 4637 8
= 4982 297
imp 4983 83
all 4984
imp 4985 83
imp 4986 83
imp 255 4987
imp 4988 83
imp 4032 4989
imp 4990 83
imp 4981 4991
imp 4992 83
imp 4993 4930
imp 4979 4994
= 116 1
imp 4996 246
= 196 297
imp 4998 83
all 4999
imp 5000 83
+ 4665 0
= 5002 460
imp 5003 83
imp 4674 5004
imp 5005 83
imp 5006 83
all 5007
imp 5008 83
imp 5001 5009
imp 5010 83
imp 4997 5011
imp 5012 83
= 0 297
imp 4996 5014
+ 467 8
= 5016 460
imp 5017 83
all 5018
imp 5019 83
imp 5020 83
imp 332 5021
imp 5022 83
imp 5001 5023
imp 5024 83
imp 5015 5025
imp 5026 83
imp 5027 335
imp 5013 5028
all 5029
= 257 4342
imp 5031 83
imp 255 5032
imp 5033 83
imp 5034 83
all 5035
imp 5036 83
imp 251 5037
imp 5038 83
imp 247 5039
imp 5040 83
= 0 460
imp 245 5042
= 355 4342
imp 5044 83
all 5045
imp 5046 83
imp 5047 83
imp 230 5048
imp 5049 83
imp 251 5050
imp 5051 83
imp 5043 5052
imp 5053 83
= 231 460
imp 5054 5055
imp 5041 5056
all 5057
all 5058
spec 378 101 500
spec 5059 20 5060
spec 5030 0 5061
spec 4995 8 5062
mp 4940 5063 500
mp 419 5064 500
* 0 20
+ 5066 8
+ 137 20
= 0 5068
= 5068 45
* 0 101
= 354 5071
spec 66 20 500
spec 5072 0 5073
refl 382
law 5075
subst 5070 70 5066 5074 5076
subst 5069 382 5067 5077 5076
+ 8 5066
= 28 45
spec 18 8 500
spec 5080 5066 5081
= 4966 28
refl 4963
law 5084
subst 5083 70 5066 5074 5085
subst 4967 5079 5067 5082 5086
subst 4967 5067 382 5078 5087
subst 4967 382 101 5065 5088
mp 4964 4965 5089
intro 5090
mp 4962 500 5091
intro 5092
gen 5093
mp 4942 4958 5094
intro 5095
dne 5096
intro 5097
gen 5098
gen 5099
gen 5100
mp 401 4928 5101
intro 5102
imp 4822 245
+ 323 0
= 5105 297
imp 5106 83
imp 332 5107
imp 5108 83
imp 5109 83
all 5110
imp 5111 83
imp 4032 5112
imp 5113 83
imp 5104 5114
imp 5115 83
imp 4993 261
imp 5116 5117
imp 4032 5118
imp 5027 338
imp 5013 5120
imp 5001 5121
all 5122
imp 5055 83
imp 230 5124
imp 5125 83
imp 5054 5126
imp 5041 5127
imp 251 5128
all 5129
all 5130
spec 372 101 500
spec 5131 20 5132
spec 5123 8 5133
spec 5119 0 5134
mp 251 5135 4895
mp 268 5136 500
mp 366 5137 500
mp 232 500 500
intro 5139
intro 5140
mp 234 5138 5141
intro 5142
dne 5143
mp 232 500 5144
intro 5145
+ 256 8
= 5147 0
= 5147 16
= 256 0
= 256 5066
refl 69
law 5152
subst 5151 20 1 500 5153
subst 5150 660 1 1068 5154
refl 231
law 5156
subst 5149 69 1 5155 5157
subst 5148 5 0 4558 5158
subst 5148 0 101 4906 5159
mp 232 500 5160
intro 5161
mp 4626 5146 5162
intro 5163
dne 5164
intro 5165
intro 5166
gen 5167
gen 5168
gen 5169
gen 5170
mp 379 5103 5171
intro 5172
mp 265 500 500
intro 5174
intro 5175
mp 267 500 5176
intro 5177
dne 5178
mp 251 5179 500
= 5147 116
imp 5181 83
imp 4636 5182
imp 5183 83
* 297 116
+ 5185 0
= 5186 460
imp 5187 83
imp 4674 5188
imp 5189 83
= 8 20
imp 5191 83
imp 1034 5192
= 149 297
imp 5194 83
all 5195
imp 5196 83
+ 323 8
= 5198 297
imp 5199 83
imp 5197 5200
imp 5201 83
= 318 460
imp 5203 83
all 5204
imp 5205 83
+ 5185 20
= 5207 460
imp 5208 83
imp 5206 5209
imp 5210 83
imp 4680 4734
imp 5211 5212
= 296 4342
imp 5214 83
all 5215
imp 5216 83
* 460 297
+ 5218 101
= 5219 4342
imp 5220 83
imp 5217 5221
imp 5222 83
imp 1034 83
imp 2712 5224
imp 5225 83
imp 4706 5226
imp 5223 5227
all 5228
* 4342 460
+ 5230 20
= 5231 4471
imp 5232 83
imp 4717 5233
imp 5234 83
= 460 8
imp 5236 341
imp 5237 83
imp 4732 5238
imp 5235 5239
all 5240
all 5241
spec 4764 101 4781
spec 5242 8 5243
spec 5229 0 5244
spec 5213 20 5245
mp 5202 5246 500
mp 4648 5247 500
mp 5191 500 500
intro 5249
intro 5250
mp 5193 5248 5251
intro 5252
dne 5253
subst 5190 8 20 5254 500
intro 5255
mp 4648 5256 4797
mp 328 500 5257
intro 5258
gen 5259
mp 4641 500 5260
intro 5261
dne 5262
intro 5263
mp 4642 5264 4811
intro 5265
mp 4636 5266 4819
intro 5267
mp 4032 4833 500
mp 4645 5268 5269
intro 5270
mp 258 500 500
intro 5272
intro 5273
mp 260 500 5274
intro 5275
dne 5276
mp 258 5271 5277
intro 5278
mp 255 500 500
intro 5280
intro 5281
mp 260 500 5282
intro 5283
dne 5284
mp 255 5279 5285
intro 5286
mp 261 5287 500
mp 5184 500 5288
intro 5289
gen 5290
mp 263 5180 5291
intro 5292
dne 5293
intro 5294
intro 5295
intro 5296
gen 5297
gen 5298
gen 5299
gen 5300
mp 373 5173 5301
intro 5302
= 297 173
imp 5304 83
all 5305
spec 201 116 500
= 196 208
imp 5308 83
all 5309
imp 5310 83
= 196 295
imp 5312 83
all 5313
imp 5314 83
= 296 8
imp 5316 83
all 5317
imp 5318 83
imp 5319 200
imp 5315 5320
spec 2974 148 2975
spec 5321 116 5322
imp 91 206
spec 155 1 500
spec 5324 20 5325
mp 3054 5326 4890
mp 5311 5323 5327
intro 4795
intro 5329
mp 327 500 5330
intro 5331
dne 5332
mp 322 5328 5333
mp 5001 5307 5334
= 116 20
imp 339 83
imp 5336 5337
imp 5338 83
= 296 9
imp 5340 83
all 5341
imp 5342 83
* 173 116
+ 5344 101
= 5345 460
imp 5346 83
imp 5343 5347
imp 5348 83
* 173 20
+ 5350 8
= 5351 460
imp 5352 83
imp 153 5353
imp 5354 83
= 102 297
imp 5356 83
all 5357
imp 5358 83
= 4497 8
imp 5360 83
all 5361
imp 5362 83
= 11 460
imp 5364 83
all 5365
imp 5366 83
imp 5367 4707
imp 5363 5368
spec 194 116 500
spec 5369 20 5370
= 318 148
imp 5372 83
all 5373
imp 5374 83
* 9 101
+ 5376 20
= 5377 4342
+ 58 116
= 5379 4342
= 11 116
imp 5381 83
all 5382
imp 5383 83
imp 5380 5384
imp 5378 5385
imp 5375 5386
= 296 208
imp 5388 83
all 5389
imp 5390 83
* 148 8
+ 5392 101
= 5393 4471
* 148 0
+ 5395 297
= 5396 4471
imp 5397 184
imp 5394 5398
imp 5391 5399
all 5400
= 4660 295
imp 5402 83
all 5403
imp 5404 83
* 208 8
+ 5406 116
= 5407 4739
+ 213 20
= 5409 4739
imp 5410 184
imp 5408 5411
imp 5405 5412
all 5413
all 5414
= 304 4765
= 307 4765
imp 5417 184
imp 5416 5418
imp 302 5419
all 5420
all 5421
all 5422
v n11
= 304 5424
= 307 5424
imp 5426 184
imp 5425 5427
imp 302 5428
all 5429
all 5430
all 5431
all 5432
spec 316 460 500
spec 5433 0 5434
spec 5423 8 5435
spec 5415 101 5436
spec 5401 20 5437
spec 5387 116 5438
mp 153 5439 500
mp 5352 5440 500
mp 5346 5441 500
mp 3809 5371 5442
= 4660 148
imp 5444 83
all 5445
imp 5446 83
* 9 297
+ 5448 116
= 5449 4342
+ 58 20
= 5451 4342
imp 5452 5367
imp 5450 5453
imp 5447 5454
= 4687 208
imp 5456 83
all 5457
imp 5458 83
+ 5392 297
= 5460 4471
+ 5395 101
= 5462 4471
imp 5463 184
imp 5461 5464
imp 5459 5465
all 5466
s 4342
+ 5468 0
= 5469 295
imp 5470 83
all 5471
imp 5472 83
+ 5406 460
= 5474 4739
imp 5475 5411
imp 5473 5476
all 5477
all 5478
spec 5423 101 5435
spec 5479 8 5480
spec 5467 116 5481
spec 5455 20 5482
mp 5343 5483 500
mp 5346 5484 500
mp 5352 5485 500
mp 5359 5443 5486
mp 5336 500 5487
+ 5344 8
= 5345 5489
= 4523 45
imp 5491 5336
= 4395 16
imp 5493 2712
all 5494
spec 49 101 500
spec 5495 8 5496
spec 5492 5344 5497
= 5449 0
= 4342 0
= 5377 5451
refl 116
law 5502
subst 5014 116 20 5487 5503
refl 5351
law 5505
subst 5501 20 116 5504 5506
= 0 5377
subst 5508 5351 460 500 5506
subst 5500 5351 5489 5507 5509
subst 5499 460 5489 5510 500
mp 5490 5498 5511
mp 339 5488 5512
intro 5513
intro 5514
mp 5352 500 500
intro 5516
intro 5517
mp 5354 500 5518
intro 5519
dne 5520
mp 5352 5515 5521
intro 5522
mp 153 500 500
intro 5524
intro 5525
mp 5354 500 5526
intro 5527
dne 5528
mp 153 5523 5529
intro 5530
+ 5071 20
= 5532 4342
imp 5533 83
imp 3038 5534
imp 5535 83
subst 5536 297 173 500 500
mp 5355 5531 5537
intro 5538
mp 5346 500 500
intro 5540
intro 5541
mp 5348 500 5542
intro 5543
dne 5544
mp 5346 5539 5545
intro 5546
mp 5343 500 500
intro 5548
intro 5549
mp 5348 500 5550
intro 5551
dne 5552
mp 5343 5547 5553
intro 5554
= 4660 8
imp 5556 83
all 5557
imp 5558 83
+ 4369 116
= 5560 4342
imp 5561 83
imp 5559 5562
imp 5563 83
subst 5564 297 173 500 500
mp 5349 5555 5565
mp 5339 500 5566
intro 5567
gen 5568
mp 5306 5335 5569
intro 5570
dne 5571
intro 5572
intro 5573
gen 5574
gen 5575
gen 5576
gen 5577
gen 5578
gen 5579
mp 351 5303 5580
intro 5581
* 298 20
+ 5583 116
s 5584
+ 5585 0
= 5586 5584
imp 5587 83
all 5588
imp 5589 83
spec 161 304 500
* 298 8
+ 5592 101
+ 5593 0
= 5594 5584
imp 5595 83
all 5596
imp 5597 83
= 5586 5593
imp 5599 83
all 5600
imp 5601 83
* 4686 101
+ 5603 297
s 5604
+ 5605 0
* 4686 20
+ 5607 116
= 5606 5608
imp 5609 83
all 5610
imp 5611 83
+ 5608 0
= 5613 8
imp 5614 83
all 5615
imp 5616 83
= 5606 8
imp 5618 83
all 5619
imp 5620 83
imp 5617 5621
imp 5612 5622
* 5468 116
+ 5624 460
s 5625
+ 5626 0
= 5627 20
imp 5628 83
all 5629
imp 5630 83
= 5627 8
imp 5632 83
all 5633
imp 5634 83
imp 97 5635
imp 5631 5636
all 5637
s 304
spec 114 5639 500
spec 5638 307 5640
spec 5623 304 5641
+ 5583 298
+ 5643 0
= 5644 5593
imp 5645 83
all 5646
imp 5647 83
= 5586 5643
imp 5649 83
all 5650
imp 5651 83
+ 5603 4686
= 5606 5653
imp 5654 83
all 5655
imp 5656 83
+ 5653 0
= 5658 8
imp 5659 83
all 5660
imp 5661 83
imp 5662 5621
imp 5657 5663
+ 303 295
spec 5638 5665 5640
spec 5664 307 5666
+ 5583 295
+ 5668 0
= 5669 5643
imp 5670 83
all 5671
imp 5672 83
= 5586 5668
imp 5674 83
all 5675
imp 5676 83
+ 5603 298
= 5606 5678
imp 5679 83
all 5680
imp 5681 83
+ 5678 0
= 5683 8
imp 5684 83
all 5685
imp 5686 83
imp 5687 5621
imp 5682 5688
+ 303 208
spec 5638 5690 5640
spec 5689 5665 5691
= 5639 5690
= 5585 0
imp 5694 5621
spec 99 5639 500
spec 5695 5690 5696
= 0 5668
addS 303 101
law 5699
refl 5690
law 5701
subst 5698 5690 5639 5700 5702
mp 5693 5697 5703
mp 5677 5692 5704
+ 5583 0
= 5706 5583
imp 5707 83
all 5708
imp 5709 83
+ 5603 0
= 5711 5603
imp 5712 83
all 5713
imp 5714 83
+ 5603 8
= 5683 5716
imp 5717 83
all 5718
imp 5719 83
imp 5559 5720
imp 5715 5721
+ 5624 0
= 5723 5624
imp 5724 83
all 5725
imp 5726 83
+ 5624 20
+ 5728 0
+ 5624 8
= 5729 5730
imp 5731 83
all 5732
imp 5733 83
imp 97 5734
imp 5727 5735
all 5736
s 4471
* 5738 297
+ 5739 0
= 5740 101
imp 5741 83
all 5742
imp 5743 83
+ 5739 20
+ 5745 0
= 5746 124
imp 5747 83
all 5748
imp 5749 83
imp 97 5750
imp 5744 5751
all 5752
all 5753
spec 133 303 500
spec 5754 303 5755
spec 5737 208 5756
spec 5722 295 5757
spec 86 303 500
mp 5710 5758 5759
mp 302 5760 500
mp 5673 5705 5761
mp 5652 5667 5762
+ 5592 0
= 5764 5593
imp 5765 83
all 5766
imp 5767 83
= 5644 5592
imp 5769 83
all 5770
imp 5771 83
= 5658 5607
imp 5773 83
all 5774
imp 5775 83
+ 5607 0
= 5777 8
imp 5778 83
all 5779
imp 5780 83
imp 5781 5662
imp 5776 5782
+ 5624 5468
+ 5784 0
= 5785 20
imp 5786 83
all 5787
imp 5788 83
= 5785 8
imp 5790 83
all 5791
imp 5792 83
imp 97 5793
imp 5789 5794
all 5795
spec 114 5665 500
spec 5796 306 5797
spec 5783 307 5798
* 298 148
+ 5800 0
= 5801 5592
imp 5802 83
all 5803
imp 5804 83
= 5644 5800
imp 5806 83
all 5807
imp 5808 83
* 4686 208
= 5658 5810
imp 5811 83
all 5812
imp 5813 83
+ 5810 0
= 5815 8
imp 5816 83
all 5817
imp 5818 83
imp 5819 5662
imp 5814 5820
* 295 9
spec 5796 5822 5797
spec 5821 306 5823
= 5665 5822
= 5643 0
imp 5826 5662
spec 99 5665 500
spec 5827 5822 5828
= 0 5800
mulS 295 8
law 5831
refl 5822
law 5833
subst 5830 5822 5665 5832 5834
mp 5825 5829 5835
mp 5809 5824 5836
= 4660 298
imp 5838 83
all 5839
imp 5840 83
= 4687 4686
imp 5842 83
all 5843
imp 5844 83
* 4686 8
= 5815 5846
imp 5847 83
all 5848
imp 5849 83
imp 3038 5850
imp 5845 5851
= 5469 5468
imp 5853 83
all 5854
imp 5855 83
* 5468 20
+ 5857 0
* 5468 8
= 5858 5859
imp 5860 83
all 5861
imp 5862 83
imp 97 5863
imp 5856 5864
all 5865
+ 5738 0
= 5867 101
imp 5868 83
all 5869
imp 5870 83
* 5738 20
+ 5872 0
= 5873 137
imp 5874 83
all 5875
imp 5876 83
imp 97 5877
imp 5871 5878
all 5879
all 5880
spec 146 295 500
spec 5881 295 5882
spec 5866 9 5883
spec 5852 0 5884
spec 86 295 500
mp 5841 5885 5886
mp 166 5887 500
mp 5805 5837 5888
mp 5772 5799 5889
= 307 307
spec 5766 20 500
refl 307
law 5893
mp 5891 5892 5894
intro 5895
mp 5768 5890 5896
mp 5648 5763 5897
mp 5602 5642 5898
= 307 304
= 5593 0
imp 5901 5617
spec 99 307 500
spec 5902 304 5903
= 0 5584
refl 304
law 5906
subst 5905 304 297 500 5907
subst 5901 297 304 5908 500
mp 5900 5904 5909
mp 5598 5899 5910
mp 5590 5591 5911
intro 5912
mp 166 5913 4333
intro 5914
dne 5915
intro 5916
intro 5917
intro 5918
gen 5919
gen 5920
gen 5921
gen 5922
gen 5923
gen 5924
mp 317 5582 5925
intro 5926
imp 439 83
spec 190 0 500
spec 189 8 5929
imp 110 83
imp 5931 397
spec 186 8 500
spec 5932 0 5933
mp 180 5934 500
mp 184 5930 5935
mp 97 500 1927
intro 5937
mp 5928 5936 5938
intro 5939
gen 5940
gen 5941
mp 294 5927 5942
intro 5943
= 231 116
imp 5945 83
imp 230 5946
imp 5947 83
imp 5948 83
all 5949
imp 5950 83
imp 5951 83
all 5952
imp 5953 83
imp 200 5954
spec 243 8 500
spec 5955 0 5956
spec 4842 0 4843
spec 91 0 500
mp 91 5958 5959
subst 171 1 0 500 1823
mp 171 500 5961
intro 5962
mp 4840 5960 5963
mp 200 5957 5964
imp 4942 83
imp 4822 171
imp 338 83
all 5968
imp 5969 83
imp 4032 5970
imp 5971 83
imp 5967 5972
imp 5973 83
imp 5974 83
all 5975
imp 5976 83
spec 5975 8 500
imp 261 5116
imp 338 5013
all 5980
imp 5126 5041
all 5982
all 5983
spec 272 101 500
spec 5984 20 5985
spec 5981 8 5986
spec 5979 0 5987
mp 235 5988 500
mp 268 5978 5989
intro 5990
mp 5977 500 5991
intro 5992
gen 5993
mp 237 500 5994
intro 5995
dne 5996
mp 5966 500 5997
intro 5998
gen 5999
mp 240 5965 6000
intro 6001
dne 6002
mp 285 500 6003
intro 6004
imp 171 1817
* 8 1
+ 6007 0
= 6008 20
imp 6009 83
imp 291 6010
imp 6011 83
imp 6012 83
all 6013
imp 6014 83
imp 200 6015
imp 6016 83
imp 6006 6017
imp 6018 83
spec 283 1 500
intro 1823
mp 6006 500 6021
imp 200 4840
spec 169 1 500
spec 6023 0 6024
mp 200 6025 500
subst 439 0 1 500 1925
mp 1459 6026 6027
intro 6028
dne 6029
intro 6030
mp 6016 6022 6031
intro 6032
mp 6019 6020 6033
intro 6034
mp 285 500 6035
intro 6036
mp 172 6005 6037
intro 6038
dne 6039
gen 6040
gen 6041
mp 287 5944 6042
intro 6043
spec 6023 20 6024
spec 4071 20 4072
spec 5324 0 5325
mp 91 6047 5959
mp 206 6046 6048
mp 230 500 500
intro 6050
intro 6051
mp 234 500 6052
intro 6053
dne 6054
mp 230 6049 6055
mp 251 6045 6056
refl 20
law 6058
subst 352 20 1 500 6059
mp 4887 6057 6060
intro 6061
dne 6062
intro 6063
mp 247 500 6064
spec 262 0 500
mp 235 6066 500
intro 6067
intro 6068
mp 265 6065 6069
intro 6070
intro 6071
gen 6072
gen 6073
gen 6074
gen 6075
mp 273 6044 6076
intro 6077
spec 201 0 500
mp 200 6079 500
imp 4936 83
all 6081
imp 6082 83
imp 4949 83
all 6084
imp 6085 83
subst 380 8 173 500 3453
= 10 148
imp 6088 83
all 6089
imp 6090 83
+ 5395 8
= 6092 116
imp 6093 83
all 6094
imp 6095 83
imp 6096 83
imp 6091 6097
imp 6098 83
imp 6099 83
all 6100
spec 225 0 500
spec 224 20 6102
= 10 295
imp 6104 83
all 6105
imp 6106 83
+ 5406 0
= 6108 297
imp 6109 83
imp 6107 6110
imp 6111 83
imp 6112 83
all 6113
imp 6114 83
imp 6115 83
all 6116
imp 6117 83
= 10 298
imp 6119 83
all 6120
imp 6121 83
+ 303 0
= 6123 460
imp 6124 83
imp 6122 6125
imp 6126 83
imp 6127 83
all 6128
imp 6129 83
imp 6130 83
all 6131
imp 6132 83
spec 6131 0 500
= 149 208
imp 6135 83
all 6136
imp 6137 83
imp 6138 6094
imp 6139 83
spec 6113 8 500
mp 6138 500 500
mp 6093 6142 500
intro 6143
mp 6140 6141 6144
intro 6145
mp 6115 6134 6146
intro 6147
mp 6133 500 6148
intro 6149
gen 6150
mp 6095 500 6151
intro 6152
dne 6153
intro 6154
mp 6096 500 500
intro 6156
intro 6157
mp 6098 500 6158
intro 6159
dne 6160
mp 6096 6155 6161
intro 6162
mp 6091 500 500
intro 6164
intro 6165
mp 6098 500 6166
intro 6167
dne 6168
mp 6091 6163 6169
intro 6170
mp 6099 6171 500
mp 6118 500 6172
intro 6173
gen 6174
mp 6101 6103 6175
intro 6176
dne 6177
subst 6086 173 8 6087 6178
mp 6083 500 6179
intro 6180
gen 6181
mp 176 6080 6182
intro 6183
dne 6184
intro 6185
gen 6186
gen 6187
mp 244 6078 6188
intro 6189
= 214 148
imp 6191 83
all 6192
imp 6193 83
imp 6194 83
imp 212 6195
imp 6196 83
imp 6197 83
all 6198
imp 6199 83
imp 224 6200
all 6201
= 6092 1
imp 6203 83
all 6204
imp 6205 83
imp 6206 83
imp 6091 6207
imp 6208 83
imp 6209 83
all 6210
imp 6211 83
ind 224
+ 58 1
= 6214 1
imp 6215 83
all 6216
imp 6217 83
imp 6218 83
imp 206 6219
imp 6220 83
spec 6210 1 500
spec 206 0 500
mp 206 500 6223
* 173 1
+ 6225 1
= 6226 1
spec 6216 1 500
* 9 1
+ 6229 1
= 6230 0
mul0 173
law 6232
add0 6225
law 6234
subst 6231 6225 1 6233 6235
mp 6227 6228 6236
intro 6237
mp 6218 6224 6238
intro 6239
mp 6221 6222 6240
intro 6241
mp 6212 6213 6242
+ 306 8
= 6244 208
imp 6245 83
all 6246
imp 6247 83
imp 6248 83
imp 6107 6249
imp 6250 83
imp 6251 83
all 6252
imp 6253 83
mp 218 500 500
intro 6255
intro 6256
mp 220 500 6257
intro 6258
dne 6259
* 298 0
+ 6261 8
= 6262 295
imp 6263 83
all 6264
imp 6265 83
imp 6266 83
imp 6122 6267
imp 6268 83
imp 6269 83
all 6270
imp 6271 83
= 9 208
imp 6273 83
s 148
+ 6275 0
= 6276 295
imp 6277 83
all 6278
imp 6279 83
+ 306 148
= 6281 208
imp 6282 83
all 6283
imp 6284 83
imp 6285 83
imp 6280 6286
imp 6287 83
spec 6270 9 500
= 149 295
imp 6290 83
all 6291
imp 6292 83
imp 3161 83
s 208
+ 6295 0
= 6296 8
imp 6297 83
all 6298
imp 6299 83
imp 6294 6300
imp 3038 6301
spec 190 9 500
spec 6302 208 6303
mp 6293 6304 500
mp 6274 6305 500
mp 6280 500 6306
+ 213 9
= 6308 148
spec 6283 0 500
+ 303 148
= 6311 0
s 214
+ 303 20
s 6314
= 6315 173
refl 6313
law 6317
subst 6316 214 20 500 6318
addS 213 8
law 6320
subst 6312 6313 148 6319 6321
mp 6309 6310 6322
intro 6323
mp 6285 6307 6324
intro 6325
mp 6288 6289 6326
intro 6327
mp 6272 500 6328
intro 6329
+ 306 1
= 6331 208
imp 6332 83
all 6333
imp 6334 83
imp 6335 83
imp 5315 6336
imp 6337 83
spec 6270 1 500
spec 206 101 500
mp 5315 500 6340
* 208 173
+ 6342 1
= 6343 148
spec 6333 173 500
+ 5822 1
= 6346 0
+ 213 208
= 5665 0
+ 64 0
+ 64 148
= 6350 6351
= 0 295
= 0 148
refl 9
law 6355
subst 6354 9 208 500 6356
refl 208
law 6358
subst 6353 208 9 6357 6359
+ 58 9
refl 6361
law 6362
subst 6352 9 208 6360 6363
subst 6349 6308 148 6322 6364
mulS 208 0
law 6366
add0 6342
law 6368
subst 6347 6342 6348 6367 6369
subst 6347 6348 148 6365 6370
mp 6344 6345 6371
intro 6372
mp 6335 6341 6373
intro 6374
mp 6338 6339 6375
intro 6376
mp 6272 500 6377
intro 6378
mp 6274 6330 6379
intro 6380
dne 6381
mp 6272 500 6382
intro 6383
gen 6384
mp 217 6260 6385
intro 6386
dne 6387
intro 6388
mp 212 500 500
intro 6390
intro 6391
mp 220 500 6392
intro 6393
dne 6394
mp 212 6389 6395
mp 6254 500 6396
intro 6397
gen 6398
mp 223 500 6399
intro 6400
dne 6401
intro 6402
gen 6403
mp 6202 6243 6404
gen 6405
mp 226 6190 6406
intro 6407
gen 6048
mp 207 6408 6409
intro 6410
spec 178 0 500
mp 172 6412 6029
intro 6413
gen 6414
mp 202 6411 6415
intro 6416
= 149 20
imp 6418 83
all 6419
imp 6420 83
spec 161 8 500
= 318 20
imp 6423 83
all 6424
imp 6425 83
imp 97 3038
imp 6426 6427
= 296 20
imp 6429 83
all 6430
imp 6431 83
imp 97 5319
imp 6432 6433
all 6434
spec 114 9 500
spec 6435 0 6436
spec 6428 8 6437
imp 341 3038
imp 110 6439
spec 190 8 500
spec 6440 0 6441
mp 97 6442 500
mp 167 6443 500
mp 166 6438 6444
mp 184 6445 500
mp 6421 6422 6446
intro 6447
dne 6448
intro 6449
intro 6450
gen 6451
gen 6452
mp 195 6417 6453
intro 6454
mp 172 6412 500
= 296 101
imp 6457 83
all 6458
imp 6459 83
spec 6458 0 500
+ 295 8
= 6462 0
= 0 122
refl 124
law 6465
subst 6464 124 20 500 6466
subst 352 20 124 6467 6059
= 6462 117
+ 54 4256
+ 101 173
+ 116 9
= 0 6472
= 6472 0
+ 116 583
= 6475 0
+ 54 2490
= 6477 196
= 117 4523
spec 18 101 500
spec 6479 0 6480
refl 4264
law 6482
subst 6478 102 4256 6481 6483
+ 116 196
+ 54 117
= 6485 6486
+ 297 11
+ 8 3805
= 6488 6489
all 6490
spec 37 101 500
spec 6491 54 6492
spec 6487 0 6493
subst 6476 4264 6470 6484 6494
= 6472 117
refl 6471
law 6497
subst 6496 173 196 4586 6498
subst 6474 4263 6470 6495 6499
subst 6473 6471 6470 6500 6498
= 3431 0
+ 3133 0
= 6503 6486
+ 583 0
+ 54 11
= 6505 6506
all 6507
spec 26 54 500
spec 6508 101 6509
spec 6504 0 6510
subst 6502 4264 6470 6484 6511
= 6462 16
= 295 0
spec 6479 54 6480
= 0 2456
= 2456 0
= 3880 173
add0 101
law 6519
refl 3862
law 6521
subst 6518 3861 101 6520 6522
addS 101 1
law 6524
subst 6517 3862 208 6523 6525
refl 2060
law 6527
subst 6516 2060 208 6526 6528
subst 6514 2060 625 6515 6529
refl 318
law 6531
subst 6513 208 625 6530 6532
subst 6463 3868 6470 6512 6533
subst 6463 6470 6471 6501 6534
subst 6469 173 8 6087 6535
subst 6463 124 20 6468 6536
mp 6423 6461 6537
intro 6538
mp 6460 500 6539
intro 6540
gen 6541
mp 176 6456 6542
intro 6543
dne 6544
mp 6426 500 6545
intro 6546
= 101 102
= 0 3861
refl 2734
law 6550
subst 6549 2734 20 2736 6551
subst 6548 1 0 6027 6552
subst 1034 28 8 500 6553
mp 40 500 6554
intro 6555
dne 6556
mp 6426 500 6557
intro 6558
mp 172 6547 6559
intro 6560
dne 6561
mp 6426 500 6562
intro 6563
gen 6564
mp 96 500 6565
intro 6566
dne 6567
intro 6568
intro 6569
gen 6570
gen 6571
mp 191 6455 6572
intro 6573
= 11 148
imp 6575 83
all 6576
imp 6577 83
imp 480 6578
all 6579
imp 186 6580
all 6581
imp 91 83
imp 6583 2961
all 6584
ind 186
mp 91 500 5959
intro 6587
dne 6588
intro 6589
gen 6590
mp 6585 6586 6591
= 28 208
imp 6593 83
all 6594
imp 6595 83
= 11 295
imp 6597 83
all 6598
imp 6599 83
spec 155 0 500
spec 154 20 6601
= 117 8
imp 6603 83
all 6604
imp 6605 83
imp 6606 83
imp 6607 5384
spec 6608 0 500
imp 6606 5343
spec 155 20 500
spec 6610 0 6611
mp 110 6612 500
subst 5319 173 8 6087 6613
mp 6426 500 6614
intro 6615
mp 5931 6609 6616
mp 397 6602 6617
subst 6600 173 8 6087 6618
mp 6596 500 6619
intro 6620
gen 6621
mp 176 6456 6622
intro 6623
dne 6624
mp 6578 500 6625
intro 6626
= 11 208
imp 6628 83
all 6629
imp 6630 83
spec 91 9 500
subst 6631 1 0 6027 6632
mp 6578 500 6633
intro 6634
mp 172 6627 6635
intro 6636
dne 6637
intro 6638
gen 6639
intro 6640
gen 6641
mp 6582 6592 6642
mp 187 6574 6643
intro 6644
= 173 1
imp 6646 83
= 9 173
imp 6648 83
all 6649
imp 6650 83
imp 6647 6651
imp 178 6652
all 6653
imp 1817 83
= 1 173
imp 6656 83
all 6657
imp 6658 83
imp 6655 6659
ind 178
mp 1817 500 1823
intro 6662
dne 6663
intro 6664
mp 6660 6661 6665
= 173 173
spec 6649 0 500
mp 6667 6668 4081
intro 6669
intro 6670
intro 6671
gen 6672
mp 6654 6666 6673
mp 179 6645 6674
intro 6675
mp 166 6438 500
subst 380 8 0 500 3453
mp 439 2502 6678
mp 184 6677 6679
mp 6421 6422 6680
intro 6681
intro 6682
gen 6683
gen 6684
mp 170 6676 6685
intro 6686
nz 0
law 6688
+ 8 173
= 6690 1095
+ 0 9
= 6692 2
= 9 1
imp 6693 6694
+ 0 148
= 6696 16
= 148 8
imp 6697 6698
all 6699
spec 49 173 500
spec 6700 1 6701
spec 6695 8 6702
+ 20 9
= 6704 0
+ 148 8
= 6706 0
= 0 2734
refl 1095
law 6709
subst 6708 1095 8 1097 6710
subst 6707 8 1095 6711 500
+ 54 16
= 0 6706
= 1853 0
+ 54 21
= 6716 196
spec 5080 0 5081
refl 6506
law 6719
subst 6717 11 16 6718 6720
+ 54 28
= 3852 6722
spec 6508 8 6509
spec 6723 0 6724
subst 6715 6506 6713 6721 6725
= 6706 16
spec 5080 54 5081
= 0 1976
= 3845 173
refl 3893
law 6731
subst 6730 1095 8 1097 6732
addS 8 1
law 6734
subst 3615 3893 9 6733 6735
refl 1962
law 6737
subst 6729 1962 9 6736 6738
subst 3161 1962 583 6728 6739
refl 10
law 6741
subst 6727 9 583 6740 6742
subst 6707 6505 6713 6726 6743
subst 6714 10 6713 6744 6742
+ 8 196
+ 20 583
= 6747 0
+ 20 196
= 6749 6722
+ 101 11
+ 8 102
= 6751 6752
all 6753
spec 37 8 500
spec 6754 54 6755
spec 6750 0 6756
subst 6748 6506 6713 6721 6757
= 6704 28
refl 6690
law 6760
subst 6759 173 196 4586 6761
subst 6705 6746 6713 6758 6762
subst 6705 6713 10 6745 6763
subst 6705 10 1095 6712 6764
mp 6691 6703 6765
mp 6646 6689 6766
mp 83 500 6767
intro 6768
gen 6769
mp 159 500 6770
intro 6771
dne 6772
intro 6773
gen 6774
mp 162 6687 6775
intro 6776
spec 5373 0 500
+ 208 8
= 6779 173
= 0 124
refl 28
law 6782
subst 6781 28 8 500 6783
subst 380 8 28 6784 3453
= 6779 0
+ 54 45
s 28
s 124
= 0 6789
= 6789 0
+ 45 54
+ 8 101
+ 6793 54
= 6794 0
+ 0 604
= 6746 6506
spec 37 0 500
spec 36 54 6798
spec 6797 20 6799
+ 0 1976
+ 8 2060
= 6802 11
refl 6801
law 6804
subst 6803 1976 604 4259 6805
+ 6793 0
= 6807 6752
spec 26 0 500
spec 25 20 6809
spec 6808 54 6810
subst 6795 6801 6796 6806 6811
subst 6795 6796 6787 6800 6812
s 45
= 0 6794
+ 45 1
s 6816
+ 6793 1
s 6818
= 6819 173
add0 45
law 6821
refl 6817
law 6823
subst 6820 6816 45 6822 6824
addS 45 1
law 6826
subst 6795 6817 6814 6825 6827
refl 6792
law 6829
subst 6815 6792 6814 6828 6830
= 6789 173
spec 4257 0 4258
refl 6788
law 6834
subst 6832 28 45 6833 6835
subst 6791 6814 6792 6831 6836
subst 6791 6792 6787 6813 6837
subst 6790 6788 6787 6838 6835
= 1866 0
+ 54 124
= 6841 196
refl 6722
law 6843
subst 6842 28 45 6833 6844
= 3868 4264
spec 6508 20 6509
spec 6846 0 6847
subst 6840 6722 6787 6845 6848
= 6779 16
= 0 2060
= 2060 0
= 3862 173
refl 3845
law 6854
subst 6853 2734 20 2736 6855
addS 20 1
law 6857
subst 6852 3845 148 6856 6858
refl 1976
law 6860
subst 6851 1976 148 6859 6861
subst 3165 1976 604 4259 6862
refl 149
law 6864
subst 6850 148 604 6863 6865
subst 6786 3852 6787 6849 6866
subst 6786 6787 6788 6839 6867
subst 6780 28 8 6785 6868
mp 150 6778 6869
intro 6870
mp 5375 500 6871
intro 6872
gen 6873
mp 96 500 6874
intro 6875
dne 6876
intro 6877
gen 6878
gen 6879
mp 156 6777 6880
intro 6881
* 297 101
+ 6883 0
= 6884 135
imp 6885 83
all 6886
imp 6887 83
* 460 116
+ 6889 0
= 6890 6883
imp 6891 83
all 6892
imp 6893 83
* 8 101
+ 6895 4637
+ 6883 6896
= 6897 135
spec 6892 6896 500
* 20 116
+ 6900 64
+ 6889 6901
= 6902 5071
+ 297 8
+ 460 20
= 0 6905
refl 6904
law 6907
subst 6906 6904 116 500 6908
subst 5014 116 6904 6909 5503
* 6905 8
+ 6900 6911
+ 6889 6912
* 6905 0
= 6913 6914
= 0 2490
refl 102
law 6917
subst 6916 102 20 500 6918
subst 352 20 102 6919 6059
= 6913 0
* 101 297
+ 6895 6922
+ 4369 6923
+ 64 6924
* 6904 102
* 6905 2490
= 0 6927
= 6927 0
+ 8 297
* 6930 4256
+ 20 460
+ 8 116
* 6932 6933
= 6934 0
+ 64 6895
+ 4369 6922
+ 6936 6937
* 8 20
+ 6939 6900
* 116 460
+ 4376 6941
+ 6940 6942
= 6943 0
+ 6895 6937
+ 64 6945
+ 6900 6942
+ 6939 6947
+ 6939 0
= 6948 6949
+ 6900 4415
+ 6900 0
+ 4376 6952
= 6951 6953
+ 6922 11
+ 6922 0
+ 8 6956
= 6955 6957
all 6958
spec 37 6895 500
spec 6959 4369 6960
spec 6954 6922 6961
refl 6946
law 6963
subst 6950 6945 6924 6962 6964
+ 6940 0
+ 6939 6952
= 6966 6967
* 20 101
+ 6969 8
+ 6970 0
+ 6969 11
= 6971 6972
all 6973
spec 26 64 500
spec 6974 6895 6975
spec 6968 6937 6976
subst 6944 6946 6925 6965 6977
* 8 4256
* 297 4256
+ 6979 6980
* 20 6933
* 460 6933
+ 6982 6983
= 6984 0
+ 6936 6980
+ 6940 6983
= 6987 6966
= 6983 0
+ 467 6883
+ 4345 6889
= 6991 0
+ 4369 6883
+ 4376 6889
= 6994 4415
spec 4427 101 4428
refl 6993
law 6997
subst 6995 6883 6922 6996 6998
+ 0 6889
= 6991 7000
refl 6990
law 7002
subst 7001 467 4369 4429 7003
subst 6992 6993 6937 6999 7004
* 460 11
+ 4345 465
= 7006 7007
* 4342 11
+ 4343 4417
= 7009 7010
all 7011
spec 74 297 500
spec 7012 0 7013
spec 7008 101 7014
subst 6989 6990 6937 7005 7015
refl 6986
law 7017
subst 6988 6980 6937 7016 7018
+ 0 6983
= 6984 7020
= 6982 0
+ 59 6895
+ 69 6900
+ 0 6900
= 7024 7025
= 70 5066
spec 66 8 500
spec 7027 0 7028
refl 7023
law 7030
subst 7026 59 64 7029 7031
* 101 11
+ 137 354
= 7033 7034
all 7035
spec 74 8 500
spec 7036 0 7037
spec 72 101 7038
subst 7022 7023 6936 7032 7039
refl 6981
law 7041
subst 7021 6979 6936 7040 7042
subst 6985 6986 6938 7019 7043
* 6932 0
+ 70 465
= 7045 7046
* 124 0
+ 354 59
= 7048 7049
all 7050
spec 80 8 500
spec 7051 297 7052
spec 7047 4256 7053
subst 6935 6981 6938 7044 7054
subst 6935 6938 6925 6978 7055
* 6930 102
* 6932 2490
= 7058 7045
refl 7057
law 7060
subst 7059 102 4256 6481 7061
* 0 2490
= 6927 7063
+ 0 460
= 4497 7065
spec 18 297 500
spec 7066 8 7067
refl 6926
law 7069
subst 7064 6904 6930 7068 7070
subst 6929 7057 6931 7062 7071
subst 6929 6931 6925 7056 7072
subst 6928 6926 6925 7073 7070
+ 4369 6895
+ 64 7075
+ 6922 7076
+ 4376 6900
+ 6939 7078
+ 6941 7079
= 7080 0
+ 6922 7075
+ 64 7082
+ 6941 7078
+ 6939 7084
= 7085 6949
= 7084 0
+ 6922 6895
+ 4369 7088
+ 6941 6900
+ 4376 7090
= 7091 4415
+ 6941 0
+ 0 6941
= 7093 7094
spec 18 6922 500
spec 7095 6895 7096
refl 7089
law 7098
subst 7092 7088 6923 7097 7099
+ 6941 4415
+ 4376 7093
= 7101 7102
* 297 4342
+ 7104 11
+ 7104 0
+ 8 7106
= 7105 7107
all 7108
spec 37 6922 500
spec 7109 4369 7110
spec 7103 6895 7111
subst 7087 7089 6924 7100 7112
refl 7083
law 7114
subst 7086 7082 6924 7113 7115
+ 6941 6949
+ 6939 7093
= 7117 7118
spec 7109 64 7110
spec 7119 7075 7120
subst 7081 7083 6925 7116 7121
* 6904 0
+ 6895 7123
+ 6922 7124
+ 6941 6912
= 7126 7093
= 6912 0
+ 64 4369
+ 6895 7129
+ 6939 4376
+ 6900 7131
= 7132 0
+ 6895 4369
+ 64 7134
+ 6900 4376
+ 6939 7136
= 7137 6949
= 6952 7025
spec 18 6895 500
spec 7139 4369 7140
refl 7135
law 7142
subst 7138 7134 7075 7141 7143
+ 6900 6949
= 7145 6967
spec 6959 64 6960
spec 7146 4369 7147
subst 7133 7135 7076 7144 7148
= 6912 6952
= 6911 0
* 6930 0
* 6932 8
= 7153 0
+ 59 467
+ 69 4345
= 7156 0
+ 64 467
+ 6939 4345
= 7159 6949
refl 7158
law 7161
subst 7160 467 4369 4429 7162
+ 0 4345
= 7156 7164
refl 7155
law 7166
subst 7165 59 64 7029 7167
subst 7157 7158 7129 7163 7168
spec 7047 0 7053
subst 7154 7155 7129 7169 7170
= 6911 64
refl 7123
law 7173
subst 7172 6904 6930 7068 7174
subst 7151 7152 7129 7171 7175
refl 7124
law 7177
subst 7150 7123 7129 7176 7178
subst 7128 7130 7076 7149 7179
refl 7125
law 7181
subst 7127 7124 7076 7180 7182
+ 0 6912
= 6913 7184
+ 6883 7124
refl 7186
law 7187
subst 7185 6883 6922 6996 7188
subst 6921 7125 7077 7183 7189
subst 6921 7077 6925 7122 7190
subst 6921 6925 6926 7074 7191
subst 6915 102 20 6920 7192
subst 6903 6904 116 6910 7193
mp 6898 6899 7194
intro 7195
mp 6894 500 7196
intro 7197
gen 7198
mp 105 500 7199
intro 7200
dne 7201
mp 6888 500 7202
intro 7203
gen 7204
mp 120 500 7205
intro 7206
dne 7207
intro 7208
intro 7209
gen 7210
gen 7211
gen 7212
gen 7213
mp 147 6882 7214
intro 7215
+ 297 101
+ 7217 0
= 7218 122
imp 7219 83
all 7220
imp 7221 83
+ 460 116
+ 7223 0
= 7224 7217
imp 7225 83
all 7226
imp 7227 83
+ 7217 11
= 7229 122
spec 7226 11 500
+ 7223 21
= 7232 4256
+ 6905 0
= 7232 7234
= 7232 0
+ 101 297
+ 8 7237
+ 0 7238
+ 6904 102
+ 6905 2490
= 0 7241
= 7241 0
+ 6930 4256
+ 6932 6933
= 7245 0
+ 0 7237
+ 8 7247
spec 6754 0 6755
spec 35 7237 7249
+ 297 4256
+ 8 7251
+ 460 6933
+ 20 7253
= 7254 28
= 7253 0
+ 0 7217
+ 8 7223
= 7258 11
spec 7066 101 7067
refl 7257
law 7261
subst 7259 7217 7237 7260 7262
+ 4342 11
+ 8 4447
= 7264 7265
all 7266
spec 37 297 500
spec 7267 0 7268
spec 4499 101 7269
subst 7256 7257 7247 7263 7270
refl 7252
law 7272
subst 7255 7251 7247 7271 7273
+ 6932 0
+ 20 4497
= 7275 7276
+ 124 0
= 7278 6751
all 7279
spec 26 8 500
spec 7280 297 7281
spec 7277 4256 7282
subst 7246 7252 7248 7274 7283
subst 7246 7248 7239 7250 7284
+ 6930 102
+ 6932 2490
= 7287 7275
refl 7286
law 7289
subst 7288 102 4256 6481 7290
+ 0 2490
= 7241 7292
refl 7240
law 7294
subst 7293 6904 6930 7068 7295
subst 7243 7286 7244 7291 7296
subst 7243 7244 7239 7285 7297
subst 7242 7240 7239 7298 7295
+ 7237 16
+ 116 460
+ 7301 593
= 7302 0
+ 0 6930
+ 101 7304
+ 8 6932
+ 116 7306
= 7307 0
+ 101 6930
+ 0 7309
+ 116 6932
+ 8 7311
= 7312 11
+ 116 28
+ 20 117
= 7314 7315
spec 6491 8 6492
spec 7316 297 7317
refl 7310
law 7319
subst 7313 7309 7238 7318 7320
spec 6491 0 6492
spec 4268 6930 7322
subst 7308 7310 7239 7321 7323
+ 297 16
+ 101 7325
+ 460 593
+ 116 7327
= 7328 117
= 7327 0
+ 0 6904
+ 8 6905
= 7332 11
refl 7331
law 7334
subst 7333 6904 6930 7068 7335
spec 4499 8 7269
subst 7330 7331 7304 7336 7337
refl 7326
law 7339
subst 7329 7325 7304 7338 7340
+ 7301 0
+ 116 4497
= 7342 7343
+ 6904 0
= 7345 6488
all 7346
spec 26 101 500
spec 7347 297 7348
spec 7344 16 7349
subst 7303 7326 7305 7341 7350
subst 7303 7305 7239 7324 7351
+ 7237 11
+ 7301 21
= 7354 7342
refl 7353
law 7356
subst 7355 11 16 6718 7357
+ 0 21
= 7232 7359
refl 7229
law 7361
subst 7360 7217 7237 7260 7362
subst 7236 7353 7300 7358 7363
subst 7236 7300 7239 7352 7364
subst 7236 7239 7240 7299 7365
subst 7235 102 20 6920 7366
subst 7233 6904 116 6910 7367
mp 7230 7231 7368
intro 7369
mp 7228 500 7370
intro 7371
gen 7372
mp 105 500 7373
intro 7374
dne 7375
mp 7222 500 7376
intro 7377
gen 7378
mp 120 500 7379
intro 7380
dne 7381
intro 7382
intro 7383
gen 7384
gen 7385
gen 7386
gen 7387
mp 134 7216 7388
intro 7389
= 117 20
imp 7391 83
all 7392
imp 7393 83
= 4266 20
spec 3807 11 500
+ 297 21
= 7397 0
= 7397 16
= 0 2713
refl 2490
law 7401
subst 7400 2490 101 500 7402
refl 101
law 7404
subst 4980 101 2490 7403 7405
+ 0 6933
+ 2490 0
+ 2713 8
= 0 7409
= 7409 0
+ 6933 0
+ 20 297
+ 7413 8
= 7414 0
+ 8 4523
spec 35 116 7249
+ 20 6904
= 7418 28
spec 4396 0 4397
refl 4267
law 7421
subst 7419 117 4523 7420 7422
+ 7413 0
+ 20 3805
= 7424 7425
spec 7280 116 7281
spec 7426 0 7427
subst 7415 4267 7416 7423 7428
subst 7415 7416 7407 7417 7429
= 7409 16
spec 4396 8 4397
refl 7408
law 7433
subst 7431 2490 6933 7432 7434
subst 7411 7412 7407 7430 7435
subst 7410 7408 7407 7436 7434
+ 116 16
+ 297 593
= 7439 0
+ 8 2713
= 7441 11
refl 7292
law 7443
subst 7442 2490 6933 7432 7444
spec 4500 0 4501
spec 6490 8 7446
subst 7440 7292 7407 7445 7447
= 7397 3805
refl 4266
law 7450
subst 7449 11 16 6718 7451
subst 7398 7438 7407 7448 7452
subst 7398 7407 7408 7437 7453
subst 7399 2490 101 7406 7454
subst 7398 102 20 6920 7455
mp 7395 7396 7456
intro 7457
mp 3809 500 7458
intro 7459
gen 7460
mp 105 500 7461
intro 7462
dne 7463
mp 7394 500 7464
intro 7465
gen 7466
mp 105 500 7467
intro 7468
dne 7469
intro 7470
intro 7471
gen 7472
gen 7473
gen 7474
mp 115 7390 7475
intro 7476
= 1095 0
spec 95 1 500
subst 3963 8 0 500 1097
mp 7478 7479 7480
intro 7481
intro 7482
gen 7483
gen 7484
mp 100 7477 7485
intro 7486
spec 89 0 500
mp 6 7488 4558
intro 7489
gen 7490
mp 92 7487 7491
intro 7492
spec 84 1 500
mp 3 7494 1046
intro 7495
gen 7496
mp 87 7493 7497
intro 7498
* 443 8
= 7500 0
* 0 21
* 8 443
= 7503 0
+ 5066 64
+ 6895 6939
= 7506 0
+ 70 64
+ 137 6939
= 7509 4358
spec 66 0 500
spec 65 8 7511
refl 7508
law 7513
subst 7510 64 59 7512 7514
+ 0 6939
= 7506 7516
spec 65 20 7511
refl 7505
law 7519
subst 7517 5066 70 7518 7520
subst 7507 7508 77 7515 7521
* 8 102
+ 6895 59
= 7523 7524
spec 74 0 500
spec 73 20 7526
spec 7525 8 7527
subst 7504 7505 77 7522 7528
* 443 0
* 0 443
= 7530 7531
spec 66 21 500
spec 7532 0 7533
subst 7501 7502 77 7529 7534
gen 7535
gen 7536
gen 7537
mp 81 7499 7538
intro 7539
* 20 6690
* 20 173
+ 69 7542
= 7541 7543
imp 72 7544
all 7545
* 8 2
+ 59 6007
= 7547 7548
ind 72
* 20 1095
= 7551 0
= 69 0
+ 59 1
+ 69 1
= 7555 231
* 20 1
= 0 7557
mul0 8
law 7559
refl 6007
law 7561
subst 7558 6007 1 7560 7562
refl 7554
law 7564
subst 7556 1 6007 7563 7565
= 0 7555
add0 59
law 7568
subst 7567 7554 59 7569 7565
subst 7553 7554 7548 7566 7570
= 7551 70
refl 7547
law 7573
subst 7572 2 0 1046 7574
subst 7552 59 7548 7571 7575
mp 7549 7550 7576
* 101 6704
= 7578 0
* 20 12
s 21
* 101 7581
= 7582 0
+ 68 20
* 101 21
+ 7585 101
= 7586 0
+ 71 20
+ 256 137
+ 7589 101
= 7590 0
+ 70 20
+ 69 7592
+ 137 101
+ 256 7594
= 7595 257
* 101 9
= 0 7597
mulS 20 0
law 7599
refl 7542
law 7601
subst 7598 7542 7592 7600 7602
refl 7593
law 7604
subst 7596 7592 7542 7603 7605
+ 7589 0
+ 256 4358
= 7607 7608
+ 5198 0
+ 323 11
= 7610 7611
all 7612
spec 26 69 500
spec 7613 70 7614
spec 7609 20 7615
subst 7591 7593 7543 7606 7616
= 7586 4256
refl 7584
law 7619
subst 7618 68 71 500 7620
subst 7587 7588 7543 7617 7621
mulS 20 11
law 7623
subst 7583 7584 7543 7622 7624
= 7578 354
addS 8 0
law 7627
refl 7541
law 7629
subst 7626 6690 12 7628 7630
subst 7579 7580 7543 7625 7631
intro 7632
gen 7633
mp 7546 7577 7634
gen 7635
gen 7636
mp 75 7540 7637
intro 7638
* 8 173
* 173 8
= 7640 7641
imp 65 7642
all 7643
= 4248 51
ind 65
= 6007 0
= 0 660
refl 51
law 7649
subst 7648 51 1 1116 7650
mul0 0
law 7652
subst 7647 1 51 7651 7653
mp 7645 7646 7654
* 20 9
= 7656 0
+ 59 8
+ 69 20
= 7659 0
+ 64 8
* 9 20
= 0 7662
spec 62 0 500
spec 61 8 7664
refl 7641
law 7666
subst 7663 7641 7661 7665 7667
= 7659 45
refl 7658
law 7670
subst 7669 59 64 500 7671
subst 7660 7661 7641 7668 7672
mulS 8 0
law 7674
subst 7657 7658 7641 7673 7675
intro 7676
gen 7677
mp 7644 7655 7678
gen 7679
mp 67 7639 7680
intro 7681
* 9 173
+ 7640 173
= 7683 7684
imp 61 7685
all 7686
+ 4248 1
= 6225 7688
ind 61
= 6229 0
+ 6007 1
= 0 7692
add0 4248
law 7694
refl 7688
law 7696
subst 7693 7688 4248 7695 7697
= 0 6007
refl 4248
law 7700
subst 7699 4248 1 7653 7701
subst 1459 4248 7688 7698 7702
subst 7691 1 7688 7703 6233
mp 7689 7690 7704
* 148 9
= 7706 0
+ 5392 148
= 7708 0
+ 60 9
+ 69 8
+ 7711 148
= 7712 0
+ 60 8
s 7714
+ 7711 20
s 7716
= 7717 0
+ 7658 0
s 7719
+ 7659 8
s 7721
= 7722 0
+ 7658 173
+ 7659 9
= 7725 6692
= 0 7656
refl 7640
law 7728
subst 7727 7640 7658 7675 7729
refl 7724
law 7731
subst 7726 7658 7640 7730 7732
= 0 7725
addS 7658 0
law 7735
subst 7734 7724 7720 7736 7732
subst 7723 7724 7684 7733 7737
= 7717 173
+ 7711 0
+ 231 8
= 7740 7741
+ 5147 0
+ 257 8
= 7743 7744
all 7745
spec 32 59 500
spec 7746 0 7747
spec 7742 8 7748
refl 7715
law 7750
subst 7739 7714 7719 7749 7751
subst 7718 7720 7684 7738 7752
addS 60 8
law 7754
subst 7713 7715 7684 7753 7755
= 7708 6696
subst 7757 58 60 500 6363
subst 7709 7710 7684 7756 7758
mulS 9 0
law 7760
subst 7707 6361 7684 7759 7761
intro 7762
gen 7763
mp 7687 7705 7764
gen 7765
mp 63 7682 7766
intro 7767
* 54 173
= 7769 173
imp 56 7770
all 7771
* 54 1
= 7773 1
ind 56
mul0 54
law 7776
mp 7774 7775 7777
* 54 9
= 7779 0
+ 55 54
+ 651 54
= 7782 0
s 2670
+ 651 1
s 7785
= 7786 0
s 55
s 651
= 7789 173
refl 7788
law 7791
subst 7790 55 0 500 7792
= 7786 173
add0 55
law 7795
refl 7784
law 7797
subst 7794 2670 55 7796 7798
subst 7787 7788 173 7793 7799
addS 55 1
law 7801
subst 7783 7784 173 7800 7802
mulS 54 0
law 7804
subst 7780 7781 173 7803 7805
intro 7806
gen 7807
mp 7772 7778 7808
mp 57 7768 7809
intro 7810
* 1 173
= 7812 1
imp 52 7813
all 7814
* 1 1
= 7816 1
ind 52
mul0 1
law 7819
mp 7817 7818 7820
* 1 9
= 7822 0
+ 660 1
= 7824 0
add0 51
law 7826
subst 7825 51 1 500 7827
mulS 1 0
law 7829
subst 7823 811 1 7828 7830
intro 7831
gen 7832
mp 7815 7821 7833
mp 53 7811 7834
intro 7835
= 102 28
imp 7837 4646
= 117 11
imp 7839 2398
all 7840
spec 43 20 500
spec 7841 8 7842
spec 7838 0 7843
= 124 0
= 6793 0
spec 17 8 4572
subst 7846 16 11 7847 500
subst 7845 45 11 7848 6833
mp 39 7844 7849
intro 7850
gen 7851
gen 7852
gen 7853
mp 50 7836 7854
intro 7855
+ 20 173
= 7857 6690
imp 7858 40
imp 41 7859
all 7860
= 1095 2
imp 7862 93
ind 41
subst 3963 2 0 1046 500
subst 340 1095 0 7865 6711
intro 7866
mp 7863 7864 7867
= 6788 12
inj 28 11
law 7870
+ 101 9
= 7872 0
subst 7873 6690 12 7628 500
= 0 7872
addS 20 0
law 7876
refl 7857
law 7878
subst 7875 7857 6788 7877 7879
subst 6791 7857 12 7874 7880
mp 7869 7871 7881
mp 39 500 7882
intro 7883
intro 7884
gen 7885
mp 7861 7868 7886
gen 7887
gen 7888
mp 44 7856 7889
intro 7890
+ 101 21
= 7892 0
= 2435 0
+ 20 102
= 1848 7895
spec 7280 20 7281
spec 7896 0 7897
= 2435 16
spec 4257 8 4258
refl 22
law 7901
subst 7899 21 593 7900 7902
subst 7894 1843 34 7898 7903
= 0 2435
+ 101 28
= 1908 7906
= 7408 4266
all 7908
spec 26 20 500
spec 7909 8 7910
spec 7907 0 7911
subst 7905 22 23 7912 7902
subst 7893 22 34 7904 7913
gen 7914
gen 7915
gen 7916
mp 38 7891 7917
intro 7918
+ 20 16
+ 124 20
= 0 7921
spec 7909 0 7910
spec 7279 8 7923
refl 29
law 7925
subst 7922 29 7920 7924 7926
= 7892 102
refl 23
law 7929
subst 7928 11 16 6718 7930
subst 7893 7920 29 7927 7931
subst 7894 23 29 7932 7912
gen 7933
gen 7934
gen 7935
mp 33 7919 7936
intro 7937
+ 21 173
+ 20 6690
= 7939 7940
imp 24 7941
all 7942
+ 11 1
+ 8 2
= 7944 7945
ind 24
+ 21 1
= 7948 0
= 21 28
= 0 1095
refl 2
law 7952
subst 7951 2 0 1046 7953
refl 11
law 7955
subst 7950 0 2 7954 7956
add0 11
law 7958
subst 7949 11 7945 7957 7959
mp 7946 7947 7960
+ 443 9
= 7962 0
s 22
s 2435
= 7965 0
s 23
s 7892
= 7968 0
+ 20 12
+ 101 7581
= 7971 102
= 0 6704
subst 7973 6690 12 7628 6761
refl 7970
law 7975
subst 7972 12 6690 7974 7976
= 0 7971
addS 20 11
law 7979
subst 7978 7970 7967 7980 7976
subst 7969 7970 7940 7977 7981
= 7965 173
refl 7964
law 7984
subst 7983 22 23 500 7985
subst 7966 7967 7940 7982 7986
addS 21 0
law 7988
subst 7963 7964 7940 7987 7989
intro 7990
gen 7991
mp 7943 7961 7992
gen 7993
gen 7994
mp 27 7938 7995
intro 7996
+ 173 8
= 6690 7998
imp 17 7999
all 8000
= 2 5
ind 17
subst 7478 0 5 4619 1046
mp 8002 8003 8004
= 7581 0
s 16
+ 9 20
= 0 8008
spec 14 0 500
spec 13 8 8010
refl 7998
law 8012
subst 8009 7998 8007 8011 8013
= 7581 173
refl 12
law 8016
subst 8015 11 16 500 8017
subst 8006 8007 7998 8014 8018
subst 6705 12 7998 8019 7628
intro 8020
gen 8021
mp 8001 8005 8022
gen 8023
mp 19 7997 8024
intro 8025
+ 9 173
s 6690
= 8027 8028
imp 13 8029
all 8030
+ 173 1
= 8032 4575
ind 13
+ 9 1
= 8035 0
subst 6648 0 2 7954 4081
add0 173
law 8038
subst 8036 173 4575 8037 8039
mp 8033 8034 8040
+ 148 9
= 8042 0
s 10
s 6706
= 8045 0
s 12
s 7581
= 8048 173
refl 8047
law 8050
subst 8049 12 6690 7974 8051
= 8045 173
refl 8044
law 8054
subst 8053 10 12 500 8055
subst 8046 8047 8028 8052 8056
addS 9 0
law 8058
subst 8043 8044 8028 8057 8059
intro 8060
gen 8061
mp 8031 8041 8062
gen 8063
mp 15 8026 8064
intro 8065
+ 1 173
= 8067 173
imp 6 8068
all 8069
ind 6
mp 810 8071 1052
+ 1 9
= 8073 0
= 2008 173
refl 3530
law 8076
subst 8075 5 0 500 8077
addS 1 0
law 8079
subst 8074 3530 173 8078 8080
intro 8081
gen 8082
mp 8070 8072 8083
mp 7 8066 8084
intro 8085
gen 1046
mp 4 8086 8087"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 11 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((n0 + (Nat.succ (Nat.succ 0))) = 0) → (n2 = (Nat.succ 0))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n3 : Nat, (((((n0 + (Nat.succ (Nat.succ 0))) * n3) + n2) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → ((((n2 = n1) → (n1 = (Nat.succ 0))) → (((n1 = (Nat.succ 0)) → (n2 = n1)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 + (Nat.succ (Nat.succ 0))) = 0) → (n2 = (Nat.succ 0))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (n0 + (Nat.succ (Nat.succ 0))))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (n0 + (Nat.succ (Nat.succ 0))))) ∧ (∃ n3 : Nat, ((((n0 + (Nat.succ (Nat.succ 0))) * n3) + n2) = (Nat.succ 0)))))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = (n0 + (Nat.succ (Nat.succ 0))))) → (((n2 = n1) → (n1 = (Nat.succ 0))) ∧ ((n1 = (Nat.succ 0)) → (n2 = n1)))))))) :=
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
