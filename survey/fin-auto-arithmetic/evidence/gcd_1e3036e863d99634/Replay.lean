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
  peanis_table% "v n3
z
s 1
+ 0 2
+ 3 2
= 4 1
v n1
= 6 1
imp 5 7
v n0
+ 2 9
v n4
+ 11 2
+ 12 2
= 10 13
bot
imp 14 15
all 16
imp 17 15
v n2
s 19
+ 20 9
= 21 13
imp 22 15
all 23
imp 24 15
* 13 9
+ 26 19
= 27 1
imp 28 15
all 29
imp 30 15
imp 31 15
imp 25 32
imp 33 15
imp 18 34
imp 35 15
imp 8 36
imp 37 15
= 10 0
imp 39 15
all 40
imp 41 15
= 10 19
imp 42 43
+ 0 9
= 45 2
imp 46 15
all 47
imp 48 15
= 9 1
imp 49 50
imp 51 15
imp 44 52
imp 53 15
s 0
+ 55 9
= 56 12
imp 57 15
all 58
imp 59 15
= 19 6
imp 61 15
s 6
+ 63 9
= 64 0
imp 65 15
all 66
imp 67 15
imp 62 68
imp 60 69
imp 54 70
imp 38 71
all 72
all 73
all 74
all 75"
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
= 28 101
imp 402 83
all 403
imp 404 83
imp 405 181
imp 106 171
imp 407 83
imp 406 408
imp 409 83
imp 410 397
all 411
all 412
all 413
= 8 101
imp 245 415
= 149 101
imp 417 83
all 418
imp 419 83
+ 354 20
= 421 116
imp 422 83
all 423
imp 424 83
imp 425 83
imp 420 426
imp 427 83
imp 251 428
imp 429 83
imp 416 430
imp 431 83
imp 366 93
imp 432 433
all 434
all 435
all 436
all 437
= 382 1
imp 439 83
all 440
imp 441 83
imp 442 83
imp 291 443
imp 444 83
imp 278 445
imp 446 83
imp 274 447
imp 448 83
imp 449 171
all 450
all 451
+ 101 20
= 453 11
imp 340 454
imp 339 455
all 456
all 457
all 458
all 459
= 173 196
all 461
* 1 20
+ 463 0
= 8 464
imp 93 465
all 466
all 467
all 468
v n6
+ 470 297
= 471 20
+ 116 101
= 473 8
* 470 0
+ 475 116
* 297 0
+ 477 101
+ 476 478
= 479 382
imp 474 480
imp 472 481
all 482
all 483
all 484
all 485
all 486
all 487
all 488
= 5 20
imp 490 83
all 491
imp 492 83
imp 493 88
= 28 1
imp 495 83
all 496
imp 497 83
imp 498 171
imp 499 83
imp 494 500
imp 501 83
= 0 8
imp 502 503
all 504
all 505
imp 166 83
imp 507 184
all 508
all 509
+ 116 54
+ 511 54
= 196 512
imp 513 83
all 514
imp 515 83
imp 516 246
+ 101 54
+ 518 54
= 519 1
imp 520 246
= 149 512
imp 522 83
all 523
imp 524 83
* 512 0
+ 526 20
= 527 1
imp 528 83
all 529
imp 530 83
imp 531 83
imp 525 532
imp 533 83
imp 516 534
imp 251 275
= 102 54
imp 537 83
all 538
imp 539 83
imp 540 171
hyp
= 149 116
imp 543 83
all 544
imp 545 83
= 101 20
= 5 101
imp 548 83
all 549
imp 550 83
+ 1 101
= 552 20
imp 551 553
= 102 1
imp 555 83
all 556
imp 557 83
= 101 1
imp 558 559
imp 560 83
imp 554 561
imp 562 83
= 5 116
imp 564 83
all 565
imp 566 83
imp 567 548
= 117 1
imp 569 83
all 570
imp 571 83
imp 572 171
imp 573 83
imp 568 574
imp 575 83
imp 576 352
spec 505 20 542
spec 577 101 578
= 117 20
imp 580 83
all 581
imp 582 83
+ 297 54
+ 584 54
= 196 585
imp 586 83
all 587
imp 588 83
imp 589 83
+ 585 0
= 591 1
imp 592 83
all 593
imp 594 83
+ 1 116
= 102 596
imp 597 83
all 598
imp 599 83
+ 596 0
= 601 101
imp 602 83
all 603
imp 604 83
+ 1 297
+ 606 0
= 607 8
imp 608 83
all 609
imp 610 83
= 11 606
imp 612 83
all 613
imp 614 83
= 596 0
imp 615 616
imp 611 617
spec 194 552 542
spec 618 20 619
= 318 596
imp 621 83
all 622
imp 623 83
imp 624 83
= 296 8
imp 626 83
all 627
imp 628 83
imp 629 83
= 11 116
imp 631 83
all 632
imp 633 83
imp 630 634
spec 509 20 542
spec 635 552 636
= 196 1
imp 638 83
all 639
imp 640 83
spec 161 1 542
+ 470 54
+ 643 54
= 196 644
imp 645 83
all 646
imp 647 83
+ 644 0
= 649 8
imp 650 83
all 651
imp 652 83
imp 653 200
imp 648 654
imp 97 200
imp 278 656
all 657
spec 114 54 542
spec 658 512 659
spec 655 1 660
+ 54 116
+ 54 662
= 663 512
spec 587 662 542
+ 54 297
+ 54 666
= 667 0
* 1 8
* 1 101
* 54 116
s 54
+ 671 672
+ 670 673
+ 463 674
+ 669 675
+ 51 676
= 0 585
= 585 0
+ 671 54
+ 670 680
+ 463 681
+ 669 682
+ 51 683
* 1 116
+ 685 54
+ 670 686
+ 463 687
+ 669 688
+ 51 689
+ 684 690
+ 683 689
= 692 676
+ 1 1
= 694 1
* 54 297
+ 696 54
+ 685 697
+ 670 698
+ 463 699
* 1 297
+ 701 54
+ 685 702
+ 670 703
+ 463 704
+ 700 705
+ 696 672
+ 685 707
+ 670 708
+ 463 709
= 706 710
+ 51 700
+ 51 705
+ 712 713
+ 51 710
= 714 715
imp 711 716
imp 695 717
* 54 470
+ 719 54
+ 701 720
+ 685 721
+ 670 722
* 1 470
+ 724 54
+ 701 725
+ 685 726
+ 670 727
+ 723 728
= 729 8
+ 51 723
+ 51 728
+ 731 732
+ 51 8
= 733 734
imp 730 735
imp 695 736
all 737
= 694 20
v n7
* 54 740
+ 741 54
+ 724 742
+ 701 743
+ 685 744
* 1 740
+ 746 54
+ 724 747
+ 701 748
+ 685 749
+ 745 750
= 751 8
+ 51 745
+ 51 750
+ 753 754
= 755 382
imp 752 756
imp 739 757
all 758
all 759
v n8
* 54 761
+ 762 54
+ 746 763
+ 724 764
+ 701 765
+ 766 101
= 767 8
+ 51 766
+ 51 101
+ 769 770
= 771 382
imp 768 772
imp 739 773
all 774
all 775
all 776
+ 51 116
+ 778 770
= 779 382
imp 474 780
imp 739 781
all 782
all 783
all 784
all 785
= 606 20
+ 778 478
= 788 382
imp 474 789
imp 787 790
all 791
all 792
all 793
all 794
all 795
spec 488 1 542
spec 796 1 797
spec 786 683 798
spec 777 689 799
spec 760 1 800
spec 738 676 801
spec 718 0 802
spec 3 1 542
mp 695 803 804
+ 682 688
= 806 675
+ 699 704
= 808 709
+ 51 699
+ 51 704
+ 810 811
+ 51 709
= 812 813
imp 809 814
imp 695 815
+ 722 727
= 817 8
+ 51 722
+ 51 727
+ 819 820
= 821 734
imp 818 822
imp 695 823
all 824
+ 744 749
= 826 8
+ 51 744
+ 51 749
+ 828 829
= 830 382
imp 827 831
imp 739 832
all 833
all 834
+ 765 101
= 836 8
+ 51 765
+ 838 770
= 839 382
imp 837 840
imp 739 841
all 842
all 843
all 844
spec 786 682 798
spec 845 688 846
spec 835 1 847
spec 825 675 848
spec 816 8 849
mp 695 850 804
+ 681 687
= 852 674
+ 698 703
= 854 708
+ 51 698
+ 51 703
+ 856 857
+ 51 708
= 858 859
imp 855 860
imp 695 861
+ 721 726
= 863 8
+ 51 721
+ 51 726
+ 865 866
= 867 734
imp 864 868
imp 695 869
all 870
+ 743 748
= 872 8
+ 51 743
+ 51 748
+ 874 875
= 876 382
imp 873 877
imp 739 878
all 879
all 880
+ 764 101
= 882 8
+ 51 764
+ 884 770
= 885 382
imp 883 886
imp 739 887
all 888
all 889
all 890
spec 786 681 798
spec 891 687 892
spec 881 1 893
spec 871 674 894
spec 862 20 895
mp 695 896 804
+ 680 686
= 898 673
+ 697 702
= 900 707
+ 51 697
+ 51 702
+ 902 903
+ 51 707
= 904 905
imp 901 906
imp 695 907
+ 720 725
= 909 8
+ 51 720
+ 51 725
+ 911 912
= 913 734
imp 910 914
imp 695 915
all 916
+ 742 747
= 918 8
+ 51 742
+ 51 747
+ 920 921
= 922 382
imp 919 923
imp 739 924
all 925
all 926
+ 763 101
= 928 8
+ 51 763
+ 930 770
= 931 382
imp 929 932
imp 739 933
all 934
all 935
all 936
spec 786 680 798
spec 937 686 938
spec 927 1 939
spec 917 673 940
spec 908 101 941
mp 695 942 804
+ 54 54
= 944 672
+ 54 1
= 946 54
+ 55 54
+ 51 54
+ 948 949
+ 55 672
= 950 951
imp 945 952
imp 947 953
= 944 8
+ 55 8
= 950 956
imp 955 957
imp 947 958
all 959
= 946 20
= 950 382
imp 955 962
imp 961 963
all 964
all 965
+ 54 101
= 967 8
+ 948 770
= 969 382
imp 968 970
imp 961 971
all 972
all 973
all 974
+ 55 116
+ 976 770
= 977 382
imp 474 978
imp 961 979
all 980
all 981
all 982
all 983
= 666 20
+ 976 478
= 986 382
imp 474 987
imp 985 988
all 989
all 990
all 991
all 992
all 993
spec 488 54 542
spec 994 1 995
spec 984 54 996
spec 975 54 997
spec 966 54 998
spec 960 672 999
spec 954 116 1000
spec 3 54 542
mp 947 1001 1002
= 944 0
s 946
= 1005 173
refl 1005
law 1007
subst 1006 946 54 1002 1008
addS 54 1
law 1010
subst 1004 1005 672 1009 1011
mp 945 1003 1012
mp 899 943 1013
mp 853 897 1014
mp 807 851 1015
mp 693 805 1016
= 54 690
= 511 684
+ 669 700
= 584 1020
= 54 0
+ 1020 0
= 585 1023
imp 1022 1024
imp 1021 1025
= 643 8
= 644 11
imp 1022 1028
imp 1027 1029
all 1030
+ 740 54
= 1032 8
+ 1032 20
= 1034 11
imp 340 1035
imp 1033 1036
all 1037
all 1038
spec 459 511 542
spec 1039 54 1040
spec 1031 684 1041
spec 1026 690 1042
= 584 0
+ 671 1
+ 670 1045
+ 463 1046
+ 669 1047
+ 51 1048
+ 1049 690
+ 1048 689
= 1051 683
+ 696 1
+ 685 1053
+ 670 1054
+ 463 1055
+ 1056 705
= 1057 700
+ 51 1056
+ 1059 713
= 1060 712
imp 1058 1061
imp 695 1062
+ 719 1
+ 701 1064
+ 685 1065
+ 670 1066
+ 1067 728
= 1068 8
+ 51 1067
+ 1070 732
= 1071 734
imp 1069 1072
imp 695 1073
all 1074
+ 741 1
+ 724 1076
+ 701 1077
+ 685 1078
+ 1079 750
= 1080 8
+ 51 1079
+ 1082 754
= 1083 382
imp 1081 1084
imp 739 1085
all 1086
all 1087
+ 762 1
+ 746 1089
+ 724 1090
+ 701 1091
+ 1092 101
= 1093 8
+ 51 1092
+ 1095 770
= 1096 382
imp 1094 1097
imp 739 1098
all 1099
all 1100
all 1101
spec 786 1048 798
spec 1102 689 1103
spec 1088 1 1104
spec 1075 683 1105
spec 1063 0 1106
mp 695 1107 804
+ 1047 688
= 1109 682
+ 1055 704
= 1111 699
+ 51 1055
+ 1113 811
= 1114 810
imp 1112 1115
imp 695 1116
+ 1066 727
= 1118 8
+ 51 1066
+ 1120 820
= 1121 734
imp 1119 1122
imp 695 1123
all 1124
+ 1078 749
= 1126 8
+ 51 1078
+ 1128 829
= 1129 382
imp 1127 1130
imp 739 1131
all 1132
all 1133
+ 1091 101
= 1135 8
+ 51 1091
+ 1137 770
= 1138 382
imp 1136 1139
imp 739 1140
all 1141
all 1142
all 1143
spec 786 1047 798
spec 1144 688 1145
spec 1134 1 1146
spec 1125 682 1147
spec 1117 8 1148
mp 695 1149 804
+ 1046 687
= 1151 681
+ 1054 703
= 1153 698
+ 51 1054
+ 1155 857
= 1156 856
imp 1154 1157
imp 695 1158
+ 1065 726
= 1160 8
+ 51 1065
+ 1162 866
= 1163 734
imp 1161 1164
imp 695 1165
all 1166
+ 1077 748
= 1168 8
+ 51 1077
+ 1170 875
= 1171 382
imp 1169 1172
imp 739 1173
all 1174
all 1175
+ 1090 101
= 1177 8
+ 51 1090
+ 1179 770
= 1180 382
imp 1178 1181
imp 739 1182
all 1183
all 1184
all 1185
spec 786 1046 798
spec 1186 687 1187
spec 1176 1 1188
spec 1167 681 1189
spec 1159 20 1190
mp 695 1191 804
+ 1045 686
= 1193 680
+ 1053 702
= 1195 697
+ 51 1053
+ 1197 903
= 1198 902
imp 1196 1199
imp 695 1200
+ 1064 725
= 1202 8
+ 51 1064
+ 1204 912
= 1205 734
imp 1203 1206
imp 695 1207
all 1208
+ 1076 747
= 1210 8
+ 51 1076
+ 1212 921
= 1213 382
imp 1211 1214
imp 739 1215
all 1216
all 1217
+ 1089 101
= 1219 8
+ 51 1089
+ 1221 770
= 1222 382
imp 1220 1223
imp 739 1224
all 1225
all 1226
all 1227
spec 786 1045 798
spec 1228 686 1229
spec 1218 1 1230
spec 1209 680 1231
spec 1201 101 1232
mp 695 1233 804
+ 1 54
= 1235 54
+ 55 1
+ 1237 949
= 1238 948
imp 1236 1239
imp 947 1240
= 1235 8
= 1238 956
imp 1242 1243
imp 947 1244
all 1245
= 1238 382
imp 1242 1247
imp 961 1248
all 1249
all 1250
= 552 8
+ 1237 770
= 1253 382
imp 1252 1254
imp 961 1255
all 1256
all 1257
all 1258
spec 984 1 996
spec 1259 54 1260
spec 1251 54 1261
spec 1246 54 1262
spec 1241 116 1263
mp 947 1264 1002
spec 6 54 542
mp 1236 1265 1266
mp 1194 1234 1267
mp 1152 1192 1268
mp 1110 1150 1269
mp 1052 1108 1270
= 116 1049
+ 669 1056
= 297 1273
+ 1273 0
= 584 1275
imp 1022 1276
imp 1274 1277
= 470 8
= 643 11
imp 1022 1280
imp 1279 1281
all 1282
= 740 8
+ 740 20
= 1285 11
imp 340 1286
imp 1284 1287
all 1288
all 1289
spec 459 116 542
spec 1290 54 1291
spec 1283 1049 1292
spec 1278 690 1293
= 0 1273
= 1273 0
spec 6 116 542
+ 1 1048
+ 1 1056
= 1299 5
= 1056 0
+ 1 1047
+ 1 1055
= 1303 5
= 1055 0
+ 1 1046
+ 1 1054
= 1307 5
= 1054 0
+ 1 1045
+ 1 1053
= 1311 5
= 1053 0
+ 116 1
add0 116
law 1315
= 1053 2
spec 56 116 542
refl 1045
law 1319
subst 1317 671 116 1318 1320
subst 1313 1314 116 1316 1321
refl 1310
law 1323
subst 1312 1045 116 1322 1324
+ 0 1053
= 1054 1326
spec 52 101 542
refl 1046
law 1329
subst 1327 670 1 1328 1330
subst 1309 1310 596 1325 1331
subst 1309 596 116 1297 1332
refl 1306
law 1334
subst 1308 1046 116 1333 1335
+ 0 1054
= 1055 1337
spec 52 20 542
refl 1047
law 1340
subst 1338 463 1 1339 1341
subst 1305 1306 596 1336 1342
subst 1305 596 116 1297 1343
refl 1302
law 1345
subst 1304 1047 116 1344 1346
+ 0 1055
= 1056 1348
spec 52 8 542
refl 1048
law 1351
subst 1349 669 1 1350 1352
subst 1301 1302 596 1347 1353
subst 1301 596 116 1297 1354
refl 1298
law 1356
subst 1300 1048 116 1355 1357
+ 0 1056
= 1273 1359
spec 52 0 542
refl 1049
law 1362
subst 1360 51 1 1361 1363
subst 1296 1298 596 1358 1364
subst 1296 596 116 1297 1365
subst 1295 1049 116 1366 1363
mp 1272 1294 1367
= 54 689
+ 669 0
= 54 1370
imp 1022 1371
spec 468 0 542
spec 467 54 1373
spec 1372 689 1374
= 54 688
= 54 464
imp 1022 1377
+ 670 0
= 8 1379
imp 93 1380
all 1381
spec 468 8 542
spec 1382 54 1383
spec 1378 688 1384
= 54 687
= 54 1379
imp 1022 1387
+ 685 0
= 8 1389
imp 93 1390
all 1391
spec 468 20 542
spec 1392 54 1393
spec 1388 687 1394
= 54 686
= 54 1389
imp 1022 1397
+ 701 0
= 8 1399
imp 93 1400
all 1401
spec 468 101 542
spec 1402 54 1403
spec 1398 686 1404
= 54 54
= 54 1399
imp 1022 1407
+ 724 0
= 8 1409
imp 93 1410
all 1411
spec 468 116 542
spec 1412 54 1413
spec 1408 54 1414
refl 54
law 1416
mp 1406 1415 1417
mp 1396 1405 1418
mp 1386 1395 1419
mp 1376 1385 1420
mp 1369 1375 1421
mp 1018 1368 1422
subst 1044 1050 684 1271 1423
mp 1019 1043 1424
mp 1018 1425 1422
subst 679 691 677 1017 1426
refl 512
law 1428
subst 678 512 677 1427 1429
+ 690 684
+ 689 683
= 1432 676
+ 705 700
= 1434 710
+ 713 712
= 1436 715
imp 1435 1437
imp 695 1438
+ 728 723
= 1440 8
+ 732 731
= 1442 734
imp 1441 1443
imp 695 1444
all 1445
+ 750 745
= 1447 8
+ 754 753
= 1449 382
imp 1448 1450
imp 739 1451
all 1452
all 1453
* 1 761
+ 1455 54
+ 746 1456
+ 724 1457
+ 701 1458
+ 1459 101
= 1460 8
+ 51 1459
+ 1462 770
= 1463 382
imp 1461 1464
imp 739 1465
all 1466
all 1467
all 1468
spec 786 689 798
spec 1469 683 1470
spec 1454 1 1471
spec 1446 676 1472
spec 1439 0 1473
mp 695 1474 804
+ 688 682
= 1476 675
+ 704 699
= 1478 709
+ 811 810
= 1480 813
imp 1479 1481
imp 695 1482
+ 727 722
= 1484 8
+ 820 819
= 1486 734
imp 1485 1487
imp 695 1488
all 1489
+ 749 744
= 1491 8
+ 829 828
= 1493 382
imp 1492 1494
imp 739 1495
all 1496
all 1497
+ 1458 101
= 1499 8
+ 51 1458
+ 1501 770
= 1502 382
imp 1500 1503
imp 739 1504
all 1505
all 1506
all 1507
spec 786 688 798
spec 1508 682 1509
spec 1498 1 1510
spec 1490 675 1511
spec 1483 8 1512
mp 695 1513 804
+ 687 681
= 1515 674
+ 703 698
= 1517 708
+ 857 856
= 1519 859
imp 1518 1520
imp 695 1521
+ 726 721
= 1523 8
+ 866 865
= 1525 734
imp 1524 1526
imp 695 1527
all 1528
+ 748 743
= 1530 8
+ 875 874
= 1532 382
imp 1531 1533
imp 739 1534
all 1535
all 1536
+ 1457 101
= 1538 8
+ 51 1457
+ 1540 770
= 1541 382
imp 1539 1542
imp 739 1543
all 1544
all 1545
all 1546
spec 786 687 798
spec 1547 681 1548
spec 1537 1 1549
spec 1529 674 1550
spec 1522 20 1551
mp 695 1552 804
+ 686 680
= 1554 673
+ 702 697
= 1556 707
+ 903 902
= 1558 905
imp 1557 1559
imp 695 1560
+ 725 720
= 1562 8
+ 912 911
= 1564 734
imp 1563 1565
imp 695 1566
all 1567
+ 747 742
= 1569 8
+ 921 920
= 1571 382
imp 1570 1572
imp 739 1573
all 1574
all 1575
+ 1456 101
= 1577 8
+ 51 1456
+ 1579 770
= 1580 382
imp 1578 1581
imp 739 1582
all 1583
all 1584
all 1585
spec 786 686 798
spec 1586 680 1587
spec 1576 1 1588
spec 1568 673 1589
spec 1561 101 1590
mp 695 1591 804
+ 949 948
= 1593 951
imp 945 1594
imp 1236 1595
= 1593 956
imp 955 1597
imp 1236 1598
all 1599
= 1235 20
= 1593 382
imp 955 1602
imp 1601 1603
all 1604
all 1605
+ 55 101
+ 949 1607
= 1608 382
imp 968 1609
imp 1601 1610
all 1611
all 1612
all 1613
+ 778 1607
= 1615 382
imp 474 1616
imp 1601 1617
all 1618
all 1619
all 1620
all 1621
spec 796 54 797
spec 1622 54 1623
spec 1614 54 1624
spec 1606 54 1625
spec 1600 672 1626
spec 1596 116 1627
mp 1236 1628 1266
mp 945 1629 1012
mp 1555 1592 1630
mp 1516 1553 1631
mp 1477 1514 1632
mp 1433 1475 1633
= 662 684
+ 669 705
= 54 1636
= 666 0
+ 1636 0
= 667 1639
imp 1638 1640
imp 1637 1641
= 54 8
+ 54 470
= 1644 0
+ 54 1644
= 1646 11
imp 1645 1647
imp 1643 1648
all 1649
+ 54 20
= 1651 11
imp 340 1652
imp 1643 1653
all 1654
all 1655
spec 459 54 542
spec 1656 662 1657
spec 1650 690 1658
spec 1642 684 1659
= 946 0
+ 685 1
+ 670 1662
+ 463 1663
+ 669 1664
+ 51 1665
+ 690 1666
+ 689 1665
= 1668 689
+ 701 1
+ 685 1670
+ 670 1671
+ 463 1672
+ 705 1673
= 1674 705
+ 51 1673
+ 713 1676
= 1677 713
imp 1675 1678
imp 695 1679
+ 724 1
+ 701 1681
+ 685 1682
+ 670 1683
+ 728 1684
= 1685 8
+ 51 1684
+ 732 1687
= 1688 734
imp 1686 1689
imp 695 1690
all 1691
+ 746 1
+ 724 1693
+ 701 1694
+ 685 1695
+ 750 1696
= 1697 8
+ 51 1696
+ 754 1699
= 1700 382
imp 1698 1701
imp 739 1702
all 1703
all 1704
spec 1469 1665 1470
spec 1705 1 1706
spec 1692 689 1707
spec 1680 0 1708
mp 695 1709 804
+ 688 1664
= 1711 688
+ 704 1672
= 1713 704
+ 51 1672
+ 811 1715
= 1716 811
imp 1714 1717
imp 695 1718
+ 727 1683
= 1720 8
+ 51 1683
+ 820 1722
= 1723 734
imp 1721 1724
imp 695 1725
all 1726
+ 749 1695
= 1728 8
+ 51 1695
+ 829 1730
= 1731 382
imp 1729 1732
imp 739 1733
all 1734
all 1735
spec 1508 1664 1509
spec 1736 1 1737
spec 1727 688 1738
spec 1719 8 1739
mp 695 1740 804
+ 687 1663
= 1742 687
+ 703 1671
= 1744 703
+ 51 1671
+ 857 1746
= 1747 857
imp 1745 1748
imp 695 1749
+ 726 1682
= 1751 8
+ 51 1682
+ 866 1753
= 1754 734
imp 1752 1755
imp 695 1756
all 1757
+ 748 1694
= 1759 8
+ 51 1694
+ 875 1761
= 1762 382
imp 1760 1763
imp 739 1764
all 1765
all 1766
spec 1547 1663 1548
spec 1767 1 1768
spec 1758 687 1769
spec 1750 20 1770
mp 695 1771 804
+ 686 1662
= 1773 686
+ 702 1670
= 1775 702
+ 51 1670
+ 903 1777
= 1778 903
imp 1776 1779
imp 695 1780
+ 725 1681
= 1782 8
+ 51 1681
+ 912 1784
= 1785 734
imp 1783 1786
imp 695 1787
all 1788
+ 747 1693
= 1790 8
+ 51 1693
+ 921 1792
= 1793 382
imp 1791 1794
imp 739 1795
all 1796
all 1797
spec 1586 1662 1587
spec 1798 1 1799
spec 1789 686 1800
spec 1781 101 1801
mp 695 1802 804
+ 51 1
+ 949 1804
= 1805 949
imp 947 1806
imp 695 1807
= 946 8
= 1805 734
imp 1809 1810
imp 695 1811
all 1812
= 1805 382
imp 1809 1814
imp 739 1815
all 1816
all 1817
+ 949 770
= 1819 382
imp 968 1820
imp 739 1821
all 1822
all 1823
all 1824
spec 786 54 798
spec 1825 1 1826
spec 1818 1 1827
spec 1813 54 1828
spec 1808 116 1829
mp 695 1830 804
mp 947 1831 1002
mp 1774 1803 1832
mp 1743 1772 1833
mp 1712 1741 1834
mp 1669 1710 1835
= 1 1666
= 1 0
= 946 1639
imp 1838 1839
imp 1637 1840
= 946 11
imp 1838 1842
imp 1643 1843
all 1844
spec 1656 1 1657
spec 1845 690 1846
spec 1841 1666 1847
mp 1018 1848 1422
= 1 1665
= 1 1370
imp 1838 1851
spec 467 1 1373
spec 1852 1665 1853
= 1 1664
= 1 464
imp 1838 1856
spec 1382 1 1383
spec 1857 1664 1858
= 1 1663
= 1 1379
imp 1838 1861
spec 1392 1 1393
spec 1862 1663 1863
= 1 1662
= 1 1389
imp 1838 1866
spec 1402 1 1403
spec 1867 1662 1868
= 1 1
= 1 1399
imp 1838 1871
spec 1412 1 1413
spec 1872 1 1873
refl 1
law 1875
mp 1870 1874 1876
mp 1865 1869 1877
mp 1860 1864 1878
mp 1855 1859 1879
mp 1850 1854 1880
mp 1837 1849 1881
subst 1661 1667 690 1836 1882
spec 461 1 542
subst 1022 946 690 1883 1884
mp 1018 1660 1885
+ 690 1049
+ 689 1048
= 1888 683
+ 705 1056
= 1890 700
+ 713 1059
= 1892 712
imp 1891 1893
imp 695 1894
+ 728 1067
= 1896 8
+ 732 1070
= 1898 734
imp 1897 1899
imp 695 1900
all 1901
+ 750 1079
= 1903 8
+ 754 1082
= 1905 382
imp 1904 1906
imp 739 1907
all 1908
all 1909
spec 1469 1048 1470
spec 1910 1 1911
spec 1902 683 1912
spec 1895 0 1913
mp 695 1914 804
+ 688 1047
= 1916 682
+ 704 1055
= 1918 699
+ 811 1113
= 1920 810
imp 1919 1921
imp 695 1922
+ 727 1066
= 1924 8
+ 820 1120
= 1926 734
imp 1925 1927
imp 695 1928
all 1929
+ 749 1078
= 1931 8
+ 829 1128
= 1933 382
imp 1932 1934
imp 739 1935
all 1936
all 1937
spec 1508 1047 1509
spec 1938 1 1939
spec 1930 682 1940
spec 1923 8 1941
mp 695 1942 804
+ 687 1046
= 1944 681
+ 703 1054
= 1946 698
+ 857 1155
= 1948 856
imp 1947 1949
imp 695 1950
+ 726 1065
= 1952 8
+ 866 1162
= 1954 734
imp 1953 1955
imp 695 1956
all 1957
+ 748 1077
= 1959 8
+ 875 1170
= 1961 382
imp 1960 1962
imp 739 1963
all 1964
all 1965
spec 1547 1046 1548
spec 1966 1 1967
spec 1958 681 1968
spec 1951 20 1969
mp 695 1970 804
+ 686 1045
= 1972 680
+ 702 1053
= 1974 697
+ 903 1197
= 1976 902
imp 1975 1977
imp 695 1978
+ 725 1064
= 1980 8
+ 912 1204
= 1982 734
imp 1981 1983
imp 695 1984
all 1985
+ 747 1076
= 1987 8
+ 921 1212
= 1989 382
imp 1988 1990
imp 739 1991
all 1992
all 1993
spec 1586 1045 1587
spec 1994 1 1995
spec 1986 680 1996
spec 1979 101 1997
mp 695 1998 804
+ 949 1237
= 2000 948
imp 947 2001
imp 1236 2002
= 2000 956
imp 1809 2004
imp 1236 2005
all 2006
= 2000 382
imp 1809 2008
imp 1601 2009
all 2010
all 2011
spec 1614 1 1624
spec 2012 54 2013
spec 2007 54 2014
spec 2003 116 2015
mp 1236 2016 1266
mp 947 2017 1002
mp 1973 1999 2018
mp 1945 1971 2019
mp 1917 1943 2020
mp 1889 1915 2021
= 297 0
= 666 1639
imp 2023 2024
imp 1637 2025
= 470 0
= 1644 11
imp 2027 2028
imp 1643 2029
all 2030
spec 1656 116 1657
spec 2031 690 2032
spec 2026 1049 2033
mp 1018 2034 1422
mp 1272 2035 1367
subst 1638 1887 684 2022 2036
mp 1635 1886 2037
subst 668 1431 677 1634 2038
subst 668 677 512 1430 2039
mp 664 665 2040
intro 2041
mp 589 661 2042
mp 595 2043 542
mp 641 642 2044
intro 2045
mp 625 637 2046
mp 605 620 2047
s 596
+ 2049 0
= 2050 101
imp 2051 83
all 2052
imp 2053 83
imp 2054 83
s 606
+ 2056 0
= 2057 8
imp 2058 83
all 2059
imp 2060 83
imp 2061 83
imp 2062 615
spec 509 552 542
spec 2063 20 2064
mp 2055 2065 2046
mp 600 2048 2066
intro 2067
imp 200 83
= 11 1
imp 2070 83
all 2071
imp 2072 83
imp 2069 2073
spec 509 1 542
spec 2074 512 2075
mp 590 2076 542
mp 595 2068 2077
mp 553 542 2078
intro 2079
= 512 1
imp 2081 83
= 196 116
imp 2083 83
all 2084
imp 2085 83
imp 2086 83
= 296 54
imp 2088 83
all 2089
imp 2090 83
+ 54 596
s 2092
+ 2093 0
= 2094 2092
imp 2095 83
all 2096
imp 2097 83
+ 54 552
spec 161 2099 542
+ 295 208
+ 2101 0
= 2102 2092
imp 2103 83
all 2104
imp 2105 83
= 2094 2101
imp 2107 83
all 2108
imp 2109 83
+ 54 606
s 2111
+ 2112 0
+ 298 295
= 2113 2114
imp 2115 83
all 2116
imp 2117 83
+ 2114 0
= 2119 8
imp 2120 83
all 2121
imp 2122 83
= 2113 8
imp 2124 83
all 2125
imp 2126 83
imp 2123 2127
imp 2118 2128
+ 1 470
+ 54 2130
s 2131
+ 2132 0
= 2133 20
imp 2134 83
all 2135
imp 2136 83
= 2133 8
imp 2138 83
all 2139
imp 2140 83
imp 97 2141
imp 2137 2142
all 2143
+ 208 148
s 2099
spec 114 2146 542
spec 2144 2145 2147
spec 2129 2099 2148
+ 2146 20
= 2150 2145
spec 2108 20 542
+ 2093 101
= 2153 0
* 54 20
* 54 101
+ 685 672
+ 2156 2157
+ 2155 2158
+ 669 2159
+ 51 2160
= 0 2101
= 2101 0
+ 2156 686
+ 463 2164
+ 669 2165
+ 51 2166
+ 2155 687
+ 669 2168
+ 51 2169
+ 2167 2170
+ 2166 2169
= 2172 2160
+ 671 702
+ 670 2174
+ 463 2175
+ 2156 703
+ 463 2177
+ 2176 2178
+ 701 672
+ 671 2180
+ 2156 2181
+ 463 2182
= 2179 2183
+ 51 2176
+ 51 2178
+ 2185 2186
+ 51 2183
= 2187 2188
imp 2184 2189
imp 695 2190
+ 696 725
+ 685 2192
+ 670 2193
+ 671 726
+ 670 2195
+ 2194 2196
= 2197 8
+ 51 2194
+ 51 2196
+ 2199 2200
= 2201 734
imp 2198 2202
imp 695 2203
all 2204
+ 719 747
+ 701 2206
+ 685 2207
+ 696 748
+ 685 2209
+ 2208 2210
= 2211 8
+ 51 2208
+ 51 2210
+ 2213 2214
= 2215 382
imp 2212 2216
imp 739 2217
all 2218
all 2219
+ 741 1456
+ 724 2221
+ 701 2222
+ 2223 101
= 2224 8
+ 51 2223
+ 2226 770
= 2227 382
imp 2225 2228
imp 739 2229
all 2230
all 2231
all 2232
spec 786 2166 798
spec 2233 2169 2234
spec 2220 1 2235
spec 2205 2160 2236
spec 2191 0 2237
mp 695 2238 804
+ 2165 2168
= 2240 2159
+ 2175 2177
= 2242 2182
+ 51 2175
+ 51 2177
+ 2244 2245
+ 51 2182
= 2246 2247
imp 2243 2248
imp 695 2249
+ 2193 2195
= 2251 8
+ 51 2193
+ 51 2195
+ 2253 2254
= 2255 734
imp 2252 2256
imp 695 2257
all 2258
+ 2207 2209
= 2260 8
+ 51 2207
+ 51 2209
+ 2262 2263
= 2264 382
imp 2261 2265
imp 739 2266
all 2267
all 2268
+ 2222 101
= 2270 8
+ 51 2222
+ 2272 770
= 2273 382
imp 2271 2274
imp 739 2275
all 2276
all 2277
all 2278
spec 786 2165 798
spec 2279 2168 2280
spec 2269 1 2281
spec 2259 2159 2282
spec 2250 8 2283
mp 695 2284 804
+ 2164 687
= 2286 2158
+ 2174 703
= 2288 2181
+ 51 2174
+ 55 703
+ 2290 2291
+ 55 2181
= 2292 2293
imp 2289 2294
imp 1236 2295
+ 2192 726
= 2297 8
+ 51 2192
+ 55 726
+ 2299 2300
= 2301 956
imp 2298 2302
imp 1236 2303
all 2304
+ 2206 748
= 2306 8
+ 51 2206
+ 55 748
+ 2308 2309
= 2310 382
imp 2307 2311
imp 1601 2312
all 2313
all 2314
+ 2221 101
= 2316 8
+ 51 2221
+ 2318 1607
= 2319 382
imp 2317 2320
imp 1601 2321
all 2322
all 2323
all 2324
spec 1622 2164 1623
spec 2325 687 2326
spec 2315 54 2327
spec 2305 2158 2328
spec 2296 20 2329
mp 1236 2330 1266
+ 686 686
= 2332 2157
+ 702 702
= 2334 2180
+ 55 702
+ 2336 903
+ 55 2180
= 2337 2338
imp 2335 2339
imp 947 2340
+ 725 725
= 2342 8
+ 55 725
+ 2344 912
= 2345 956
imp 2343 2346
imp 947 2347
all 2348
+ 747 747
= 2350 8
+ 55 747
+ 2352 921
= 2353 382
imp 2351 2354
imp 961 2355
all 2356
all 2357
+ 55 1456
+ 2359 770
= 2360 382
imp 1578 2361
imp 961 2362
all 2363
all 2364
all 2365
spec 984 686 996
spec 2366 686 2367
spec 2358 54 2368
spec 2349 2157 2369
spec 2341 101 2370
mp 947 2371 1002
+ 949 949
+ 51 672
= 2373 2374
imp 945 2375
imp 695 2376
= 2373 734
imp 955 2378
imp 695 2379
all 2380
= 2373 382
imp 955 2382
imp 739 2383
all 2384
all 2385
spec 1825 54 1826
spec 2386 1 2387
spec 2381 672 2388
spec 2377 116 2389
mp 695 2390 804
mp 945 2391 1012
mp 2333 2372 2392
mp 2287 2331 2393
mp 2241 2285 2394
mp 2173 2239 2395
= 148 2170
= 208 2167
+ 669 2176
= 295 2399
= 208 0
+ 2399 0
= 2101 2402
imp 2401 2403
imp 2400 2404
= 298 8
= 295 0
= 2114 11
imp 2407 2408
imp 2406 2409
all 2410
s 470
= 2412 8
+ 2412 20
= 2414 11
imp 340 2415
imp 2413 2416
all 2417
all 2418
spec 459 208 542
spec 2419 148 2420
spec 2411 2167 2421
spec 2405 2170 2422
= 662 0
+ 2156 1662
+ 463 2425
+ 669 2426
+ 51 2427
+ 690 2428
+ 689 2427
= 2430 2166
+ 671 1670
+ 670 2432
+ 463 2433
+ 705 2434
= 2435 2176
+ 51 2434
+ 713 2437
= 2438 2185
imp 2436 2439
imp 695 2440
+ 696 1681
+ 685 2442
+ 670 2443
+ 728 2444
= 2445 8
+ 51 2444
+ 732 2447
= 2448 734
imp 2446 2449
imp 695 2450
all 2451
+ 719 1693
+ 701 2453
+ 685 2454
+ 750 2455
= 2456 8
+ 51 2455
+ 754 2458
= 2459 382
imp 2457 2460
imp 739 2461
all 2462
all 2463
spec 1469 2427 1470
spec 2464 1 2465
spec 2452 2166 2466
spec 2441 0 2467
mp 695 2468 804
+ 688 2426
= 2470 2165
+ 704 2433
= 2472 2175
+ 51 2433
+ 811 2474
= 2475 2244
imp 2473 2476
imp 695 2477
+ 727 2443
= 2479 8
+ 51 2443
+ 820 2481
= 2482 734
imp 2480 2483
imp 695 2484
all 2485
+ 749 2454
= 2487 8
+ 51 2454
+ 829 2489
= 2490 382
imp 2488 2491
imp 739 2492
all 2493
all 2494
spec 1508 2426 1509
spec 2495 1 2496
spec 2486 2165 2497
spec 2478 8 2498
mp 695 2499 804
+ 687 2425
= 2501 2164
+ 703 2432
= 2503 2174
+ 51 2432
+ 857 2505
= 2506 2290
imp 2504 2507
imp 695 2508
+ 726 2442
= 2510 8
+ 51 2442
+ 866 2512
= 2513 734
imp 2511 2514
imp 695 2515
all 2516
+ 748 2453
= 2518 8
+ 51 2453
+ 875 2520
= 2521 382
imp 2519 2522
imp 739 2523
all 2524
all 2525
spec 1547 2425 1548
spec 2526 1 2527
spec 2517 2164 2528
spec 2509 20 2529
mp 695 2530 804
+ 55 1670
+ 903 2532
= 2533 2336
imp 1776 2534
imp 1236 2535
+ 55 1681
+ 912 2537
= 2538 956
imp 1783 2539
imp 1236 2540
all 2541
+ 55 1693
+ 921 2543
= 2544 382
imp 1791 2545
imp 1601 2546
all 2547
all 2548
+ 1579 1607
= 2550 382
imp 1578 2551
imp 1601 2552
all 2553
all 2554
all 2555
spec 1622 686 1623
spec 2556 1662 2557
spec 2549 54 2558
spec 2542 686 2559
spec 2536 101 2560
mp 1236 2561 1266
mp 1774 2562 1832
mp 2502 2531 2563
mp 2471 2500 2564
mp 2431 2469 2565
= 101 2428
= 116 0
= 662 1639
imp 2568 2569
imp 1637 2570
= 666 11
imp 2023 2572
imp 1643 2573
all 2574
spec 1656 101 1657
spec 2575 690 2576
spec 2571 2428 2577
mp 1018 2578 1422
+ 669 2434
= 0 2580
= 2580 0
spec 6 101 542
+ 1 2427
+ 1 2434
= 2585 5
= 2434 0
+ 1 2426
+ 1 2433
= 2589 5
= 2433 0
+ 1 2425
+ 1 2432
= 2593 5
= 2432 0
+ 101 1
add0 101
law 2597
+ 101 1662
+ 116 1670
= 2600 117
= 1670 0
add0 1
law 2603
= 1670 2
spec 52 116 542
refl 1662
law 2607
subst 2605 685 1 2606 2608
subst 2602 694 1 2604 2609
refl 2599
law 2611
subst 2601 1662 1 2610 2612
+ 0 1670
= 2432 2614
spec 56 101 542
refl 2425
law 2617
subst 2615 2156 101 2616 2618
subst 2595 2599 2596 2613 2619
subst 2595 2596 101 2598 2620
refl 2592
law 2622
subst 2594 2425 101 2621 2623
+ 0 2432
= 2433 2625
refl 2426
law 2627
subst 2626 463 1 1339 2628
subst 2591 2592 552 2624 2629
subst 2591 552 101 2583 2630
refl 2588
law 2632
subst 2590 2426 101 2631 2633
+ 0 2433
= 2434 2635
refl 2427
law 2637
subst 2636 669 1 1350 2638
subst 2587 2588 552 2634 2639
subst 2587 552 101 2583 2640
refl 2584
law 2642
subst 2586 2427 101 2641 2643
+ 0 2434
= 2580 2645
refl 2428
law 2647
subst 2646 51 1 1361 2648
subst 2582 2584 552 2644 2649
subst 2582 552 101 2583 2650
subst 2581 2428 101 2651 2648
mp 2567 2579 2652
subst 2424 2429 2167 2566 2653
spec 461 101 542
subst 2407 967 2167 2654 2655
mp 2398 2423 2656
= 967 0
+ 2155 1663
+ 669 2659
+ 51 2660
+ 690 2661
+ 689 2660
= 2663 2169
+ 2156 1671
+ 463 2665
+ 705 2666
= 2667 2178
+ 51 2666
+ 713 2669
= 2670 2186
imp 2668 2671
imp 695 2672
+ 671 1682
+ 670 2674
+ 728 2675
= 2676 8
+ 51 2675
+ 732 2678
= 2679 734
imp 2677 2680
imp 695 2681
all 2682
+ 696 1694
+ 685 2684
+ 750 2685
= 2686 8
+ 51 2685
+ 754 2688
= 2689 382
imp 2687 2690
imp 739 2691
all 2692
all 2693
spec 1469 2660 1470
spec 2694 1 2695
spec 2683 2169 2696
spec 2673 0 2697
mp 695 2698 804
+ 688 2659
= 2700 2168
+ 704 2665
= 2702 2177
+ 51 2665
+ 811 2704
= 2705 2245
imp 2703 2706
imp 695 2707
+ 727 2674
= 2709 8
+ 51 2674
+ 820 2711
= 2712 734
imp 2710 2713
imp 695 2714
all 2715
+ 749 2684
= 2717 8
+ 51 2684
+ 829 2719
= 2720 382
imp 2718 2721
imp 739 2722
all 2723
all 2724
spec 1508 2659 1509
spec 2725 1 2726
spec 2716 2168 2727
spec 2708 8 2728
mp 695 2729 804
+ 55 1671
+ 857 2731
= 2732 2291
imp 1745 2733
imp 1236 2734
+ 55 1682
+ 866 2736
= 2737 956
imp 1752 2738
imp 1236 2739
all 2740
+ 55 1694
+ 875 2742
= 2743 382
imp 1760 2744
imp 1601 2745
all 2746
all 2747
+ 1540 1607
= 2749 382
imp 1539 2750
imp 1601 2751
all 2752
all 2753
all 2754
spec 1622 687 1623
spec 2755 1663 2756
spec 2748 54 2757
spec 2741 687 2758
spec 2735 20 2759
mp 1236 2760 1266
mp 1743 2761 1833
mp 2701 2730 2762
mp 2664 2699 2763
= 20 2661
= 101 0
= 967 1639
imp 2766 2767
imp 1637 2768
= 662 11
imp 2568 2770
imp 1643 2771
all 2772
spec 1656 20 1657
spec 2773 690 2774
spec 2769 2661 2775
mp 1018 2776 1422
+ 669 2666
= 0 2778
= 2778 0
+ 1 20
spec 6 20 542
+ 1 2660
+ 1 2666
= 2784 5
= 2666 0
+ 1 2659
+ 1 2665
= 2788 5
= 2665 0
+ 20 1
add0 20
law 2792
+ 20 1663
+ 101 1671
= 2795 102
= 1671 0
+ 1 1662
+ 1 1670
= 2799 5
refl 2798
law 2801
subst 2800 1662 1 2610 2802
= 1671 2614
refl 1663
law 2805
subst 2804 670 1 1328 2806
subst 2797 2798 694 2803 2807
subst 2797 694 1 2604 2808
refl 2794
law 2810
subst 2796 1663 1 2809 2811
+ 0 1671
= 2665 2813
spec 56 20 542
refl 2659
law 2816
subst 2814 2155 20 2815 2817
subst 2790 2794 2791 2812 2818
subst 2790 2791 20 2793 2819
refl 2787
law 2821
subst 2789 2659 20 2820 2822
+ 0 2665
= 2666 2824
refl 2660
law 2826
subst 2825 669 1 1350 2827
subst 2786 2787 2781 2823 2828
subst 2786 2781 20 2782 2829
refl 2783
law 2831
subst 2785 2660 20 2830 2832
+ 0 2666
= 2778 2834
refl 2661
law 2836
subst 2835 51 1 1361 2837
subst 2780 2783 2781 2833 2838
subst 2780 2781 20 2782 2839
subst 2779 2661 20 2840 2837
mp 2765 2777 2841
subst 2658 2662 2170 2764 2842
spec 461 20 542
subst 2401 1651 2170 2843 2844
mp 2397 2657 2845
subst 2163 2171 2161 2396 2846
refl 2145
law 2848
subst 2162 2145 2161 2847 2849
+ 463 2158
+ 669 2851
+ 51 2852
+ 2853 2661
+ 2852 2660
= 2855 2160
+ 670 2181
+ 463 2857
+ 2858 2666
= 2859 2183
+ 51 2858
+ 2861 2669
= 2862 2188
imp 2860 2863
imp 695 2864
+ 724 672
+ 696 2866
+ 685 2867
+ 670 2868
+ 2869 2675
= 2870 8
+ 51 2869
+ 2872 2678
= 2873 734
imp 2871 2874
imp 695 2875
all 2876
+ 746 672
+ 719 2878
+ 701 2879
+ 685 2880
+ 2881 2685
= 2882 8
+ 51 2881
+ 2884 2688
= 2885 382
imp 2883 2886
imp 739 2887
all 2888
all 2889
+ 1455 672
+ 741 2891
+ 724 2892
+ 701 2893
+ 2894 101
= 2895 8
+ 51 2894
+ 2897 770
= 2898 382
imp 2896 2899
imp 739 2900
all 2901
all 2902
all 2903
spec 786 2852 798
spec 2904 2660 2905
spec 2890 1 2906
spec 2877 2160 2907
spec 2865 0 2908
mp 695 2909 804
+ 2851 2659
= 2911 2159
+ 2857 2665
= 2913 2182
+ 51 2857
+ 2915 2704
= 2916 2247
imp 2914 2917
imp 695 2918
+ 2868 2674
= 2920 8
+ 51 2868
+ 2922 2711
= 2923 734
imp 2921 2924
imp 695 2925
all 2926
+ 2880 2684
= 2928 8
+ 51 2880
+ 2930 2719
= 2931 382
imp 2929 2932
imp 739 2933
all 2934
all 2935
+ 2893 101
= 2937 8
+ 51 2893
+ 2939 770
= 2940 382
imp 2938 2941
imp 739 2942
all 2943
all 2944
all 2945
spec 786 2851 798
spec 2946 2659 2947
spec 2936 1 2948
spec 2927 2159 2949
spec 2919 8 2950
mp 695 2951 804
+ 2158 1663
= 2953 2158
+ 2181 1671
= 2955 2181
+ 51 2181
+ 2957 2731
= 2958 2293
imp 2956 2959
imp 1236 2960
+ 2867 1682
= 2962 8
+ 51 2867
+ 2964 2736
= 2965 956
imp 2963 2966
imp 1236 2967
all 2968
+ 2879 1694
= 2970 8
+ 51 2879
+ 2972 2742
= 2973 382
imp 2971 2974
imp 1601 2975
all 2976
all 2977
+ 2892 101
= 2979 8
+ 51 2892
+ 2981 1607
= 2982 382
imp 2980 2983
imp 1601 2984
all 2985
all 2986
all 2987
spec 1622 2158 1623
spec 2988 1663 2989
spec 2978 54 2990
spec 2969 2158 2991
spec 2961 20 2992
mp 1236 2993 1266
+ 2157 1662
= 2995 2157
+ 2180 1670
= 2997 2180
+ 2338 1777
= 2999 2338
imp 2998 3000
imp 947 3001
+ 2866 1681
= 3003 8
+ 55 2866
+ 3005 1784
= 3006 956
imp 3004 3007
imp 947 3008
all 3009
+ 2878 1693
= 3011 8
+ 55 2878
+ 3013 1792
= 3014 382
imp 3012 3015
imp 961 3016
all 3017
all 3018
+ 2891 101
= 3020 8
+ 55 2891
+ 3022 770
= 3023 382
imp 3021 3024
imp 961 3025
all 3026
all 3027
all 3028
spec 984 2157 996
spec 3029 1662 3030
spec 3019 54 3031
spec 3010 2157 3032
spec 3002 101 3033
mp 947 3034 1002
+ 672 1
= 3036 672
+ 2374 1804
= 3038 2374
imp 3037 3039
imp 695 3040
= 3036 8
= 3038 734
imp 3042 3043
imp 695 3044
all 3045
= 3038 382
imp 3042 3047
imp 739 3048
all 3049
all 3050
+ 672 101
= 3052 8
+ 2374 770
= 3054 382
imp 3053 3055
imp 739 3056
all 3057
all 3058
all 3059
spec 786 672 798
spec 3060 1 3061
spec 3051 1 3062
spec 3046 672 3063
spec 3041 116 3064
mp 695 3065 804
spec 3 672 542
mp 3037 3066 3067
mp 2996 3035 3068
mp 2954 2994 3069
mp 2912 2952 3070
mp 2856 2910 3071
= 2146 2853
+ 669 2858
= 2093 3074
+ 3074 0
= 2153 3076
imp 2766 3077
imp 3075 3078
= 2112 8
+ 2112 116
= 3081 11
imp 2568 3082
imp 3080 3083
all 3084
= 2132 8
+ 2132 20
= 3087 11
imp 340 3088
imp 3086 3089
all 3090
all 3091
spec 459 2146 542
spec 3092 20 3093
spec 3085 2853 3094
spec 3079 2661 3095
= 2093 0
+ 54 2099
+ 54 2092
= 3099 0
+ 690 2167
+ 689 2166
= 3102 2852
+ 705 2176
= 3104 2858
+ 713 2185
= 3106 2861
imp 3105 3107
imp 695 3108
+ 728 2194
= 3110 8
+ 732 2199
= 3112 734
imp 3111 3113
imp 695 3114
all 3115
+ 750 2208
= 3117 8
+ 754 2213
= 3119 382
imp 3118 3120
imp 739 3121
all 3122
all 3123
spec 1469 2166 1470
spec 3124 1 3125
spec 3116 2852 3126
spec 3109 0 3127
mp 695 3128 804
+ 688 2165
= 3130 2851
+ 704 2175
= 3132 2857
+ 811 2244
= 3134 2915
imp 3133 3135
imp 695 3136
+ 727 2193
= 3138 8
+ 820 2253
= 3140 734
imp 3139 3141
imp 695 3142
all 3143
+ 749 2207
= 3145 8
+ 829 2262
= 3147 382
imp 3146 3148
imp 739 3149
all 3150
all 3151
spec 1508 2165 1509
spec 3152 1 3153
spec 3144 2851 3154
spec 3137 8 3155
mp 695 3156 804
+ 687 2164
= 3158 2158
+ 703 2174
= 3160 2181
+ 857 2290
= 3162 2957
imp 3161 3163
imp 695 3164
+ 726 2192
= 3166 8
+ 866 2299
= 3168 734
imp 3167 3169
imp 695 3170
all 3171
+ 748 2206
= 3173 8
+ 875 2308
= 3175 382
imp 3174 3176
imp 739 3177
all 3178
all 3179
spec 1547 2164 1548
spec 3180 1 3181
spec 3172 2158 3182
spec 3165 20 3183
mp 695 3184 804
+ 903 2336
= 3186 2338
imp 2335 3187
imp 1236 3188
+ 912 2344
= 3190 956
imp 2343 3191
imp 1236 3192
all 3193
+ 921 2352
= 3195 382
imp 2351 3196
imp 1601 3197
all 3198
all 3199
spec 2556 686 2557
spec 3200 54 3201
spec 3194 2157 3202
spec 3189 101 3203
mp 1236 3204 1266
mp 2333 3205 2392
mp 3159 3185 3206
mp 3131 3157 3207
mp 3103 3129 3208
= 2099 2167
= 2092 0
= 3099 1639
imp 3211 3212
imp 1637 3213
= 2111 0
+ 54 2111
= 3216 11
imp 3215 3217
imp 1643 3218
all 3219
spec 1656 2099 1657
spec 3220 690 3221
spec 3214 2167 3222
mp 1018 3223 1422
= 552 2428
= 2092 1639
imp 616 3226
imp 1637 3227
= 606 0
= 2111 11
imp 3229 3230
imp 1643 3231
all 3232
spec 1656 552 1657
spec 3233 690 3234
spec 3228 2428 3235
mp 1018 3236 1422
+ 1666 2428
+ 1665 2427
= 3239 2427
+ 1673 2434
= 3241 2434
+ 1676 2437
= 3243 2437
imp 3242 3244
imp 695 3245
+ 1684 2444
= 3247 8
+ 1687 2447
= 3249 734
imp 3248 3250
imp 695 3251
all 3252
+ 1696 2455
= 3254 8
+ 1699 2458
= 3256 382
imp 3255 3257
imp 739 3258
all 3259
all 3260
+ 1455 1
+ 746 3262
+ 724 3263
+ 701 3264
+ 3265 101
= 3266 8
+ 51 3265
+ 3268 770
= 3269 382
imp 3267 3270
imp 739 3271
all 3272
all 3273
all 3274
spec 786 1665 798
spec 3275 2427 3276
spec 3261 1 3277
spec 3253 2427 3278
spec 3246 0 3279
mp 695 3280 804
+ 1664 2426
= 3282 2426
+ 1672 2433
= 3284 2433
+ 1715 2474
= 3286 2474
imp 3285 3287
imp 695 3288
+ 1683 2443
= 3290 8
+ 1722 2481
= 3292 734
imp 3291 3293
imp 695 3294
all 3295
+ 1695 2454
= 3297 8
+ 1730 2489
= 3299 382
imp 3298 3300
imp 739 3301
all 3302
all 3303
+ 3264 101
= 3305 8
+ 51 3264
+ 3307 770
= 3308 382
imp 3306 3309
imp 739 3310
all 3311
all 3312
all 3313
spec 786 1664 798
spec 3314 2426 3315
spec 3304 1 3316
spec 3296 2426 3317
spec 3289 8 3318
mp 695 3319 804
+ 1663 2425
= 3321 2425
+ 1671 2432
= 3323 2432
+ 1746 2505
= 3325 2505
imp 3324 3326
imp 695 3327
+ 1682 2442
= 3329 8
+ 1753 2512
= 3331 734
imp 3330 3332
imp 695 3333
all 3334
+ 1694 2453
= 3336 8
+ 1761 2520
= 3338 382
imp 3337 3339
imp 739 3340
all 3341
all 3342
+ 3263 101
= 3344 8
+ 51 3263
+ 3346 770
= 3347 382
imp 3345 3348
imp 739 3349
all 3350
all 3351
all 3352
spec 786 1663 798
spec 3353 2425 3354
spec 3343 1 3355
spec 3335 2425 3356
spec 3328 20 3357
mp 695 3358 804
+ 1662 1662
= 3360 1662
+ 1670 1670
= 3362 1670
+ 1777 2532
= 3364 2532
imp 3363 3365
imp 1236 3366
+ 1681 1681
= 3368 8
+ 1784 2537
= 3370 956
imp 3369 3371
imp 1236 3372
all 3373
+ 1693 1693
= 3375 8
+ 1792 2543
= 3377 382
imp 3376 3378
imp 1601 3379
all 3380
all 3381
+ 3262 101
= 3383 8
+ 51 3262
+ 3385 1607
= 3386 382
imp 3384 3387
imp 1601 3388
all 3389
all 3390
all 3391
spec 1622 1662 1623
spec 3392 1662 3393
spec 3382 54 3394
spec 3374 1662 3395
spec 3367 101 3396
mp 1236 3397 1266
+ 1804 1804
= 3399 1804
imp 695 3400
imp 695 3401
= 694 8
= 3399 734
imp 3403 3404
imp 695 3405
all 3406
= 3399 382
imp 3403 3408
imp 739 3409
all 3410
all 3411
+ 1804 770
= 3413 382
imp 1252 3414
imp 739 3415
all 3416
all 3417
all 3418
spec 786 1 798
spec 3419 1 3420
spec 3412 1 3421
spec 3407 1 3422
spec 3402 116 3423
mp 695 3424 804
mp 695 3425 804
mp 3361 3398 3426
mp 3322 3359 3427
mp 3283 3320 3428
mp 3240 3281 3429
+ 669 1673
= 1 3431
+ 3431 0
= 596 3433
imp 2568 3434
imp 3432 3435
= 1 8
= 606 11
imp 2023 3438
imp 3437 3439
all 3440
= 2781 11
imp 340 3442
imp 3437 3443
all 3444
all 3445
spec 459 1 542
spec 3446 101 3447
spec 3441 1666 3448
spec 3436 2428 3449
mp 1837 3450 1881
mp 2567 3451 2652
subst 616 3238 2428 3430 3452
mp 3225 3237 3453
subst 3211 2429 2167 2566 3454
mp 3210 3224 3455
subst 3100 3101 2853 3209 3456
spec 461 2099 542
subst 3097 3098 2853 3457 3458
mp 3073 3096 3459
mp 2765 3460 2841
subst 2154 2854 2161 3072 3461
subst 2154 2161 2145 2850 3462
mp 2151 2152 3463
intro 3464
mp 2110 2149 3465
+ 298 0
= 3467 54
imp 3468 83
all 3469
imp 3470 83
+ 54 8
= 2119 3472
imp 3473 83
all 3474
imp 3475 83
imp 629 3476
imp 3471 3477
+ 2412 0
= 3479 54
imp 3480 83
all 3481
imp 3482 83
+ 2414 0
= 3484 3472
imp 3485 83
all 3486
imp 3487 83
imp 97 3488
imp 3483 3489
all 3490
s 740
+ 3492 0
= 3493 101
imp 3494 83
all 3495
imp 3496 83
+ 3492 20
+ 3498 0
= 3499 124
imp 3500 83
all 3501
imp 3502 83
imp 97 3503
imp 3497 3504
all 3505
all 3506
spec 133 208 542
spec 3507 54 3508
spec 3491 148 3509
spec 3478 552 3510
mp 2091 3511 542
mp 624 3512 542
mp 2106 3466 3513
mp 2098 2100 3514
intro 3515
mp 625 637 3516
mp 605 620 3517
s 552
+ 3519 0
= 3520 552
imp 3521 83
all 3522
imp 3523 83
spec 161 2781 542
+ 101 2049
+ 3526 0
= 3527 552
imp 3528 83
all 3529
imp 3530 83
= 3520 3526
imp 3532 83
all 3533
imp 3534 83
+ 116 2056
= 2050 3536
imp 3537 83
all 3538
imp 3539 83
+ 3536 0
= 3541 8
imp 3542 83
all 3543
imp 3544 83
= 2050 8
imp 3546 83
all 3547
imp 3548 83
imp 3545 3549
imp 3540 3550
= 2057 20
imp 3552 83
all 3553
imp 3554 83
imp 97 2061
imp 3555 3556
all 3557
+ 20 3519
s 2781
spec 114 3560 542
spec 3558 3559 3561
spec 3551 2781 3562
+ 3560 101
= 3564 3559
spec 3533 101 542
+ 3519 116
= 3567 0
+ 2155 2164
+ 669 3569
+ 51 3570
= 0 3526
= 3526 0
+ 2661 2167
+ 2660 2166
= 3575 3570
+ 2666 2176
+ 2156 2174
+ 463 3578
= 3577 3579
+ 2669 2185
+ 51 3579
= 3581 3582
imp 3580 3583
imp 695 3584
+ 2675 2194
= 3586 8
+ 2678 2199
= 3588 734
imp 3587 3589
imp 695 3590
all 3591
+ 2685 2208
= 3593 8
+ 2688 2213
= 3595 382
imp 3594 3596
imp 739 3597
all 3598
all 3599
+ 719 3263
+ 701 3601
+ 3602 101
= 3603 8
+ 51 3602
+ 3605 770
= 3606 382
imp 3604 3607
imp 739 3608
all 3609
all 3610
all 3611
spec 786 2660 798
spec 3612 2166 3613
spec 3600 1 3614
spec 3592 3570 3615
spec 3585 0 3616
mp 695 3617 804
+ 2659 2165
= 3619 3569
+ 2665 2175
= 3621 3578
+ 2704 2244
+ 51 3578
= 3623 3624
imp 3622 3625
imp 695 3626
+ 2674 2193
= 3628 8
+ 2711 2253
= 3630 734
imp 3629 3631
imp 695 3632
all 3633
+ 2684 2207
= 3635 8
+ 2719 2262
= 3637 382
imp 3636 3638
imp 739 3639
all 3640
all 3641
+ 3601 101
= 3643 8
+ 51 3601
+ 3645 770
= 3646 382
imp 3644 3647
imp 739 3648
all 3649
all 3650
all 3651
spec 786 2659 798
spec 3652 2165 3653
spec 3642 1 3654
spec 3634 3569 3655
spec 3627 8 3656
mp 695 3657 804
+ 1663 2164
= 3659 2164
+ 1671 2174
= 3661 2174
+ 2731 2290
+ 55 2174
= 3663 3664
imp 3662 3665
imp 947 3666
+ 1682 2192
= 3668 8
+ 2736 2299
= 3670 956
imp 3669 3671
imp 947 3672
all 3673
+ 1694 2206
= 3675 8
+ 2742 2308
= 3677 382
imp 3676 3678
imp 961 3679
all 3680
all 3681
+ 55 3263
+ 3683 770
= 3684 382
imp 3345 3685
imp 961 3686
all 3687
all 3688
all 3689
spec 984 1663 996
spec 3690 2164 3691
spec 3682 54 3692
spec 3674 2164 3693
spec 3667 20 3694
mp 947 3695 1002
+ 1662 686
= 3697 686
+ 1670 702
= 3699 702
+ 1777 2336
= 3701 2336
imp 3700 3702
imp 1236 3703
+ 1681 725
= 3705 8
+ 1784 2344
= 3707 956
imp 3706 3708
imp 1236 3709
all 3710
+ 1693 747
= 3712 8
+ 1792 2352
= 3714 382
imp 3713 3715
imp 1601 3716
all 3717
all 3718
spec 3392 686 3393
spec 3719 54 3720
spec 3711 686 3721
spec 3704 101 3722
mp 1236 3723 1266
+ 1804 949
= 3725 949
imp 1236 3726
imp 695 3727
= 3725 734
imp 1242 3729
imp 695 3730
all 3731
= 3725 382
imp 1242 3733
imp 739 3734
all 3735
all 3736
spec 3419 54 3420
spec 3737 1 3738
spec 3732 54 3739
spec 3728 116 3740
mp 695 3741 804
mp 1236 3742 1266
mp 3698 3724 3743
mp 3660 3696 3744
mp 3620 3658 3745
mp 3576 3618 3746
= 3519 2167
= 101 2778
= 2049 0
+ 2778 0
= 3526 3751
imp 3750 3752
imp 3749 3753
= 116 8
= 2056 0
= 3536 11
imp 3756 3757
imp 3755 3758
all 3759
= 297 8
+ 297 20
= 3762 11
imp 340 3763
imp 3761 3764
all 3765
all 3766
spec 459 20 542
spec 3767 3519 3768
spec 3760 2661 3769
spec 3754 2167 3770
mp 2765 3771 2841
spec 461 552 542
subst 3750 2099 2167 3455 3773
mp 3748 3772 3774
subst 3573 3574 3571 3747 3775
refl 3559
law 3777
subst 3572 3559 3571 3776 3778
+ 2170 2428
+ 2169 2427
= 3781 3570
+ 2178 2434
= 3783 3579
+ 2186 2437
= 3785 3582
imp 3784 3786
imp 695 3787
+ 2196 2444
= 3789 8
+ 2200 2447
= 3791 734
imp 3790 3792
imp 695 3793
all 3794
+ 2210 2455
= 3796 8
+ 2214 2458
= 3798 382
imp 3797 3799
imp 739 3800
all 3801
all 3802
+ 719 1457
+ 701 3804
+ 3805 101
= 3806 8
+ 51 3805
+ 3808 770
= 3809 382
imp 3807 3810
imp 739 3811
all 3812
all 3813
all 3814
spec 786 2169 798
spec 3815 2427 3816
spec 3803 1 3817
spec 3795 3570 3818
spec 3788 0 3819
mp 695 3820 804
+ 2168 2426
= 3822 3569
+ 2177 2433
= 3824 3578
+ 2245 2474
= 3826 3624
imp 3825 3827
imp 695 3828
+ 2195 2443
= 3830 8
+ 2254 2481
= 3832 734
imp 3831 3833
imp 695 3834
all 3835
+ 2209 2454
= 3837 8
+ 2263 2489
= 3839 382
imp 3838 3840
imp 739 3841
all 3842
all 3843
+ 3804 101
= 3845 8
+ 51 3804
+ 3847 770
= 3848 382
imp 3846 3849
imp 739 3850
all 3851
all 3852
all 3853
spec 786 2168 798
spec 3854 2426 3855
spec 3844 1 3856
spec 3836 3569 3857
spec 3829 8 3858
mp 695 3859 804
+ 2291 2505
= 3861 3664
imp 2504 3862
imp 947 3863
+ 2300 2512
= 3865 956
imp 2511 3866
imp 947 3867
all 3868
+ 2309 2520
= 3870 382
imp 2519 3871
imp 961 3872
all 3873
all 3874
+ 55 1457
+ 3876 770
= 3877 382
imp 1539 3878
imp 961 3879
all 3880
all 3881
all 3882
spec 984 687 996
spec 3883 2425 3884
spec 3875 54 3885
spec 3869 2164 3886
spec 3864 20 3887
mp 947 3888 1002
mp 2502 3889 2563
mp 3823 3860 3890
mp 3782 3821 3891
= 3560 2170
+ 669 2178
= 3519 3894
+ 3894 0
= 3567 3896
imp 2568 3897
imp 3895 3898
= 2049 8
+ 2049 297
= 3901 11
imp 2023 3902
imp 3900 3903
all 3904
= 2056 8
+ 2056 20
= 3907 11
imp 340 3908
imp 3906 3909
all 3910
all 3911
spec 459 3560 542
spec 3912 101 3913
spec 3905 2170 3914
spec 3899 2428 3915
= 3519 0
+ 54 2781
= 2099 0
= 2781 2661
= 552 0
= 2099 1639
imp 3921 3922
imp 1637 3923
= 2092 11
imp 616 3925
imp 1643 3926
all 3927
spec 1656 2781 1657
spec 3928 690 3929
spec 3924 2661 3930
mp 1018 3931 1422
+ 1666 2661
+ 1665 2660
= 3934 2660
+ 1673 2666
= 3936 2666
+ 1676 2669
= 3938 2669
imp 3937 3939
imp 695 3940
+ 1684 2675
= 3942 8
+ 1687 2678
= 3944 734
imp 3943 3945
imp 695 3946
all 3947
+ 1696 2685
= 3949 8
+ 1699 2688
= 3951 382
imp 3950 3952
imp 739 3953
all 3954
all 3955
spec 3275 2660 3276
spec 3956 1 3957
spec 3948 2660 3958
spec 3941 0 3959
mp 695 3960 804
+ 1664 2659
= 3962 2659
+ 1672 2665
= 3964 2665
+ 1715 2704
= 3966 2704
imp 3965 3967
imp 695 3968
+ 1683 2674
= 3970 8
+ 1722 2711
= 3972 734
imp 3971 3973
imp 695 3974
all 3975
+ 1695 2684
= 3977 8
+ 1730 2719
= 3979 382
imp 3978 3980
imp 739 3981
all 3982
all 3983
spec 3314 2659 3315
spec 3984 1 3985
spec 3976 2659 3986
spec 3969 8 3987
mp 695 3988 804
+ 1663 1663
= 3990 1663
+ 1671 1671
= 3992 1671
+ 1746 2731
= 3994 2731
imp 3993 3995
imp 1236 3996
+ 1682 1682
= 3998 8
+ 1753 2736
= 4000 956
imp 3999 4001
imp 1236 4002
all 4003
+ 1694 1694
= 4005 8
+ 1761 2742
= 4007 382
imp 4006 4008
imp 1601 4009
all 4010
all 4011
+ 3346 1607
= 4013 382
imp 3345 4014
imp 1601 4015
all 4016
all 4017
all 4018
spec 1622 1663 1623
spec 4019 1663 4020
spec 4012 54 4021
spec 4004 1663 4022
spec 3997 20 4023
mp 1236 4024 1266
+ 1777 1777
= 4026 1777
imp 3363 4027
imp 695 4028
+ 1784 1784
= 4030 734
imp 3369 4031
imp 695 4032
all 4033
+ 1792 1792
= 4035 382
imp 3376 4036
imp 739 4037
all 4038
all 4039
+ 3385 770
= 4041 382
imp 3384 4042
imp 739 4043
all 4044
all 4045
all 4046
spec 786 1662 798
spec 4047 1662 4048
spec 4040 1 4049
spec 4034 1662 4050
spec 4029 101 4051
mp 695 4052 804
mp 3361 4053 3426
mp 3991 4025 4054
mp 3963 3989 4055
mp 3935 3961 4056
= 552 3433
imp 2766 4058
imp 3432 4059
= 596 11
imp 2568 4061
imp 3437 4062
all 4063
spec 3446 20 3447
spec 4064 1666 4065
spec 4060 2661 4066
mp 1837 4067 1881
mp 2765 4068 2841
subst 3921 3933 2661 4057 4069
mp 3920 3932 4070
subst 3919 2662 2170 2764 4071
spec 461 2781 542
subst 3917 3918 2170 4072 4073
mp 3893 3916 4074
mp 2567 4075 2652
subst 3568 3780 3571 3892 4076
subst 3568 3571 3559 3779 4077
mp 3565 3566 4078
intro 4079
mp 3535 3563 4080
+ 1 8
= 3541 4082
imp 4083 83
all 4084
imp 4085 83
imp 2061 4086
imp 572 4087
+ 297 0
= 4089 1
imp 4090 83
all 4091
imp 4092 83
+ 3762 0
= 4094 4082
imp 4095 83
all 4096
imp 4097 83
imp 97 4098
imp 4093 4099
all 4100
+ 470 0
= 4102 101
imp 4103 83
all 4104
imp 4105 83
+ 470 20
+ 4107 0
= 4108 124
imp 4109 83
all 4110
imp 4111 83
imp 97 4112
imp 4106 4113
all 4114
all 4115
spec 133 20 542
spec 4116 1 4117
spec 4101 3519 4118
spec 4088 20 4119
mp 558 4120 542
mp 2054 4121 542
mp 3531 4081 4122
mp 3524 3525 4123
intro 4124
mp 2055 2065 4125
mp 600 3518 4126
intro 4127
= 10 54
imp 4129 83
all 4130
imp 4131 83
imp 2069 4132
spec 293 54 542
spec 4133 101 4134
mp 2087 4135 542
mp 2091 4128 4136
mp 553 542 4137
intro 4138
= 3472 101
+ 20 116
s 4141
+ 4142 0
= 4143 4141
imp 4144 83
all 4145
imp 4146 83
+ 8 101
spec 161 4148 542
+ 116 1651
+ 4150 0
= 4151 4141
imp 4152 83
all 4153
imp 4154 83
= 4143 4150
imp 4156 83
all 4157
imp 4158 83
+ 101 297
s 4160
+ 4161 0
+ 297 967
= 4162 4163
imp 4164 83
all 4165
imp 4166 83
+ 4163 0
= 4168 8
imp 4169 83
all 4170
imp 4171 83
= 4162 8
imp 4173 83
all 4174
imp 4175 83
imp 4172 4176
imp 4167 4177
+ 116 470
s 4179
+ 4180 0
= 4181 20
imp 4182 83
all 4183
imp 4184 83
= 4181 8
imp 4186 83
all 4187
imp 4188 83
imp 97 4189
imp 4185 4190
all 4191
+ 101 3472
s 4148
spec 114 4194 542
spec 4192 4193 4195
spec 4178 4148 4196
+ 4194 1
= 4198 4193
spec 4157 1 542
+ 4142 1
= 4201 0
* 54 8
+ 4203 2165
+ 51 4204
= 0 4150
= 4150 0
+ 4203 688
+ 51 4208
+ 2428 4209
+ 2427 4208
= 4211 4204
+ 2155 704
+ 2434 4213
+ 2155 2175
= 4214 4215
+ 51 4213
+ 2437 4217
+ 51 4215
= 4218 4219
imp 4216 4220
imp 695 4221
+ 2156 727
+ 2444 4223
= 4224 8
+ 51 4223
+ 2447 4226
= 4227 734
imp 4225 4228
imp 695 4229
all 4230
+ 671 749
+ 2455 4232
= 4233 8
+ 51 4232
+ 2458 4235
= 4236 382
imp 4234 4237
imp 739 4238
all 4239
all 4240
+ 741 3262
+ 724 4242
+ 701 4243
+ 4244 101
= 4245 8
+ 51 4244
+ 4247 770
= 4248 382
imp 4246 4249
imp 739 4250
all 4251
all 4252
all 4253
spec 786 2427 798
spec 4254 4208 4255
spec 4241 1 4256
spec 4231 4204 4257
spec 4222 0 4258
mp 695 4259 804
+ 2426 688
= 4261 2165
+ 2433 704
= 4263 2175
+ 55 704
+ 2474 4265
+ 55 2175
= 4266 4267
imp 4264 4268
imp 1236 4269
+ 2443 727
= 4271 8
+ 55 727
+ 2481 4273
= 4274 956
imp 4272 4275
imp 1236 4276
all 4277
+ 2454 749
= 4279 8
+ 55 749
+ 2489 4281
= 4282 382
imp 4280 4283
imp 1601 4284
all 4285
all 4286
+ 4243 101
= 4288 8
+ 51 4243
+ 4290 1607
= 4291 382
imp 4289 4292
imp 1601 4293
all 4294
all 4295
all 4296
spec 1622 2426 1623
spec 4297 688 4298
spec 4287 54 4299
spec 4278 2165 4300
spec 4270 8 4301
mp 1236 4302 1266
+ 2425 687
= 4304 2164
+ 2432 703
= 4306 2174
+ 2505 857
= 4308 2290
imp 4307 4309
imp 695 4310
+ 2442 726
= 4312 8
+ 2512 866
= 4314 734
imp 4313 4315
imp 695 4316
all 4317
+ 2453 748
= 4319 8
+ 2520 875
= 4321 382
imp 4320 4322
imp 739 4323
all 4324
all 4325
+ 4242 101
= 4327 8
+ 51 4242
+ 4329 770
= 4330 382
imp 4328 4331
imp 739 4332
all 4333
all 4334
all 4335
spec 786 2425 798
spec 4336 687 4337
spec 4326 1 4338
spec 4318 2164 4339
spec 4311 20 4340
mp 695 4341 804
+ 2532 903
= 4343 2336
imp 3700 4344
imp 947 4345
+ 2537 912
= 4347 956
imp 3706 4348
imp 947 4349
all 4350
+ 2543 921
= 4352 382
imp 3713 4353
imp 961 4354
all 4355
all 4356
+ 55 3262
+ 4358 770
= 4359 382
imp 3384 4360
imp 961 4361
all 4362
all 4363
all 4364
spec 984 1662 996
spec 4365 686 4366
spec 4357 54 4367
spec 4351 686 4368
spec 4346 101 4369
mp 947 4370 1002
mp 3698 4371 3743
mp 4305 4342 4372
mp 4262 4303 4373
mp 4212 4260 4374
= 3472 4209
= 116 2580
= 1651 0
+ 2580 0
= 4150 4379
imp 4378 4380
imp 4377 4381
= 4163 11
imp 2658 4383
imp 3761 4384
all 4385
= 4107 11
imp 340 4387
imp 1279 4388
all 4389
all 4390
spec 459 101 542
spec 4391 3472 4392
spec 4386 2428 4393
spec 4382 4209 4394
mp 2567 4395 2652
+ 4203 1664
+ 51 4397
+ 690 4398
+ 689 4397
= 4400 4208
+ 2155 1672
+ 705 4402
= 4403 4213
+ 51 4402
+ 713 4405
= 4406 4217
imp 4404 4407
imp 695 4408
+ 2156 1683
+ 728 4410
= 4411 8
+ 51 4410
+ 732 4413
= 4414 734
imp 4412 4415
imp 695 4416
all 4417
+ 671 1695
+ 750 4419
= 4420 8
+ 51 4419
+ 754 4422
= 4423 382
imp 4421 4424
imp 739 4425
all 4426
all 4427
spec 1469 4397 1470
spec 4428 1 4429
spec 4418 4208 4430
spec 4409 0 4431
mp 695 4432 804
+ 55 1672
+ 811 4434
= 4435 4265
imp 1714 4436
imp 1236 4437
+ 55 1683
+ 820 4439
= 4440 956
imp 1721 4441
imp 1236 4442
all 4443
+ 55 1695
+ 829 4445
= 4446 382
imp 1729 4447
imp 1601 4448
all 4449
all 4450
+ 1501 1607
= 4452 382
imp 1500 4453
imp 1601 4454
all 4455
all 4456
all 4457
spec 1622 688 1623
spec 4458 1664 4459
spec 4451 54 4460
spec 4444 688 4461
spec 4438 8 4462
mp 1236 4463 1266
mp 1712 4464 1834
mp 4401 4433 4465
= 8 4398
= 1651 1639
imp 340 4468
imp 1637 4469
= 967 11
imp 2766 4471
imp 1643 4472
all 4473
spec 1656 8 1657
spec 4474 690 4475
spec 4470 4398 4476
mp 1018 4477 1422
+ 669 4402
= 0 4479
= 4479 0
spec 6 8 542
+ 1 4397
+ 1 4402
= 4484 5
= 4402 0
+ 8 1
add0 8
law 4488
+ 8 1664
+ 20 1672
= 4491 28
= 1672 0
+ 1 1663
+ 1 1671
= 4495 5
refl 4494
law 4497
subst 4496 1663 1 2809 4498
= 1672 2813
refl 1664
law 4501
subst 4500 463 1 1339 4502
subst 4493 4494 694 4499 4503
subst 4493 694 1 2604 4504
refl 4490
law 4506
subst 4492 1664 1 4505 4507
+ 0 1672
= 4402 4509
spec 56 8 542
refl 4397
law 4512
subst 4510 4203 8 4511 4513
subst 4486 4490 4487 4508 4514
subst 4486 4487 8 4489 4515
refl 4483
law 4517
subst 4485 4397 8 4516 4518
+ 0 4402
= 4479 4520
refl 4398
law 4522
subst 4521 51 1 1361 4523
subst 4481 4483 4082 4519 4524
subst 4481 4082 8 4482 4525
subst 4480 4398 8 4526 4523
mp 4467 4478 4527
subst 4378 4399 4209 4466 4528
mp 4376 4396 4529
subst 4207 4210 4205 4375 4530
refl 4193
law 4532
subst 4206 4193 4205 4531 4533
+ 4205 1666
+ 4204 1665
= 4536 4204
+ 4215 1673
= 4538 4215
+ 4219 1676
= 4540 4219
imp 4539 4541
imp 695 4542
+ 2156 2193
+ 4544 1684
= 4545 8
+ 51 4544
+ 4547 1687
= 4548 734
imp 4546 4549
imp 695 4550
all 4551
+ 671 2207
+ 4553 1696
= 4554 8
+ 51 4553
+ 4556 1699
= 4557 382
imp 4555 4558
imp 739 4559
all 4560
all 4561
+ 696 2222
+ 4563 101
= 4564 8
+ 51 4563
+ 4566 770
= 4567 382
imp 4565 4568
imp 739 4569
all 4570
all 4571
all 4572
spec 786 4204 798
spec 4573 1665 4574
spec 4562 1 4575
spec 4552 4204 4576
spec 4543 0 4577
mp 695 4578 804
+ 2165 1664
= 4580 2165
+ 2175 1672
= 4582 2175
+ 4267 1715
= 4584 4267
imp 4583 4585
imp 947 4586
+ 2193 1683
= 4588 8
+ 55 2193
+ 4590 1722
= 4591 956
imp 4589 4592
imp 947 4593
all 4594
+ 2207 1695
= 4596 8
+ 55 2207
+ 4598 1730
= 4599 382
imp 4597 4600
imp 961 4601
all 4602
all 4603
+ 55 2222
+ 4605 770
= 4606 382
imp 2271 4607
imp 961 4608
all 4609
all 4610
all 4611
spec 984 2165 996
spec 4612 1664 4613
spec 4604 54 4614
spec 4595 2165 4615
spec 4587 8 4616
mp 947 4617 1002
+ 2164 1663
= 4619 2164
+ 2174 1671
= 4621 2174
+ 2290 1746
= 4623 2290
imp 4622 4624
imp 695 4625
+ 2192 1682
= 4627 8
+ 2299 1753
= 4629 734
imp 4628 4630
imp 695 4631
all 4632
+ 2206 1694
= 4634 8
+ 2308 1761
= 4636 382
imp 4635 4637
imp 739 4638
all 4639
all 4640
+ 2318 770
= 4642 382
imp 2317 4643
imp 739 4644
all 4645
all 4646
all 4647
spec 786 2164 798
spec 4648 1663 4649
spec 4641 1 4650
spec 4633 2164 4651
spec 4626 20 4652
mp 695 4653 804
+ 2336 1777
= 4655 2336
imp 1776 4656
imp 947 4657
+ 2344 1784
= 4659 956
imp 1783 4660
imp 947 4661
all 4662
+ 2352 1792
= 4664 382
imp 1791 4665
imp 961 4666
all 4667
all 4668
spec 2366 1662 2367
spec 4669 54 4670
spec 4663 686 4671
spec 4658 101 4672
mp 947 4673 1002
mp 1774 4674 1832
mp 4620 4654 4675
mp 4581 4618 4676
mp 4537 4579 4677
= 4194 4205
+ 669 4215
= 4142 4680
+ 4680 0
= 4201 4682
imp 1838 4683
imp 4681 4684
= 4161 8
+ 4161 1
= 4687 11
imp 1838 4688
imp 4686 4689
all 4690
= 4180 8
+ 4180 20
= 4693 11
imp 340 4694
imp 4692 4695
all 4696
all 4697
spec 459 4194 542
spec 4698 1 4699
spec 4691 4205 4700
spec 4685 1666 4701
= 4142 0
+ 54 4148
+ 54 4141
= 4705 0
+ 4203 2426
+ 51 4707
+ 690 4708
+ 689 4707
= 4710 4204
+ 2155 2433
+ 705 4712
= 4713 4215
+ 51 4712
+ 713 4715
= 4716 4219
imp 4714 4717
imp 695 4718
+ 2156 2443
+ 728 4720
= 4721 8
+ 51 4720
+ 732 4723
= 4724 734
imp 4722 4725
imp 695 4726
all 4727
+ 671 2454
+ 750 4729
= 4730 8
+ 51 4729
+ 754 4732
= 4733 382
imp 4731 4734
imp 739 4735
all 4736
all 4737
spec 1469 4707 1470
spec 4738 1 4739
spec 4728 4204 4740
spec 4719 0 4741
mp 695 4742 804
+ 55 2433
+ 811 4744
= 4745 4267
imp 2473 4746
imp 1236 4747
+ 55 2443
+ 820 4749
= 4750 956
imp 2480 4751
imp 1236 4752
all 4753
+ 55 2454
+ 829 4755
= 4756 382
imp 2488 4757
imp 1601 4758
all 4759
all 4760
spec 4458 2426 4459
spec 4761 54 4762
spec 4754 2165 4763
spec 4748 8 4764
mp 1236 4765 1266
mp 2471 4766 2564
mp 4711 4743 4767
= 4148 4708
= 4141 0
= 4705 1639
imp 4770 4771
imp 1637 4772
= 4160 0
+ 54 4160
= 4775 11
imp 4774 4776
imp 1643 4777
all 4778
spec 1656 4148 1657
spec 4779 690 4780
spec 4773 4708 4781
mp 1018 4782 1422
+ 4398 2428
+ 4397 2427
= 4785 4707
+ 4402 2434
= 4787 4712
+ 4405 2437
= 4789 4715
imp 4788 4790
imp 695 4791
+ 4410 2444
= 4793 8
+ 4413 2447
= 4795 734
imp 4794 4796
imp 695 4797
all 4798
+ 4419 2455
= 4800 8
+ 4422 2458
= 4802 382
imp 4801 4803
imp 739 4804
all 4805
all 4806
+ 696 3264
+ 4808 101
= 4809 8
+ 51 4808
+ 4811 770
= 4812 382
imp 4810 4813
imp 739 4814
all 4815
all 4816
all 4817
spec 786 4397 798
spec 4818 2427 4819
spec 4807 1 4820
spec 4799 4707 4821
spec 4792 0 4822
mp 695 4823 804
+ 4434 2474
= 4825 4744
imp 3285 4826
imp 947 4827
+ 4439 2481
= 4829 956
imp 3291 4830
imp 947 4831
all 4832
+ 4445 2489
= 4834 382
imp 3298 4835
imp 961 4836
all 4837
all 4838
+ 55 3264
+ 4840 770
= 4841 382
imp 3306 4842
imp 961 4843
all 4844
all 4845
all 4846
spec 984 1664 996
spec 4847 2426 4848
spec 4839 54 4849
spec 4833 2426 4850
spec 4828 8 4851
mp 947 4852 1002
mp 3283 4853 3428
mp 4786 4824 4854
= 20 4479
+ 4479 0
= 4141 4857
imp 2568 4858
imp 4856 4859
= 4160 11
imp 2023 4861
imp 339 4862
all 4863
= 122 11
imp 340 4865
imp 3755 4866
all 4867
all 4868
spec 459 8 542
spec 4869 101 4870
spec 4864 4398 4871
spec 4860 2428 4872
mp 4467 4873 4527
mp 2567 4874 2652
subst 4770 4784 4708 4855 4875
mp 4769 4783 4876
subst 4706 4709 4205 4768 4877
spec 461 4148 542
subst 4703 4704 4205 4878 4879
mp 4679 4702 4880
mp 1837 4881 1881
subst 4202 4535 4205 4678 4882
subst 4202 4205 4193 4534 4883
mp 4199 4200 4884
intro 4885
mp 4159 4197 4886
+ 1651 0
= 4888 116
imp 4889 83
all 4890
imp 4891 83
= 4089 101
imp 4893 83
all 4894
imp 4895 83
+ 967 0
= 4897 8
imp 4898 83
all 4899
imp 4900 83
= 4168 124
imp 4902 83
all 4903
imp 4904 83
imp 4901 4905
imp 4896 4906
= 4102 116
imp 4908 83
all 4909
imp 4910 83
+ 116 8
= 4108 4912
imp 4913 83
all 4914
imp 4915 83
imp 97 4916
imp 4911 4917
all 4918
+ 740 0
= 4920 101
imp 4921 83
all 4922
imp 4923 83
+ 1285 0
= 4925 124
imp 4926 83
all 4927
imp 4928 83
imp 97 4929
imp 4924 4930
all 4931
all 4932
spec 133 101 542
spec 4933 8 4934
spec 4919 3472 4935
spec 4907 101 4936
mp 583 4937 542
imp 4378 4901
spec 99 3472 542
spec 4939 101 4940
mp 4140 4941 542
mp 4892 4938 4942
mp 4155 4887 4943
mp 4147 4149 4944
intro 4945
mp 625 637 4946
mp 605 620 4947
mp 600 4948 4126
intro 4949
imp 2091 83
= 3467 8
imp 4952 83
all 4953
imp 4954 83
imp 4955 83
= 11 297
imp 4957 83
all 4958
imp 4959 83
imp 4956 4960
spec 509 101 542
spec 4961 54 4962
s 511
+ 4964 0
= 4965 511
imp 4966 83
all 4967
imp 4968 83
spec 161 518 542
+ 54 295
+ 4971 0
= 4972 511
imp 4973 83
all 4974
imp 4975 83
= 4965 4971
imp 4977 83
all 4978
imp 4979 83
s 584
+ 4981 0
+ 54 298
= 4982 4983
imp 4984 83
all 4985
imp 4986 83
+ 4983 0
= 4988 8
imp 4989 83
all 4990
imp 4991 83
= 4982 8
imp 4993 83
all 4994
imp 4995 83
imp 4992 4996
imp 4987 4997
s 643
+ 4999 0
= 5000 20
imp 5001 83
all 5002
imp 5003 83
= 5000 8
imp 5005 83
all 5006
imp 5007 83
imp 97 5008
imp 5004 5009
all 5010
+ 54 208
s 518
spec 114 5013 542
spec 5011 5012 5014
spec 4998 518 5015
+ 5013 1
= 5017 5012
spec 4978 1 542
+ 4964 1
= 5020 0
= 0 4971
= 4971 0
= 4971 1639
imp 2407 5024
imp 1637 5025
= 298 0
= 4983 11
imp 5027 5028
imp 1643 5029
all 5030
spec 1656 208 1657
spec 5031 690 5032
spec 5026 2167 5033
mp 1018 5034 1422
mp 2398 5035 2656
subst 5023 3101 2853 3209 5036
refl 5012
law 5038
subst 5022 5012 2853 5037 5039
+ 2853 1666
+ 2852 1665
= 5042 2852
+ 2858 1673
= 5044 2858
+ 2861 1676
= 5046 2861
imp 5045 5047
imp 695 5048
+ 2869 1684
= 5050 8
+ 2872 1687
= 5052 734
imp 5051 5053
imp 695 5054
all 5055
+ 2881 1696
= 5057 8
+ 2884 1699
= 5059 382
imp 5058 5060
imp 739 5061
all 5062
all 5063
spec 2904 1665 2905
spec 5064 1 5065
spec 5056 2852 5066
spec 5049 0 5067
mp 695 5068 804
+ 2851 1664
= 5070 2851
+ 2857 1672
= 5072 2857
+ 2915 1715
= 5074 2915
imp 5073 5075
imp 695 5076
+ 2868 1683
= 5078 8
+ 2922 1722
= 5080 734
imp 5079 5081
imp 695 5082
all 5083
+ 2880 1695
= 5085 8
+ 2930 1730
= 5087 382
imp 5086 5088
imp 739 5089
all 5090
all 5091
spec 2946 1664 2947
spec 5092 1 5093
spec 5084 2851 5094
spec 5077 8 5095
mp 695 5096 804
+ 2957 1746
= 5098 2957
imp 2956 5099
imp 695 5100
+ 2964 1753
= 5102 734
imp 2963 5103
imp 695 5104
all 5105
+ 2972 1761
= 5107 382
imp 2971 5108
imp 739 5109
all 5110
all 5111
+ 2981 770
= 5113 382
imp 2980 5114
imp 739 5115
all 5116
all 5117
all 5118
spec 786 2158 798
spec 5119 1663 5120
spec 5112 1 5121
spec 5106 2158 5122
spec 5101 20 5123
mp 695 5124 804
mp 2954 5125 3069
mp 5071 5097 5126
mp 5043 5069 5127
= 5013 2853
= 4964 3074
= 5020 3076
imp 1838 5131
imp 5130 5132
= 4981 8
+ 4981 1
= 5135 11
imp 1838 5136
imp 5134 5137
all 5138
= 4999 8
+ 4999 20
= 5141 11
imp 340 5142
imp 5140 5143
all 5144
all 5145
spec 459 5013 542
spec 5146 1 5147
spec 5139 2853 5148
spec 5133 1666 5149
= 4964 0
+ 54 518
+ 54 511
= 5153 0
= 518 2167
= 511 0
= 5153 1639
imp 5156 5157
imp 1637 5158
+ 54 584
= 5160 11
imp 1044 5161
imp 1643 5162
all 5163
spec 1656 518 1657
spec 5164 690 5165
spec 5159 2167 5166
mp 1018 5167 1422
+ 2428 690
+ 2427 689
= 5170 2166
+ 2434 705
= 5172 2176
+ 2437 713
= 5174 2185
imp 5173 5175
imp 695 5176
+ 2444 728
= 5178 8
+ 2447 732
= 5180 734
imp 5179 5181
imp 695 5182
all 5183
+ 2455 750
= 5185 8
+ 2458 754
= 5187 382
imp 5186 5188
imp 739 5189
all 5190
all 5191
spec 4254 689 4255
spec 5192 1 5193
spec 5184 2166 5194
spec 5177 0 5195
mp 695 5196 804
+ 2474 811
= 5198 2244
imp 4264 5199
imp 695 5200
+ 2481 820
= 5202 734
imp 4272 5203
imp 695 5204
all 5205
+ 2489 829
= 5207 382
imp 4280 5208
imp 739 5209
all 5210
all 5211
+ 4290 770
= 5213 382
imp 4289 5214
imp 739 5215
all 5216
all 5217
all 5218
spec 786 2426 798
spec 5219 688 5220
spec 5212 1 5221
spec 5206 2165 5222
spec 5201 8 5223
mp 695 5224 804
mp 4262 5225 4373
mp 5171 5197 5226
= 511 4379
imp 1022 5228
imp 4377 5229
= 584 11
imp 1022 5231
imp 3761 5232
all 5233
spec 4391 54 4392
spec 5234 2428 5235
spec 5230 690 5236
mp 2567 5237 2652
mp 1018 5238 1422
subst 5156 5169 2167 5227 5239
mp 5155 5168 5240
subst 5154 3101 2853 3209 5241
spec 461 518 542
subst 5151 5152 2853 5242 5243
mp 5129 5150 5244
mp 1837 5245 1881
subst 5021 5041 2853 5128 5246
subst 5021 2853 5012 5040 5247
mp 5018 5019 5248
intro 5249
mp 4980 5016 5250
= 196 297
imp 5252 83
all 5253
imp 5254 83
+ 297 8
= 4988 5256
imp 5257 83
all 5258
imp 5259 83
imp 4955 5260
imp 5255 5261
= 196 470
imp 5263 83
all 5264
imp 5265 83
+ 470 8
= 4888 5267
imp 5268 83
all 5269
imp 5270 83
imp 97 5271
imp 5266 5272
all 5273
= 4888 124
imp 5275 83
all 5276
imp 5277 83
imp 97 5278
imp 251 5279
all 5280
all 5281
spec 133 54 542
spec 5282 101 5283
spec 5274 208 5284
spec 5262 54 5285
mp 2086 5286 542
mp 2091 5287 542
mp 4976 5251 5288
mp 4969 4970 5289
intro 5290
mp 4951 4963 5291
mp 2086 542 5292
mp 4140 4950 5293
mp 553 542 5294
intro 5295
mp 2087 4139 5296
intro 5297
dne 5298
mp 553 542 5299
intro 5300
imp 679 653
spec 99 512 542
spec 5302 1 5303
mp 2081 5304 542
mp 595 2043 5305
mp 641 642 5306
intro 5307
mp 625 637 5308
mp 605 620 5309
mp 2055 2065 5308
mp 600 5310 5311
mp 553 542 5312
intro 5313
mp 2082 5301 5314
intro 5315
dne 5316
mp 553 542 5317
intro 5318
mp 590 2080 5319
intro 5320
dne 5321
intro 5322
imp 546 83
= 318 8
imp 5325 83
all 5326
imp 5327 83
imp 5328 83
imp 5329 397
spec 509 8 542
spec 5330 101 5331
mp 5324 5332 542
mp 583 5323 5333
intro 5334
mp 554 542 5335
= 4089 8
imp 5337 83
all 5338
imp 5339 83
imp 4960 2568
imp 5340 5341
spec 194 101 542
spec 5342 1 5343
spec 2074 101 2075
mp 2087 5345 2046
mp 572 5344 5346
= 296 1
imp 5348 83
all 5349
imp 5350 83
imp 5351 83
spec 4961 1 4962
mp 5352 5353 2046
mp 567 5347 5354
intro 5355
mp 595 5356 2077
mp 559 542 5357
intro 5358
s 662
+ 5360 0
= 5361 662
imp 5362 83
all 5363
imp 5364 83
spec 161 967 542
+ 295 54
+ 5367 0
= 5368 662
imp 5369 83
all 5370
imp 5371 83
= 5361 5367
imp 5373 83
all 5374
imp 5375 83
s 666
+ 5377 0
+ 298 54
= 5378 5379
imp 5380 83
all 5381
imp 5382 83
+ 5379 0
= 5384 8
imp 5385 83
all 5386
imp 5387 83
= 5378 8
imp 5389 83
all 5390
imp 5391 83
imp 5388 5392
imp 5383 5393
s 1644
+ 5395 0
= 5396 20
imp 5397 83
all 5398
imp 5399 83
= 5396 8
imp 5401 83
all 5402
imp 5403 83
imp 97 5404
imp 5400 5405
all 5406
+ 208 54
s 967
spec 114 5409 542
spec 5407 5408 5410
spec 5394 967 5411
+ 5409 1
= 5413 5408
spec 5374 1 542
+ 5360 1
= 5416 0
= 0 5367
= 5367 0
+ 2167 690
+ 2166 689
= 5421 2852
+ 2176 705
= 5423 2858
+ 2185 713
= 5425 2861
imp 5424 5426
imp 695 5427
+ 2194 728
= 5429 8
+ 2199 732
= 5431 734
imp 5430 5432
imp 695 5433
all 5434
+ 2208 750
= 5436 8
+ 2213 754
= 5438 382
imp 5437 5439
imp 739 5440
all 5441
all 5442
spec 2233 689 2234
spec 5443 1 5444
spec 5435 2852 5445
spec 5428 0 5446
mp 695 5447 804
+ 2165 688
= 5449 2851
+ 2175 704
= 5451 2857
+ 2244 811
= 5453 2915
imp 5452 5454
imp 695 5455
+ 2193 727
= 5457 8
+ 2253 820
= 5459 734
imp 5458 5460
imp 695 5461
all 5462
+ 2207 749
= 5464 8
+ 2262 829
= 5466 382
imp 5465 5467
imp 739 5468
all 5469
all 5470
spec 2279 688 2280
spec 5471 1 5472
spec 5463 2851 5473
spec 5456 8 5474
mp 695 5475 804
+ 2290 857
= 5477 2957
imp 2289 5478
imp 695 5479
+ 2299 866
= 5481 734
imp 2298 5482
imp 695 5483
all 5484
+ 2308 875
= 5486 382
imp 2307 5487
imp 739 5488
all 5489
all 5490
spec 4648 687 4649
spec 5491 1 5492
spec 5485 2158 5493
spec 5480 20 5494
mp 695 5495 804
mp 2287 5496 2393
mp 5450 5476 5497
mp 5422 5448 5498
= 5367 2402
imp 1022 5500
imp 2400 5501
= 5379 11
imp 1022 5503
imp 2406 5504
all 5505
spec 2419 54 2420
spec 5506 2167 5507
spec 5502 690 5508
mp 2398 5509 2656
mp 1018 5510 1885
subst 5419 5420 2853 5499 5511
refl 5408
law 5513
subst 5418 5408 2853 5512 5514
= 5409 2853
= 5360 3074
= 5416 3076
imp 1838 5518
imp 5517 5519
= 5377 8
+ 5377 1
= 5522 11
imp 1838 5523
imp 5521 5524
all 5525
= 5395 8
+ 5395 20
= 5528 11
imp 340 5529
imp 5527 5530
all 5531
all 5532
spec 459 5409 542
spec 5533 1 5534
spec 5526 2853 5535
spec 5520 1666 5536
= 5360 0
+ 54 967
= 663 0
= 967 2167
= 663 1639
imp 2424 5542
imp 1637 5543
= 667 11
imp 1638 5545
imp 1643 5546
all 5547
spec 1656 967 1657
spec 5548 690 5549
spec 5544 2167 5550
mp 1018 5551 1422
mp 5541 5552 2654
subst 5540 3101 2853 3209 5553
spec 461 967 542
subst 5538 5539 2853 5554 5555
mp 5516 5537 5556
mp 1837 5557 1881
subst 5417 5041 2853 5128 5558
subst 5417 2853 5408 5515 5559
mp 5414 5415 5560
intro 5561
mp 5376 5412 5562
= 5384 3472
imp 5564 83
all 5565
imp 5566 83
imp 200 5567
imp 3471 5568
spec 3491 54 3509
spec 5569 101 5570
mp 2091 5571 542
mp 2086 5572 542
mp 5372 5563 5573
mp 5365 5366 5574
intro 5575
mp 2087 5345 5576
mp 572 5344 5577
= 196 295
imp 5579 83
all 5580
imp 5581 83
= 196 298
imp 5583 83
all 5584
imp 5585 83
imp 4955 200
imp 5586 5587
spec 658 208 659
spec 5588 1 5589
= 967 208
spec 5580 101 542
= 0 295
refl 208
law 5594
subst 5593 208 2167 2656 5595
mp 1018 2578 1885
mp 2567 5597 2652
subst 2424 2429 2167 2566 5598
subst 2424 2167 208 5596 5599
mp 5591 5592 5600
intro 5601
mp 5582 5590 5602
mp 5351 5603 542
mp 641 642 5604
intro 5605
mp 5352 5353 5606
mp 567 5578 5607
intro 5608
mp 2091 5609 4136
mp 559 542 5610
intro 5611
mp 2087 5345 4946
mp 572 5344 5613
mp 567 5614 5607
intro 5615
mp 4140 5616 5293
mp 559 542 5617
intro 5618
mp 2087 5612 5619
intro 5620
dne 5621
mp 559 542 5622
intro 5623
mp 2087 5345 5308
mp 572 5344 5625
mp 5352 5353 5308
mp 567 5626 5627
mp 559 542 5628
intro 5629
mp 2082 5624 5630
intro 5631
dne 5632
mp 559 542 5633
intro 5634
mp 590 5359 5635
intro 5636
dne 5637
intro 5638
mp 583 5639 5333
intro 5640
mp 560 5336 5641
intro 5642
mp 563 579 5643
mp 547 542 5644
intro 5645
dne 5646
mp 546 542 5647
intro 5648
gen 5649
mp 530 542 5650
intro 5651
dne 5652
intro 5653
mp 531 542 542
intro 5655
intro 5656
mp 533 542 5657
intro 5658
dne 5659
mp 531 5654 5660
intro 5661
mp 525 542 542
intro 5663
intro 5664
mp 533 542 5665
intro 5666
dne 5667
mp 525 5662 5668
intro 5669
+ 512 0
= 5671 1
imp 5672 83
all 5673
imp 5674 83
imp 5675 83
= 591 8
imp 5677 83
all 5678
imp 5679 83
imp 5680 83
= 10 585
imp 5682 83
all 5683
imp 5684 83
imp 5681 5685
spec 293 519 542
spec 5686 1 5687
imp 5680 200
imp 589 5689
spec 658 519 659
spec 5690 1 5691
= 5539 519
spec 514 967 542
+ 2156 672
+ 463 5695
+ 669 5696
+ 51 5697
= 0 512
= 512 0
+ 2156 54
+ 463 5701
+ 669 5702
+ 51 5703
+ 670 54
+ 463 5705
+ 669 5706
+ 51 5707
+ 5704 5708
+ 5703 5707
= 5710 5697
+ 51 682
+ 51 688
+ 5712 5713
+ 51 675
= 5714 5715
imp 807 5716
imp 695 5717
= 808 8
= 812 734
imp 5719 5720
imp 695 5721
all 5722
= 821 382
imp 818 5724
imp 739 5725
all 5726
all 5727
+ 744 101
= 5729 8
+ 828 770
= 5731 382
imp 5730 5732
imp 739 5733
all 5734
all 5735
all 5736
spec 786 5703 798
spec 5737 5707 5738
spec 5728 1 5739
spec 5723 5697 5740
spec 5718 0 5741
mp 695 5742 804
+ 5702 5706
= 5744 5696
+ 51 681
+ 51 687
+ 5746 5747
+ 51 674
= 5748 5749
imp 853 5750
imp 695 5751
= 854 8
= 858 734
imp 5753 5754
imp 695 5755
all 5756
= 867 382
imp 864 5758
imp 739 5759
all 5760
all 5761
+ 743 101
= 5763 8
+ 874 770
= 5765 382
imp 5764 5766
imp 739 5767
all 5768
all 5769
all 5770
spec 786 5702 798
spec 5771 5706 5772
spec 5762 1 5773
spec 5757 5696 5774
spec 5752 8 5775
mp 695 5776 804
+ 5701 5705
= 5778 5695
+ 51 680
+ 51 686
+ 5780 5781
+ 51 673
= 5782 5783
imp 899 5784
imp 695 5785
= 900 8
= 904 734
imp 5787 5788
imp 695 5789
all 5790
= 913 382
imp 910 5792
imp 739 5793
all 5794
all 5795
+ 742 101
= 5797 8
+ 920 770
= 5799 382
imp 5798 5800
imp 739 5801
all 5802
all 5803
all 5804
spec 786 5701 798
spec 5805 5705 5806
spec 5796 1 5807
spec 5791 5695 5808
spec 5786 20 5809
mp 695 5810 804
spec 954 101 1000
mp 947 5812 1002
mp 945 5813 1012
mp 5779 5811 5814
mp 5745 5777 5815
mp 5711 5743 5816
= 54 5708
= 518 5704
= 511 683
+ 683 0
= 512 5821
imp 1022 5822
imp 5820 5823
= 584 8
= 585 11
imp 1022 5826
imp 5825 5827
all 5828
+ 643 20
= 5830 11
imp 340 5831
imp 1027 5832
all 5833
all 5834
spec 459 518 542
spec 5835 54 5836
spec 5829 5704 5837
spec 5824 5708 5838
+ 2156 1
+ 463 5840
+ 669 5841
+ 51 5842
+ 5843 5708
+ 5842 5707
= 5845 5703
+ 51 1047
+ 5847 5713
= 5848 5712
imp 1110 5849
imp 695 5850
= 1111 8
= 1114 734
imp 5852 5853
imp 695 5854
all 5855
= 1121 382
imp 1119 5857
imp 739 5858
all 5859
all 5860
+ 1078 101
= 5862 8
+ 1128 770
= 5864 382
imp 5863 5865
imp 739 5866
all 5867
all 5868
all 5869
spec 786 5842 798
spec 5870 5707 5871
spec 5861 1 5872
spec 5856 5703 5873
spec 5851 0 5874
mp 695 5875 804
+ 5841 5706
= 5877 5702
+ 51 1046
+ 5879 5747
= 5880 5746
imp 1152 5881
imp 695 5882
= 1153 8
= 1156 734
imp 5884 5885
imp 695 5886
all 5887
= 1163 382
imp 1161 5889
imp 739 5890
all 5891
all 5892
+ 1077 101
= 5894 8
+ 1170 770
= 5896 382
imp 5895 5897
imp 739 5898
all 5899
all 5900
all 5901
spec 786 5841 798
spec 5902 5706 5903
spec 5893 1 5904
spec 5888 5702 5905
spec 5883 8 5906
mp 695 5907 804
+ 5840 5705
= 5909 5701
+ 51 1045
+ 5911 5781
= 5912 5780
imp 1194 5913
imp 695 5914
= 1195 8
= 1198 734
imp 5916 5917
imp 695 5918
all 5919
= 1205 382
imp 1203 5921
imp 739 5922
all 5923
all 5924
+ 1076 101
= 5926 8
+ 1212 770
= 5928 382
imp 5927 5929
imp 739 5930
all 5931
all 5932
all 5933
spec 786 5840 798
spec 5934 5705 5935
spec 5925 1 5936
spec 5920 5701 5937
spec 5915 20 5938
mp 695 5939 804
spec 1241 101 1263
mp 947 5941 1002
mp 1236 5942 1266
mp 5910 5940 5943
mp 5878 5908 5944
mp 5846 5876 5945
= 101 5843
= 116 1048
+ 1048 0
= 511 5949
imp 1022 5950
imp 5948 5951
spec 5234 5843 5235
spec 5952 5708 5953
= 0 1048
= 1048 0
+ 1 5842
= 1302 5
= 1047 0
+ 1 5841
= 1306 5
= 1046 0
+ 1 5840
= 1310 5
= 1045 0
= 1045 2
refl 5840
law 5967
subst 5966 2156 101 2616 5968
subst 5965 2596 101 2598 5969
refl 5963
law 5971
subst 5964 5840 101 5970 5972
+ 0 1045
= 1046 5974
refl 5841
law 5976
subst 5975 463 1 1339 5977
subst 5962 5963 552 5973 5978
subst 5962 552 101 2583 5979
refl 5960
law 5981
subst 5961 5841 101 5980 5982
+ 0 1046
= 1047 5984
refl 5842
law 5986
subst 5985 669 1 1350 5987
subst 5959 5960 552 5983 5988
subst 5959 552 101 2583 5989
refl 5957
law 5991
subst 5958 5842 101 5990 5992
+ 0 1047
= 1048 5994
refl 5843
law 5996
subst 5995 51 1 1361 5997
subst 5956 5957 552 5993 5998
subst 5956 552 101 2583 5999
subst 5955 5843 101 6000 5997
mp 5947 5954 6001
= 54 5707
spec 1372 5707 1374
= 54 5706
spec 1378 5706 1384
= 54 5705
spec 1388 5705 1394
spec 1398 54 1404
mp 1406 6009 1417
mp 6007 6008 6010
mp 6005 6006 6011
mp 6003 6004 6012
mp 5818 6002 6013
subst 5156 5844 5704 5946 6014
mp 5819 5839 6015
mp 5818 6016 6013
subst 5700 5709 5698 5817 6017
refl 519
law 6019
subst 5699 519 5698 6018 6020
+ 5708 5704
+ 5707 5703
= 6023 5697
+ 5713 5712
= 6025 5715
imp 1477 6026
imp 695 6027
= 1478 8
= 1480 734
imp 6029 6030
imp 695 6031
all 6032
= 1486 382
imp 1485 6034
imp 739 6035
all 6036
all 6037
+ 749 101
= 6039 8
+ 829 770
= 6041 382
imp 6040 6042
imp 739 6043
all 6044
all 6045
all 6046
spec 786 5707 798
spec 6047 5703 6048
spec 6038 1 6049
spec 6033 5697 6050
spec 6028 0 6051
mp 695 6052 804
+ 5706 5702
= 6054 5696
+ 5747 5746
= 6056 5749
imp 1516 6057
imp 695 6058
= 1517 8
= 1519 734
imp 6060 6061
imp 695 6062
all 6063
= 1525 382
imp 1524 6065
imp 739 6066
all 6067
all 6068
+ 748 101
= 6070 8
+ 875 770
= 6072 382
imp 6071 6073
imp 739 6074
all 6075
all 6076
all 6077
spec 786 5706 798
spec 6078 5702 6079
spec 6069 1 6080
spec 6064 5696 6081
spec 6059 8 6082
mp 695 6083 804
+ 5705 5701
= 6085 5695
+ 5781 5780
= 6087 5783
imp 1555 6088
imp 695 6089
= 1556 8
= 1558 734
imp 6091 6092
imp 695 6093
all 6094
= 1564 382
imp 1563 6096
imp 739 6097
all 6098
all 6099
+ 747 101
= 6101 8
+ 921 770
= 6103 382
imp 6102 6104
imp 739 6105
all 6106
all 6107
all 6108
spec 786 5705 798
spec 6109 5701 6110
spec 6100 1 6111
spec 6095 5695 6112
spec 6090 20 6113
mp 695 6114 804
spec 1596 101 1627
mp 1236 6116 1266
mp 945 6117 1012
mp 6086 6115 6118
mp 6055 6084 6119
mp 6024 6053 6120
= 967 5704
+ 689 0
= 663 6123
imp 2424 6124
imp 1369 6125
spec 5548 5708 5549
spec 6126 5704 6127
+ 670 1
+ 463 6129
+ 669 6130
+ 51 6131
+ 5708 6132
+ 5707 6131
= 6134 5707
+ 51 1664
+ 5713 6136
= 6137 5713
imp 1712 6138
imp 695 6139
= 1713 8
= 1716 734
imp 6141 6142
imp 695 6143
all 6144
= 1723 382
imp 1721 6146
imp 739 6147
all 6148
all 6149
spec 6047 6131 6048
spec 6150 1 6151
spec 6145 5707 6152
spec 6140 0 6153
mp 695 6154 804
+ 5706 6130
= 6156 5706
+ 51 1663
+ 5747 6158
= 6159 5747
imp 1743 6160
imp 695 6161
= 1744 8
= 1747 734
imp 6163 6164
imp 695 6165
all 6166
= 1754 382
imp 1752 6168
imp 739 6169
all 6170
all 6171
spec 6078 6130 6079
spec 6172 1 6173
spec 6167 5706 6174
spec 6162 8 6175
mp 695 6176 804
+ 5705 6129
= 6178 5705
+ 51 1662
+ 5781 6180
= 6181 5781
imp 1774 6182
imp 695 6183
= 1775 8
= 1778 734
imp 6185 6186
imp 695 6187
all 6188
= 1785 382
imp 1783 6190
imp 739 6191
all 6192
all 6193
spec 6109 6129 6110
spec 6194 1 6195
spec 6189 5705 6196
spec 6184 20 6197
mp 695 6198 804
spec 1808 101 1829
mp 695 6200 804
mp 947 6201 1002
mp 6179 6199 6202
mp 6157 6177 6203
mp 6135 6155 6204
= 1 6132
= 946 6123
imp 1838 6207
imp 1369 6208
spec 1845 5708 1846
spec 6209 6132 6210
mp 5818 6211 6013
= 1 6131
spec 1852 6131 1853
= 1 6130
spec 1857 6130 1858
= 1 6129
spec 1862 6129 1863
spec 1867 1 1868
mp 1870 6219 1876
mp 6217 6218 6220
mp 6215 6216 6221
mp 6213 6214 6222
mp 6206 6212 6223
subst 1661 6133 5708 6205 6224
subst 1022 946 5708 6225 1884
mp 5818 6128 6226
+ 5708 5843
+ 5707 5842
= 6229 5703
+ 5713 5847
= 6231 5712
imp 1917 6232
imp 695 6233
= 1918 8
= 1920 734
imp 6235 6236
imp 695 6237
all 6238
= 1926 382
imp 1925 6240
imp 739 6241
all 6242
all 6243
spec 6047 5842 6048
spec 6244 1 6245
spec 6239 5703 6246
spec 6234 0 6247
mp 695 6248 804
+ 5706 5841
= 6250 5702
+ 5747 5879
= 6252 5746
imp 1945 6253
imp 695 6254
= 1946 8
= 1948 734
imp 6256 6257
imp 695 6258
all 6259
= 1954 382
imp 1953 6261
imp 739 6262
all 6263
all 6264
spec 6078 5841 6079
spec 6265 1 6266
spec 6260 5702 6267
spec 6255 8 6268
mp 695 6269 804
+ 5705 5840
= 6271 5701
+ 5781 5911
= 6273 5780
imp 1973 6274
imp 695 6275
= 1974 8
= 1976 734
imp 6277 6278
imp 695 6279
all 6280
= 1982 382
imp 1981 6282
imp 739 6283
all 6284
all 6285
spec 6109 5840 6110
spec 6286 1 6287
spec 6281 5701 6288
spec 6276 20 6289
mp 695 6290 804
spec 2003 101 2015
mp 1236 6292 1266
mp 947 6293 1002
mp 6272 6291 6294
mp 6251 6270 6295
mp 6230 6249 6296
= 662 6123
imp 2568 6298
imp 1369 6299
spec 2575 5708 2576
spec 6300 5843 6301
mp 5818 6302 6013
mp 5947 6303 6001
subst 2424 6228 5704 6297 6304
mp 6122 6227 6305
subst 5540 6022 5698 6121 6306
subst 5540 5698 519 6021 6307
mp 5693 5694 6308
intro 6309
mp 516 5692 6310
mp 5675 6311 542
mp 641 642 6312
intro 6313
mp 5676 5688 6314
mp 516 542 6315
mp 534 5670 6316
intro 6317
imp 541 83
imp 536 6319
mp 541 542 542
intro 6321
intro 6322
mp 6320 542 6323
intro 6324
dne 6325
mp 541 6318 6326
intro 6327
mp 536 542 542
intro 6329
intro 6330
mp 6320 542 6331
intro 6332
dne 6333
mp 536 6328 6334
intro 6335
imp 535 83
imp 521 6337
mp 535 542 542
intro 6339
intro 6340
mp 6338 542 6341
intro 6342
dne 6343
mp 535 6336 6344
intro 6345
mp 521 542 542
intro 6347
intro 6348
mp 6338 542 6349
intro 6350
dne 6351
mp 521 6346 6352
intro 6353
imp 520 1870
+ 526 1
= 6356 1
imp 6357 83
all 6358
imp 6359 83
imp 6360 83
imp 516 6361
imp 6362 83
imp 516 6363
imp 6364 83
imp 6355 6365
imp 6366 83
imp 6338 83
imp 2081 245
= 318 585
imp 6370 83
all 6371
imp 6372 83
* 585 0
+ 6374 101
= 6375 1
imp 6376 83
all 6377
imp 6378 83
imp 6379 83
imp 6373 6380
imp 6381 83
imp 589 6382
imp 6383 83
imp 6369 6384
imp 6385 83
imp 2081 171
+ 6374 8
= 6388 1
imp 6389 83
all 6390
imp 6391 83
imp 6392 83
imp 5685 6393
imp 6394 83
imp 589 6395
imp 6396 83
imp 6387 6397
imp 6398 83
imp 6399 340
imp 6386 6400
= 585 1
imp 6402 246
= 149 644
imp 6404 83
all 6405
imp 6406 83
* 644 0
+ 6408 20
= 6409 1
imp 6410 83
all 6411
imp 6412 83
imp 6413 83
imp 6407 6414
imp 6415 83
imp 648 6416
imp 6417 83
imp 6403 6418
imp 6419 83
imp 6402 171
= 10 644
imp 6422 83
all 6423
imp 6424 83
+ 6408 8
= 6426 1
imp 6427 83
all 6428
imp 6429 83
imp 6430 83
imp 6425 6431
imp 6432 83
imp 648 6433
imp 6434 83
imp 6421 6435
imp 6436 83
imp 6437 93
imp 6420 6438
all 6439
= 421 1
imp 6441 83
all 6442
imp 6443 83
imp 6444 83
imp 420 6445
imp 6446 83
imp 251 6447
imp 6448 83
imp 247 6449
imp 6450 83
imp 245 171
= 355 1
imp 6453 83
all 6454
imp 6455 83
imp 6456 83
imp 230 6457
imp 6458 83
imp 251 6459
imp 6460 83
imp 6452 6461
imp 6462 83
imp 6463 93
imp 6451 6464
all 6465
all 6466
spec 437 1 542
spec 6467 519 6468
spec 6440 8 6469
spec 6401 1 6470
mp 6368 6471 542
intro 1876
mp 6355 542 6473
mp 516 542 542
* 519 1
+ 6476 1
= 6477 1
spec 6358 1 542
* 512 1
+ 6480 1
= 6481 0
= 6481 2
= 6480 0
* 5539 1
mul0 5539
law 6486
* 0 1
= 6480 6488
+ 967 54
+ 662 54
= 6491 0
= 5153 196
+ 0 116
= 117 6494
spec 18 101 542
spec 6495 54 6496
refl 5152
law 6498
subst 6493 518 967 6497 6499
+ 662 0
+ 54 117
= 6501 6502
+ 3472 0
+ 54 11
= 6504 6505
all 6506
spec 26 54 542
spec 6507 101 6508
spec 6503 54 6509
subst 6492 5152 5539 6500 6510
+ 0 54
= 512 6512
subst 6513 518 967 6497 6020
subst 5700 6490 5539 6511 6514
refl 6476
law 6516
subst 6489 519 5539 6515 6517
subst 6484 6485 1 6487 6518
refl 6477
law 6520
subst 6483 6476 1 6519 6521
subst 6482 694 1 2604 6522
mp 6478 6479 6523
intro 6524
mp 6360 6475 6525
intro 6526
intro 6527
mp 6364 6474 6528
intro 6529
mp 6367 6472 6530
intro 6531
mp 517 6354 6532
intro 6533
imp 6399 171
spec 451 519 542
spec 6535 8 6536
mp 6368 6537 542
mp 246 6534 6538
intro 6539
imp 6320 83
imp 2086 248
= 117 54
imp 6543 83
all 6544
imp 6545 83
imp 6546 171
imp 6547 83
imp 6542 6548
imp 6549 83
imp 6550 634
= 28 297
imp 6552 83
all 6553
imp 6554 83
imp 6555 631
= 4089 20
imp 6557 83
all 6558
imp 6559 83
imp 6560 171
imp 6561 83
imp 6556 6562
imp 6563 83
imp 6564 4960
all 6565
spec 413 20 542
spec 6566 54 6567
spec 6551 0 6568
mp 6541 6569 542
mp 397 6540 6570
intro 6571
imp 6399 2073
imp 449 2073
all 6574
spec 400 1 542
spec 6575 519 6576
spec 6573 8 6577
mp 6368 6578 542
mp 498 6572 6579
intro 6580
intro 6581
intro 6582
intro 6583
gen 6584
gen 6585
gen 6586
gen 6587
intro 6588
imp 184 83
spec 293 0 542
spec 292 8 6591
mp 6590 6592 542
mp 166 542 6593
intro 6594
dne 6595
intro 6596
gen 6597
gen 6598
mp 510 6589 6599
intro 6600
mp 494 542 542
intro 6602
intro 6603
mp 501 542 6604
intro 6605
dne 6606
spec 91 8 542
mp 493 6607 6608
= 0 4082
spec 6 0 542
refl 5
law 6612
subst 6610 5 0 6611 6613
subst 93 5 8 6609 6614
intro 6615
gen 6616
gen 6617
mp 506 6601 6618
intro 6619
* 740 8
+ 6621 297
* 470 8
+ 6623 116
+ 6622 6624
= 6625 0
* 471 0
+ 6627 473
+ 740 470
* 6629 8
+ 297 116
+ 6630 6631
= 6632 0
+ 70 473
+ 137 6631
+ 137 0
= 6635 6636
refl 6634
law 6638
subst 6637 473 8 542 6639
+ 64 6631
= 6632 6641
refl 6628
law 6643
subst 6642 471 20 542 6644
subst 6633 6634 382 6640 6645
* 0 297
* 0 470
+ 101 116
+ 6648 6649
+ 6647 6650
= 0 6632
+ 6647 6648
+ 6653 6649
* 8 470
* 8 740
+ 6655 6656
+ 6657 0
+ 6656 0
+ 6655 6659
= 6658 6660
* 20 740
+ 6662 8
+ 6663 0
+ 6662 11
= 6664 6665
all 6666
spec 26 6647 542
spec 6667 6648 6668
spec 6661 6649 6669
+ 6653 473
+ 6657 6631
= 6672 6658
+ 0 297
= 4089 6674
spec 18 116 542
spec 6675 101 6676
refl 6671
law 6678
subst 6673 473 6649 6677 6679
+ 0 6631
= 6632 6681
= 6630 0
+ 297 470
* 6684 0
+ 470 740
* 6686 8
= 6687 0
+ 477 475
+ 6623 6621
= 6690 0
+ 6647 475
+ 6655 6621
+ 6655 0
= 6693 6694
* 740 0
* 0 740
= 6696 6697
spec 66 470 542
spec 6698 0 6699
refl 6692
law 6701
subst 6695 475 6648 6700 6702
+ 0 6621
= 6690 6704
= 475 6648
spec 66 297 542
spec 6706 0 6707
refl 6689
law 6709
subst 6705 477 6647 6708 6710
subst 6691 6692 6653 6703 6711
* 6686 0
+ 475 6696
= 6713 6714
+ 740 8
* 6716 0
+ 6696 59
= 6717 6718
all 6719
spec 80 297 542
spec 6720 470 6721
spec 6715 0 6722
subst 6688 6689 6653 6712 6723
= 6630 64
+ 0 740
= 4920 6726
spec 18 470 542
spec 6727 297 6728
refl 6627
law 6730
subst 6725 471 6684 6729 6731
subst 6683 6685 6653 6724 6732
subst 6682 6627 6653 6733 6644
subst 6633 6671 6654 6680 6734
subst 6633 6654 6651 6670 6735
subst 6652 6628 6651 6736 6644
+ 6648 116
+ 6647 101
+ 6738 6739
+ 6656 297
+ 6655 116
+ 6741 6742
= 6743 0
+ 6647 6649
+ 6648 6745
+ 6656 6694
= 6747 6660
* 20 761
+ 6749 11
+ 6749 0
+ 8 6751
= 6750 6752
all 6753
spec 37 6648 542
spec 6754 6647 6755
spec 6748 6649 6756
+ 116 6739
+ 6648 6758
+ 297 6742
+ 6656 6760
= 6761 6659
= 6760 0
+ 6647 473
+ 6655 6631
= 6765 6694
refl 6764
law 6767
subst 6766 473 6649 6677 6768
+ 297 6694
+ 6655 4089
= 6770 6771
+ 470 11
+ 8 4102
= 6773 6774
all 6775
spec 37 116 542
spec 6776 6647 6777
spec 6772 101 6778
subst 6763 6764 6745 6769 6779
refl 6759
law 6781
subst 6762 6758 6745 6780 6782
+ 6741 0
+ 6656 4089
= 6784 6785
+ 6749 8
+ 6787 0
= 6788 6750
all 6789
spec 26 6648 542
spec 6790 116 6791
spec 6786 6739 6792
subst 6744 6759 6746 6783 6793
subst 6744 6746 6651 6757 6794
+ 6738 478
+ 6741 6624
= 6797 6784
= 6624 6494
refl 478
law 6800
subst 6799 477 6647 6708 6801
refl 6796
law 6803
subst 6798 478 6739 6802 6804
+ 0 6624
= 6625 6806
= 6622 6674
refl 476
law 6809
subst 6808 475 6648 6700 6810
refl 479
law 6812
subst 6807 476 6738 6811 6813
subst 6626 6796 6740 6805 6814
subst 6626 6740 6651 6795 6815
subst 6626 6651 6628 6737 6816
subst 6626 6628 382 6646 6817
intro 6818
intro 6819
gen 6820
gen 6821
gen 6822
gen 6823
gen 6824
gen 6825
gen 6826
mp 489 6620 6827
intro 6828
+ 670 8
= 0 6830
= 6830 0
= 6830 16
refl 464
law 6834
subst 6833 463 1 1339 6835
subst 6832 5 0 6611 6836
subst 6831 464 0 6837 6835
subst 340 0 464 6838 542
intro 6839
gen 6840
gen 6841
gen 6842
mp 469 6829 6843
intro 6844
= 9 0
spec 18 0 542
spec 17 54 6847
+ 8 54
= 0 6849
= 6849 0
s 2
s 4487
= 6853 173
add0 0
law 6855
refl 6852
law 6857
subst 6854 2 0 6856 6858
addS 0 1
law 6860
subst 6851 6852 173 6859 6861
refl 6512
law 6863
subst 6850 6512 173 6862 6864
subst 6846 6512 196 6848 6865
gen 6866
mp 462 6845 6867
intro 6868
= 473 0
+ 8 20
+ 20 101
= 6872 28
refl 6871
law 6874
subst 6873 20 0 542 6875
+ 0 101
= 473 6877
refl 453
law 6879
subst 6878 101 8 542 6880
subst 6870 6871 11 6876 6881
intro 6882
intro 6883
gen 6884
gen 6885
gen 6886
gen 6887
mp 460 6869 6888
intro 6889
imp 246 1870
+ 70 1
= 6892 1
imp 6893 83
all 6894
imp 6895 83
imp 6896 83
imp 278 6897
imp 6898 83
imp 278 6899
imp 6900 83
imp 6891 6901
imp 6902 83
imp 559 246
* 116 0
+ 6905 20
= 6906 1
imp 6907 83
all 6908
imp 6909 83
imp 6910 83
imp 546 6911
imp 6912 83
imp 2086 6913
imp 6914 83
imp 6904 6915
imp 6916 83
imp 559 171
+ 6905 8
= 6919 1
imp 6920 83
all 6921
imp 6922 83
imp 6923 83
imp 255 6924
imp 6925 83
imp 2086 6926
imp 6927 83
imp 6918 6928
imp 6929 83
imp 6930 93
imp 6917 6931
all 6932
spec 6467 8 6468
spec 6933 0 6934
spec 6465 1 6935
mp 449 6936 542
mp 6891 542 6473
mp 278 542 542
* 8 1
+ 6940 1
= 6941 1
spec 6894 1 542
* 20 1
+ 6944 1
= 6945 0
= 6945 2
mul0 8
law 6948
refl 6941
law 6950
subst 6947 6940 1 6949 6951
subst 6946 694 1 2604 6952
mp 6942 6943 6953
intro 6954
mp 6896 6939 6955
intro 6956
intro 6957
mp 6900 6938 6958
intro 6959
mp 6903 6937 6960
intro 6961
gen 6962
gen 6963
mp 452 6890 6964
intro 6965
imp 245 83
= 318 116
imp 6968 83
all 6969
imp 6970 83
imp 6971 423
imp 6972 83
= 6906 297
imp 6974 83
all 6975
imp 6976 83
imp 6977 83
imp 546 6978
imp 6979 83
imp 322 6975
imp 6981 83
imp 547 83
imp 93 6983
= 296 297
imp 6985 83
all 6986
imp 6987 83
+ 333 101
= 6989 297
imp 6990 83
imp 6988 6991
imp 6992 83
= 3467 470
imp 6994 83
all 6995
imp 6996 83
* 297 20
+ 6998 116
= 6999 470
imp 7000 83
imp 6997 7001
imp 7002 83
= 10 470
imp 7004 83
all 7005
imp 7006 83
* 297 8
+ 7008 0
= 7009 470
imp 7010 83
imp 7007 7011
imp 7012 83
imp 2568 83
imp 40 7014
imp 7015 83
imp 7013 7016
imp 7003 7017
= 3479 740
imp 7019 83
all 7020
imp 7021 83
* 470 101
+ 7023 297
= 7024 740
imp 7025 83
imp 7022 7026
imp 7027 83
= 10 740
imp 7029 83
all 7030
imp 7031 83
+ 6623 0
= 7033 740
imp 7034 83
imp 7032 7035
imp 7036 83
imp 2023 83
imp 339 7038
imp 7039 83
imp 7037 7040
imp 7028 7041
all 7042
= 318 761
imp 7044 83
all 7045
imp 7046 83
* 740 116
+ 7048 20
= 7049 761
imp 7050 83
imp 7047 7051
imp 7052 83
= 10 761
imp 7054 83
all 7055
imp 7056 83
+ 6621 0
= 7058 761
imp 7059 83
imp 7057 7060
imp 7061 83
imp 3755 341
imp 7063 83
imp 7062 7064
imp 7053 7065
all 7066
all 7067
v n9
= 318 7069
imp 7070 83
all 7071
imp 7072 83
* 761 101
+ 7074 20
= 7075 7069
imp 7076 83
imp 7073 7077
imp 7078 83
= 10 7069
imp 7080 83
all 7081
imp 7082 83
* 761 8
+ 7084 0
= 7085 7069
imp 7086 83
imp 7083 7087
imp 7088 83
imp 7089 343
imp 7079 7090
all 7091
all 7092
all 7093
v n10
= 324 7095
imp 7096 83
imp 322 7097
imp 7098 83
= 334 7095
imp 7100 83
imp 332 7101
imp 7102 83
imp 7103 343
imp 7099 7104
all 7105
all 7106
all 7107
all 7108
spec 350 297 542
spec 7109 116 7110
spec 7094 8 7111
spec 7068 101 7112
spec 7043 0 7113
spec 7018 20 7114
mp 6993 7115 542
mp 6982 7116 542
mp 547 542 542
intro 7118
intro 7119
mp 6984 7117 7120
intro 7121
dne 7122
intro 7123
mp 322 542 542
mp 6974 7125 542
intro 7126
mp 6982 7124 7127
mp 547 542 7128
intro 7129
gen 7130
mp 6976 542 7131
intro 7132
dne 7133
intro 7134
mp 6977 542 542
intro 7136
intro 7137
mp 6979 542 7138
intro 7139
dne 7140
mp 6977 7135 7141
intro 7142
mp 546 542 542
intro 7144
intro 7145
mp 6979 542 7146
intro 7147
dne 7148
mp 546 7143 7149
intro 7150
= 8 116
imp 559 7152
imp 2086 6980
imp 7154 83
imp 7153 7155
mp 7154 542 542
intro 7157
intro 7158
mp 7156 542 7159
intro 7160
dne 7161
= 1 101
imp 7163 83
imp 1838 83
imp 7165 200
imp 91 7166
spec 190 1 542
spec 7167 101 7168
spec 91 101 542
mp 567 7169 7170
subst 171 1 101 542 1876
mp 559 542 7172
intro 7173
mp 7164 7171 7174
mp 2086 7162 7175
mp 6980 7151 7176
intro 7177
mp 6971 542 542
mp 422 7179 542
intro 7180
mp 6973 7178 7181
mp 40 542 7182
intro 7183
gen 7184
mp 424 542 7185
intro 7186
dne 7187
intro 7188
mp 425 542 542
intro 7190
intro 7191
mp 427 542 7192
intro 7193
dne 7194
mp 425 7189 7195
intro 7196
mp 420 542 542
intro 7198
intro 7199
mp 427 542 7200
intro 7201
dne 7202
mp 420 7197 7203
intro 7204
mp 429 542 542
intro 7206
intro 7207
mp 431 542 7208
intro 7209
dne 7210
= 1 20
imp 7212 83
spec 7167 20 7168
spec 91 20 542
mp 551 7214 7215
subst 171 1 20 542 1876
mp 245 542 7217
intro 7218
mp 7213 7216 7219
mp 251 7211 7220
mp 428 7205 7221
mp 93 542 7222
intro 7223
mp 353 542 542
intro 7225
intro 7226
mp 365 542 7227
intro 7228
dne 7229
mp 245 7230 542
refl 0
law 7232
subst 503 0 101 7231 7233
mp 416 542 542
intro 7235
intro 7236
mp 431 542 7237
intro 7238
dne 7239
mp 245 7240 542
subst 340 101 0 7234 7241
mp 93 542 7242
intro 7243
mp 6967 7224 7244
intro 7245
dne 7246
intro 7247
intro 7248
gen 7249
gen 7250
gen 7251
gen 7252
mp 438 6966 7253
intro 7254
imp 106 83
= 16 20
spec 395 8 542
= 6871 0
mp 406 542 542
intro 7260
intro 7261
mp 409 542 7262
intro 7263
dne 7264
= 117 8
imp 7266 83
all 7267
imp 7268 83
imp 7269 83
imp 7270 634
spec 186 20 542
spec 7271 8 7272
mp 7256 7273 542
mp 405 7265 7274
spec 17 8 6847
subst 7259 11 20 7275 7276
mp 7257 7258 7277
intro 7278
mp 397 542 7279
intro 7280
mp 407 542 542
intro 7282
intro 7283
mp 409 542 7284
intro 7285
dne 7286
mp 106 7287 542
subst 503 0 1 7288 7233
subst 634 1 0 7289 7215
mp 397 542 7290
intro 7291
mp 7256 7281 7292
intro 7293
dne 7294
intro 7295
gen 7296
gen 7297
gen 7298
mp 414 7255 7299
intro 7300
= 6636 116
imp 7302 83
imp 255 7303
imp 7304 83
imp 7305 83
all 7306
imp 7307 83
imp 251 7308
imp 7309 83
imp 6452 7310
imp 7311 83
imp 7312 83
all 7313
= 231 297
imp 7315 83
imp 230 7316
imp 7317 83
imp 7318 83
all 7319
imp 7320 83
imp 278 7321
imp 7322 83
imp 274 7323
imp 7324 83
imp 7325 83
all 7326
imp 7327 83
spec 286 20 542
spec 7328 8 7329
= 28 116
imp 7331 83
all 7332
imp 7333 83
+ 8 70
= 7335 101
spec 7332 70 542
+ 20 137
= 7338 0
= 136 297
imp 7340 83
imp 332 7341
imp 7342 83
imp 7343 83
all 7344
imp 7345 83
imp 2086 7346
imp 7347 83
imp 6904 7348
imp 7349 83
= 0 116
imp 559 7351
= 6919 297
imp 7353 83
all 7354
imp 7355 83
imp 7356 83
imp 255 7357
imp 7358 83
imp 2086 7359
imp 7360 83
imp 7352 7361
imp 7362 83
imp 7363 7302
imp 7350 7364
= 116 1
imp 7366 246
+ 6998 0
= 7368 470
imp 7369 83
imp 7007 7370
imp 7371 83
imp 7372 83
all 7373
imp 7374 83
imp 5255 7375
imp 7376 83
imp 7367 7377
imp 7378 83
= 0 297
imp 7366 7380
+ 477 8
= 7382 470
imp 7383 83
all 7384
imp 7385 83
imp 7386 83
imp 332 7387
imp 7388 83
imp 5255 7389
imp 7390 83
imp 7381 7391
imp 7392 83
imp 7393 335
imp 7379 7394
all 7395
= 257 740
imp 7397 83
imp 255 7398
imp 7399 83
imp 7400 83
all 7401
imp 7402 83
imp 251 7403
imp 7404 83
imp 247 7405
imp 7406 83
= 0 470
imp 245 7408
= 355 740
imp 7410 83
all 7411
imp 7412 83
imp 7413 83
imp 230 7414
imp 7415 83
imp 251 7416
imp 7417 83
imp 7409 7418
imp 7419 83
= 231 470
imp 7420 7421
imp 7407 7422
all 7423
all 7424
spec 378 101 542
spec 7425 20 7426
spec 7396 0 7427
spec 7365 8 7428
mp 7312 7429 542
mp 432 7430 542
* 0 20
+ 7432 8
+ 137 20
= 0 7434
= 7434 45
* 0 101
= 354 7437
spec 66 20 542
spec 7438 0 7439
refl 382
law 7441
subst 7436 70 7432 7440 7442
subst 7435 382 7433 7443 7442
+ 8 7432
= 28 45
spec 18 8 542
spec 7446 7432 7447
= 7338 28
refl 7335
law 7450
subst 7449 70 7432 7440 7451
subst 7339 7445 7433 7448 7452
subst 7339 7433 382 7444 7453
subst 7339 382 101 7431 7454
mp 7336 7337 7455
intro 7456
mp 7334 542 7457
intro 7458
gen 7459
mp 7314 7330 7460
intro 7461
dne 7462
intro 7463
gen 7464
gen 7465
gen 7466
mp 401 7301 7467
intro 7468
imp 559 245
+ 323 0
= 7471 297
imp 7472 83
imp 332 7473
imp 7474 83
imp 7475 83
all 7476
imp 7477 83
imp 2086 7478
imp 7479 83
imp 7470 7480
imp 7481 83
imp 7363 261
imp 7482 7483
imp 2086 7484
imp 7393 338
imp 7379 7486
imp 5255 7487
all 7488
imp 7421 83
imp 230 7490
imp 7491 83
imp 7420 7492
imp 7407 7493
imp 251 7494
all 7495
all 7496
spec 372 101 542
spec 7497 20 7498
spec 7489 8 7499
spec 7485 0 7500
mp 251 7501 7220
mp 268 7502 542
mp 366 7503 542
mp 232 542 542
intro 7505
intro 7506
mp 234 7504 7507
intro 7508
dne 7509
mp 232 542 7510
intro 7511
+ 256 8
= 7513 0
= 7513 16
= 256 0
= 256 7432
refl 69
law 7518
subst 7517 20 1 542 7519
subst 7516 669 1 1350 7520
refl 231
law 7522
subst 7515 69 1 7521 7523
subst 7514 5 0 6611 7524
subst 7514 0 101 7231 7525
mp 232 542 7526
intro 7527
mp 6967 7512 7528
intro 7529
dne 7530
intro 7531
intro 7532
gen 7533
gen 7534
gen 7535
gen 7536
mp 379 7469 7537
intro 7538
mp 265 542 542
intro 7540
intro 7541
mp 267 542 7542
intro 7543
dne 7544
mp 251 7545 542
= 7513 116
imp 7547 83
imp 546 7548
imp 7549 83
* 297 116
+ 7551 0
= 7552 470
imp 7553 83
imp 7007 7554
imp 7555 83
= 8 20
imp 7557 83
imp 2766 7558
= 149 297
imp 7560 83
all 7561
imp 7562 83
+ 323 8
= 7564 297
imp 7565 83
imp 7563 7566
imp 7567 83
= 318 470
imp 7569 83
all 7570
imp 7571 83
+ 7551 20
= 7573 470
imp 7574 83
imp 7572 7575
imp 7576 83
imp 7013 7064
imp 7577 7578
= 296 740
imp 7580 83
all 7581
imp 7582 83
* 470 297
+ 7584 101
= 7585 740
imp 7586 83
imp 7583 7587
imp 7588 83
imp 2766 83
imp 3761 7590
imp 7591 83
imp 7037 7592
imp 7589 7593
all 7594
* 740 470
+ 7596 20
= 7597 761
imp 7598 83
imp 7047 7599
imp 7600 83
imp 1279 341
imp 7602 83
imp 7062 7603
imp 7601 7604
all 7605
all 7606
spec 7094 101 7111
spec 7607 8 7608
spec 7595 0 7609
spec 7579 20 7610
mp 7568 7611 542
mp 6982 7612 542
mp 7557 542 542
intro 7614
intro 7615
mp 7559 7613 7616
intro 7617
dne 7618
subst 7556 8 20 7619 542
intro 7620
mp 6982 7621 7127
mp 328 542 7622
intro 7623
gen 7624
mp 6976 542 7625
intro 7626
dne 7627
intro 7628
mp 6977 7629 7141
intro 7630
mp 546 7631 7149
intro 7632
mp 2086 7162 542
mp 6980 7633 7634
intro 7635
mp 258 542 542
intro 7637
intro 7638
mp 260 542 7639
intro 7640
dne 7641
mp 258 7636 7642
intro 7643
mp 255 542 542
intro 7645
intro 7646
mp 260 542 7647
intro 7648
dne 7649
mp 255 7644 7650
intro 7651
mp 261 7652 542
mp 7550 542 7653
intro 7654
gen 7655
mp 263 7546 7656
intro 7657
dne 7658
intro 7659
intro 7660
intro 7661
gen 7662
gen 7663
gen 7664
gen 7665
mp 373 7539 7666
intro 7667
= 297 173
imp 7669 83
all 7670
spec 201 116 542
= 196 208
imp 7673 83
all 7674
imp 7675 83
imp 629 200
imp 5582 7677
spec 658 148 659
spec 7678 116 7679
imp 91 206
spec 155 1 542
spec 7681 20 7682
mp 551 7683 7215
mp 7676 7680 7684
intro 7125
intro 7686
mp 327 542 7687
intro 7688
dne 7689
mp 322 7685 7690
mp 5255 7672 7691
= 116 20
imp 339 83
imp 7693 7694
imp 7695 83
= 296 9
imp 7697 83
all 7698
imp 7699 83
* 173 116
+ 7701 101
= 7702 470
imp 7703 83
imp 7700 7704
imp 7705 83
* 173 20
+ 7707 8
= 7708 470
imp 7709 83
imp 153 7710
imp 7711 83
= 102 297
imp 7713 83
all 7714
imp 7715 83
= 4102 8
imp 7717 83
all 7718
imp 7719 83
= 11 470
imp 7721 83
all 7722
imp 7723 83
imp 7724 2023
imp 7720 7725
spec 194 116 542
spec 7726 20 7727
= 318 148
imp 7729 83
all 7730
imp 7731 83
* 9 101
+ 7733 20
= 7734 740
+ 58 116
= 7736 740
imp 7737 634
imp 7735 7738
imp 7732 7739
= 296 208
imp 7741 83
all 7742
imp 7743 83
* 148 8
+ 7745 101
= 7746 761
* 148 0
+ 7748 297
= 7749 761
imp 7750 184
imp 7747 7751
imp 7744 7752
all 7753
= 3467 295
imp 7755 83
all 7756
imp 7757 83
* 208 8
+ 7759 116
= 7760 7069
+ 213 20
= 7762 7069
imp 7763 184
imp 7761 7764
imp 7758 7765
all 7766
all 7767
= 304 7095
= 307 7095
imp 7770 184
imp 7769 7771
imp 302 7772
all 7773
all 7774
all 7775
v n11
= 304 7777
= 307 7777
imp 7779 184
imp 7778 7780
imp 302 7781
all 7782
all 7783
all 7784
all 7785
spec 316 470 542
spec 7786 0 7787
spec 7776 8 7788
spec 7768 101 7789
spec 7754 20 7790
spec 7740 116 7791
mp 153 7792 542
mp 7709 7793 542
mp 7703 7794 542
mp 4896 7728 7795
= 3467 148
imp 7797 83
all 7798
imp 7799 83
* 9 297
+ 7801 116
= 7802 740
+ 58 20
= 7804 740
imp 7805 7724
imp 7803 7806
imp 7800 7807
= 3479 208
imp 7809 83
all 7810
imp 7811 83
+ 7745 297
= 7813 761
+ 7748 101
= 7815 761
imp 7816 184
imp 7814 7817
imp 7812 7818
all 7819
= 3493 295
imp 7821 83
all 7822
imp 7823 83
+ 7759 470
= 7825 7069
imp 7826 7764
imp 7824 7827
all 7828
all 7829
spec 7776 101 7788
spec 7830 8 7831
spec 7820 116 7832
spec 7808 20 7833
mp 7700 7834 542
mp 7703 7835 542
mp 7709 7836 542
mp 7716 7796 7837
mp 7693 542 7838
+ 7701 8
= 7702 7840
= 6494 45
imp 7842 7693
= 6674 16
imp 7844 3761
all 7845
spec 49 101 542
spec 7846 8 7847
spec 7843 7701 7848
= 7802 0
= 740 0
= 7734 7804
refl 116
law 7853
subst 7380 116 20 7838 7854
refl 7708
law 7856
subst 7852 20 116 7855 7857
= 0 7734
subst 7859 7708 470 542 7857
subst 7851 7708 7840 7858 7860
subst 7850 470 7840 7861 542
mp 7841 7849 7862
mp 339 7839 7863
intro 7864
intro 7865
mp 7709 542 542
intro 7867
intro 7868
mp 7711 542 7869
intro 7870
dne 7871
mp 7709 7866 7872
intro 7873
mp 153 542 542
intro 7875
intro 7876
mp 7711 542 7877
intro 7878
dne 7879
mp 153 7874 7880
intro 7881
+ 7437 20
= 7883 740
imp 7884 83
imp 5328 7885
imp 7886 83
subst 7887 297 173 542 542
mp 7712 7882 7888
intro 7889
mp 7703 542 542
intro 7891
intro 7892
mp 7705 542 7893
intro 7894
dne 7895
mp 7703 7890 7896
intro 7897
mp 7700 542 542
intro 7899
intro 7900
mp 7705 542 7901
intro 7902
dne 7903
mp 7700 7898 7904
intro 7905
+ 6647 116
= 7907 740
imp 7908 83
imp 4955 7909
imp 7910 83
subst 7911 297 173 542 542
mp 7706 7906 7912
mp 7696 542 7913
intro 7914
gen 7915
mp 7671 7692 7916
intro 7917
dne 7918
intro 7919
intro 7920
gen 7921
gen 7922
gen 7923
gen 7924
gen 7925
gen 7926
mp 351 7668 7927
intro 7928
* 298 20
+ 7930 116
s 7931
+ 7932 0
= 7933 7931
imp 7934 83
all 7935
imp 7936 83
spec 161 304 542
* 298 8
+ 7939 101
+ 7940 0
= 7941 7931
imp 7942 83
all 7943
imp 7944 83
= 7933 7940
imp 7946 83
all 7947
imp 7948 83
* 2412 101
+ 7950 297
s 7951
+ 7952 0
* 2412 20
+ 7954 116
= 7953 7955
imp 7956 83
all 7957
imp 7958 83
+ 7955 0
= 7960 8
imp 7961 83
all 7962
imp 7963 83
= 7953 8
imp 7965 83
all 7966
imp 7967 83
imp 7964 7968
imp 7959 7969
* 3492 116
+ 7971 470
s 7972
+ 7973 0
= 7974 20
imp 7975 83
all 7976
imp 7977 83
= 7974 8
imp 7979 83
all 7980
imp 7981 83
imp 97 7982
imp 7978 7983
all 7984
s 304
spec 114 7986 542
spec 7985 307 7987
spec 7970 304 7988
+ 7930 298
+ 7990 0
= 7991 7940
imp 7992 83
all 7993
imp 7994 83
= 7933 7990
imp 7996 83
all 7997
imp 7998 83
+ 7950 2412
= 7953 8000
imp 8001 83
all 8002
imp 8003 83
+ 8000 0
= 8005 8
imp 8006 83
all 8007
imp 8008 83
imp 8009 7968
imp 8004 8010
+ 303 295
spec 7985 8012 7987
spec 8011 307 8013
+ 7930 295
+ 8015 0
= 8016 7990
imp 8017 83
all 8018
imp 8019 83
= 7933 8015
imp 8021 83
all 8022
imp 8023 83
+ 7950 298
= 7953 8025
imp 8026 83
all 8027
imp 8028 83
+ 8025 0
= 8030 8
imp 8031 83
all 8032
imp 8033 83
imp 8034 7968
imp 8029 8035
+ 303 208
spec 7985 8037 7987
spec 8036 8012 8038
= 7986 8037
= 7932 0
imp 8041 7968
spec 99 7986 542
spec 8042 8037 8043
= 0 8015
addS 303 101
law 8046
refl 8037
law 8048
subst 8045 8037 7986 8047 8049
mp 8040 8044 8050
mp 8024 8039 8051
+ 7930 0
= 8053 7930
imp 8054 83
all 8055
imp 8056 83
+ 7950 0
= 8058 7950
imp 8059 83
all 8060
imp 8061 83
+ 7950 8
= 8030 8063
imp 8064 83
all 8065
imp 8066 83
imp 4955 8067
imp 8062 8068
+ 7971 0
= 8070 7971
imp 8071 83
all 8072
imp 8073 83
+ 7971 20
+ 8075 0
+ 7971 8
= 8076 8077
imp 8078 83
all 8079
imp 8080 83
imp 97 8081
imp 8074 8082
all 8083
s 761
* 8085 297
+ 8086 0
= 8087 101
imp 8088 83
all 8089
imp 8090 83
+ 8086 20
+ 8092 0
= 8093 124
imp 8094 83
all 8095
imp 8096 83
imp 97 8097
imp 8091 8098
all 8099
all 8100
spec 133 303 542
spec 8101 303 8102
spec 8084 208 8103
spec 8069 295 8104
spec 86 303 542
mp 8057 8105 8106
mp 302 8107 542
mp 8020 8052 8108
mp 7999 8014 8109
+ 7939 0
= 8111 7940
imp 8112 83
all 8113
imp 8114 83
= 7991 7939
imp 8116 83
all 8117
imp 8118 83
= 8005 7954
imp 8120 83
all 8121
imp 8122 83
+ 7954 0
= 8124 8
imp 8125 83
all 8126
imp 8127 83
imp 8128 8009
imp 8123 8129
+ 7971 3492
+ 8131 0
= 8132 20
imp 8133 83
all 8134
imp 8135 83
= 8132 8
imp 8137 83
all 8138
imp 8139 83
imp 97 8140
imp 8136 8141
all 8142
spec 114 8012 542
spec 8143 306 8144
spec 8130 307 8145
* 298 148
+ 8147 0
= 8148 7939
imp 8149 83
all 8150
imp 8151 83
= 7991 8147
imp 8153 83
all 8154
imp 8155 83
* 2412 208
= 8005 8157
imp 8158 83
all 8159
imp 8160 83
+ 8157 0
= 8162 8
imp 8163 83
all 8164
imp 8165 83
imp 8166 8009
imp 8161 8167
* 295 9
spec 8143 8169 8144
spec 8168 306 8170
= 8012 8169
= 7990 0
imp 8173 8009
spec 99 8012 542
spec 8174 8169 8175
= 0 8147
mulS 295 8
law 8178
refl 8169
law 8180
subst 8177 8169 8012 8179 8181
mp 8172 8176 8182
mp 8156 8171 8183
= 3467 298
imp 8185 83
all 8186
imp 8187 83
= 3479 2412
imp 8189 83
all 8190
imp 8191 83
* 2412 8
= 8162 8193
imp 8194 83
all 8195
imp 8196 83
imp 5328 8197
imp 8192 8198
= 3493 3492
imp 8200 83
all 8201
imp 8202 83
* 3492 20
+ 8204 0
* 3492 8
= 8205 8206
imp 8207 83
all 8208
imp 8209 83
imp 97 8210
imp 8203 8211
all 8212
+ 8085 0
= 8214 101
imp 8215 83
all 8216
imp 8217 83
* 8085 20
+ 8219 0
= 8220 137
imp 8221 83
all 8222
imp 8223 83
imp 97 8224
imp 8218 8225
all 8226
all 8227
spec 146 295 542
spec 8228 295 8229
spec 8213 9 8230
spec 8199 0 8231
spec 86 295 542
mp 8188 8232 8233
mp 166 8234 542
mp 8152 8184 8235
mp 8119 8146 8236
= 307 307
spec 8113 20 542
refl 307
law 8240
mp 8238 8239 8241
intro 8242
mp 8115 8237 8243
mp 7995 8110 8244
mp 7949 7989 8245
= 307 304
= 7940 0
imp 8248 7964
spec 99 307 542
spec 8249 304 8250
= 0 7931
refl 304
law 8253
subst 8252 304 297 542 8254
subst 8248 297 304 8255 542
mp 8247 8251 8256
mp 7945 8246 8257
mp 7937 7938 8258
intro 8259
mp 166 8260 6593
intro 8261
dne 8262
intro 8263
intro 8264
intro 8265
gen 8266
gen 8267
gen 8268
gen 8269
gen 8270
gen 8271
mp 317 7929 8272
intro 8273
imp 503 83
spec 190 0 542
spec 189 8 8276
imp 110 83
imp 8278 397
spec 186 8 542
spec 8279 0 8280
mp 180 8281 542
mp 184 8277 8282
imp 340 110
spec 99 8 542
spec 8284 0 8285
subst 503 0 8 542 7233
mp 93 8286 8287
mp 97 542 8288
intro 8289
mp 8275 8283 8290
intro 8291
gen 8292
gen 8293
mp 294 8274 8294
intro 8295
= 231 116
imp 8297 83
imp 230 8298
imp 8299 83
imp 8300 83
all 8301
imp 8302 83
imp 8303 83
all 8304
imp 8305 83
imp 200 8306
spec 243 8 542
spec 8307 0 8308
spec 7167 0 7168
spec 91 0 542
mp 91 8310 8311
subst 171 1 0 542 1876
mp 171 542 8313
intro 8314
mp 7165 8312 8315
mp 200 8309 8316
imp 7314 83
imp 338 83
all 8319
imp 8320 83
imp 2086 8321
imp 8322 83
imp 6918 8323
imp 8324 83
imp 8325 83
all 8326
imp 8327 83
spec 8326 8 542
imp 261 7482
imp 338 7379
all 8331
imp 7492 7407
all 8333
all 8334
spec 272 101 542
spec 8335 20 8336
spec 8332 8 8337
spec 8330 0 8338
mp 235 8339 542
mp 268 8329 8340
intro 8341
mp 8328 542 8342
intro 8343
gen 8344
mp 237 542 8345
intro 8346
dne 8347
mp 8318 542 8348
intro 8349
gen 8350
mp 240 8317 8351
intro 8352
dne 8353
mp 285 542 8354
intro 8355
imp 171 1870
+ 6940 0
= 8358 20
imp 8359 83
imp 291 8360
imp 8361 83
imp 8362 83
all 8363
imp 8364 83
imp 200 8365
imp 8366 83
imp 8357 8367
imp 8368 83
spec 283 1 542
mp 8357 542 6473
imp 200 7165
spec 169 1 542
spec 8372 0 8373
mp 200 8374 542
subst 503 0 1 542 7233
mp 1838 8375 8376
intro 8377
dne 8378
intro 8379
mp 8366 8371 8380
intro 8381
mp 8369 8370 8382
intro 8383
mp 285 542 8384
intro 8385
mp 172 8356 8386
intro 8387
dne 8388
gen 8389
gen 8390
mp 287 8296 8391
intro 8392
spec 8372 20 8373
= 196 148
imp 8395 83
all 8396
imp 8397 83
imp 166 200
imp 8398 8399
spec 658 173 659
spec 8400 20 8401
spec 7681 0 7682
mp 91 8403 8311
mp 206 8402 8404
mp 230 542 542
intro 8406
intro 8407
mp 234 542 8408
intro 8409
dne 8410
mp 230 8405 8411
mp 251 8394 8412
refl 20
law 8414
subst 352 20 1 542 8415
mp 7212 8413 8416
intro 8417
dne 8418
intro 8419
mp 247 542 8420
spec 262 0 542
mp 235 8422 542
intro 8423
intro 8424
mp 265 8421 8425
intro 8426
intro 8427
gen 8428
gen 8429
gen 8430
gen 8431
mp 273 8393 8432
intro 8433
spec 201 0 542
mp 200 8435 542
imp 7308 83
all 8437
imp 8438 83
imp 7321 83
all 8440
imp 8441 83
refl 8
law 8443
subst 380 8 173 542 8444
= 10 148
imp 8446 83
all 8447
imp 8448 83
+ 7748 8
= 8450 116
imp 8451 83
all 8452
imp 8453 83
imp 8454 83
imp 8449 8455
imp 8456 83
imp 8457 83
all 8458
spec 225 0 542
spec 224 20 8460
= 10 295
imp 8462 83
all 8463
imp 8464 83
+ 7759 0
= 8466 297
imp 8467 83
imp 8465 8468
imp 8469 83
imp 8470 83
all 8471
imp 8472 83
imp 8473 83
all 8474
imp 8475 83
= 10 298
imp 8477 83
all 8478
imp 8479 83
+ 303 0
= 8481 470
imp 8482 83
imp 8480 8483
imp 8484 83
imp 8485 83
all 8486
imp 8487 83
imp 8488 83
all 8489
imp 8490 83
spec 8489 0 542
= 149 208
imp 8493 83
all 8494
imp 8495 83
imp 8496 8452
imp 8497 83
spec 8471 8 542
mp 8496 542 542
mp 8451 8500 542
intro 8501
mp 8498 8499 8502
intro 8503
mp 8473 8492 8504
intro 8505
mp 8491 542 8506
intro 8507
gen 8508
mp 8453 542 8509
intro 8510
dne 8511
intro 8512
mp 8454 542 542
intro 8514
intro 8515
mp 8456 542 8516
intro 8517
dne 8518
mp 8454 8513 8519
intro 8520
mp 8449 542 542
intro 8522
intro 8523
mp 8456 542 8524
intro 8525
dne 8526
mp 8449 8521 8527
intro 8528
mp 8457 8529 542
mp 8476 542 8530
intro 8531
gen 8532
mp 8459 8461 8533
intro 8534
dne 8535
subst 8442 173 8 8445 8536
mp 8439 542 8537
intro 8538
gen 8539
mp 176 8436 8540
intro 8541
dne 8542
intro 8543
gen 8544
gen 8545
mp 244 8434 8546
intro 8547
= 214 148
imp 8549 83
all 8550
imp 8551 83
imp 8552 83
imp 212 8553
imp 8554 83
imp 8555 83
all 8556
imp 8557 83
imp 224 8558
all 8559
= 8450 1
imp 8561 83
all 8562
imp 8563 83
imp 8564 83
imp 8449 8565
imp 8566 83
imp 8567 83
all 8568
imp 8569 83
ind 224
+ 58 1
= 8572 1
imp 8573 83
all 8574
imp 8575 83
imp 8576 83
imp 206 8577
imp 8578 83
spec 8568 1 542
spec 206 0 542
mp 206 542 8581
* 173 1
+ 8583 1
= 8584 1
spec 8574 1 542
* 9 1
+ 8587 1
= 8588 0
mul0 173
law 8590
add0 8583
law 8592
subst 8589 8583 1 8591 8593
mp 8585 8586 8594
intro 8595
mp 8576 8582 8596
intro 8597
mp 8579 8580 8598
intro 8599
mp 8570 8571 8600
+ 306 8
= 8602 208
imp 8603 83
all 8604
imp 8605 83
imp 8606 83
imp 8465 8607
imp 8608 83
imp 8609 83
all 8610
imp 8611 83
mp 218 542 542
intro 8613
intro 8614
mp 220 542 8615
intro 8616
dne 8617
* 298 0
+ 8619 8
= 8620 295
imp 8621 83
all 8622
imp 8623 83
imp 8624 83
imp 8480 8625
imp 8626 83
imp 8627 83
all 8628
imp 8629 83
= 9 208
imp 8631 83
s 148
+ 8633 0
= 8634 295
imp 8635 83
all 8636
imp 8637 83
+ 306 148
= 8639 208
imp 8640 83
all 8641
imp 8642 83
imp 8643 83
imp 8638 8644
imp 8645 83
spec 8628 9 542
= 149 295
imp 8648 83
all 8649
imp 8650 83
= 148 0
imp 8652 83
s 208
+ 8654 0
= 8655 8
imp 8656 83
all 8657
imp 8658 83
imp 8653 8659
imp 5328 8660
spec 190 9 542
spec 8661 208 8662
mp 8651 8663 542
mp 8632 8664 542
mp 8638 542 8665
+ 213 9
= 8667 148
spec 8641 0 542
+ 303 148
= 8670 0
s 214
+ 303 20
s 8673
= 8674 173
refl 8672
law 8676
subst 8675 214 20 542 8677
addS 213 8
law 8679
subst 8671 8672 148 8678 8680
mp 8668 8669 8681
intro 8682
mp 8643 8666 8683
intro 8684
mp 8646 8647 8685
intro 8686
mp 8630 542 8687
intro 8688
+ 306 1
= 8690 208
imp 8691 83
all 8692
imp 8693 83
imp 8694 83
imp 5582 8695
imp 8696 83
spec 8628 1 542
spec 206 101 542
mp 5582 542 8699
* 208 173
+ 8701 1
= 8702 148
spec 8692 173 542
+ 8169 1
= 8705 0
+ 213 208
= 8012 0
+ 64 0
+ 64 148
= 8709 8710
= 0 148
refl 9
law 8713
subst 8712 9 208 542 8714
subst 5593 208 9 8715 5595
+ 58 9
refl 8717
law 8718
subst 8711 9 208 8716 8719
subst 8708 8667 148 8681 8720
mulS 208 0
law 8722
add0 8701
law 8724
subst 8706 8701 8707 8723 8725
subst 8706 8707 148 8721 8726
mp 8703 8704 8727
intro 8728
mp 8694 8700 8729
intro 8730
mp 8697 8698 8731
intro 8732
mp 8630 542 8733
intro 8734
mp 8632 8689 8735
intro 8736
dne 8737
mp 8630 542 8738
intro 8739
gen 8740
mp 217 8618 8741
intro 8742
dne 8743
intro 8744
mp 212 542 542
intro 8746
intro 8747
mp 220 542 8748
intro 8749
dne 8750
mp 212 8745 8751
mp 8612 542 8752
intro 8753
gen 8754
mp 223 542 8755
intro 8756
dne 8757
intro 8758
gen 8759
mp 8560 8601 8760
gen 8761
mp 226 8548 8762
intro 8763
gen 8404
mp 207 8764 8765
intro 8766
spec 178 0 542
mp 172 8768 8378
intro 8769
gen 8770
mp 202 8767 8771
intro 8772
= 149 20
imp 8774 83
all 8775
imp 8776 83
spec 161 8 542
= 318 20
imp 8779 83
all 8780
imp 8781 83
imp 97 5328
imp 8782 8783
= 296 20
imp 8785 83
all 8786
imp 8787 83
imp 97 629
imp 8788 8789
all 8790
spec 114 9 542
spec 8791 0 8792
spec 8784 8 8793
imp 341 5328
imp 110 8795
spec 190 8 542
spec 8796 0 8797
mp 97 8798 542
mp 167 8799 542
mp 166 8794 8800
mp 184 8801 542
mp 8777 8778 8802
intro 8803
dne 8804
intro 8805
intro 8806
gen 8807
gen 8808
mp 195 8773 8809
intro 8810
mp 172 8768 542
= 296 101
imp 8813 83
all 8814
imp 8815 83
spec 8814 0 542
+ 295 8
= 8818 0
= 0 122
refl 124
law 8821
subst 8820 124 20 542 8822
subst 352 20 124 8823 8415
= 8818 117
+ 54 6877
+ 101 173
+ 116 9
= 0 8828
= 8828 0
+ 101 196
+ 116 3472
= 8832 0
+ 54 102
+ 54 4912
= 8835 196
spec 6495 0 6496
refl 8834
law 8838
subst 8836 102 6877 8837 8839
+ 116 196
= 8841 6502
+ 297 11
+ 8 4089
= 8843 8844
all 8845
spec 37 101 542
spec 8846 54 8847
spec 8842 0 8848
subst 8833 8834 8826 8840 8849
= 8828 117
refl 8827
law 8852
subst 8851 173 196 6866 8853
subst 8830 8831 8826 8850 8854
subst 8829 8827 8826 8855 8853
+ 662 8
= 8857 0
spec 6503 0 6509
subst 8858 8834 8826 8840 8859
= 8818 16
= 0 511
s 2596
s 1314
= 8864 173
refl 8863
law 8866
subst 8865 2596 101 2598 8867
addS 101 1
law 8869
subst 5156 8863 208 8868 8870
refl 518
law 8872
subst 8862 518 208 8871 8873
subst 2407 518 967 6497 8874
refl 318
law 8876
subst 8861 208 967 8875 8877
subst 8819 4897 8826 8860 8878
subst 8819 8826 8827 8856 8879
subst 8825 173 8 8445 8880
subst 8819 124 20 8824 8881
mp 8779 8817 8882
intro 8883
mp 8816 542 8884
intro 8885
gen 8886
mp 176 8812 8887
intro 8888
dne 8889
mp 8782 542 8890
intro 8891
= 101 102
= 0 2596
refl 2791
law 8895
subst 8894 2791 20 2793 8896
subst 8893 1 0 8376 8897
subst 2766 28 8 542 8898
mp 40 542 8899
intro 8900
dne 8901
mp 8782 542 8902
intro 8903
mp 172 8892 8904
intro 8905
dne 8906
mp 8782 542 8907
intro 8908
gen 8909
mp 96 542 8910
intro 8911
dne 8912
intro 8913
intro 8914
gen 8915
gen 8916
mp 191 8811 8917
intro 8918
= 11 148
imp 8920 83
all 8921
imp 8922 83
imp 507 8923
all 8924
imp 186 8925
all 8926
imp 91 83
imp 8928 2073
all 8929
ind 186
mp 91 542 8311
intro 8932
dne 8933
intro 8934
gen 8935
mp 8930 8931 8936
= 28 208
imp 8938 83
all 8939
imp 8940 83
= 11 295
imp 8942 83
all 8943
imp 8944 83
spec 155 0 542
spec 154 20 8946
spec 7271 0 542
imp 7269 7700
spec 155 20 542
spec 8949 0 8950
mp 110 8951 542
subst 629 173 8 8445 8952
mp 8782 542 8953
intro 8954
mp 8278 8948 8955
mp 397 8947 8956
subst 8945 173 8 8445 8957
mp 8941 542 8958
intro 8959
gen 8960
mp 176 8812 8961
intro 8962
dne 8963
mp 8923 542 8964
intro 8965
= 11 208
imp 8967 83
all 8968
imp 8969 83
spec 91 9 542
subst 8970 1 0 8376 8971
mp 8923 542 8972
intro 8973
mp 172 8966 8974
intro 8975
dne 8976
intro 8977
gen 8978
intro 8979
gen 8980
mp 8927 8937 8981
mp 187 8919 8982
intro 8983
= 173 1
imp 8985 83
= 9 173
imp 8987 83
all 8988
imp 8989 83
imp 8986 8990
imp 178 8991
all 8992
imp 1870 83
= 1 173
imp 8995 83
all 8996
imp 8997 83
imp 8994 8998
ind 178
mp 1870 542 1876
intro 9001
dne 9002
intro 9003
mp 8999 9000 9004
= 173 173
spec 8988 0 542
refl 173
law 9008
mp 9006 9007 9009
intro 9010
intro 9011
intro 9012
gen 9013
mp 8993 9005 9014
mp 179 8984 9015
intro 9016
mp 166 8794 542
spec 99 0 542
spec 98 8 9019
subst 380 8 0 542 8444
mp 503 9020 9021
mp 184 9018 9022
mp 8777 8778 9023
intro 9024
intro 9025
gen 9026
gen 9027
mp 170 9017 9028
intro 9029
nz 0
law 9031
+ 8 173
= 9033 4487
+ 0 9
= 9035 2
= 9 1
imp 9036 9037
+ 0 148
= 9039 16
= 148 8
imp 9040 9041
all 9042
spec 49 173 542
spec 9043 1 9044
spec 9038 8 9045
+ 20 9
= 9047 0
+ 148 8
= 9049 0
= 0 2791
refl 4487
law 9052
subst 9051 4487 8 4489 9053
subst 9050 8 4487 9054 542
+ 54 16
= 0 9049
+ 1651 8
= 9058 0
+ 54 21
= 9060 196
spec 7446 0 7447
refl 6505
law 9063
subst 9061 11 16 9062 9064
+ 54 28
= 4888 9066
spec 6507 8 6508
spec 9067 0 9068
subst 9059 6505 9056 9065 9069
= 9049 16
spec 7446 54 7447
+ 20 54
= 0 9073
= 9073 0
s 2791
= 9076 173
refl 6853
law 9078
subst 9077 4487 8 4489 9079
addS 8 1
law 9081
subst 9075 6853 9 9080 9082
refl 6849
law 9084
subst 9074 6849 9 9083 9085
subst 8652 6849 3472 9072 9086
refl 10
law 9088
subst 9071 9 3472 9087 9089
subst 9050 6504 9056 9070 9090
subst 9057 10 9056 9091 9089
+ 8 196
+ 20 3472
= 9094 0
+ 20 196
= 9096 9066
+ 101 11
+ 8 102
= 9098 9099
all 9100
spec 37 8 542
spec 9101 54 9102
spec 9097 0 9103
subst 9095 6505 9056 9065 9104
= 9047 28
refl 9033
law 9107
subst 9106 173 196 6866 9108
subst 9048 9093 9056 9105 9109
subst 9048 9056 10 9092 9110
subst 9048 10 4487 9055 9111
mp 9034 9046 9112
mp 8985 9032 9113
mp 83 542 9114
intro 9115
gen 9116
mp 159 542 9117
intro 9118
dne 9119
intro 9120
gen 9121
mp 162 9030 9122
intro 9123
spec 7730 0 542
+ 208 8
= 9126 173
= 0 124
refl 28
law 9129
subst 9128 28 8 542 9130
subst 380 8 28 9131 8444
= 9126 0
+ 54 45
s 28
s 124
= 0 9136
= 9136 0
+ 45 54
+ 4148 54
= 9140 0
+ 0 1651
= 9093 6505
spec 37 0 542
spec 36 54 9144
spec 9143 20 9145
+ 0 9073
+ 8 518
= 9148 11
= 102 6877
spec 18 20 542
spec 9150 54 9151
refl 9147
law 9153
subst 9149 9073 1651 9152 9154
+ 4148 0
= 9156 9099
spec 26 0 542
spec 25 20 9158
spec 9157 54 9159
subst 9141 9147 9142 9155 9160
subst 9141 9142 9134 9146 9161
s 45
= 0 9140
+ 45 1
s 9165
+ 4148 1
s 9167
= 9168 173
add0 45
law 9170
refl 9166
law 9172
subst 9169 9165 45 9171 9173
addS 45 1
law 9175
subst 9141 9166 9163 9174 9176
refl 9139
law 9178
subst 9164 9139 9163 9177 9179
= 9136 173
spec 9150 0 9151
refl 9135
law 9183
subst 9181 28 45 9182 9184
subst 9138 9163 9139 9180 9185
subst 9138 9139 9134 9162 9186
subst 9137 9135 9134 9187 9184
+ 967 8
= 9189 0
+ 54 124
= 9191 196
refl 9066
law 9193
subst 9192 28 45 9182 9194
= 4897 8834
spec 6507 20 6508
spec 9196 0 9197
subst 9190 9066 9134 9195 9198
= 9126 16
= 0 518
= 518 0
= 8863 173
refl 9076
law 9204
subst 9203 2791 20 2793 9205
addS 20 1
law 9207
subst 9202 9076 148 9206 9208
refl 9073
law 9210
subst 9201 9073 148 9209 9211
subst 2401 9073 1651 9152 9212
refl 149
law 9214
subst 9200 148 1651 9213 9215
subst 9133 4888 9134 9199 9216
subst 9133 9134 9135 9188 9217
subst 9127 28 8 9132 9218
mp 150 9125 9219
intro 9220
mp 7732 542 9221
intro 9222
gen 9223
mp 96 542 9224
intro 9225
dne 9226
intro 9227
gen 9228
gen 9229
mp 156 9124 9230
intro 9231
* 297 101
+ 9233 0
= 9234 135
imp 9235 83
all 9236
imp 9237 83
* 470 116
+ 9239 0
= 9240 9233
imp 9241 83
all 9242
imp 9243 83
* 8 101
+ 9245 6905
+ 9233 9246
= 9247 135
spec 9242 9246 542
* 20 116
+ 9250 64
+ 9239 9251
= 9252 7437
= 0 4107
refl 5256
law 9255
subst 9254 5256 116 542 9256
subst 7380 116 5256 9257 7854
* 4107 8
+ 9250 9259
+ 9239 9260
* 4107 0
= 9261 9262
= 0 4912
refl 102
law 9265
subst 9264 102 20 542 9266
subst 352 20 102 9267 8415
= 9261 0
* 101 297
+ 9245 9270
+ 6647 9271
+ 64 9272
* 5256 102
* 4107 4912
= 0 9275
= 9275 0
+ 8 297
* 9278 6877
+ 20 470
+ 8 116
* 9280 9281
= 9282 0
+ 64 9245
+ 6647 9270
+ 9284 9285
* 8 20
+ 9287 9250
* 116 470
+ 6655 9289
+ 9288 9290
= 9291 0
+ 9245 9285
+ 64 9293
+ 9250 9290
+ 9287 9295
+ 9287 0
= 9296 9297
+ 9250 6694
+ 9250 0
+ 6655 9300
= 9299 9301
+ 9270 11
+ 9270 0
+ 8 9304
= 9303 9305
all 9306
spec 37 9245 542
spec 9307 6647 9308
spec 9302 9270 9309
refl 9294
law 9311
subst 9298 9293 9272 9310 9312
+ 9288 0
+ 9287 9300
= 9314 9315
* 20 101
+ 9317 8
+ 9318 0
+ 9317 11
= 9319 9320
all 9321
spec 26 64 542
spec 9322 9245 9323
spec 9316 9285 9324
subst 9292 9294 9273 9313 9325
* 8 6877
* 297 6877
+ 9327 9328
* 20 9281
* 470 9281
+ 9330 9331
= 9332 0
+ 9284 9328
+ 9288 9331
= 9335 9314
= 9331 0
+ 477 9233
+ 6623 9239
= 9339 0
+ 6647 9233
+ 6655 9239
= 9342 6694
spec 6706 101 6707
refl 9341
law 9345
subst 9343 9233 9270 9344 9346
+ 0 9239
= 9339 9348
refl 9338
law 9350
subst 9349 477 6647 6708 9351
subst 9340 9341 9285 9347 9352
* 470 11
+ 6623 475
= 9354 9355
* 740 11
+ 6621 6696
= 9357 9358
all 9359
spec 74 297 542
spec 9360 0 9361
spec 9356 101 9362
subst 9337 9338 9285 9353 9363
refl 9334
law 9365
subst 9336 9328 9285 9364 9366
+ 0 9331
= 9332 9368
= 9330 0
+ 59 9245
+ 69 9250
+ 0 9250
= 9372 9373
= 70 7432
spec 66 8 542
spec 9375 0 9376
refl 9371
law 9378
subst 9374 59 64 9377 9379
* 101 11
+ 137 354
= 9381 9382
all 9383
spec 74 8 542
spec 9384 0 9385
spec 72 101 9386
subst 9370 9371 9284 9380 9387
refl 9329
law 9389
subst 9369 9327 9284 9388 9390
subst 9333 9334 9286 9367 9391
* 9280 0
+ 70 475
= 9393 9394
* 124 0
+ 354 59
= 9396 9397
all 9398
spec 80 8 542
spec 9399 297 9400
spec 9395 6877 9401
subst 9283 9329 9286 9392 9402
subst 9283 9286 9273 9326 9403
* 9278 102
* 9280 4912
= 9406 9393
refl 9405
law 9408
subst 9407 102 6877 8837 9409
* 0 4912
= 9275 9411
+ 0 470
= 4102 9413
spec 18 297 542
spec 9414 8 9415
refl 9274
law 9417
subst 9412 5256 9278 9416 9418
subst 9277 9405 9279 9410 9419
subst 9277 9279 9273 9404 9420
subst 9276 9274 9273 9421 9418
+ 6647 9245
+ 64 9423
+ 9270 9424
+ 6655 9250
+ 9287 9426
+ 9289 9427
= 9428 0
+ 9270 9423
+ 64 9430
+ 9289 9426
+ 9287 9432
= 9433 9297
= 9432 0
+ 9270 9245
+ 6647 9436
+ 9289 9250
+ 6655 9438
= 9439 6694
+ 9289 0
+ 0 9289
= 9441 9442
spec 18 9270 542
spec 9443 9245 9444
refl 9437
law 9446
subst 9440 9436 9271 9445 9447
+ 9289 6694
+ 6655 9441
= 9449 9450
* 297 740
+ 9452 11
+ 9452 0
+ 8 9454
= 9453 9455
all 9456
spec 37 9270 542
spec 9457 6647 9458
spec 9451 9245 9459
subst 9435 9437 9272 9448 9460
refl 9431
law 9462
subst 9434 9430 9272 9461 9463
+ 9289 9297
+ 9287 9441
= 9465 9466
spec 9457 64 9458
spec 9467 9423 9468
subst 9429 9431 9273 9464 9469
* 5256 0
+ 9245 9471
+ 9270 9472
+ 9289 9260
= 9474 9441
= 9260 0
+ 64 6647
+ 9245 9477
+ 9287 6655
+ 9250 9479
= 9480 0
+ 9245 6647
+ 64 9482
+ 9250 6655
+ 9287 9484
= 9485 9297
= 9300 9373
spec 18 9245 542
spec 9487 6647 9488
refl 9483
law 9490
subst 9486 9482 9423 9489 9491
+ 9250 9297
= 9493 9315
spec 9307 64 9308
spec 9494 6647 9495
subst 9481 9483 9424 9492 9496
= 9260 9300
= 9259 0
* 9278 0
* 9280 8
= 9501 0
+ 59 477
+ 69 6623
= 9504 0
+ 64 477
+ 9287 6623
= 9507 9297
refl 9506
law 9509
subst 9508 477 6647 6708 9510
+ 0 6623
= 9504 9512
refl 9503
law 9514
subst 9513 59 64 9377 9515
subst 9505 9506 9477 9511 9516
spec 9395 0 9401
subst 9502 9503 9477 9517 9518
= 9259 64
refl 9471
law 9521
subst 9520 5256 9278 9416 9522
subst 9499 9500 9477 9519 9523
refl 9472
law 9525
subst 9498 9471 9477 9524 9526
subst 9476 9478 9424 9497 9527
refl 9473
law 9529
subst 9475 9472 9424 9528 9530
+ 0 9260
= 9261 9532
+ 9233 9472
refl 9534
law 9535
subst 9533 9233 9270 9344 9536
subst 9269 9473 9425 9531 9537
subst 9269 9425 9273 9470 9538
subst 9269 9273 9274 9422 9539
subst 9263 102 20 9268 9540
subst 9253 5256 116 9258 9541
mp 9248 9249 9542
intro 9543
mp 9244 542 9544
intro 9545
gen 9546
mp 105 542 9547
intro 9548
dne 9549
mp 9238 542 9550
intro 9551
gen 9552
mp 120 542 9553
intro 9554
dne 9555
intro 9556
intro 9557
gen 9558
gen 9559
gen 9560
gen 9561
mp 147 9232 9562
intro 9563
+ 297 101
+ 9565 0
= 9566 122
imp 9567 83
all 9568
imp 9569 83
+ 470 116
+ 9571 0
= 9572 9565
imp 9573 83
all 9574
imp 9575 83
+ 9565 11
= 9577 122
spec 9574 11 542
+ 9571 21
= 9580 6877
= 9580 4108
= 9580 0
+ 8 4160
+ 0 9584
+ 5256 102
+ 4107 4912
= 0 9587
= 9587 0
+ 9278 6877
+ 9280 9281
= 9591 0
+ 0 4160
+ 8 9593
spec 9101 0 9102
spec 35 4160 9595
+ 297 6877
+ 8 9597
+ 470 9281
+ 20 9599
= 9600 28
= 9599 0
+ 0 9565
+ 8 9571
= 9604 11
spec 9414 101 9415
refl 9603
law 9607
subst 9605 9565 4160 9606 9608
+ 740 11
+ 8 4920
= 9610 9611
all 9612
spec 37 297 542
spec 9613 0 9614
spec 6775 101 9615
subst 9602 9603 9593 9609 9616
refl 9598
law 9618
subst 9601 9597 9593 9617 9619
+ 9280 0
+ 20 4102
= 9621 9622
+ 124 0
= 9624 9098
all 9625
spec 26 8 542
spec 9626 297 9627
spec 9623 6877 9628
subst 9592 9598 9594 9620 9629
subst 9592 9594 9585 9596 9630
+ 9278 102
+ 9280 4912
= 9633 9621
refl 9632
law 9635
subst 9634 102 6877 8837 9636
+ 0 4912
= 9587 9638
refl 9586
law 9640
subst 9639 5256 9278 9416 9641
subst 9589 9632 9590 9637 9642
subst 9589 9590 9585 9631 9643
subst 9588 9586 9585 9644 9641
+ 4160 16
+ 4179 6871
= 9647 0
+ 0 9278
+ 101 9649
+ 8 9280
+ 116 9651
= 9652 0
+ 101 9278
+ 0 9654
+ 116 9280
+ 8 9656
= 9657 11
+ 116 28
+ 20 117
= 9659 9660
spec 8846 8 8847
spec 9661 297 9662
refl 9655
law 9664
subst 9658 9654 9584 9663 9665
+ 116 11
+ 8 117
= 9667 9668
spec 8846 0 8847
spec 9669 9278 9670
subst 9653 9655 9585 9666 9671
+ 297 16
+ 101 9673
+ 470 6871
+ 116 9675
= 9676 117
= 9675 0
+ 0 5256
+ 8 4107
= 9680 11
refl 9679
law 9682
subst 9681 5256 9278 9416 9683
spec 6775 8 9615
subst 9678 9679 9649 9684 9685
refl 9674
law 9687
subst 9677 9673 9649 9686 9688
+ 4179 0
+ 116 4102
= 9690 9691
+ 5256 0
= 9693 8843
all 9694
spec 26 101 542
spec 9695 297 9696
spec 9692 16 9697
subst 9648 9674 9650 9689 9698
subst 9648 9650 9585 9672 9699
+ 4160 11
+ 4179 21
= 9702 9690
refl 9701
law 9704
subst 9703 11 16 9062 9705
+ 0 21
= 9580 9707
refl 9577
law 9709
subst 9708 9565 4160 9606 9710
subst 9583 9701 9646 9706 9711
subst 9583 9646 9585 9700 9712
subst 9583 9585 9586 9645 9713
subst 9582 102 20 9268 9714
subst 9581 5256 116 9258 9715
mp 9578 9579 9716
intro 9717
mp 9576 542 9718
intro 9719
gen 9720
mp 105 542 9721
intro 9722
dne 9723
mp 9570 542 9724
intro 9725
gen 9726
mp 120 542 9727
intro 9728
dne 9729
intro 9730
intro 9731
gen 9732
gen 9733
gen 9734
gen 9735
mp 134 9564 9736
intro 9737
= 9667 20
spec 4894 11 542
+ 297 21
= 9741 0
= 9741 16
= 0 3762
refl 4912
law 9745
subst 9744 4912 101 542 9746
refl 101
law 9748
subst 7351 101 4912 9747 9749
+ 0 9281
+ 4912 0
+ 3762 8
= 0 9753
= 9753 0
+ 9281 0
+ 20 297
+ 9757 8
= 9758 0
+ 8 6494
spec 35 116 9595
+ 20 5256
= 9762 28
spec 6675 0 6676
refl 9668
law 9765
subst 9763 117 6494 9764 9766
+ 9757 0
+ 20 4089
= 9768 9769
spec 9626 116 9627
spec 9770 0 9771
subst 9759 9668 9760 9767 9772
subst 9759 9760 9751 9761 9773
= 9753 16
spec 6675 8 6676
refl 9752
law 9777
subst 9775 4912 9281 9776 9778
subst 9755 9756 9751 9774 9779
subst 9754 9752 9751 9780 9778
+ 116 16
+ 297 6871
= 9783 0
+ 8 3762
= 9785 11
refl 9638
law 9787
subst 9786 4912 9281 9776 9788
spec 6776 0 6777
spec 8845 8 9790
subst 9784 9638 9751 9789 9791
= 9741 4089
refl 9667
law 9794
subst 9793 11 16 9062 9795
subst 9742 9782 9751 9792 9796
subst 9742 9751 9752 9781 9797
subst 9743 4912 101 9750 9798
subst 9742 102 20 9268 9799
mp 9739 9740 9800
intro 9801
mp 4896 542 9802
intro 9803
gen 9804
mp 105 542 9805
intro 9806
dne 9807
mp 583 542 9808
intro 9809
gen 9810
mp 105 542 9811
intro 9812
dne 9813
intro 9814
intro 9815
gen 9816
gen 9817
gen 9818
mp 115 9738 9819
intro 9820
= 4487 0
spec 95 1 542
= 2791 0
subst 9824 8 0 542 4489
mp 9822 9823 9825
intro 9826
intro 9827
gen 9828
gen 9829
mp 100 9821 9830
intro 9831
spec 89 0 542
mp 6 9833 6611
intro 9834
gen 9835
mp 92 9832 9836
intro 9837
spec 84 1 542
mp 3 9839 6856
intro 9840
gen 9841
mp 87 9838 9842
intro 9843
* 453 8
= 9845 0
* 0 21
* 8 453
= 9848 0
+ 7432 64
+ 9245 9287
= 9851 0
+ 70 64
+ 137 9287
= 9854 6636
spec 66 0 542
spec 65 8 9856
refl 9853
law 9858
subst 9855 64 59 9857 9859
+ 0 9287
= 9851 9861
spec 65 20 9856
refl 9850
law 9864
subst 9862 7432 70 9863 9865
subst 9852 9853 77 9860 9866
* 8 102
+ 9245 59
= 9868 9869
spec 74 0 542
spec 73 20 9871
spec 9870 8 9872
subst 9849 9850 77 9867 9873
* 453 0
* 0 453
= 9875 9876
spec 66 21 542
spec 9877 0 9878
subst 9846 9847 77 9874 9879
gen 9880
gen 9881
gen 9882
mp 81 9844 9883
intro 9884
* 20 9033
* 20 173
+ 69 9887
= 9886 9888
imp 72 9889
all 9890
* 8 2
+ 59 6940
= 9892 9893
ind 72
* 20 4487
= 9896 0
= 69 0
+ 59 1
+ 69 1
= 9900 231
= 0 6944
refl 6940
law 9903
subst 9902 6940 1 6949 9904
refl 9899
law 9906
subst 9901 1 6940 9905 9907
= 0 9900
add0 59
law 9910
subst 9909 9899 59 9911 9907
subst 9898 9899 9893 9908 9912
= 9896 70
refl 9892
law 9915
subst 9914 2 0 6856 9916
subst 9897 59 9893 9913 9917
mp 9894 9895 9918
* 101 9047
= 9920 0
* 20 12
s 21
* 101 9923
= 9924 0
+ 68 20
* 101 21
+ 9927 101
= 9928 0
+ 71 20
+ 256 137
+ 9931 101
= 9932 0
+ 70 20
+ 69 9934
+ 137 101
+ 256 9936
= 9937 257
* 101 9
= 0 9939
mulS 20 0
law 9941
refl 9887
law 9943
subst 9940 9887 9934 9942 9944
refl 9935
law 9946
subst 9938 9934 9887 9945 9947
+ 9931 0
+ 256 6636
= 9949 9950
+ 7564 0
+ 323 11
= 9952 9953
all 9954
spec 26 69 542
spec 9955 70 9956
spec 9951 20 9957
subst 9933 9935 9888 9948 9958
= 9928 6877
refl 9926
law 9961
subst 9960 68 71 542 9962
subst 9929 9930 9888 9959 9963
mulS 20 11
law 9965
subst 9925 9926 9888 9964 9966
= 9920 354
addS 8 0
law 9969
refl 9886
law 9971
subst 9968 9033 12 9970 9972
subst 9921 9922 9888 9967 9973
intro 9974
gen 9975
mp 9891 9919 9976
gen 9977
gen 9978
mp 75 9885 9979
intro 9980
* 8 173
* 173 8
= 9982 9983
imp 65 9984
all 9985
= 6488 51
ind 65
= 6940 0
= 0 669
refl 51
law 9991
subst 9990 51 1 1361 9992
mul0 0
law 9994
subst 9989 1 51 9993 9995
mp 9987 9988 9996
* 20 9
= 9998 0
+ 59 8
+ 69 20
= 10001 0
+ 64 8
* 9 20
= 0 10004
spec 62 0 542
spec 61 8 10006
refl 9983
law 10008
subst 10005 9983 10003 10007 10009
= 10001 45
refl 10000
law 10012
subst 10011 59 64 542 10013
subst 10002 10003 9983 10010 10014
mulS 8 0
law 10016
subst 9999 10000 9983 10015 10017
intro 10018
gen 10019
mp 9986 9997 10020
gen 10021
mp 67 9981 10022
intro 10023
* 9 173
+ 9982 173
= 10025 10026
imp 61 10027
all 10028
+ 6488 1
= 8583 10030
ind 61
= 8587 0
= 0 6941
add0 6488
law 10035
refl 10030
law 10037
subst 10034 10030 6488 10036 10038
= 0 6940
refl 6488
law 10041
subst 10040 6488 1 9995 10042
subst 1838 6488 10030 10039 10043
subst 10033 1 10030 10044 8591
mp 10031 10032 10045
* 148 9
= 10047 0
+ 7745 148
= 10049 0
+ 60 9
+ 69 8
+ 10052 148
= 10053 0
+ 60 8
s 10055
+ 10052 20
s 10057
= 10058 0
+ 10000 0
s 10060
+ 10001 8
s 10062
= 10063 0
+ 10000 173
+ 10001 9
= 10066 9035
= 0 9998
refl 9982
law 10069
subst 10068 9982 10000 10017 10070
refl 10065
law 10072
subst 10067 10000 9982 10071 10073
= 0 10066
addS 10000 0
law 10076
subst 10075 10065 10061 10077 10073
subst 10064 10065 10026 10074 10078
= 10058 173
+ 10052 0
+ 231 8
= 10081 10082
+ 7513 0
+ 257 8
= 10084 10085
all 10086
spec 32 59 542
spec 10087 0 10088
spec 10083 8 10089
refl 10056
law 10091
subst 10080 10055 10060 10090 10092
subst 10059 10061 10026 10079 10093
addS 60 8
law 10095
subst 10054 10056 10026 10094 10096
= 10049 9039
subst 10098 58 60 542 8719
subst 10050 10051 10026 10097 10099
mulS 9 0
law 10101
subst 10048 8717 10026 10100 10102
intro 10103
gen 10104
mp 10029 10046 10105
gen 10106
mp 63 10024 10107
intro 10108
* 54 173
= 10110 173
imp 56 10111
all 10112
* 54 1
= 10114 1
ind 56
mul0 54
law 10117
mp 10115 10116 10118
* 54 9
= 10120 0
+ 4203 54
= 10122 0
s 1237
+ 4203 1
s 10125
= 10126 0
s 55
s 4203
= 10129 173
refl 10128
law 10131
subst 10130 55 0 542 10132
= 10126 173
add0 55
law 10135
refl 10124
law 10137
subst 10134 1237 55 10136 10138
subst 10127 10128 173 10133 10139
addS 55 1
law 10141
subst 10123 10124 173 10140 10142
mulS 54 0
law 10144
subst 10121 948 173 10143 10145
intro 10146
gen 10147
mp 10113 10119 10148
mp 57 10109 10149
intro 10150
* 1 173
= 10152 1
imp 52 10153
all 10154
* 1 1
= 10156 1
ind 52
mul0 1
law 10159
mp 10157 10158 10160
* 1 9
= 10162 0
+ 669 1
= 10164 0
add0 51
law 10166
subst 10165 51 1 542 10167
mulS 1 0
law 10169
subst 10163 1804 1 10168 10170
intro 10171
gen 10172
mp 10155 10161 10173
mp 53 10151 10174
intro 10175
= 102 28
imp 10177 547
= 117 11
imp 10179 3755
all 10180
spec 43 20 542
spec 10181 8 10182
spec 10178 0 10183
= 124 0
= 4148 0
subst 10186 16 11 7276 542
subst 10185 45 11 10187 9182
mp 39 10184 10188
intro 10189
gen 10190
gen 10191
gen 10192
mp 50 10176 10193
intro 10194
+ 20 173
= 10196 9033
imp 10197 40
imp 41 10198
all 10199
= 4487 2
imp 10201 93
ind 41
subst 9824 2 0 6856 542
subst 340 4487 0 10204 9054
intro 10205
mp 10202 10203 10206
= 9135 12
inj 28 11
law 10209
+ 101 9
= 10211 0
subst 10212 9033 12 9970 542
= 0 10211
addS 20 0
law 10215
refl 10196
law 10217
subst 10214 10196 9135 10216 10218
subst 9138 10196 12 10213 10219
mp 10208 10210 10220
mp 39 542 10221
intro 10222
intro 10223
gen 10224
mp 10200 10207 10225
gen 10226
gen 10227
mp 44 10195 10228
intro 10229
+ 101 21
= 10231 0
+ 453 8
= 10233 0
+ 6871 0
+ 6872 0
+ 20 102
= 10236 10237
spec 9626 20 9627
spec 10238 0 10239
= 10233 16
spec 9150 8 9151
refl 22
law 10243
subst 10241 21 6871 10242 10244
subst 10234 10235 34 10240 10245
= 0 10233
+ 453 0
+ 101 28
= 10248 10249
= 9752 9667
all 10251
spec 26 20 542
spec 10252 8 10253
spec 10250 0 10254
subst 10247 22 23 10255 10244
subst 10232 22 34 10246 10256
gen 10257
gen 10258
gen 10259
mp 38 10230 10260
intro 10261
+ 20 16
+ 124 20
= 0 10264
spec 10252 0 10253
spec 9625 8 10266
refl 29
law 10268
subst 10265 29 10263 10267 10269
= 10231 102
refl 23
law 10272
subst 10271 11 16 9062 10273
subst 10232 10263 29 10270 10274
subst 10234 23 29 10275 10255
gen 10276
gen 10277
gen 10278
mp 33 10262 10279
intro 10280
+ 21 173
+ 20 9033
= 10282 10283
imp 24 10284
all 10285
+ 11 1
+ 8 2
= 10287 10288
ind 24
+ 21 1
= 10291 0
= 21 28
= 0 4487
refl 2
law 10295
subst 10294 2 0 6856 10296
refl 11
law 10298
subst 10293 0 2 10297 10299
add0 11
law 10301
subst 10292 11 10288 10300 10302
mp 10289 10290 10303
+ 453 9
= 10305 0
s 22
s 10233
= 10308 0
s 23
s 10231
= 10311 0
+ 20 12
+ 101 9923
= 10314 102
= 0 9047
subst 10316 9033 12 9970 9108
refl 10313
law 10318
subst 10315 12 9033 10317 10319
= 0 10314
addS 20 11
law 10322
subst 10321 10313 10310 10323 10319
subst 10312 10313 10283 10320 10324
= 10308 173
refl 10307
law 10327
subst 10326 22 23 542 10328
subst 10309 10310 10283 10325 10329
addS 21 0
law 10331
subst 10306 10307 10283 10330 10332
intro 10333
gen 10334
mp 10286 10304 10335
gen 10336
gen 10337
mp 27 10281 10338
intro 10339
+ 173 8
= 9033 10341
imp 17 10342
all 10343
= 2 5
ind 17
subst 9822 0 5 6614 6856
mp 10345 10346 10347
= 9923 0
s 16
+ 9 20
= 0 10351
spec 14 0 542
spec 13 8 10353
refl 10341
law 10355
subst 10352 10341 10350 10354 10356
= 9923 173
refl 12
law 10359
subst 10358 11 16 542 10360
subst 10349 10350 10341 10357 10361
subst 9048 12 10341 10362 9970
intro 10363
gen 10364
mp 10344 10348 10365
gen 10366
mp 19 10340 10367
intro 10368
+ 9 173
s 9033
= 10370 10371
imp 13 10372
all 10373
+ 173 1
= 10375 6852
ind 13
+ 9 1
= 10378 0
subst 8987 0 2 10297 9009
add0 173
law 10381
subst 10379 173 6852 10380 10382
mp 10376 10377 10383
+ 148 9
= 10385 0
s 10
s 9049
= 10388 0
s 12
s 9923
= 10391 173
refl 10390
law 10393
subst 10392 12 9033 10317 10394
= 10388 173
refl 10387
law 10397
subst 10396 10 12 542 10398
subst 10389 10390 10371 10395 10399
addS 9 0
law 10401
subst 10386 10387 10371 10400 10402
intro 10403
gen 10404
mp 10374 10384 10405
gen 10406
mp 15 10369 10407
intro 10408
+ 1 173
= 10410 173
imp 6 10411
all 10412
ind 6
mp 695 10414 2604
+ 1 9
= 10416 0
s 5
s 4082
= 10419 173
refl 10418
law 10421
subst 10420 5 0 542 10422
addS 1 0
law 10424
subst 10417 10418 173 10423 10425
intro 10426
gen 10427
mp 10413 10415 10428
mp 7 10409 10429
intro 10430
gen 6856
mp 4 10431 10432"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 3
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 3 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((((n0 + (Nat.succ 0)) + (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = ((n0 + (Nat.succ 0)) + (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = ((n0 + (Nat.succ 0)) + (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, ((((((n0 + (Nat.succ 0)) + (Nat.succ 0)) * n4) + n2) = 0) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → (((Nat.succ 0) + n3) = n1)) → ((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (n0 + (Nat.succ 0))) → False)) → False) → (((n1 = n2) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((n0 + (Nat.succ 0)) + (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = ((n0 + (Nat.succ 0)) + (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = ((n0 + (Nat.succ 0)) + (Nat.succ 0)))) ∧ (∃ n4 : Nat, (((((n0 + (Nat.succ 0)) + (Nat.succ 0)) * n4) + n2) = 0))))) → ((((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (((Nat.succ 0) + n3) = n1)) ∧ ((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n3 = 0))) → ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (n0 + (Nat.succ 0)))) → (((n1 = n2) → False) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)))))))))) :=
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
