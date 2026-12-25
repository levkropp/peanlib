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
= 17 6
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
imp 497 93
imp 93 497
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
mp 93 1923 500
mp 97 1920 1924
mp 1847 1893 1925
mp 573 1926 500
mp 599 1842 1927
mp 590 592 1928
intro 1929
mp 574 582 1930
mp 554 569 1931
s 545
+ 1933 0
= 1934 54
imp 1935 83
all 1936
imp 1937 83
imp 1938 83
s 555
+ 1940 0
= 1941 8
imp 1942 83
all 1943
imp 1944 83
imp 1945 83
imp 1946 564
spec 482 505 500
spec 1947 54 1948
+ 21 54
s 1950
+ 1951 0
= 1952 1950
imp 1953 83
all 1954
imp 1955 83
+ 11 54
spec 161 1957 500
+ 8 54
+ 1959 1933
+ 1960 0
= 1961 1950
imp 1962 83
all 1963
imp 1964 83
= 1952 1960
imp 1966 83
all 1967
imp 1968 83
+ 443 54
s 1970
+ 1971 0
+ 20 54
+ 1973 1940
= 1972 1974
imp 1975 83
all 1976
imp 1977 83
+ 1974 0
= 1979 8
imp 1980 83
all 1981
imp 1982 83
= 1972 8
imp 1984 83
all 1985
imp 1986 83
imp 1983 1987
imp 1978 1988
+ 463 54
s 1990
+ 1991 0
= 1992 20
imp 1993 83
all 1994
imp 1995 83
= 1992 8
imp 1997 83
all 1998
imp 1999 83
imp 97 2000
imp 1996 2001
all 2002
+ 0 54
s 505
+ 2004 2005
s 1957
spec 114 2007 500
spec 2003 2006 2008
spec 1989 1957 2009
+ 2007 1
= 2011 2006
spec 1967 1 500
+ 1951 1
= 2014 0
= 0 1960
= 1960 0
+ 51 1485
+ 1578 2018
+ 51 1490
+ 1584 2020
= 2021 680
imp 1492 2022
imp 667 2023
+ 51 1498
+ 1591 2025
= 2026 695
imp 1500 2027
imp 667 2028
all 2029
+ 51 1507
+ 1599 2031
= 2032 382
imp 1509 2033
imp 700 2034
all 2035
all 2036
spec 1613 1485 1614
spec 2037 54 2038
spec 2030 653 2039
spec 2024 0 2040
mp 667 2041 759
mp 1489 2042 1561
= 2005 2018
= 2004 1578
= 1959 1672
= 1933 0
= 1960 1674
imp 2047 2048
imp 2046 2049
= 1973 8
= 1940 0
= 1974 11
imp 2052 2053
imp 2051 2054
all 2055
+ 101 54
= 2057 8
+ 2057 20
= 2059 11
imp 340 2060
imp 2058 2061
all 2062
all 2063
spec 449 2004 500
spec 2064 2005 2065
spec 2056 1578 2066
spec 2050 2018 2067
= 1959 0
+ 898 1130
+ 897 1129
= 2071 1129
+ 903 1135
= 2073 1135
+ 906 1138
= 2075 1584
imp 2074 2076
imp 667 2077
+ 912 1144
= 2079 8
+ 915 1147
= 2081 695
imp 2080 2082
imp 667 2083
all 2084
+ 922 1154
= 2086 8
+ 925 1157
= 2088 382
imp 2087 2089
imp 700 2090
all 2091
all 2092
spec 943 1129 944
spec 2093 54 2094
spec 2085 1129 2095
spec 2078 0 2096
mp 667 2097 759
+ 657 1128
= 2099 1128
+ 670 1134
= 2101 1134
+ 956 1186
= 2103 1186
imp 2102 2104
imp 810 2105
+ 686 1143
= 2107 8
+ 963 1193
= 2109 818
imp 2108 2110
imp 810 2111
all 2112
+ 703 1153
= 2114 8
+ 972 1201
= 2116 382
imp 2115 2117
imp 823 2118
all 2119
all 2120
+ 979 724
= 2122 382
imp 792 2123
imp 823 2124
all 2125
all 2126
all 2127
spec 845 657 858
spec 2128 1128 2129
spec 2121 1 2130
spec 2113 1128 2131
spec 2106 8 2132
mp 810 2133 864
+ 811 1225
= 2135 1225
imp 953 2136
imp 810 2137
= 952 8
= 2135 818
imp 2139 2140
imp 810 2141
all 2142
= 2135 382
imp 2139 2144
imp 823 2145
all 2146
all 2147
spec 836 54 859
spec 2148 1 2149
spec 2143 54 2150
spec 2138 20 2151
mp 810 2152 864
mp 953 2153 1002
mp 2100 2134 2154
mp 2072 2098 2155
= 1959 1030
imp 1268 2157
imp 1029 2158
= 1973 11
imp 1268 2160
imp 40 2161
all 2162
spec 448 54 1039
spec 2163 898 2164
spec 2159 1130 2165
mp 1027 2166 1085
mp 1265 2167 1318
subst 2069 2070 1578 2156 2168
mp 2045 2068 2169
+ 54 505
+ 54 545
= 2172 0
+ 1130 899
+ 1138 907
= 2175 2020
imp 1583 2176
imp 810 2177
+ 1147 916
= 2179 818
imp 1590 2180
imp 810 2181
all 2182
+ 1157 926
= 2184 382
imp 1598 2185
imp 823 2186
all 2187
all 2188
spec 1175 658 1176
spec 2189 1 2190
spec 2183 1485 2191
spec 2178 0 2192
mp 810 2193 864
mp 1581 2194 1668
= 2172 1269
imp 565 2196
imp 1267 2197
+ 54 555
= 2199 11
imp 1679 2200
imp 1273 2201
all 2202
spec 1282 505 1283
spec 2203 1130 2204
spec 2198 899 2205
mp 1265 2206 1318
mp 1670 2207 1829
subst 2173 2174 2018 2195 2208
spec 451 505 500
subst 2047 2171 2018 2209 2210
mp 2044 2170 2211
subst 2017 2019 654 2043 2212
refl 2006
law 2214
subst 2016 2006 654 2213 2215
= 2007 654
= 1951 1457
= 2014 1460
imp 1459 2219
imp 2218 2220
= 1971 8
+ 1971 1
= 2223 11
imp 1459 2224
imp 2222 2225
all 2226
= 1991 8
+ 1991 20
= 2229 11
imp 340 2230
imp 2228 2231
all 2232
all 2233
spec 449 2007 500
spec 2234 1 2235
spec 2227 654 2236
spec 2221 1329 2237
= 1951 0
+ 54 1957
+ 54 1950
= 2241 0
= 1957 1486
= 1950 0
= 2241 1269
imp 2244 2245
imp 1267 2246
= 1970 0
+ 54 1970
= 2249 11
imp 2248 2250
imp 1273 2251
all 2252
spec 1282 1957 1283
spec 2253 1130 2254
spec 2247 1486 2255
mp 1265 2256 1318
+ 659 1130
+ 658 1129
= 2259 1485
+ 671 1135
= 2261 1490
+ 677 1138
= 2263 1493
imp 2262 2264
imp 667 2265
+ 687 1144
= 2267 8
+ 692 1147
= 2269 695
imp 2268 2270
imp 667 2271
all 2272
+ 704 1154
= 2274 8
+ 709 1157
= 2276 382
imp 2275 2277
imp 700 2278
all 2279
all 2280
spec 731 1129 754
spec 2281 54 2282
spec 2273 1485 2283
spec 2266 0 2284
mp 667 2285 759
+ 765 1186
= 2287 1530
imp 2102 2288
imp 667 2289
+ 774 1193
= 2291 695
imp 2108 2292
imp 667 2293
all 2294
+ 783 1201
= 2296 382
imp 2115 2297
imp 700 2298
all 2299
all 2300
spec 800 1128 801
spec 2301 54 2302
spec 2295 1128 2303
spec 2290 8 2304
mp 667 2305 759
mp 2100 2306 2154
mp 2260 2286 2307
= 11 659
= 21 872
= 1950 875
imp 1268 2311
imp 2310 2312
= 443 8
= 1970 11
imp 1268 2315
imp 2314 2316
all 2317
+ 463 20
= 2319 11
imp 340 2320
imp 464 2321
all 2322
all 2323
spec 449 11 500
spec 2324 54 2325
spec 2318 659 2326
spec 2313 1130 2327
= 21 0
+ 899 898
+ 658 897
= 2331 658
+ 671 903
= 2333 671
+ 907 906
= 2335 677
imp 2334 2336
imp 953 2337
+ 687 912
= 2339 8
+ 916 915
= 2341 695
imp 2340 2342
imp 953 2343
all 2344
+ 704 922
= 2346 8
+ 926 925
= 2348 382
imp 2347 2349
imp 969 2350
all 2351
all 2352
+ 51 720
+ 2354 980
= 2355 382
imp 722 2356
imp 969 2357
all 2358
all 2359
all 2360
spec 995 658 996
spec 2361 897 2362
spec 2353 54 2363
spec 2345 658 2364
spec 2338 0 2365
mp 953 2366 1002
+ 765 956
= 2368 765
imp 955 2369
imp 667 2370
+ 774 963
= 2372 695
imp 962 2373
imp 667 2374
all 2375
+ 783 972
= 2377 382
imp 971 2378
imp 700 2379
all 2380
all 2381
spec 800 657 801
spec 2382 54 2383
spec 2376 657 2384
spec 2371 8 2385
mp 667 2386 759
mp 951 2387 1023
mp 2332 2367 2388
= 20 1087
+ 1087 0
= 21 2391
imp 93 2392
imp 2390 2393
= 116 8
= 122 11
imp 340 2396
imp 2395 2397
all 2398
all 2399
spec 449 8 500
spec 2400 0 2401
spec 447 899 2402
spec 2394 898 2403
mp 1026 2404 1122
mp 1027 2405 1085
subst 2329 2330 659 2389 2406
mp 2309 2328 2407
mp 1265 2408 1318
subst 2244 2258 1486 2308 2409
mp 2243 2257 2410
subst 2242 1487 654 1562 2411
spec 451 1957 500
subst 2239 2240 654 2412 2413
mp 2217 2238 2414
mp 1455 2415 1826
subst 2015 1330 654 1454 2416
subst 2015 654 2006 2216 2417
mp 2012 2013 2418
intro 2419
mp 1969 2010 2420
+ 1959 0
= 2422 21
imp 2423 83
all 2424
imp 2425 83
+ 1973 0
= 2427 443
imp 2428 83
all 2429
imp 2430 83
+ 443 8
= 1979 2432
imp 2433 83
all 2434
imp 2435 83
imp 1945 2436
imp 2431 2437
+ 2057 0
= 2439 463
imp 2440 83
all 2441
imp 2442 83
+ 2059 0
+ 463 8
= 2444 2445
imp 2446 83
all 2447
imp 2448 83
imp 97 2449
imp 2443 2450
all 2451
+ 116 54
+ 2453 0
= 2454 101
imp 2455 83
all 2456
imp 2457 83
+ 2453 20
+ 2459 0
= 2460 124
imp 2461 83
all 2462
imp 2463 83
imp 97 2464
imp 2458 2465
all 2466
all 2467
spec 133 2004 500
spec 2468 11 2469
spec 2452 2005 2470
spec 2438 54 2471
= 28 101
imp 2473 83
all 2474
imp 2475 83
= 2427 124
imp 2477 83
all 2478
imp 2479 83
imp 200 2480
imp 2476 2481
= 102 116
imp 2483 83
all 2484
imp 2485 83
+ 116 8
= 1908 2487
imp 2488 83
all 2489
imp 2490 83
imp 97 2491
imp 2486 2492
all 2493
spec 132 8 1916
spec 2494 54 2495
spec 2482 0 2496
spec 99 0 500
spec 98 8 2498
refl 8
law 2500
subst 380 8 0 500 2501
mp 439 2499 2502
mp 184 2497 2503
imp 1268 200
spec 99 54 500
spec 2505 0 2506
refl 0
law 2508
subst 439 0 54 500 2509
mp 1268 2507 2510
mp 200 2504 2511
mp 2426 2472 2512
mp 1938 2513 500
mp 1965 2421 2514
mp 1956 1958 2515
intro 2516
mp 1939 1949 2517
mp 549 1932 2518
intro 2519
+ 490 0
= 2521 54
imp 2522 83
all 2523
imp 2524 83
imp 2525 83
+ 116 488
+ 2527 0
= 2528 8
imp 2529 83
all 2530
imp 2531 83
imp 2532 83
= 10 2527
imp 2534 83
all 2535
imp 2536 83
imp 2533 2537
spec 293 524 500
spec 2538 54 2539
= 489 54
imp 2541 83
all 2542
imp 2543 83
spec 161 54 500
= 489 2527
imp 2546 83
all 2547
imp 2548 83
imp 2532 578
imp 2549 2550
= 489 20
imp 2552 83
all 2553
imp 2554 83
imp 97 578
imp 2555 2556
all 2557
spec 114 488 500
spec 2558 524 2559
spec 2551 54 2560
+ 488 20
= 2562 524
spec 492 20 500
= 1436 0
+ 668 488
+ 660 2566
+ 51 2567
= 0 490
= 490 0
+ 668 1
+ 660 2571
+ 51 2572
+ 2573 662
+ 2572 661
= 2575 2567
+ 684 1
+ 453 2577
+ 2578 673
+ 684 488
+ 453 2580
= 2579 2581
+ 51 2578
+ 2583 678
+ 51 2581
= 2584 2585
imp 2582 2586
imp 810 2587
+ 701 1
+ 669 2589
+ 2590 689
= 2591 8
+ 51 2590
+ 2593 693
= 2594 818
imp 2592 2595
imp 810 2596
all 2597
+ 717 1
+ 685 2599
+ 2600 706
= 2601 8
+ 51 2600
+ 2603 710
= 2604 382
imp 2602 2605
imp 823 2606
all 2607
all 2608
* 54 460
+ 2610 1
+ 702 2611
+ 2612 101
= 2613 8
+ 51 2612
+ 2615 724
= 2616 382
imp 2614 2617
imp 823 2618
all 2619
all 2620
all 2621
spec 845 2572 858
spec 2622 661 2623
spec 2609 1 2624
spec 2598 2567 2625
spec 2588 0 2626
mp 810 2627 864
+ 2571 652
= 2629 2566
+ 2577 672
= 2631 2580
+ 51 2577
+ 2633 766
+ 51 2580
= 2634 2635
imp 2632 2636
imp 810 2637
+ 2589 688
= 2639 8
+ 51 2589
+ 2641 775
= 2642 818
imp 2640 2643
imp 810 2644
all 2645
+ 2599 705
= 2647 8
+ 51 2599
+ 2649 784
= 2650 382
imp 2648 2651
imp 823 2652
all 2653
all 2654
+ 2611 101
= 2656 8
+ 51 2611
+ 2658 724
= 2659 382
imp 2657 2660
imp 823 2661
all 2662
all 2663
all 2664
spec 845 2571 858
spec 2665 652 2666
spec 2655 1 2667
spec 2646 2566 2668
spec 2638 8 2669
mp 810 2670 864
+ 55 1
+ 2672 812
+ 55 488
= 2673 2674
imp 808 2675
imp 667 2676
= 2673 695
imp 817 2678
imp 667 2679
all 2680
= 2673 382
imp 817 2682
imp 700 2683
all 2684
all 2685
+ 2672 724
= 2687 382
imp 829 2688
imp 700 2689
all 2690
all 2691
all 2692
spec 740 1 753
spec 2693 488 2694
spec 2686 54 2695
spec 2681 488 2696
spec 2677 20 2697
mp 667 2698 759
mp 808 2699 866
mp 2630 2671 2700
mp 2576 2628 2701
= 20 2573
+ 660 2578
= 101 2704
+ 2704 0
= 490 2706
imp 874 2707
imp 2705 2708
= 2527 11
imp 874 2710
imp 2395 2711
all 2712
= 297 8
+ 297 20
= 2715 11
imp 340 2716
imp 2714 2717
all 2718
all 2719
spec 449 20 500
spec 2720 488 2721
spec 2713 2573 2722
spec 2709 662 2723
= 0 2704
= 2704 0
spec 6 20 500
+ 1 2572
+ 1 2578
= 2729 5
= 2578 0
+ 1 2571
+ 1 2577
= 2733 5
= 2577 0
+ 20 1
add0 20
law 2737
= 2577 2
spec 56 20 500
refl 2571
law 2741
subst 2739 668 20 2740 2742
subst 2735 2736 20 2738 2743
refl 2732
law 2745
subst 2734 2571 20 2744 2746
+ 0 2577
= 2578 2748
refl 2572
law 2750
subst 2749 660 1 1068 2751
subst 2731 2732 545 2747 2752
subst 2731 545 20 2727 2753
refl 2728
law 2755
subst 2730 2572 20 2754 2756
+ 0 2578
= 2704 2758
refl 2573
law 2760
subst 2759 51 1 1116 2761
subst 2726 2728 545 2757 2762
subst 2726 545 20 2727 2763
subst 2725 2573 20 2764 2761
mp 2703 2724 2765
= 488 661
= 488 1288
imp 874 2768
spec 457 488 1291
spec 2769 661 2770
= 488 652
= 488 454
imp 874 2773
spec 1300 488 1301
spec 2774 652 2775
= 488 488
= 488 1297
imp 874 2778
spec 1310 488 1311
spec 2779 488 2780
refl 488
law 2782
mp 2777 2781 2783
mp 2772 2776 2784
mp 2767 2771 2785
mp 870 2766 2786
subst 2570 2574 2568 2702 2787
refl 524
law 2789
subst 2569 524 2568 2788 2790
+ 662 2573
+ 661 2572
= 2793 2567
+ 673 2578
= 2795 2581
+ 678 2583
= 2797 2585
imp 2796 2798
imp 810 2799
+ 689 2590
= 2801 8
+ 693 2593
= 2803 818
imp 2802 2804
imp 810 2805
all 2806
+ 706 2600
= 2808 8
+ 710 2603
= 2810 382
imp 2809 2811
imp 823 2812
all 2813
all 2814
+ 702 1361
+ 2816 101
= 2817 8
+ 51 2816
+ 2819 724
= 2820 382
imp 2818 2821
imp 823 2822
all 2823
all 2824
all 2825
spec 845 661 858
spec 2826 2572 2827
spec 2815 1 2828
spec 2807 2567 2829
spec 2800 0 2830
mp 810 2831 864
+ 652 2571
= 2833 2566
+ 672 2577
= 2835 2580
+ 766 2633
= 2837 2635
imp 2836 2838
imp 810 2839
+ 688 2589
= 2841 8
+ 775 2641
= 2843 818
imp 2842 2844
imp 810 2845
all 2846
+ 705 2599
= 2848 8
+ 784 2649
= 2850 382
imp 2849 2851
imp 823 2852
all 2853
all 2854
+ 51 1361
+ 2856 724
= 2857 382
imp 1405 2858
imp 823 2859
all 2860
all 2861
all 2862
spec 845 652 858
spec 2863 2571 2864
spec 2855 1 2865
spec 2847 2566 2866
spec 2840 8 2867
mp 810 2868 864
+ 812 2672
= 2870 2674
imp 1421 2871
imp 953 2872
= 2870 695
imp 1426 2874
imp 953 2875
all 2876
= 2870 382
imp 1426 2878
imp 969 2879
all 2880
all 2881
+ 812 980
= 2883 382
imp 1437 2884
imp 969 2885
all 2886
all 2887
all 2888
spec 995 488 996
spec 2889 1 2890
spec 2882 54 2891
spec 2877 488 2892
spec 2873 20 2893
mp 953 2894 1002
mp 1421 2895 1451
mp 2834 2869 2896
mp 2794 2832 2897
+ 660 673
= 488 2899
+ 2899 0
= 1436 2901
imp 1034 2902
imp 2900 2903
= 488 8
= 116 0
+ 488 116
= 2907 11
imp 2906 2908
imp 2905 2909
all 2910
= 2562 11
imp 340 2912
imp 2905 2913
all 2914
all 2915
spec 449 488 500
spec 2916 20 2917
spec 2911 662 2918
spec 2904 2573 2919
mp 870 2920 1323
mp 2703 2921 2765
subst 2565 2792 2568 2898 2922
subst 2565 2568 524 2791 2923
mp 2563 2564 2924
intro 2925
mp 494 2561 2926
mp 2525 2927 500
mp 2544 2545 2928
intro 2929
mp 2526 2540 2930
mp 494 500 2931
mp 495 2520 2932
intro 2933
imp 544 83
imp 526 2935
mp 544 500 500
intro 2937
intro 2938
mp 2936 500 2939
intro 2940
dne 2941
mp 544 2934 2942
intro 2943
mp 526 500 500
intro 2945
intro 2946
mp 2936 500 2947
intro 2948
dne 2949
mp 526 2944 2950
intro 2951
mp 507 500 2952
imp 397 340
imp 110 2954
spec 194 8 500
spec 2955 1 2956
imp 278 83
imp 200 83
= 11 1
imp 2960 83
all 2961
imp 2962 83
imp 2959 2963
spec 482 1 500
spec 2964 8 2965
spec 161 1 500
= 196 54
imp 2968 83
all 2969
imp 2970 83
imp 200 200
imp 2971 2972
imp 97 200
imp 278 2974
all 2975
spec 114 54 500
spec 2976 54 2977
spec 2973 1 2978
spec 2969 1 500
= 666 0
subst 495 54 1130 1318 1315
+ 1130 1329
+ 1138 1335
= 2984 1138
imp 1699 2985
imp 810 2986
+ 1147 1344
= 2988 818
imp 1705 2989
imp 810 2990
all 2991
+ 1157 1354
= 2993 382
imp 1712 2994
imp 823 2995
all 2996
all 2997
spec 1175 897 1176
spec 2998 1 2999
spec 2992 1129 3000
spec 2987 0 3001
mp 810 3002 864
mp 1697 3003 1744
= 666 1269
imp 1459 3005
imp 1267 3006
= 666 11
imp 1459 3008
imp 1273 3009
all 3010
spec 1282 1 1283
spec 3011 1130 3012
spec 3007 1329 3013
mp 1265 3014 1318
mp 1455 3015 1826
subst 2981 2983 1130 3004 3016
spec 451 1 500
subst 1268 666 1130 3017 3018
mp 1265 3014 3019
mp 1455 3020 1826
subst 2981 2983 1130 3004 3021
subst 2981 1130 54 2982 3022
mp 667 2980 3023
intro 3024
mp 2971 2979 3025
mp 511 3026 500
mp 511 2967 3027
intro 3028
mp 2958 2966 3029
mp 434 2957 3030
= 149 1
imp 3032 83
all 3033
imp 3034 83
imp 3035 83
= 318 8
imp 3037 83
all 3038
imp 3039 83
imp 3040 83
imp 3041 397
spec 482 8 500
spec 3042 1 3043
mp 3036 3044 3029
mp 429 3031 3045
intro 3046
mp 512 2953 3047
intro 3048
mp 515 523 3049
intro 3050
mp 499 500 3051
= 505 0
imp 91 3053
imp 2963 246
imp 3055 83
imp 3054 3056
imp 3057 83
spec 441 0 500
spec 440 8 3059
= 11 545
imp 3061 83
all 3062
imp 3063 83
= 550 8
imp 3065 83
all 3066
imp 3067 83
spec 567 0 568
= 10 545
imp 3070 83
all 3071
imp 3072 83
imp 3073 83
spec 482 0 500
spec 481 505 3075
+ 1973 9
+ 3077 0
= 3078 584
imp 3079 83
all 3080
imp 3081 83
= 586 3077
imp 3083 83
all 3084
imp 3085 83
+ 2057 148
= 607 3087
imp 3088 83
all 3089
imp 3090 83
+ 3087 0
= 3092 8
imp 3093 83
all 3094
imp 3095 83
imp 3096 622
imp 3091 3097
+ 1959 173
spec 640 3099 643
spec 3098 591 3100
= 646 3099
spec 3084 1 500
= 0 3077
= 3077 0
+ 2018 1578
+ 1485 1129
= 3107 653
+ 1490 1135
= 3109 675
+ 2020 1584
= 3111 680
imp 3110 3112
imp 953 3113
+ 1498 1144
= 3115 8
+ 2025 1591
= 3117 695
imp 3116 3118
imp 953 3119
all 3120
+ 1507 1154
= 3122 8
+ 2031 1599
= 3124 382
imp 3123 3125
imp 969 3126
all 3127
all 3128
+ 717 1164
+ 3130 101
= 3131 8
+ 51 3130
+ 3133 980
= 3134 382
imp 3132 3135
imp 969 3136
all 3137
all 3138
all 3139
spec 995 1485 996
spec 3140 1129 3141
spec 3129 54 3142
spec 3121 653 3143
spec 3114 0 3144
mp 953 3145 1002
+ 1530 1186
= 3147 768
imp 1185 3148
imp 667 3149
+ 1535 1193
= 3151 695
imp 1192 3152
imp 667 3153
all 3154
+ 1541 1201
= 3156 382
imp 1200 3157
imp 700 3158
all 3159
all 3160
+ 55 1164
+ 3162 724
= 3163 382
imp 1209 3164
imp 700 3165
all 3166
all 3167
all 3168
spec 740 1128 753
spec 3169 1128 3170
spec 3161 54 3171
spec 3155 652 3172
spec 3150 8 3173
mp 667 3174 759
mp 1183 3175 1262
mp 3108 3146 3176
= 173 1578
= 1959 2018
+ 660 1490
= 1973 3180
= 9 0
+ 3180 0
= 3077 3183
imp 3182 3184
imp 3181 3185
= 148 0
= 3087 11
imp 3187 3188
imp 2058 3189
all 3190
= 2453 8
= 2459 11
imp 340 3193
imp 3192 3194
all 3195
all 3196
spec 449 1959 500
spec 3197 173 3198
spec 3191 2018 3199
spec 3186 1578 3200
= 1973 0
+ 899 1130
+ 907 1138
= 3204 2020
imp 2262 3205
imp 810 3206
+ 916 1147
= 3208 818
imp 2268 3209
imp 810 3210
all 3211
+ 926 1157
= 3213 382
imp 2275 3214
imp 823 3215
all 3216
all 3217
+ 2354 724
= 3219 382
imp 722 3220
imp 823 3221
all 3222
all 3223
all 3224
spec 845 658 858
spec 3225 1129 3226
spec 3218 1 3227
spec 3212 1485 3228
spec 3207 0 3229
mp 810 3230 864
mp 2260 3231 2307
= 1973 2391
imp 1268 3233
imp 2390 3234
= 2057 11
imp 1268 3236
imp 339 3237
all 3238
spec 2400 54 2401
spec 3239 899 3240
spec 3235 1130 3241
mp 1026 3242 1122
mp 1265 3243 1318
subst 3202 3203 2018 3232 3244
mp 3179 3201 3245
spec 451 0 500
subst 3182 196 1578 1754 3247
mp 3178 3246 3248
subst 3105 3106 654 3177 3249
refl 3099
law 3251
subst 3104 3099 654 3250 3252
subst 650 654 3099 3253 1838
mp 3102 3103 3254
intro 3255
mp 3086 3101 3256
= 2427 583
imp 3258 83
all 3259
imp 3260 83
= 2439 604
imp 3262 83
all 3263
imp 3264 83
= 3092 1853
imp 3266 83
all 3267
imp 3268 83
imp 166 3269
imp 3265 3270
= 2454 625
imp 3272 83
all 3273
imp 3274 83
= 2460 1866
imp 3276 83
all 3277
imp 3278 83
imp 97 3279
imp 3275 3280
all 3281
+ 297 54
+ 3283 0
= 3284 101
imp 3285 83
all 3286
imp 3287 83
+ 3283 20
+ 3289 0
= 3290 124
imp 3291 83
all 3292
imp 3293 83
imp 97 3294
imp 3288 3295
all 3296
all 3297
spec 133 1959 500
spec 3298 196 3299
spec 3282 173 3300
spec 3271 505 3301
= 2439 583
imp 3303 83
all 3304
imp 3305 83
imp 200 3306
imp 1907 3307
= 117 54
imp 3309 83
all 3310
imp 3311 83
= 123 583
imp 3313 83
all 3314
imp 3315 83
imp 97 3316
imp 3312 3317
all 3318
+ 297 0
= 3320 101
imp 3321 83
all 3322
imp 3323 83
+ 2715 0
= 3325 124
imp 3326 83
all 3327
imp 3328 83
imp 97 3329
imp 3324 3330
all 3331
all 3332
spec 133 8 500
spec 3333 54 3334
spec 3319 54 3335
spec 3308 0 3336
spec 1921 54 1922
mp 497 3338 500
mp 1897 3337 3339
mp 200 3340 2511
mp 3261 3302 3341
mp 3073 3342 500
mp 3082 3257 3343
mp 590 592 3344
intro 3345
mp 3074 3076 3346
mp 3068 3069 3347
= 1934 8
imp 3349 83
all 3350
imp 3351 83
imp 3352 83
spec 1947 0 1948
s 1853
+ 3355 0
= 3356 1853
imp 3357 83
all 3358
imp 3359 83
+ 583 0
spec 161 3361 500
= 1961 1853
imp 3363 83
all 3364
imp 3365 83
= 3356 1960
imp 3367 83
all 3368
imp 3369 83
s 1684
+ 3371 0
= 3372 1974
imp 3373 83
all 3374
imp 3375 83
= 3372 8
imp 3377 83
all 3378
imp 3379 83
imp 1983 3380
imp 3376 3381
+ 54 116
+ 3383 101
s 3384
+ 3385 0
= 3386 20
imp 3387 83
all 3388
imp 3389 83
= 3386 8
imp 3391 83
all 3392
imp 3393 83
imp 97 3394
imp 3390 3395
all 3396
s 3361
spec 114 3398 500
spec 3397 2006 3399
spec 3382 3361 3400
+ 3398 1
= 3402 2006
spec 3368 1 500
+ 3355 1
= 3405 0
= 3398 654
= 3355 1457
= 3405 1460
imp 1459 3409
imp 3408 3410
= 3371 8
+ 3371 1
= 3413 11
imp 1459 3414
imp 3412 3415
all 3416
= 3385 8
+ 3385 20
= 3419 11
imp 340 3420
imp 3418 3421
all 3422
all 3423
spec 449 3398 500
spec 3424 1 3425
spec 3417 654 3426
spec 3411 1329 3427
= 3355 0
+ 54 3361
+ 54 1853
= 3431 0
= 3361 1486
= 1853 0
= 3431 1269
imp 3434 3435
imp 1267 3436
= 1684 0
+ 54 1684
= 3439 11
imp 3438 3440
imp 1273 3441
all 3442
spec 1282 3361 1283
spec 3443 1130 3444
spec 3437 1486 3445
mp 1265 3446 1318
+ 2018 898
+ 1485 897
= 3449 1485
+ 1490 903
= 3451 1490
+ 2020 906
= 3453 1493
imp 3452 3454
imp 953 3455
+ 1498 912
= 3457 8
+ 2025 915
= 3459 695
imp 3458 3460
imp 953 3461
all 3462
+ 1507 922
= 3464 8
+ 2031 925
= 3466 382
imp 3465 3467
imp 969 3468
all 3469
all 3470
spec 3140 897 3141
spec 3471 54 3472
spec 3463 1485 3473
spec 3456 0 3474
mp 953 3475 1002
+ 1530 956
= 3477 1530
imp 1623 3478
imp 667 3479
+ 1535 963
= 3481 695
imp 1629 3482
imp 667 3483
all 3484
+ 1541 972
= 3486 382
imp 1636 3487
imp 700 3488
all 3489
all 3490
spec 3169 657 3170
spec 3491 54 3492
spec 3485 1128 3493
spec 3480 8 3494
mp 667 3495 759
mp 1621 3496 1667
mp 3450 3476 3497
= 583 2018
= 604 3180
= 1853 3183
imp 93 3501
imp 3500 3502
= 3383 8
+ 3383 20
= 3505 11
imp 340 3506
imp 3504 3507
all 3508
all 3509
spec 449 583 500
spec 3510 0 3511
spec 1688 2018 3512
spec 3503 898 3513
= 604 0
= 604 1269
imp 340 3516
imp 1267 3517
= 625 11
imp 1034 3519
imp 1273 3520
all 3521
spec 1282 8 1283
spec 3522 1130 3523
spec 3518 899 3524
mp 1265 3525 1318
mp 1026 3526 1122
subst 3515 2174 2018 2195 3527
mp 3499 3514 3528
mp 1027 3529 1085
subst 3434 3448 1486 3498 3530
mp 3433 3447 3531
subst 3432 1487 654 1562 3532
spec 451 3361 500
subst 3429 3430 654 3533 3534
mp 3407 3428 3535
mp 1455 3536 1826
subst 3406 1330 654 1454 3537
subst 3406 654 2006 2216 3538
mp 3403 3404 3539
intro 3540
mp 3370 3401 3541
= 2422 604
imp 3543 83
all 3544
imp 3545 83
= 2427 625
imp 3547 83
all 3548
imp 3549 83
= 1979 1866
imp 3551 83
all 3552
imp 3553 83
imp 1945 3554
imp 3550 3555
= 2439 3383
imp 3557 83
all 3558
imp 3559 83
+ 3383 8
= 2444 3561
imp 3562 83
all 3563
imp 3564 83
imp 97 3565
imp 3560 3566
all 3567
spec 2468 583 2469
spec 3568 2005 3569
spec 3556 0 3570
imp 200 3261
imp 1897 3572
spec 1915 54 1917
spec 3573 8 3574
mp 487 3575 500
spec 2505 8 2506
subst 380 8 54 500 2501
mp 1273 3577 3578
mp 278 3576 3579
mp 3546 3571 3580
mp 3352 3581 500
mp 3366 3542 3582
mp 3360 3362 3583
intro 3584
mp 3353 3354 3585
mp 3064 3348 3586
intro 3587
mp 495 3588 2932
intro 3589
mp 544 3590 2942
intro 3591
mp 526 3592 2950
intro 3593
mp 3054 500 3594
+ 2005 0
= 3596 505
imp 3597 83
all 3598
imp 3599 83
spec 161 5 500
= 2422 505
imp 3602 83
all 3603
imp 3604 83
= 3596 1959
imp 3606 83
all 3607
imp 3608 83
= 1934 1973
imp 3610 83
all 3611
imp 3612 83
= 2427 8
imp 3614 83
all 3615
imp 3616 83
imp 3617 3352
imp 3613 3618
= 1941 20
imp 3620 83
all 3621
imp 3622 83
imp 97 1945
imp 3623 3624
all 3625
s 5
spec 114 3627 500
spec 3626 2004 3628
spec 3619 5 3629
+ 3627 1
= 3631 2004
spec 3607 1 500
+ 2005 1
= 3634 0
= 0 1959
refl 2004
law 3637
subst 3636 2004 1578 2169 3638
+ 1578 1329
+ 1584 1335
= 3641 1584
imp 1699 3642
imp 667 3643
+ 1591 1344
= 3645 695
imp 1705 3646
imp 667 3647
all 3648
+ 1599 1354
= 3650 382
imp 1712 3651
imp 700 3652
all 3653
all 3654
spec 1613 897 1614
spec 3655 54 3656
spec 3649 1129 3657
spec 3644 0 3658
mp 667 3659 759
mp 1697 3660 1744
= 3627 1578
= 2005 1672
= 3634 1674
imp 1459 3664
imp 3663 3665
= 1933 8
+ 1933 1
= 3668 11
imp 1459 3669
imp 3667 3670
all 3671
= 1940 8
+ 1940 20
= 3674 11
imp 340 3675
imp 3673 3676
all 3677
all 3678
spec 449 3627 500
spec 3679 1 3680
spec 3672 1578 3681
spec 3666 1329 3682
= 2005 0
+ 54 5
= 2171 0
= 5 898
= 2171 1269
imp 3053 3688
imp 1267 3689
= 2172 11
imp 565 3691
imp 1273 3692
all 3693
spec 1282 5 1283
spec 3694 1130 3695
spec 3690 898 3696
mp 1265 3697 1318
+ 1329 898
+ 897 897
= 3700 897
+ 903 903
= 3702 903
+ 1335 906
= 3704 906
imp 3703 3705
imp 953 3706
+ 912 912
= 3708 8
+ 1344 915
= 3710 695
imp 3709 3711
imp 953 3712
all 3713
+ 922 922
= 3715 8
+ 1354 925
= 3717 382
imp 3716 3718
imp 969 3719
all 3720
all 3721
+ 1772 980
= 3723 382
imp 935 3724
imp 969 3725
all 3726
all 3727
all 3728
spec 995 897 996
spec 3729 897 3730
spec 3722 54 3731
spec 3714 897 3732
spec 3707 0 3733
mp 953 3734 1002
+ 956 956
= 3736 956
imp 955 3737
imp 810 3738
+ 963 963
= 3740 818
imp 962 3741
imp 810 3742
all 3743
+ 972 972
= 3745 382
imp 971 3746
imp 823 3747
all 3748
all 3749
spec 2128 657 2129
spec 3750 1 3751
spec 3744 657 3752
spec 3739 8 3753
mp 810 3754 864
mp 951 3755 1023
mp 3701 3735 3756
= 505 1789
imp 93 3758
imp 1788 3759
spec 1802 0 1803
spec 1801 1329 3761
spec 3760 898 3762
mp 1455 3763 1826
mp 1027 3764 1085
subst 3053 3699 898 3757 3765
mp 3687 3698 3766
subst 3686 1695 1578 1745 3767
spec 451 5 500
subst 3684 3685 1578 3768 3769
mp 3662 3683 3770
mp 1455 3771 1826
subst 3635 3640 1578 3661 3772
subst 3635 1578 2004 3639 3773
mp 3632 3633 3774
intro 3775
mp 3609 3630 3776
= 2427 505
imp 3778 83
all 3779
imp 3780 83
imp 200 3781
imp 434 3782
= 102 1
imp 3784 83
all 3785
imp 3786 83
= 1908 505
imp 3788 83
all 3789
imp 3790 83
imp 97 3791
imp 3787 3792
all 3793
spec 132 1 1916
spec 3794 54 3795
spec 3783 0 3796
mp 2963 3797 500
mp 200 3798 2511
mp 3605 3777 3799
mp 3600 3601 3800
intro 3801
mp 2958 2966 3802
mp 434 2957 3803
= 196 148
imp 3805 83
all 3806
imp 3807 83
= 196 208
imp 3809 83
all 3810
imp 3811 83
imp 3040 200
imp 3812 3813
spec 2976 9 2977
spec 3814 1 3815
= 583 9
spec 3806 8 500
= 0 148
spec 451 8 500
subst 3187 583 2018 3528 3820
refl 9
law 3822
subst 3819 9 2018 3821 3823
mp 1265 3525 3019
mp 1026 3825 1122
subst 3515 2174 2018 2195 3826
subst 3515 2018 9 3824 3827
mp 3817 3818 3828
intro 3829
mp 3808 3816 3830
mp 3035 3831 500
mp 511 2967 3832
intro 3833
mp 3036 3044 3834
mp 429 3804 3835
intro 3836
mp 495 3837 2932
intro 3838
mp 544 3839 2942
intro 3840
mp 526 3841 2950
intro 3842
mp 3055 3595 3843
intro 3844
mp 3058 3060 3845
intro 3846
mp 498 3052 3847
intro 3848
intro 3849
imp 525 1304
+ 535 54
= 3852 54
imp 3853 83
all 3854
imp 3855 83
imp 3856 83
imp 494 3857
imp 3858 83
imp 530 3859
imp 3860 83
imp 3851 3861
imp 3862 83
imp 2936 83
= 490 1
imp 3865 497
= 196 2527
imp 3867 83
all 3868
imp 3869 83
= 149 2527
imp 3871 83
all 3872
imp 3873 83
* 2527 0
+ 3875 20
= 3876 54
imp 3877 83
all 3878
imp 3879 83
imp 3880 83
imp 3874 3881
imp 3882 83
imp 3870 3883
imp 3884 83
imp 3866 3885
imp 3886 83
imp 3865 495
+ 3875 8
= 3889 54
imp 3890 83
all 3891
imp 3892 83
imp 3893 83
imp 2537 3894
imp 3895 83
imp 3870 3896
imp 3897 83
imp 3888 3898
imp 3899 83
imp 3900 93
imp 3887 3901
= 2527 1
imp 3903 497
+ 297 488
= 196 3905
imp 3906 83
all 3907
imp 3908 83
= 149 3905
imp 3910 83
all 3911
imp 3912 83
* 3905 0
+ 3914 20
= 3915 54
imp 3916 83
all 3917
imp 3918 83
imp 3919 83
imp 3913 3920
imp 3921 83
imp 3909 3922
imp 3923 83
imp 3904 3924
imp 3925 83
imp 3903 495
= 10 3905
imp 3928 83
all 3929
imp 3930 83
+ 3914 8
= 3932 54
imp 3933 83
all 3934
imp 3935 83
imp 3936 83
imp 3931 3937
imp 3938 83
imp 3909 3939
imp 3940 83
imp 3927 3941
imp 3942 83
imp 3943 93
imp 3926 3944
all 3945
imp 245 497
= 408 54
imp 3948 83
all 3949
imp 3950 83
imp 3951 83
imp 407 3952
imp 3953 83
imp 251 3954
imp 3955 83
imp 3947 3956
imp 3957 83
imp 245 495
= 355 54
imp 3960 83
all 3961
imp 3962 83
imp 3963 83
imp 230 3964
imp 3965 83
imp 251 3966
imp 3967 83
imp 3959 3968
imp 3969 83
imp 3970 93
imp 3958 3971
all 3972
all 3973
spec 424 54 500
spec 3974 524 3975
spec 3946 0 3976
spec 3902 54 3977
mp 3864 3978 500
intro 1315
mp 3851 500 3980
mp 494 500 500
* 524 1
+ 3983 54
= 3984 54
spec 3854 1 500
* 490 1
+ 3987 54
= 3988 0
= 3988 2004
= 3987 0
+ 54 604
* 3992 1
mul0 3992
law 3994
* 0 1
= 3987 3996
+ 20 1126
+ 101 1126
= 3999 0
+ 54 1973
+ 54 2057
= 4002 196
+ 0 101
= 102 4004
spec 18 20 500
spec 4005 54 4006
refl 4001
law 4008
subst 4003 1973 604 4007 4009
+ 101 196
+ 54 102
= 4011 4012
+ 116 11
+ 8 117
= 4014 4015
all 4016
spec 37 20 500
spec 4017 54 4018
spec 4013 54 4019
subst 4000 4001 3992 4010 4020
= 490 102
= 0 1126
add0 54
law 4024
subst 1255 666 54 4025 1257
subst 1127 1254 488 4026 1260
refl 1126
law 4028
subst 4023 1126 488 4027 4029
subst 4022 488 1126 4030 2790
subst 2570 3998 3992 4021 4031
refl 3983
law 4033
subst 3997 524 3992 4032 4034
subst 3991 3993 1 3995 4035
refl 3984
law 4037
subst 3990 3983 1 4036 4038
subst 3989 952 54 1002 4039
mp 3985 3986 4040
intro 4041
mp 3856 3982 4042
intro 4043
intro 4044
mp 3860 3981 4045
intro 4046
mp 3863 3979 4047
intro 4048
mp 496 3850 4049
intro 4050
imp 3900 487
imp 246 495
= 382 54
imp 4054 83
all 4055
imp 4056 83
imp 4057 83
imp 291 4058
imp 4059 83
imp 278 4060
imp 4061 83
imp 4053 4062
imp 4063 83
imp 4064 487
all 4065
spec 400 54 500
spec 4066 524 4067
spec 4052 0 4068
mp 3864 4069 500
mp 487 4051 4070
intro 4071
intro 4072
gen 4073
gen 4074
gen 4075
intro 4076
imp 184 83
spec 293 0 500
spec 292 8 4079
mp 4078 4080 500
mp 166 500 4081
intro 4082
dne 4083
intro 4084
gen 4085
gen 4086
mp 483 4077 4087
intro 4088
v n7
* 4090 8
+ 4091 297
* 460 8
+ 4093 116
+ 4092 4094
= 4095 0
* 461 0
+ 4097 463
+ 4090 460
* 4099 8
+ 297 116
+ 4100 4101
= 4102 0
+ 70 463
+ 137 4101
+ 137 0
= 4105 4106
refl 4104
law 4108
subst 4107 463 8 500 4109
+ 64 4101
= 4102 4111
refl 4098
law 4113
subst 4112 461 20 500 4114
subst 4103 4104 382 4110 4115
* 0 297
* 0 460
+ 4118 884
+ 4117 4119
= 0 4102
+ 4117 4118
+ 4122 884
* 8 460
* 8 4090
+ 4124 4125
+ 4126 0
+ 4125 0
+ 4124 4128
= 4127 4129
* 20 4090
+ 4131 8
+ 4132 0
+ 4131 11
= 4133 4134
all 4135
spec 26 4117 500
spec 4136 4118 4137
spec 4130 884 4138
+ 4122 463
+ 4126 4101
= 4141 4127
+ 0 297
= 3320 4143
spec 18 116 500
spec 4144 101 4145
refl 4140
law 4147
subst 4142 463 884 4146 4148
+ 0 4101
= 4102 4150
= 4100 0
+ 297 460
* 4153 0
+ 460 4090
* 4155 8
= 4156 0
+ 467 465
+ 4093 4091
= 4159 0
+ 4117 465
+ 4124 4091
+ 4124 0
= 4162 4163
* 4090 0
* 0 4090
= 4165 4166
spec 66 460 500
spec 4167 0 4168
refl 4161
law 4170
subst 4164 465 4118 4169 4171
+ 0 4091
= 4159 4173
= 465 4118
spec 66 297 500
spec 4175 0 4176
refl 4158
law 4178
subst 4174 467 4117 4177 4179
subst 4160 4161 4122 4172 4180
* 4155 0
+ 465 4165
= 4182 4183
+ 4090 8
* 4185 0
+ 4165 59
= 4186 4187
all 4188
spec 80 297 500
spec 4189 460 4190
spec 4184 0 4191
subst 4157 4158 4122 4181 4192
= 4100 64
+ 4090 0
+ 0 4090
= 4195 4196
spec 18 460 500
spec 4197 297 4198
refl 4097
law 4200
subst 4194 461 4153 4199 4201
subst 4152 4154 4122 4193 4202
subst 4151 4097 4122 4203 4114
subst 4103 4140 4123 4149 4204
subst 4103 4123 4120 4139 4205
subst 4121 4098 4120 4206 4114
+ 4118 116
+ 4117 101
+ 4208 4209
+ 4125 297
+ 4124 116
+ 4211 4212
= 4213 0
+ 4117 884
+ 4118 4215
+ 4125 4163
= 4217 4129
v n8
* 20 4219
+ 4220 11
+ 4220 0
+ 8 4222
= 4221 4223
all 4224
spec 37 4118 500
spec 4225 4117 4226
spec 4218 884 4227
+ 116 4209
+ 4118 4229
+ 297 4212
+ 4125 4231
= 4232 4128
= 4231 0
+ 4117 463
+ 4124 4101
= 4236 4163
refl 4235
law 4238
subst 4237 463 884 4146 4239
+ 297 4163
+ 4124 3320
= 4241 4242
+ 460 11
+ 460 0
+ 8 4245
= 4244 4246
all 4247
spec 37 116 500
spec 4248 4117 4249
spec 4243 101 4250
subst 4234 4235 4215 4240 4251
refl 4230
law 4253
subst 4233 4229 4215 4252 4254
+ 4211 0
+ 4125 3320
= 4256 4257
+ 4220 8
+ 4259 0
= 4260 4221
all 4261
spec 26 4118 500
spec 4262 116 4263
spec 4258 4209 4264
subst 4214 4230 4216 4255 4265
subst 4214 4216 4120 4228 4266
+ 4208 468
+ 4211 4094
= 4269 4256
+ 0 116
= 4094 4271
refl 468
law 4273
subst 4272 467 4117 4177 4274
refl 4268
law 4276
subst 4270 468 4209 4275 4277
+ 0 4094
= 4095 4279
= 4092 4143
refl 466
law 4282
subst 4281 465 4118 4169 4283
refl 469
law 4285
subst 4280 466 4208 4284 4286
subst 4096 4268 4210 4278 4287
subst 4096 4210 4120 4267 4288
subst 4096 4120 4098 4207 4289
subst 4096 4098 382 4116 4290
intro 4291
intro 4292
gen 4293
gen 4294
gen 4295
gen 4296
gen 4297
gen 4298
gen 4299
mp 479 4089 4300
intro 4301
+ 669 8
= 0 4303
= 4303 0
spec 6 0 500
= 4303 16
refl 454
law 4308
subst 4307 453 1 1058 4309
subst 4305 5 0 4306 4310
subst 4304 454 0 4311 4309
subst 340 0 454 4312 500
intro 4313
gen 4314
gen 4315
gen 4316
mp 459 4302 4317
intro 4318
spec 18 0 500
spec 17 54 4320
s 2
s 1095
= 4323 173
refl 4322
law 4325
subst 4324 2 0 1046 4326
addS 0 1
law 4328
subst 2069 4322 173 4327 4329
subst 3636 2004 173 4330 3638
subst 3182 2004 196 4321 4331
gen 4332
mp 452 4319 4333
intro 4334
= 463 0
= 608 28
refl 593
law 4338
subst 4337 20 0 500 4339
= 463 4004
refl 443
law 4342
subst 4341 101 8 500 4343
subst 4336 593 11 4340 4344
intro 4345
intro 4346
gen 4347
gen 4348
gen 4349
gen 4350
mp 450 4335 4351
intro 4352
mp 430 500 500
intro 4354
intro 4355
mp 437 500 4356
intro 4357
dne 4358
spec 91 8 500
mp 429 4359 4360
= 0 505
refl 5
law 4363
subst 4362 5 0 4306 4364
subst 93 5 8 4361 4365
intro 4366
gen 4367
gen 4368
mp 442 4353 4369
intro 4370
imp 245 83
= 318 116
imp 4373 83
all 4374
imp 4375 83
imp 4376 410
imp 4377 83
= 149 116
imp 4379 83
all 4380
imp 4381 83
* 116 0
+ 4383 20
= 4384 297
imp 4385 83
all 4386
imp 4387 83
imp 4388 83
imp 4382 4389
imp 4390 83
= 101 20
imp 322 4386
imp 4393 83
imp 4392 83
imp 93 4395
= 296 297
imp 4397 83
all 4398
imp 4399 83
+ 333 101
= 4401 297
imp 4402 83
imp 4400 4403
imp 4404 83
+ 298 0
= 4406 460
imp 4407 83
all 4408
imp 4409 83
* 297 20
+ 4411 116
= 4412 460
imp 4413 83
imp 4410 4414
imp 4415 83
= 10 460
imp 4417 83
all 4418
imp 4419 83
* 297 8
+ 4421 0
= 4422 460
imp 4423 83
imp 4420 4424
imp 4425 83
imp 2906 83
imp 40 4427
imp 4428 83
imp 4426 4429
imp 4416 4430
s 460
+ 4432 0
= 4433 4090
imp 4434 83
all 4435
imp 4436 83
* 460 101
+ 4438 297
= 4439 4090
imp 4440 83
imp 4437 4441
imp 4442 83
= 10 4090
imp 4444 83
all 4445
imp 4446 83
+ 4093 0
= 4448 4090
imp 4449 83
imp 4447 4450
imp 4451 83
= 297 0
imp 4453 83
imp 339 4454
imp 4455 83
imp 4452 4456
imp 4443 4457
all 4458
= 318 4219
imp 4460 83
all 4461
imp 4462 83
* 4090 116
+ 4464 20
= 4465 4219
imp 4466 83
imp 4463 4467
imp 4468 83
= 10 4219
imp 4470 83
all 4471
imp 4472 83
+ 4091 0
= 4474 4219
imp 4475 83
imp 4473 4476
imp 4477 83
imp 2395 341
imp 4479 83
imp 4478 4480
imp 4469 4481
all 4482
all 4483
v n9
= 318 4485
imp 4486 83
all 4487
imp 4488 83
* 4219 101
+ 4490 20
= 4491 4485
imp 4492 83
imp 4489 4493
imp 4494 83
= 10 4485
imp 4496 83
all 4497
imp 4498 83
* 4219 8
+ 4500 0
= 4501 4485
imp 4502 83
imp 4499 4503
imp 4504 83
imp 4505 343
imp 4495 4506
all 4507
all 4508
all 4509
v n10
= 324 4511
imp 4512 83
imp 322 4513
imp 4514 83
= 334 4511
imp 4516 83
imp 332 4517
imp 4518 83
imp 4519 343
imp 4515 4520
all 4521
all 4522
all 4523
all 4524
spec 350 297 500
spec 4525 116 4526
spec 4510 8 4527
spec 4484 101 4528
spec 4459 0 4529
spec 4431 20 4530
mp 4405 4531 500
mp 4394 4532 500
mp 4392 500 500
intro 4534
intro 4535
mp 4396 4533 4536
intro 4537
dne 4538
intro 4539
mp 322 500 500
mp 4385 4541 500
intro 4542
mp 4394 4540 4543
mp 4392 500 4544
intro 4545
gen 4546
mp 4387 500 4547
intro 4548
dne 4549
intro 4550
mp 4388 500 500
intro 4552
intro 4553
mp 4390 500 4554
intro 4555
dne 4556
mp 4388 4551 4557
intro 4558
mp 4382 500 500
intro 4560
intro 4561
mp 4390 500 4562
intro 4563
dne 4564
mp 4382 4559 4565
intro 4566
= 196 116
imp 4568 83
all 4569
imp 4570 83
= 101 1
= 8 116
imp 4572 4573
imp 4571 4391
imp 4575 83
imp 4574 4576
mp 4575 500 500
intro 4578
intro 4579
mp 4577 500 4580
intro 4581
dne 4582
= 1 101
imp 4584 83
= 5 116
imp 4586 83
all 4587
imp 4588 83
imp 1459 83
imp 4590 200
imp 91 4591
spec 190 1 500
spec 4592 101 4593
spec 91 101 500
mp 4589 4594 4595
subst 171 1 101 500 1823
mp 4572 500 4597
intro 4598
mp 4585 4596 4599
mp 4571 4583 4600
mp 4391 4567 4601
intro 4602
mp 4376 500 500
mp 409 4604 500
intro 4605
mp 4378 4603 4606
mp 40 500 4607
intro 4608
gen 4609
mp 411 500 4610
intro 4611
dne 4612
intro 4613
mp 412 500 500
intro 4615
intro 4616
mp 414 500 4617
intro 4618
dne 4619
mp 412 4614 4620
intro 4621
mp 407 500 500
intro 4623
intro 4624
mp 414 500 4625
intro 4626
dne 4627
mp 407 4622 4628
intro 4629
mp 416 500 500
intro 4631
intro 4632
mp 418 500 4633
intro 4634
dne 4635
= 1 20
imp 4637 83
= 5 101
imp 4639 83
all 4640
imp 4641 83
spec 4592 20 4593
spec 91 20 500
mp 4642 4643 4644
subst 171 1 20 500 1823
mp 245 500 4646
intro 4647
mp 4638 4645 4648
mp 251 4636 4649
mp 415 4630 4650
mp 93 500 4651
intro 4652
mp 353 500 500
intro 4654
intro 4655
mp 365 500 4656
intro 4657
dne 4658
mp 245 4659 500
subst 439 0 101 4660 2509
mp 403 500 500
intro 4662
intro 4663
mp 418 500 4664
intro 4665
dne 4666
mp 245 4667 500
subst 340 101 0 4661 4668
mp 93 500 4669
intro 4670
mp 4372 4653 4671
intro 4672
dne 4673
intro 4674
intro 4675
gen 4676
gen 4677
gen 4678
gen 4679
mp 425 4371 4680
intro 4681
imp 245 171
= 4106 116
imp 4684 83
imp 255 4685
imp 4686 83
imp 4687 83
all 4688
imp 4689 83
imp 251 4690
imp 4691 83
imp 4683 4692
imp 4693 83
imp 4694 83
all 4695
= 231 297
imp 4697 83
imp 230 4698
imp 4699 83
imp 4700 83
all 4701
imp 4702 83
imp 278 4703
imp 4704 83
imp 274 4705
imp 4706 83
imp 4707 83
all 4708
imp 4709 83
spec 286 20 500
spec 4710 8 4711
= 28 116
imp 4713 83
all 4714
imp 4715 83
+ 8 70
= 4717 101
spec 4714 70 500
+ 20 137
= 4720 0
imp 4572 246
= 136 297
imp 4723 83
imp 332 4724
imp 4725 83
imp 4726 83
all 4727
imp 4728 83
imp 4571 4729
imp 4730 83
imp 4722 4731
imp 4732 83
= 0 116
imp 4572 4734
+ 4383 8
= 4736 297
imp 4737 83
all 4738
imp 4739 83
imp 4740 83
imp 255 4741
imp 4742 83
imp 4571 4743
imp 4744 83
imp 4735 4745
imp 4746 83
imp 4747 4684
imp 4733 4748
= 116 1
imp 4750 246
= 196 297
imp 4752 83
all 4753
imp 4754 83
+ 4411 0
= 4756 460
imp 4757 83
imp 4420 4758
imp 4759 83
imp 4760 83
all 4761
imp 4762 83
imp 4755 4763
imp 4764 83
imp 4751 4765
imp 4766 83
= 0 297
imp 4750 4768
+ 467 8
= 4770 460
imp 4771 83
all 4772
imp 4773 83
imp 4774 83
imp 332 4775
imp 4776 83
imp 4755 4777
imp 4778 83
imp 4769 4779
imp 4780 83
imp 4781 335
imp 4767 4782
all 4783
= 257 4090
imp 4785 83
imp 255 4786
imp 4787 83
imp 4788 83
all 4789
imp 4790 83
imp 251 4791
imp 4792 83
imp 247 4793
imp 4794 83
= 0 460
imp 245 4796
= 355 4090
imp 4798 83
all 4799
imp 4800 83
imp 4801 83
imp 230 4802
imp 4803 83
imp 251 4804
imp 4805 83
imp 4797 4806
imp 4807 83
= 231 460
imp 4808 4809
imp 4795 4810
all 4811
all 4812
spec 378 101 500
spec 4813 20 4814
spec 4784 0 4815
spec 4749 8 4816
mp 4694 4817 500
mp 419 4818 500
* 0 20
+ 4820 8
+ 137 20
= 0 4822
= 4822 45
* 0 101
= 354 4825
spec 66 20 500
spec 4826 0 4827
refl 382
law 4829
subst 4824 70 4820 4828 4830
subst 4823 382 4821 4831 4830
+ 8 4820
= 28 45
spec 18 8 500
spec 4834 4820 4835
= 4720 28
refl 4717
law 4838
subst 4837 70 4820 4828 4839
subst 4721 4833 4821 4836 4840
subst 4721 4821 382 4832 4841
subst 4721 382 101 4819 4842
mp 4718 4719 4843
intro 4844
mp 4716 500 4845
intro 4846
gen 4847
mp 4696 4712 4848
intro 4849
dne 4850
intro 4851
gen 4852
gen 4853
gen 4854
mp 401 4682 4855
intro 4856
imp 4572 245
+ 323 0
= 4859 297
imp 4860 83
imp 332 4861
imp 4862 83
imp 4863 83
all 4864
imp 4865 83
imp 4571 4866
imp 4867 83
imp 4858 4868
imp 4869 83
imp 4747 261
imp 4870 4871
imp 4571 4872
imp 4781 338
imp 4767 4874
imp 4755 4875
all 4876
imp 4809 83
imp 230 4878
imp 4879 83
imp 4808 4880
imp 4795 4881
imp 251 4882
all 4883
all 4884
spec 372 101 500
spec 4885 20 4886
spec 4877 8 4887
spec 4873 0 4888
mp 251 4889 4649
mp 268 4890 500
mp 366 4891 500
mp 232 500 500
intro 4893
intro 4894
mp 234 4892 4895
intro 4896
dne 4897
mp 232 500 4898
intro 4899
+ 256 8
= 4901 0
= 4901 16
= 256 0
= 256 4820
refl 69
law 4906
subst 4905 20 1 500 4907
subst 4904 660 1 1068 4908
refl 231
law 4910
subst 4903 69 1 4909 4911
subst 4902 5 0 4306 4912
subst 4902 0 101 4660 4913
mp 232 500 4914
intro 4915
mp 4372 4900 4916
intro 4917
dne 4918
intro 4919
intro 4920
gen 4921
gen 4922
gen 4923
gen 4924
mp 379 4857 4925
intro 4926
mp 265 500 500
intro 4928
intro 4929
mp 267 500 4930
intro 4931
dne 4932
mp 251 4933 500
= 4901 116
imp 4935 83
imp 4382 4936
imp 4937 83
* 297 116
+ 4939 0
= 4940 460
imp 4941 83
imp 4420 4942
imp 4943 83
= 8 20
imp 4945 83
imp 1034 4946
= 149 297
imp 4948 83
all 4949
imp 4950 83
+ 323 8
= 4952 297
imp 4953 83
imp 4951 4954
imp 4955 83
= 318 460
imp 4957 83
all 4958
imp 4959 83
+ 4939 20
= 4961 460
imp 4962 83
imp 4960 4963
imp 4964 83
imp 4426 4480
imp 4965 4966
= 296 4090
imp 4968 83
all 4969
imp 4970 83
* 460 297
+ 4972 101
= 4973 4090
imp 4974 83
imp 4971 4975
imp 4976 83
imp 1034 83
imp 2714 4978
imp 4979 83
imp 4452 4980
imp 4977 4981
all 4982
* 4090 460
+ 4984 20
= 4985 4219
imp 4986 83
imp 4463 4987
imp 4988 83
= 460 8
imp 4990 341
imp 4991 83
imp 4478 4992
imp 4989 4993
all 4994
all 4995
spec 4510 101 4527
spec 4996 8 4997
spec 4983 0 4998
spec 4967 20 4999
mp 4956 5000 500
mp 4394 5001 500
mp 4945 500 500
intro 5003
intro 5004
mp 4947 5002 5005
intro 5006
dne 5007
subst 4944 8 20 5008 500
intro 5009
mp 4394 5010 4543
mp 328 500 5011
intro 5012
gen 5013
mp 4387 500 5014
intro 5015
dne 5016
intro 5017
mp 4388 5018 4557
intro 5019
mp 4382 5020 4565
intro 5021
mp 4571 4583 500
mp 4391 5022 5023
intro 5024
mp 258 500 500
intro 5026
intro 5027
mp 260 500 5028
intro 5029
dne 5030
mp 258 5025 5031
intro 5032
mp 255 500 500
intro 5034
intro 5035
mp 260 500 5036
intro 5037
dne 5038
mp 255 5033 5039
intro 5040
mp 261 5041 500
mp 4938 500 5042
intro 5043
gen 5044
mp 263 4934 5045
intro 5046
dne 5047
intro 5048
intro 5049
intro 5050
gen 5051
gen 5052
gen 5053
gen 5054
mp 373 4927 5055
intro 5056
= 297 173
imp 5058 83
all 5059
spec 201 116 500
= 196 295
imp 5062 83
all 5063
imp 5064 83
= 296 8
imp 5066 83
all 5067
imp 5068 83
imp 5069 200
imp 5065 5070
spec 2976 148 2977
spec 5071 116 5072
imp 91 206
spec 155 1 500
spec 5074 20 5075
mp 4642 5076 4644
mp 3812 5073 5077
intro 4541
intro 5079
mp 327 500 5080
intro 5081
dne 5082
mp 322 5078 5083
mp 4755 5061 5084
= 116 20
imp 339 83
imp 5086 5087
imp 5088 83
= 296 9
imp 5090 83
all 5091
imp 5092 83
* 173 116
+ 5094 101
= 5095 460
imp 5096 83
imp 5093 5097
imp 5098 83
* 173 20
+ 5100 8
= 5101 460
imp 5102 83
imp 153 5103
imp 5104 83
= 102 297
imp 5106 83
all 5107
imp 5108 83
= 4245 8
imp 5110 83
all 5111
imp 5112 83
= 11 460
imp 5114 83
all 5115
imp 5116 83
imp 5117 4453
imp 5113 5118
spec 194 116 500
spec 5119 20 5120
= 318 148
imp 5122 83
all 5123
imp 5124 83
* 9 101
+ 5126 20
= 5127 4090
+ 58 116
= 5129 4090
= 11 116
imp 5131 83
all 5132
imp 5133 83
imp 5130 5134
imp 5128 5135
imp 5125 5136
= 296 208
imp 5138 83
all 5139
imp 5140 83
* 148 8
+ 5142 101
= 5143 4219
* 148 0
+ 5145 297
= 5146 4219
imp 5147 184
imp 5144 5148
imp 5141 5149
all 5150
= 4406 295
imp 5152 83
all 5153
imp 5154 83
* 208 8
+ 5156 116
= 5157 4485
+ 213 20
= 5159 4485
imp 5160 184
imp 5158 5161
imp 5155 5162
all 5163
all 5164
= 304 4511
= 307 4511
imp 5167 184
imp 5166 5168
imp 302 5169
all 5170
all 5171
all 5172
v n11
= 304 5174
= 307 5174
imp 5176 184
imp 5175 5177
imp 302 5178
all 5179
all 5180
all 5181
all 5182
spec 316 460 500
spec 5183 0 5184
spec 5173 8 5185
spec 5165 101 5186
spec 5151 20 5187
spec 5137 116 5188
mp 153 5189 500
mp 5102 5190 500
mp 5096 5191 500
mp 3324 5121 5192
= 4406 148
imp 5194 83
all 5195
imp 5196 83
* 9 297
+ 5198 116
= 5199 4090
+ 58 20
= 5201 4090
imp 5202 5117
imp 5200 5203
imp 5197 5204
= 4433 208
imp 5206 83
all 5207
imp 5208 83
+ 5142 297
= 5210 4219
+ 5145 101
= 5212 4219
imp 5213 184
imp 5211 5214
imp 5209 5215
all 5216
s 4090
+ 5218 0
= 5219 295
imp 5220 83
all 5221
imp 5222 83
+ 5156 460
= 5224 4485
imp 5225 5161
imp 5223 5226
all 5227
all 5228
spec 5173 101 5185
spec 5229 8 5230
spec 5217 116 5231
spec 5205 20 5232
mp 5093 5233 500
mp 5096 5234 500
mp 5102 5235 500
mp 5109 5193 5236
mp 5086 500 5237
+ 5094 8
= 5095 5239
= 4271 45
imp 5241 5086
= 4143 16
imp 5243 2714
all 5244
spec 49 101 500
spec 5245 8 5246
spec 5242 5094 5247
= 5199 0
= 4090 0
= 5127 5201
refl 116
law 5252
subst 4768 116 20 5237 5253
refl 5101
law 5255
subst 5251 20 116 5254 5256
= 0 5127
subst 5258 5101 460 500 5256
subst 5250 5101 5239 5257 5259
subst 5249 460 5239 5260 500
mp 5240 5248 5261
mp 339 5238 5262
intro 5263
intro 5264
mp 5102 500 500
intro 5266
intro 5267
mp 5104 500 5268
intro 5269
dne 5270
mp 5102 5265 5271
intro 5272
mp 153 500 500
intro 5274
intro 5275
mp 5104 500 5276
intro 5277
dne 5278
mp 153 5273 5279
intro 5280
+ 4825 20
= 5282 4090
imp 5283 83
imp 3040 5284
imp 5285 83
subst 5286 297 173 500 500
mp 5105 5281 5287
intro 5288
mp 5096 500 500
intro 5290
intro 5291
mp 5098 500 5292
intro 5293
dne 5294
mp 5096 5289 5295
intro 5296
mp 5093 500 500
intro 5298
intro 5299
mp 5098 500 5300
intro 5301
dne 5302
mp 5093 5297 5303
intro 5304
= 4406 8
imp 5306 83
all 5307
imp 5308 83
+ 4117 116
= 5310 4090
imp 5311 83
imp 5309 5312
imp 5313 83
subst 5314 297 173 500 500
mp 5099 5305 5315
mp 5089 500 5316
intro 5317
gen 5318
mp 5060 5085 5319
intro 5320
dne 5321
intro 5322
intro 5323
gen 5324
gen 5325
gen 5326
gen 5327
gen 5328
gen 5329
mp 351 5057 5330
intro 5331
* 298 20
+ 5333 116
s 5334
+ 5335 0
= 5336 5334
imp 5337 83
all 5338
imp 5339 83
spec 161 304 500
* 298 8
+ 5342 101
+ 5343 0
= 5344 5334
imp 5345 83
all 5346
imp 5347 83
= 5336 5343
imp 5349 83
all 5350
imp 5351 83
* 4432 101
+ 5353 297
s 5354
+ 5355 0
* 4432 20
+ 5357 116
= 5356 5358
imp 5359 83
all 5360
imp 5361 83
+ 5358 0
= 5363 8
imp 5364 83
all 5365
imp 5366 83
= 5356 8
imp 5368 83
all 5369
imp 5370 83
imp 5367 5371
imp 5362 5372
* 5218 116
+ 5374 460
s 5375
+ 5376 0
= 5377 20
imp 5378 83
all 5379
imp 5380 83
= 5377 8
imp 5382 83
all 5383
imp 5384 83
imp 97 5385
imp 5381 5386
all 5387
s 304
spec 114 5389 500
spec 5388 307 5390
spec 5373 304 5391
+ 5333 298
+ 5393 0
= 5394 5343
imp 5395 83
all 5396
imp 5397 83
= 5336 5393
imp 5399 83
all 5400
imp 5401 83
+ 5353 4432
= 5356 5403
imp 5404 83
all 5405
imp 5406 83
+ 5403 0
= 5408 8
imp 5409 83
all 5410
imp 5411 83
imp 5412 5371
imp 5407 5413
+ 303 295
spec 5388 5415 5390
spec 5414 307 5416
+ 5333 295
+ 5418 0
= 5419 5393
imp 5420 83
all 5421
imp 5422 83
= 5336 5418
imp 5424 83
all 5425
imp 5426 83
+ 5353 298
= 5356 5428
imp 5429 83
all 5430
imp 5431 83
+ 5428 0
= 5433 8
imp 5434 83
all 5435
imp 5436 83
imp 5437 5371
imp 5432 5438
+ 303 208
spec 5388 5440 5390
spec 5439 5415 5441
= 5389 5440
= 5335 0
imp 5444 5371
spec 99 5389 500
spec 5445 5440 5446
= 0 5418
addS 303 101
law 5449
refl 5440
law 5451
subst 5448 5440 5389 5450 5452
mp 5443 5447 5453
mp 5427 5442 5454
+ 5333 0
= 5456 5333
imp 5457 83
all 5458
imp 5459 83
+ 5353 0
= 5461 5353
imp 5462 83
all 5463
imp 5464 83
+ 5353 8
= 5433 5466
imp 5467 83
all 5468
imp 5469 83
imp 5309 5470
imp 5465 5471
+ 5374 0
= 5473 5374
imp 5474 83
all 5475
imp 5476 83
+ 5374 20
+ 5478 0
+ 5374 8
= 5479 5480
imp 5481 83
all 5482
imp 5483 83
imp 97 5484
imp 5477 5485
all 5486
s 4219
* 5488 297
+ 5489 0
= 5490 101
imp 5491 83
all 5492
imp 5493 83
+ 5489 20
+ 5495 0
= 5496 124
imp 5497 83
all 5498
imp 5499 83
imp 97 5500
imp 5494 5501
all 5502
all 5503
spec 133 303 500
spec 5504 303 5505
spec 5487 208 5506
spec 5472 295 5507
spec 86 303 500
mp 5460 5508 5509
mp 302 5510 500
mp 5423 5455 5511
mp 5402 5417 5512
+ 5342 0
= 5514 5343
imp 5515 83
all 5516
imp 5517 83
= 5394 5342
imp 5519 83
all 5520
imp 5521 83
= 5408 5357
imp 5523 83
all 5524
imp 5525 83
+ 5357 0
= 5527 8
imp 5528 83
all 5529
imp 5530 83
imp 5531 5412
imp 5526 5532
+ 5374 5218
+ 5534 0
= 5535 20
imp 5536 83
all 5537
imp 5538 83
= 5535 8
imp 5540 83
all 5541
imp 5542 83
imp 97 5543
imp 5539 5544
all 5545
spec 114 5415 500
spec 5546 306 5547
spec 5533 307 5548
* 298 148
+ 5550 0
= 5551 5342
imp 5552 83
all 5553
imp 5554 83
= 5394 5550
imp 5556 83
all 5557
imp 5558 83
* 4432 208
= 5408 5560
imp 5561 83
all 5562
imp 5563 83
+ 5560 0
= 5565 8
imp 5566 83
all 5567
imp 5568 83
imp 5569 5412
imp 5564 5570
* 295 9
spec 5546 5572 5547
spec 5571 306 5573
= 5415 5572
= 5393 0
imp 5576 5412
spec 99 5415 500
spec 5577 5572 5578
= 0 5550
mulS 295 8
law 5581
refl 5572
law 5583
subst 5580 5572 5415 5582 5584
mp 5575 5579 5585
mp 5559 5574 5586
= 4406 298
imp 5588 83
all 5589
imp 5590 83
= 4433 4432
imp 5592 83
all 5593
imp 5594 83
* 4432 8
= 5565 5596
imp 5597 83
all 5598
imp 5599 83
imp 3040 5600
imp 5595 5601
= 5219 5218
imp 5603 83
all 5604
imp 5605 83
* 5218 20
+ 5607 0
* 5218 8
= 5608 5609
imp 5610 83
all 5611
imp 5612 83
imp 97 5613
imp 5606 5614
all 5615
+ 5488 0
= 5617 101
imp 5618 83
all 5619
imp 5620 83
* 5488 20
+ 5622 0
= 5623 137
imp 5624 83
all 5625
imp 5626 83
imp 97 5627
imp 5621 5628
all 5629
all 5630
spec 146 295 500
spec 5631 295 5632
spec 5616 9 5633
spec 5602 0 5634
spec 86 295 500
mp 5591 5635 5636
mp 166 5637 500
mp 5555 5587 5638
mp 5522 5549 5639
= 307 307
spec 5516 20 500
refl 307
law 5643
mp 5641 5642 5644
intro 5645
mp 5518 5640 5646
mp 5398 5513 5647
mp 5352 5392 5648
= 307 304
= 5343 0
imp 5651 5367
spec 99 307 500
spec 5652 304 5653
= 0 5334
refl 304
law 5656
subst 5655 304 297 500 5657
subst 5651 297 304 5658 500
mp 5650 5654 5659
mp 5348 5649 5660
mp 5340 5341 5661
intro 5662
mp 166 5663 4081
intro 5664
dne 5665
intro 5666
intro 5667
intro 5668
gen 5669
gen 5670
gen 5671
gen 5672
gen 5673
gen 5674
mp 317 5332 5675
intro 5676
imp 439 83
spec 190 0 500
spec 189 8 5679
imp 110 83
imp 5681 397
spec 186 8 500
spec 5682 0 5683
mp 180 5684 500
mp 184 5680 5685
subst 439 0 8 500 2509
mp 93 1923 5687
mp 97 500 5688
intro 5689
mp 5678 5686 5690
intro 5691
gen 5692
gen 5693
mp 294 5677 5694
intro 5695
= 231 116
imp 5697 83
imp 230 5698
imp 5699 83
imp 5700 83
all 5701
imp 5702 83
imp 5703 83
all 5704
imp 5705 83
imp 200 5706
spec 243 8 500
spec 5707 0 5708
spec 4592 0 4593
spec 91 0 500
mp 91 5710 5711
subst 171 1 0 500 1823
mp 171 500 5713
intro 5714
mp 4590 5712 5715
mp 200 5709 5716
imp 4696 83
imp 4572 171
imp 338 83
all 5720
imp 5721 83
imp 4571 5722
imp 5723 83
imp 5719 5724
imp 5725 83
imp 5726 83
all 5727
imp 5728 83
spec 5727 8 500
imp 261 4870
imp 338 4767
all 5732
imp 4880 4795
all 5734
all 5735
spec 272 101 500
spec 5736 20 5737
spec 5733 8 5738
spec 5731 0 5739
mp 235 5740 500
mp 268 5730 5741
intro 5742
mp 5729 500 5743
intro 5744
gen 5745
mp 237 500 5746
intro 5747
dne 5748
mp 5718 500 5749
intro 5750
gen 5751
mp 240 5717 5752
intro 5753
dne 5754
mp 285 500 5755
intro 5756
imp 171 1817
* 8 1
+ 5759 0
= 5760 20
imp 5761 83
imp 291 5762
imp 5763 83
imp 5764 83
all 5765
imp 5766 83
imp 200 5767
imp 5768 83
imp 5758 5769
imp 5770 83
spec 283 1 500
intro 1823
mp 5758 500 5773
imp 200 4590
spec 169 1 500
spec 5775 0 5776
mp 200 5777 500
subst 439 0 1 500 2509
mp 1459 5778 5779
intro 5780
dne 5781
intro 5782
mp 5768 5774 5783
intro 5784
mp 5771 5772 5785
intro 5786
mp 285 500 5787
intro 5788
mp 172 5757 5789
intro 5790
dne 5791
gen 5792
gen 5793
mp 287 5696 5794
intro 5795
spec 5775 20 5776
imp 166 200
imp 3808 5798
spec 2976 173 2977
spec 5799 20 5800
spec 5074 0 5075
mp 91 5802 5711
mp 206 5801 5803
mp 230 500 500
intro 5805
intro 5806
mp 234 500 5807
intro 5808
dne 5809
mp 230 5804 5810
mp 251 5797 5811
refl 20
law 5813
subst 352 20 1 500 5814
mp 4637 5812 5815
intro 5816
dne 5817
intro 5818
mp 247 500 5819
spec 262 0 500
mp 235 5821 500
intro 5822
intro 5823
mp 265 5820 5824
intro 5825
intro 5826
gen 5827
gen 5828
gen 5829
gen 5830
mp 273 5796 5831
intro 5832
spec 201 0 500
mp 200 5834 500
imp 4690 83
all 5836
imp 5837 83
imp 4703 83
all 5839
imp 5840 83
subst 380 8 173 500 2501
= 10 148
imp 5843 83
all 5844
imp 5845 83
+ 5145 8
= 5847 116
imp 5848 83
all 5849
imp 5850 83
imp 5851 83
imp 5846 5852
imp 5853 83
imp 5854 83
all 5855
spec 225 0 500
spec 224 20 5857
= 10 295
imp 5859 83
all 5860
imp 5861 83
+ 5156 0
= 5863 297
imp 5864 83
imp 5862 5865
imp 5866 83
imp 5867 83
all 5868
imp 5869 83
imp 5870 83
all 5871
imp 5872 83
= 10 298
imp 5874 83
all 5875
imp 5876 83
+ 303 0
= 5878 460
imp 5879 83
imp 5877 5880
imp 5881 83
imp 5882 83
all 5883
imp 5884 83
imp 5885 83
all 5886
imp 5887 83
spec 5886 0 500
= 149 208
imp 5890 83
all 5891
imp 5892 83
imp 5893 5849
imp 5894 83
spec 5868 8 500
mp 5893 500 500
mp 5848 5897 500
intro 5898
mp 5895 5896 5899
intro 5900
mp 5870 5889 5901
intro 5902
mp 5888 500 5903
intro 5904
gen 5905
mp 5850 500 5906
intro 5907
dne 5908
intro 5909
mp 5851 500 500
intro 5911
intro 5912
mp 5853 500 5913
intro 5914
dne 5915
mp 5851 5910 5916
intro 5917
mp 5846 500 500
intro 5919
intro 5920
mp 5853 500 5921
intro 5922
dne 5923
mp 5846 5918 5924
intro 5925
mp 5854 5926 500
mp 5873 500 5927
intro 5928
gen 5929
mp 5856 5858 5930
intro 5931
dne 5932
subst 5841 173 8 5842 5933
mp 5838 500 5934
intro 5935
gen 5936
mp 176 5835 5937
intro 5938
dne 5939
intro 5940
gen 5941
gen 5942
mp 244 5833 5943
intro 5944
= 214 148
imp 5946 83
all 5947
imp 5948 83
imp 5949 83
imp 212 5950
imp 5951 83
imp 5952 83
all 5953
imp 5954 83
imp 224 5955
all 5956
= 5847 1
imp 5958 83
all 5959
imp 5960 83
imp 5961 83
imp 5846 5962
imp 5963 83
imp 5964 83
all 5965
imp 5966 83
ind 224
+ 58 1
= 5969 1
imp 5970 83
all 5971
imp 5972 83
imp 5973 83
imp 206 5974
imp 5975 83
spec 5965 1 500
spec 206 0 500
mp 206 500 5978
* 173 1
+ 5980 1
= 5981 1
spec 5971 1 500
* 9 1
+ 5984 1
= 5985 0
mul0 173
law 5987
add0 5980
law 5989
subst 5986 5980 1 5988 5990
mp 5982 5983 5991
intro 5992
mp 5973 5979 5993
intro 5994
mp 5976 5977 5995
intro 5996
mp 5967 5968 5997
+ 306 8
= 5999 208
imp 6000 83
all 6001
imp 6002 83
imp 6003 83
imp 5862 6004
imp 6005 83
imp 6006 83
all 6007
imp 6008 83
mp 218 500 500
intro 6010
intro 6011
mp 220 500 6012
intro 6013
dne 6014
* 298 0
+ 6016 8
= 6017 295
imp 6018 83
all 6019
imp 6020 83
imp 6021 83
imp 5877 6022
imp 6023 83
imp 6024 83
all 6025
imp 6026 83
= 9 208
imp 6028 83
s 148
+ 6030 0
= 6031 295
imp 6032 83
all 6033
imp 6034 83
+ 306 148
= 6036 208
imp 6037 83
all 6038
imp 6039 83
imp 6040 83
imp 6035 6041
imp 6042 83
spec 6025 9 500
= 149 295
imp 6045 83
all 6046
imp 6047 83
imp 3187 83
s 208
+ 6050 0
= 6051 8
imp 6052 83
all 6053
imp 6054 83
imp 6049 6055
imp 3040 6056
spec 190 9 500
spec 6057 208 6058
mp 6048 6059 500
mp 6029 6060 500
mp 6035 500 6061
+ 213 9
= 6063 148
spec 6038 0 500
+ 303 148
= 6066 0
s 214
+ 303 20
s 6069
= 6070 173
refl 6068
law 6072
subst 6071 214 20 500 6073
addS 213 8
law 6075
subst 6067 6068 148 6074 6076
mp 6064 6065 6077
intro 6078
mp 6040 6062 6079
intro 6080
mp 6043 6044 6081
intro 6082
mp 6027 500 6083
intro 6084
+ 306 1
= 6086 208
imp 6087 83
all 6088
imp 6089 83
imp 6090 83
imp 5065 6091
imp 6092 83
spec 6025 1 500
spec 206 101 500
mp 5065 500 6095
* 208 173
+ 6097 1
= 6098 148
spec 6088 173 500
+ 5572 1
= 6101 0
+ 213 208
= 5415 0
+ 64 0
+ 64 148
= 6105 6106
= 0 295
subst 3819 9 208 500 3823
refl 208
law 6110
subst 6108 208 9 6109 6111
+ 58 9
refl 6113
law 6114
subst 6107 9 208 6112 6115
subst 6104 6063 148 6077 6116
mulS 208 0
law 6118
add0 6097
law 6120
subst 6102 6097 6103 6119 6121
subst 6102 6103 148 6117 6122
mp 6099 6100 6123
intro 6124
mp 6090 6096 6125
intro 6126
mp 6093 6094 6127
intro 6128
mp 6027 500 6129
intro 6130
mp 6029 6085 6131
intro 6132
dne 6133
mp 6027 500 6134
intro 6135
gen 6136
mp 217 6015 6137
intro 6138
dne 6139
intro 6140
mp 212 500 500
intro 6142
intro 6143
mp 220 500 6144
intro 6145
dne 6146
mp 212 6141 6147
mp 6009 500 6148
intro 6149
gen 6150
mp 223 500 6151
intro 6152
dne 6153
intro 6154
gen 6155
mp 5957 5998 6156
gen 6157
mp 226 5945 6158
intro 6159
gen 5803
mp 207 6160 6161
intro 6162
spec 178 0 500
mp 172 6164 5781
intro 6165
gen 6166
mp 202 6163 6167
intro 6168
= 149 20
imp 6170 83
all 6171
imp 6172 83
spec 161 8 500
= 318 20
imp 6175 83
all 6176
imp 6177 83
imp 97 3040
imp 6178 6179
= 296 20
imp 6181 83
all 6182
imp 6183 83
imp 97 5069
imp 6184 6185
all 6186
spec 114 9 500
spec 6187 0 6188
spec 6180 8 6189
imp 341 3040
imp 110 6191
spec 190 8 500
spec 6192 0 6193
mp 97 6194 500
mp 167 6195 500
mp 166 6190 6196
mp 184 6197 500
mp 6173 6174 6198
intro 6199
dne 6200
intro 6201
intro 6202
gen 6203
gen 6204
mp 195 6169 6205
intro 6206
mp 172 6164 500
= 296 101
imp 6209 83
all 6210
imp 6211 83
spec 6210 0 500
+ 295 8
= 6214 0
= 0 122
refl 124
law 6217
subst 6216 124 20 500 6218
subst 352 20 124 6219 5814
= 6214 117
+ 54 4004
+ 101 173
+ 116 9
= 0 6224
= 6224 0
+ 116 583
= 6227 0
+ 54 2487
= 6229 196
= 117 4271
spec 18 101 500
spec 6231 0 6232
refl 4012
law 6234
subst 6230 102 4004 6233 6235
+ 116 196
+ 54 117
= 6237 6238
+ 297 11
+ 8 3320
= 6240 6241
all 6242
spec 37 101 500
spec 6243 54 6244
spec 6239 0 6245
subst 6228 4012 6222 6236 6246
= 6224 117
refl 6223
law 6249
subst 6248 173 196 4332 6250
subst 6226 4011 6222 6247 6251
subst 6225 6223 6222 6252 6250
+ 625 0
= 3561 0
+ 3383 0
= 6256 6238
+ 54 11
= 3361 6258
all 6259
spec 26 54 500
spec 6260 101 6261
spec 6257 0 6262
subst 6255 4012 6222 6236 6263
= 6214 16
= 295 0
spec 6231 54 6232
= 0 2453
= 2453 0
+ 101 1
s 6270
+ 116 1
s 6272
= 6273 173
add0 101
law 6275
refl 6271
law 6277
subst 6274 6270 101 6276 6278
addS 101 1
law 6280
subst 6269 6271 208 6279 6281
refl 2057
law 6283
subst 6268 2057 208 6282 6284
subst 6266 2057 625 6267 6285
refl 318
law 6287
subst 6265 208 625 6286 6288
subst 6215 6254 6222 6264 6289
subst 6215 6222 6223 6253 6290
subst 6221 173 8 5842 6291
subst 6215 124 20 6220 6292
mp 6175 6213 6293
intro 6294
mp 6212 500 6295
intro 6296
gen 6297
mp 176 6208 6298
intro 6299
dne 6300
mp 6178 500 6301
intro 6302
= 101 102
= 0 6270
refl 2736
law 6306
subst 6305 2736 20 2738 6307
subst 6304 1 0 5779 6308
subst 1034 28 8 500 6309
mp 40 500 6310
intro 6311
dne 6312
mp 6178 500 6313
intro 6314
mp 172 6303 6315
intro 6316
dne 6317
mp 6178 500 6318
intro 6319
gen 6320
mp 96 500 6321
intro 6322
dne 6323
intro 6324
intro 6325
gen 6326
gen 6327
mp 191 6207 6328
intro 6329
= 11 148
imp 6331 83
all 6332
imp 6333 83
imp 480 6334
all 6335
imp 186 6336
all 6337
imp 91 83
imp 6339 2963
all 6340
ind 186
mp 91 500 5711
intro 6343
dne 6344
intro 6345
gen 6346
mp 6341 6342 6347
= 28 208
imp 6349 83
all 6350
imp 6351 83
= 11 295
imp 6353 83
all 6354
imp 6355 83
spec 155 0 500
spec 154 20 6357
= 117 8
imp 6359 83
all 6360
imp 6361 83
imp 6362 83
imp 6363 5134
spec 6364 0 500
imp 6362 5093
spec 155 20 500
spec 6366 0 6367
mp 110 6368 500
subst 5069 173 8 5842 6369
mp 6178 500 6370
intro 6371
mp 5681 6365 6372
mp 397 6358 6373
subst 6356 173 8 5842 6374
mp 6352 500 6375
intro 6376
gen 6377
mp 176 6208 6378
intro 6379
dne 6380
mp 6334 500 6381
intro 6382
= 11 208
imp 6384 83
all 6385
imp 6386 83
spec 91 9 500
subst 6387 1 0 5779 6388
mp 6334 500 6389
intro 6390
mp 172 6383 6391
intro 6392
dne 6393
intro 6394
gen 6395
intro 6396
gen 6397
mp 6338 6348 6398
mp 187 6330 6399
intro 6400
= 173 1
imp 6402 83
= 9 173
imp 6404 83
all 6405
imp 6406 83
imp 6403 6407
imp 178 6408
all 6409
imp 1817 83
= 1 173
imp 6412 83
all 6413
imp 6414 83
imp 6411 6415
ind 178
mp 1817 500 1823
intro 6418
dne 6419
intro 6420
mp 6416 6417 6421
= 173 173
spec 6405 0 500
refl 173
law 6425
mp 6423 6424 6426
intro 6427
intro 6428
intro 6429
gen 6430
mp 6410 6422 6431
mp 179 6401 6432
intro 6433
mp 166 6190 500
mp 184 6435 2503
mp 6173 6174 6436
intro 6437
intro 6438
gen 6439
gen 6440
mp 170 6434 6441
intro 6442
nz 0
law 6444
+ 8 173
= 6446 1095
+ 0 9
= 6448 2
= 9 1
imp 6449 6450
+ 0 148
= 6452 16
= 148 8
imp 6453 6454
all 6455
spec 49 173 500
spec 6456 1 6457
spec 6451 8 6458
+ 20 9
= 6460 0
+ 148 8
= 6462 0
= 0 2736
refl 1095
law 6465
subst 6464 1095 8 1097 6466
subst 6463 8 1095 6467 500
+ 54 16
= 0 6462
+ 54 21
= 6471 196
spec 4834 0 4835
refl 6258
law 6474
subst 6472 11 16 6473 6475
+ 604 0
+ 54 28
= 6477 6478
spec 6260 8 6261
spec 6479 0 6480
subst 3434 6258 6469 6476 6481
= 6462 16
spec 4834 54 4835
= 0 1973
s 2736
= 6486 173
refl 4323
law 6488
subst 6487 1095 8 1097 6489
addS 8 1
law 6491
subst 3202 4323 9 6490 6492
refl 1959
law 6494
subst 6485 1959 9 6493 6495
subst 3187 1959 583 6484 6496
refl 10
law 6498
subst 6483 9 583 6497 6499
subst 6463 3361 6469 6482 6500
subst 6470 10 6469 6501 6499
+ 8 196
+ 20 583
= 6504 0
+ 20 196
= 6506 6478
+ 101 11
+ 8 102
= 6508 6509
all 6510
spec 37 8 500
spec 6511 54 6512
spec 6507 0 6513
subst 6505 6258 6469 6476 6514
= 6460 28
refl 6446
law 6517
subst 6516 173 196 4332 6518
subst 6461 6503 6469 6515 6519
subst 6461 6469 10 6502 6520
subst 6461 10 1095 6468 6521
mp 6447 6459 6522
mp 6402 6445 6523
mp 83 500 6524
intro 6525
gen 6526
mp 159 500 6527
intro 6528
dne 6529
intro 6530
gen 6531
mp 162 6443 6532
intro 6533
spec 5123 0 500
+ 208 8
= 6536 173
= 0 124
refl 28
law 6539
subst 6538 28 8 500 6540
subst 380 8 28 6541 2501
= 6536 0
+ 54 45
s 28
s 124
= 0 6546
= 6546 0
+ 45 54
+ 8 101
+ 6550 54
= 6551 0
+ 0 604
= 6503 6258
spec 37 0 500
spec 36 54 6555
spec 6554 20 6556
+ 0 1973
+ 8 2057
= 6559 11
refl 6558
law 6561
subst 6560 1973 604 4007 6562
+ 6550 0
= 6564 6509
spec 26 0 500
spec 25 20 6566
spec 6565 54 6567
subst 6552 6558 6553 6563 6568
subst 6552 6553 6544 6557 6569
s 45
= 0 6551
+ 45 1
s 6573
+ 6550 1
s 6575
= 6576 173
add0 45
law 6578
refl 6574
law 6580
subst 6577 6573 45 6579 6581
addS 45 1
law 6583
subst 6552 6574 6571 6582 6584
refl 6549
law 6586
subst 6572 6549 6571 6585 6587
= 6546 173
spec 4005 0 4006
refl 6545
law 6591
subst 6589 28 45 6590 6592
subst 6548 6571 6549 6588 6593
subst 6548 6549 6544 6570 6594
subst 6547 6545 6544 6595 6592
= 1866 0
+ 54 124
= 6598 196
refl 6478
law 6600
subst 6599 28 45 6590 6601
= 6254 4012
spec 6260 20 6261
spec 6603 0 6604
subst 6597 6478 6544 6602 6605
= 6536 16
= 208 0
= 0 2057
= 2057 0
= 6271 173
refl 6486
law 6612
subst 6611 2736 20 2738 6613
addS 20 1
law 6615
subst 6610 6486 148 6614 6616
refl 1973
law 6618
subst 6609 1973 148 6617 6619
subst 6608 1973 604 4007 6620
refl 149
law 6622
subst 6607 148 604 6621 6623
subst 6543 6477 6544 6606 6624
subst 6543 6544 6545 6596 6625
subst 6537 28 8 6542 6626
mp 150 6535 6627
intro 6628
mp 5125 500 6629
intro 6630
gen 6631
mp 96 500 6632
intro 6633
dne 6634
intro 6635
gen 6636
gen 6637
mp 156 6534 6638
intro 6639
* 297 101
+ 6641 0
= 6642 135
imp 6643 83
all 6644
imp 6645 83
* 460 116
+ 6647 0
= 6648 6641
imp 6649 83
all 6650
imp 6651 83
* 8 101
+ 6653 4383
+ 6641 6654
= 6655 135
spec 6650 6654 500
* 20 116
+ 6658 64
+ 6647 6659
= 6660 4825
+ 297 8
+ 460 20
= 0 6663
refl 6662
law 6665
subst 6664 6662 116 500 6666
subst 4768 116 6662 6667 5253
* 6663 8
+ 6658 6669
+ 6647 6670
* 6663 0
= 6671 6672
= 0 2487
refl 102
law 6675
subst 6674 102 20 500 6676
subst 352 20 102 6677 5814
= 6671 0
* 101 297
+ 6653 6680
+ 4117 6681
+ 64 6682
* 6662 102
* 6663 2487
= 0 6685
= 6685 0
+ 8 297
* 6688 4004
+ 20 460
+ 8 116
* 6690 6691
= 6692 0
+ 64 6653
+ 4117 6680
+ 6694 6695
* 8 20
+ 6697 6658
* 116 460
+ 4124 6699
+ 6698 6700
= 6701 0
+ 6653 6695
+ 64 6703
+ 6658 6700
+ 6697 6705
+ 6697 0
= 6706 6707
+ 6658 4163
+ 6658 0
+ 4124 6710
= 6709 6711
+ 6680 11
+ 6680 0
+ 8 6714
= 6713 6715
all 6716
spec 37 6653 500
spec 6717 4117 6718
spec 6712 6680 6719
refl 6704
law 6721
subst 6708 6703 6682 6720 6722
+ 6698 0
+ 6697 6710
= 6724 6725
* 20 101
+ 6727 8
+ 6728 0
+ 6727 11
= 6729 6730
all 6731
spec 26 64 500
spec 6732 6653 6733
spec 6726 6695 6734
subst 6702 6704 6683 6723 6735
* 8 4004
* 297 4004
+ 6737 6738
* 20 6691
* 460 6691
+ 6740 6741
= 6742 0
+ 6694 6738
+ 6698 6741
= 6745 6724
= 6741 0
+ 467 6641
+ 4093 6647
= 6749 0
+ 4117 6641
+ 4124 6647
= 6752 4163
spec 4175 101 4176
refl 6751
law 6755
subst 6753 6641 6680 6754 6756
+ 0 6647
= 6749 6758
refl 6748
law 6760
subst 6759 467 4117 4177 6761
subst 6750 6751 6695 6757 6762
* 460 11
+ 4093 465
= 6764 6765
* 4090 11
+ 4091 4165
= 6767 6768
all 6769
spec 74 297 500
spec 6770 0 6771
spec 6766 101 6772
subst 6747 6748 6695 6763 6773
refl 6744
law 6775
subst 6746 6738 6695 6774 6776
+ 0 6741
= 6742 6778
= 6740 0
+ 59 6653
+ 69 6658
+ 0 6658
= 6782 6783
= 70 4820
spec 66 8 500
spec 6785 0 6786
refl 6781
law 6788
subst 6784 59 64 6787 6789
* 101 11
+ 137 354
= 6791 6792
all 6793
spec 74 8 500
spec 6794 0 6795
spec 72 101 6796
subst 6780 6781 6694 6790 6797
refl 6739
law 6799
subst 6779 6737 6694 6798 6800
subst 6743 6744 6696 6777 6801
* 6690 0
+ 70 465
= 6803 6804
* 124 0
+ 354 59
= 6806 6807
all 6808
spec 80 8 500
spec 6809 297 6810
spec 6805 4004 6811
subst 6693 6739 6696 6802 6812
subst 6693 6696 6683 6736 6813
* 6688 102
* 6690 2487
= 6816 6803
refl 6815
law 6818
subst 6817 102 4004 6233 6819
* 0 2487
= 6685 6821
+ 0 460
= 4245 6823
spec 18 297 500
spec 6824 8 6825
refl 6684
law 6827
subst 6822 6662 6688 6826 6828
subst 6687 6815 6689 6820 6829
subst 6687 6689 6683 6814 6830
subst 6686 6684 6683 6831 6828
+ 4117 6653
+ 64 6833
+ 6680 6834
+ 4124 6658
+ 6697 6836
+ 6699 6837
= 6838 0
+ 6680 6833
+ 64 6840
+ 6699 6836
+ 6697 6842
= 6843 6707
= 6842 0
+ 6680 6653
+ 4117 6846
+ 6699 6658
+ 4124 6848
= 6849 4163
+ 6699 0
+ 0 6699
= 6851 6852
spec 18 6680 500
spec 6853 6653 6854
refl 6847
law 6856
subst 6850 6846 6681 6855 6857
+ 6699 4163
+ 4124 6851
= 6859 6860
* 297 4090
+ 6862 11
+ 6862 0
+ 8 6864
= 6863 6865
all 6866
spec 37 6680 500
spec 6867 4117 6868
spec 6861 6653 6869
subst 6845 6847 6682 6858 6870
refl 6841
law 6872
subst 6844 6840 6682 6871 6873
+ 6699 6707
+ 6697 6851
= 6875 6876
spec 6867 64 6868
spec 6877 6833 6878
subst 6839 6841 6683 6874 6879
* 6662 0
+ 6653 6881
+ 6680 6882
+ 6699 6670
= 6884 6851
= 6670 0
+ 64 4117
+ 6653 6887
+ 6697 4124
+ 6658 6889
= 6890 0
+ 6653 4117
+ 64 6892
+ 6658 4124
+ 6697 6894
= 6895 6707
= 6710 6783
spec 18 6653 500
spec 6897 4117 6898
refl 6893
law 6900
subst 6896 6892 6833 6899 6901
+ 6658 6707
= 6903 6725
spec 6717 64 6718
spec 6904 4117 6905
subst 6891 6893 6834 6902 6906
= 6670 6710
= 6669 0
* 6688 0
* 6690 8
= 6911 0
+ 59 467
+ 69 4093
= 6914 0
+ 64 467
+ 6697 4093
= 6917 6707
refl 6916
law 6919
subst 6918 467 4117 4177 6920
+ 0 4093
= 6914 6922
refl 6913
law 6924
subst 6923 59 64 6787 6925
subst 6915 6916 6887 6921 6926
spec 6805 0 6811
subst 6912 6913 6887 6927 6928
= 6669 64
refl 6881
law 6931
subst 6930 6662 6688 6826 6932
subst 6909 6910 6887 6929 6933
refl 6882
law 6935
subst 6908 6881 6887 6934 6936
subst 6886 6888 6834 6907 6937
refl 6883
law 6939
subst 6885 6882 6834 6938 6940
+ 0 6670
= 6671 6942
+ 6641 6882
refl 6944
law 6945
subst 6943 6641 6680 6754 6946
subst 6679 6883 6835 6941 6947
subst 6679 6835 6683 6880 6948
subst 6679 6683 6684 6832 6949
subst 6673 102 20 6678 6950
subst 6661 6662 116 6668 6951
mp 6656 6657 6952
intro 6953
mp 6652 500 6954
intro 6955
gen 6956
mp 105 500 6957
intro 6958
dne 6959
mp 6646 500 6960
intro 6961
gen 6962
mp 120 500 6963
intro 6964
dne 6965
intro 6966
intro 6967
gen 6968
gen 6969
gen 6970
gen 6971
mp 147 6640 6972
intro 6973
+ 297 101
+ 6975 0
= 6976 122
imp 6977 83
all 6978
imp 6979 83
+ 460 116
+ 6981 0
= 6982 6975
imp 6983 83
all 6984
imp 6985 83
+ 6975 11
= 6987 122
spec 6984 11 500
+ 6981 21
= 6990 4004
+ 6663 0
= 6990 6992
= 6990 0
+ 101 297
+ 8 6995
+ 0 6996
+ 6662 102
+ 6663 2487
= 0 6999
= 6999 0
+ 6688 4004
+ 6690 6691
= 7003 0
+ 0 6995
+ 8 7005
spec 6511 0 6512
spec 35 6995 7007
+ 297 4004
+ 8 7009
+ 460 6691
+ 20 7011
= 7012 28
= 7011 0
+ 0 6975
+ 8 6981
= 7016 11
spec 6824 101 6825
refl 7015
law 7019
subst 7017 6975 6995 7018 7020
+ 4090 11
+ 8 4195
= 7022 7023
all 7024
spec 37 297 500
spec 7025 0 7026
spec 4247 101 7027
subst 7014 7015 7005 7021 7028
refl 7010
law 7030
subst 7013 7009 7005 7029 7031
+ 6690 0
+ 20 4245
= 7033 7034
+ 124 0
= 7036 6508
all 7037
spec 26 8 500
spec 7038 297 7039
spec 7035 4004 7040
subst 7004 7010 7006 7032 7041
subst 7004 7006 6997 7008 7042
+ 6688 102
+ 6690 2487
= 7045 7033
refl 7044
law 7047
subst 7046 102 4004 6233 7048
+ 0 2487
= 6999 7050
refl 6998
law 7052
subst 7051 6662 6688 6826 7053
subst 7001 7044 7002 7049 7054
subst 7001 7002 6997 7043 7055
subst 7000 6998 6997 7056 7053
+ 6995 16
+ 116 460
+ 7059 593
= 7060 0
+ 0 6688
+ 101 7062
+ 8 6690
+ 116 7064
= 7065 0
+ 101 6688
+ 0 7067
+ 116 6690
+ 8 7069
= 7070 11
+ 116 28
+ 20 117
= 7072 7073
spec 6243 8 6244
spec 7074 297 7075
refl 7068
law 7077
subst 7071 7067 6996 7076 7078
spec 6243 0 6244
spec 4016 6688 7080
subst 7066 7068 6997 7079 7081
+ 297 16
+ 101 7083
+ 460 593
+ 116 7085
= 7086 117
= 7085 0
+ 0 6662
+ 8 6663
= 7090 11
refl 7089
law 7092
subst 7091 6662 6688 6826 7093
spec 4247 8 7027
subst 7088 7089 7062 7094 7095
refl 7084
law 7097
subst 7087 7083 7062 7096 7098
+ 7059 0
+ 116 4245
= 7100 7101
+ 6662 0
= 7103 6240
all 7104
spec 26 101 500
spec 7105 297 7106
spec 7102 16 7107
subst 7061 7084 7063 7099 7108
subst 7061 7063 6997 7082 7109
+ 6995 11
+ 7059 21
= 7112 7100
refl 7111
law 7114
subst 7113 11 16 6473 7115
+ 0 21
= 6990 7117
refl 6987
law 7119
subst 7118 6975 6995 7018 7120
subst 6994 7111 7058 7116 7121
subst 6994 7058 6997 7110 7122
subst 6994 6997 6998 7057 7123
subst 6993 102 20 6678 7124
subst 6991 6662 116 6668 7125
mp 6988 6989 7126
intro 7127
mp 6986 500 7128
intro 7129
gen 7130
mp 105 500 7131
intro 7132
dne 7133
mp 6980 500 7134
intro 7135
gen 7136
mp 120 500 7137
intro 7138
dne 7139
intro 7140
intro 7141
gen 7142
gen 7143
gen 7144
gen 7145
mp 134 6974 7146
intro 7147
= 117 20
imp 7149 83
all 7150
imp 7151 83
= 4014 20
spec 3322 11 500
+ 297 21
= 7155 0
= 7155 16
= 0 2715
refl 2487
law 7159
subst 7158 2487 101 500 7160
refl 101
law 7162
subst 4734 101 2487 7161 7163
+ 0 6691
+ 2487 0
+ 2715 8
= 0 7167
= 7167 0
+ 6691 0
+ 20 297
+ 7171 8
= 7172 0
+ 8 4271
spec 35 116 7007
+ 20 6662
= 7176 28
spec 4144 0 4145
refl 4015
law 7179
subst 7177 117 4271 7178 7180
+ 7171 0
+ 20 3320
= 7182 7183
spec 7038 116 7039
spec 7184 0 7185
subst 7173 4015 7174 7181 7186
subst 7173 7174 7165 7175 7187
= 7167 16
spec 4144 8 4145
refl 7166
law 7191
subst 7189 2487 6691 7190 7192
subst 7169 7170 7165 7188 7193
subst 7168 7166 7165 7194 7192
+ 116 16
+ 297 593
= 7197 0
+ 8 2715
= 7199 11
refl 7050
law 7201
subst 7200 2487 6691 7190 7202
spec 4248 0 4249
spec 6242 8 7204
subst 7198 7050 7165 7203 7205
= 7155 3320
refl 4014
law 7208
subst 7207 11 16 6473 7209
subst 7156 7196 7165 7206 7210
subst 7156 7165 7166 7195 7211
subst 7157 2487 101 7164 7212
subst 7156 102 20 6678 7213
mp 7153 7154 7214
intro 7215
mp 3324 500 7216
intro 7217
gen 7218
mp 105 500 7219
intro 7220
dne 7221
mp 7152 500 7222
intro 7223
gen 7224
mp 105 500 7225
intro 7226
dne 7227
intro 7228
intro 7229
gen 7230
gen 7231
gen 7232
mp 115 7148 7233
intro 7234
= 1095 0
spec 95 1 500
= 2736 0
subst 7238 8 0 500 1097
mp 7236 7237 7239
intro 7240
intro 7241
gen 7242
gen 7243
mp 100 7235 7244
intro 7245
spec 89 0 500
mp 6 7247 4306
intro 7248
gen 7249
mp 92 7246 7250
intro 7251
spec 84 1 500
mp 3 7253 1046
intro 7254
gen 7255
mp 87 7252 7256
intro 7257
* 443 8
= 7259 0
* 0 21
* 8 443
= 7262 0
+ 4820 64
+ 6653 6697
= 7265 0
+ 70 64
+ 137 6697
= 7268 4106
spec 66 0 500
spec 65 8 7270
refl 7267
law 7272
subst 7269 64 59 7271 7273
+ 0 6697
= 7265 7275
spec 65 20 7270
refl 7264
law 7278
subst 7276 4820 70 7277 7279
subst 7266 7267 77 7274 7280
* 8 102
+ 6653 59
= 7282 7283
spec 74 0 500
spec 73 20 7285
spec 7284 8 7286
subst 7263 7264 77 7281 7287
* 443 0
* 0 443
= 7289 7290
spec 66 21 500
spec 7291 0 7292
subst 7260 7261 77 7288 7293
gen 7294
gen 7295
gen 7296
mp 81 7258 7297
intro 7298
* 20 6446
* 20 173
+ 69 7301
= 7300 7302
imp 72 7303
all 7304
* 8 2
+ 59 5759
= 7306 7307
ind 72
* 20 1095
= 7310 0
= 69 0
+ 59 1
+ 69 1
= 7314 231
* 20 1
= 0 7316
mul0 8
law 7318
refl 5759
law 7320
subst 7317 5759 1 7319 7321
refl 7313
law 7323
subst 7315 1 5759 7322 7324
= 0 7314
add0 59
law 7327
subst 7326 7313 59 7328 7324
subst 7312 7313 7307 7325 7329
= 7310 70
refl 7306
law 7332
subst 7331 2 0 1046 7333
subst 7311 59 7307 7330 7334
mp 7308 7309 7335
* 101 6460
= 7337 0
* 20 12
s 21
* 101 7340
= 7341 0
+ 68 20
* 101 21
+ 7344 101
= 7345 0
+ 71 20
+ 256 137
+ 7348 101
= 7349 0
+ 70 20
+ 69 7351
+ 137 101
+ 256 7353
= 7354 257
* 101 9
= 0 7356
mulS 20 0
law 7358
refl 7301
law 7360
subst 7357 7301 7351 7359 7361
refl 7352
law 7363
subst 7355 7351 7301 7362 7364
+ 7348 0
+ 256 4106
= 7366 7367
+ 4952 0
+ 323 11
= 7369 7370
all 7371
spec 26 69 500
spec 7372 70 7373
spec 7368 20 7374
subst 7350 7352 7302 7365 7375
= 7345 4004
refl 7343
law 7378
subst 7377 68 71 500 7379
subst 7346 7347 7302 7376 7380
mulS 20 11
law 7382
subst 7342 7343 7302 7381 7383
= 7337 354
addS 8 0
law 7386
refl 7300
law 7388
subst 7385 6446 12 7387 7389
subst 7338 7339 7302 7384 7390
intro 7391
gen 7392
mp 7305 7336 7393
gen 7394
gen 7395
mp 75 7299 7396
intro 7397
* 8 173
* 173 8
= 7399 7400
imp 65 7401
all 7402
= 3996 51
ind 65
= 5759 0
= 0 660
refl 51
law 7408
subst 7407 51 1 1116 7409
mul0 0
law 7411
subst 7406 1 51 7410 7412
mp 7404 7405 7413
* 20 9
= 7415 0
+ 59 8
+ 69 20
= 7418 0
+ 64 8
* 9 20
= 0 7421
spec 62 0 500
spec 61 8 7423
refl 7400
law 7425
subst 7422 7400 7420 7424 7426
= 7418 45
refl 7417
law 7429
subst 7428 59 64 500 7430
subst 7419 7420 7400 7427 7431
mulS 8 0
law 7433
subst 7416 7417 7400 7432 7434
intro 7435
gen 7436
mp 7403 7414 7437
gen 7438
mp 67 7398 7439
intro 7440
* 9 173
+ 7399 173
= 7442 7443
imp 61 7444
all 7445
+ 3996 1
= 5980 7447
ind 61
= 5984 0
+ 5759 1
= 0 7451
add0 3996
law 7453
refl 7447
law 7455
subst 7452 7447 3996 7454 7456
= 0 5759
refl 3996
law 7459
subst 7458 3996 1 7412 7460
subst 1459 3996 7447 7457 7461
subst 7450 1 7447 7462 5988
mp 7448 7449 7463
* 148 9
= 7465 0
+ 5142 148
= 7467 0
+ 60 9
+ 69 8
+ 7470 148
= 7471 0
+ 60 8
s 7473
+ 7470 20
s 7475
= 7476 0
+ 7417 0
s 7478
+ 7418 8
s 7480
= 7481 0
+ 7417 173
+ 7418 9
= 7484 6448
= 0 7415
refl 7399
law 7487
subst 7486 7399 7417 7434 7488
refl 7483
law 7490
subst 7485 7417 7399 7489 7491
= 0 7484
addS 7417 0
law 7494
subst 7493 7483 7479 7495 7491
subst 7482 7483 7443 7492 7496
= 7476 173
+ 7470 0
+ 231 8
= 7499 7500
+ 4901 0
+ 257 8
= 7502 7503
all 7504
spec 32 59 500
spec 7505 0 7506
spec 7501 8 7507
refl 7474
law 7509
subst 7498 7473 7478 7508 7510
subst 7477 7479 7443 7497 7511
addS 60 8
law 7513
subst 7472 7474 7443 7512 7514
= 7467 6452
subst 7516 58 60 500 6115
subst 7468 7469 7443 7515 7517
mulS 9 0
law 7519
subst 7466 6113 7443 7518 7520
intro 7521
gen 7522
mp 7446 7464 7523
gen 7524
mp 63 7441 7525
intro 7526
* 54 173
= 7528 173
imp 56 7529
all 7530
* 54 1
= 7532 1
ind 56
mul0 54
law 7535
mp 7533 7534 7536
* 54 9
= 7538 0
+ 55 54
+ 651 54
= 7541 0
s 2672
+ 651 1
s 7544
= 7545 0
s 55
s 651
= 7548 173
refl 7547
law 7550
subst 7549 55 0 500 7551
= 7545 173
add0 55
law 7554
refl 7543
law 7556
subst 7553 2672 55 7555 7557
subst 7546 7547 173 7552 7558
addS 55 1
law 7560
subst 7542 7543 173 7559 7561
mulS 54 0
law 7563
subst 7539 7540 173 7562 7564
intro 7565
gen 7566
mp 7531 7537 7567
mp 57 7527 7568
intro 7569
* 1 173
= 7571 1
imp 52 7572
all 7573
* 1 1
= 7575 1
ind 52
mul0 1
law 7578
mp 7576 7577 7579
* 1 9
= 7581 0
+ 660 1
= 7583 0
add0 51
law 7585
subst 7584 51 1 500 7586
mulS 1 0
law 7588
subst 7582 811 1 7587 7589
intro 7590
gen 7591
mp 7574 7580 7592
mp 53 7570 7593
intro 7594
= 102 28
imp 7596 4392
= 117 11
imp 7598 2395
all 7599
spec 43 20 500
spec 7600 8 7601
spec 7597 0 7602
= 124 0
= 6550 0
spec 17 8 4320
subst 7605 16 11 7606 500
subst 7604 45 11 7607 6590
mp 39 7603 7608
intro 7609
gen 7610
gen 7611
gen 7612
mp 50 7595 7613
intro 7614
+ 20 173
= 7616 6446
imp 7617 40
imp 41 7618
all 7619
= 1095 2
imp 7621 93
ind 41
subst 7238 2 0 1046 500
subst 340 1095 0 7624 6467
intro 7625
mp 7622 7623 7626
= 6545 12
inj 28 11
law 7629
+ 101 9
= 7631 0
subst 7632 6446 12 7387 500
= 0 7631
addS 20 0
law 7635
refl 7616
law 7637
subst 7634 7616 6545 7636 7638
subst 6548 7616 12 7633 7639
mp 7628 7630 7640
mp 39 500 7641
intro 7642
intro 7643
gen 7644
mp 7620 7627 7645
gen 7646
gen 7647
mp 44 7615 7648
intro 7649
+ 101 21
= 7651 0
= 2432 0
+ 20 102
= 1848 7654
spec 7038 20 7039
spec 7655 0 7656
= 2432 16
spec 4005 8 4006
refl 22
law 7660
subst 7658 21 593 7659 7661
subst 7653 1843 34 7657 7662
= 0 2432
+ 101 28
= 1908 7665
= 7166 4014
all 7667
spec 26 20 500
spec 7668 8 7669
spec 7666 0 7670
subst 7664 22 23 7671 7661
subst 7652 22 34 7663 7672
gen 7673
gen 7674
gen 7675
mp 38 7650 7676
intro 7677
+ 20 16
+ 124 20
= 0 7680
spec 7668 0 7669
spec 7037 8 7682
refl 29
law 7684
subst 7681 29 7679 7683 7685
= 7651 102
refl 23
law 7688
subst 7687 11 16 6473 7689
subst 7652 7679 29 7686 7690
subst 7653 23 29 7691 7671
gen 7692
gen 7693
gen 7694
mp 33 7678 7695
intro 7696
+ 21 173
+ 20 6446
= 7698 7699
imp 24 7700
all 7701
+ 11 1
+ 8 2
= 7703 7704
ind 24
+ 21 1
= 7707 0
= 21 28
= 0 1095
refl 2
law 7711
subst 7710 2 0 1046 7712
refl 11
law 7714
subst 7709 0 2 7713 7715
add0 11
law 7717
subst 7708 11 7704 7716 7718
mp 7705 7706 7719
+ 443 9
= 7721 0
s 22
s 2432
= 7724 0
s 23
s 7651
= 7727 0
+ 20 12
+ 101 7340
= 7730 102
= 0 6460
subst 7732 6446 12 7387 6518
refl 7729
law 7734
subst 7731 12 6446 7733 7735
= 0 7730
addS 20 11
law 7738
subst 7737 7729 7726 7739 7735
subst 7728 7729 7699 7736 7740
= 7724 173
refl 7723
law 7743
subst 7742 22 23 500 7744
subst 7725 7726 7699 7741 7745
addS 21 0
law 7747
subst 7722 7723 7699 7746 7748
intro 7749
gen 7750
mp 7702 7720 7751
gen 7752
gen 7753
mp 27 7697 7754
intro 7755
+ 173 8
= 6446 7757
imp 17 7758
all 7759
= 2 5
ind 17
subst 7236 0 5 4365 1046
mp 7761 7762 7763
= 7340 0
s 16
+ 9 20
= 0 7767
spec 14 0 500
spec 13 8 7769
refl 7757
law 7771
subst 7768 7757 7766 7770 7772
= 7340 173
refl 12
law 7775
subst 7774 11 16 500 7776
subst 7765 7766 7757 7773 7777
subst 6461 12 7757 7778 7387
intro 7779
gen 7780
mp 7760 7764 7781
gen 7782
mp 19 7756 7783
intro 7784
+ 9 173
s 6446
= 7786 7787
imp 13 7788
all 7789
+ 173 1
= 7791 4322
ind 13
+ 9 1
= 7794 0
subst 6404 0 2 7713 6426
add0 173
law 7797
subst 7795 173 4322 7796 7798
mp 7792 7793 7799
+ 148 9
= 7801 0
s 10
s 6462
= 7804 0
s 12
s 7340
= 7807 173
refl 7806
law 7809
subst 7808 12 6446 7733 7810
= 7804 173
refl 7803
law 7813
subst 7812 10 12 500 7814
subst 7805 7806 7787 7811 7815
addS 9 0
law 7817
subst 7802 7803 7787 7816 7818
intro 7819
gen 7820
mp 7790 7800 7821
gen 7822
mp 15 7785 7823
intro 7824
+ 1 173
= 7826 173
imp 6 7827
all 7828
ind 6
mp 810 7830 1052
+ 1 9
= 7832 0
= 2005 173
refl 3627
law 7835
subst 7834 5 0 500 7836
addS 1 0
law 7838
subst 7833 3627 173 7837 7839
intro 7840
gen 7841
mp 7829 7831 7842
mp 7 7825 7843
intro 7844
gen 1046
mp 4 7845 7846"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((n0 + (Nat.succ (Nat.succ 0))) = 0) → (n2 = (Nat.succ 0))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n3 : Nat, (((((n0 + (Nat.succ (Nat.succ 0))) * n3) + n2) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → ((((n1 = n2) → (n1 = (Nat.succ 0))) → (((n1 = (Nat.succ 0)) → (n1 = n2)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 + (Nat.succ (Nat.succ 0))) = 0) → (n2 = (Nat.succ 0))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (n0 + (Nat.succ (Nat.succ 0))))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (n0 + (Nat.succ (Nat.succ 0))))) ∧ (∃ n3 : Nat, ((((n0 + (Nat.succ (Nat.succ 0))) * n3) + n2) = (Nat.succ 0)))))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = (n0 + (Nat.succ (Nat.succ 0))))) → (((n1 = n2) → (n1 = (Nat.succ 0))) ∧ ((n1 = (Nat.succ 0)) → (n1 = n2)))))))) :=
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
