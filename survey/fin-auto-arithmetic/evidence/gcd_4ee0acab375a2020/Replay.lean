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
s 2
+ 0 3
= 4 1
v n1
= 6 2
imp 5 7
v n0
+ 2 9
v n4
+ 11 3
= 10 12
bot
imp 13 14
all 15
imp 16 14
v n2
s 18
+ 19 9
= 20 12
imp 21 14
all 22
imp 23 14
* 12 9
+ 25 18
= 26 2
imp 27 14
all 28
imp 29 14
imp 30 14
imp 24 31
imp 32 14
imp 17 33
imp 34 14
imp 8 35
imp 36 14
= 9 1
imp 5 38
s 6
+ 40 9
= 41 12
imp 42 14
all 43
imp 44 14
+ 25 6
= 46 1
imp 47 14
all 48
imp 49 14
imp 50 14
imp 45 51
imp 52 14
imp 17 53
imp 54 14
imp 39 55
imp 56 14
s 0
+ 58 9
= 59 12
imp 60 14
all 61
imp 62 14
= 59 18
imp 64 14
all 65
imp 66 14
= 18 9
imp 67 68
imp 68 67
imp 70 14
imp 69 71
imp 72 14
imp 63 73
imp 57 74
imp 37 75
all 76
all 77
all 78
all 79"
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
= 382 1
imp 426 83
all 427
imp 428 83
imp 429 83
imp 291 430
imp 431 83
imp 278 432
imp 433 83
imp 274 434
imp 435 83
imp 436 171
all 437
all 438
= 5 20
imp 440 83
all 441
imp 442 83
imp 443 88
= 28 1
imp 445 83
all 446
imp 447 83
imp 448 171
imp 449 83
imp 444 450
imp 451 83
= 0 8
imp 452 453
all 454
all 455
imp 166 83
imp 457 184
all 458
all 459
+ 101 20
= 461 11
imp 340 462
imp 339 463
all 464
all 465
all 466
all 467
= 173 196
all 469
* 1 20
+ 471 0
= 8 472
imp 93 473
all 474
all 475
all 476
v n6
+ 478 297
= 479 20
+ 116 101
= 481 8
* 478 0
+ 483 116
* 297 0
+ 485 101
+ 484 486
= 487 382
imp 482 488
imp 480 489
all 490
all 491
all 492
all 493
all 494
all 495
all 496
= 28 54
imp 498 83
all 499
imp 500 83
= 11 1
imp 502 83
all 503
imp 504 83
s 54
+ 506 0
+ 116 506
= 507 508
imp 509 83
all 510
imp 511 83
= 8 54
imp 512 513
= 196 508
imp 515 83
all 516
imp 517 83
imp 518 171
= 318 20
imp 520 83
all 521
imp 522 83
imp 340 523
imp 523 340
hyp
+ 1 20
= 527 0
imp 91 528
imp 505 245
imp 530 83
imp 529 531
imp 532 83
spec 455 0 526
spec 454 20 534
+ 1 101
= 11 536
imp 537 83
all 538
imp 539 83
+ 536 0
= 541 8
imp 542 83
all 543
imp 544 83
+ 1 116
+ 546 0
= 547 8
imp 548 83
all 549
imp 550 83
= 11 546
imp 552 83
all 553
imp 554 83
= 536 0
imp 555 556
imp 551 557
spec 194 527 526
spec 558 0 559
= 10 536
imp 561 83
all 562
imp 563 83
imp 564 83
spec 459 0 526
spec 458 527 566
+ 54 20
+ 568 536
s 569
+ 570 0
= 571 569
imp 572 83
all 573
imp 574 83
+ 54 8
+ 576 527
spec 161 577 526
+ 20 208
+ 579 9
+ 580 0
= 581 569
imp 582 83
all 583
imp 584 83
= 571 580
imp 586 83
all 587
imp 588 83
+ 54 101
+ 590 546
s 591
+ 592 0
+ 101 295
+ 594 148
= 593 595
imp 596 83
all 597
imp 598 83
+ 595 0
= 600 8
imp 601 83
all 602
imp 603 83
= 593 8
imp 605 83
all 606
imp 607 83
imp 604 608
imp 599 609
+ 54 116
+ 1 297
+ 611 612
s 613
+ 614 0
= 615 20
imp 616 83
all 617
imp 618 83
= 615 8
imp 620 83
all 621
imp 622 83
imp 97 623
imp 619 624
all 625
+ 8 148
+ 627 173
s 577
spec 114 629 526
spec 626 628 630
spec 610 577 631
+ 629 0
= 633 628
spec 587 0 526
+ 570 8
= 636 0
* 54 8
* 54 20
* 1 101
+ 640 506
+ 639 641
+ 638 642
+ 55 643
= 0 580
= 580 0
+ 640 54
+ 639 647
+ 638 648
+ 51 649
* 1 8
+ 471 647
+ 651 652
+ 55 653
+ 650 654
+ 649 653
= 656 643
+ 1 54
= 658 54
* 54 101
* 1 116
+ 661 54
+ 660 662
+ 639 663
+ 640 662
+ 471 665
+ 664 666
+ 661 506
+ 660 668
+ 639 669
= 667 670
+ 51 664
+ 55 666
+ 672 673
+ 55 670
= 674 675
imp 671 676
imp 659 677
* 54 116
* 1 297
+ 680 54
+ 679 681
+ 660 682
+ 661 681
+ 640 684
+ 683 685
= 686 8
+ 51 683
+ 55 685
+ 688 689
+ 55 8
= 690 691
imp 687 692
imp 659 693
all 694
= 658 20
* 54 297
* 1 478
+ 698 54
+ 697 699
+ 679 700
+ 680 699
+ 661 702
+ 701 703
= 704 8
+ 51 701
+ 55 703
+ 706 707
= 708 382
imp 705 709
imp 696 710
all 711
all 712
* 54 478
v n7
* 1 715
+ 716 54
+ 714 717
+ 697 718
+ 719 101
= 720 8
+ 51 719
+ 55 101
+ 722 723
= 724 382
imp 721 725
imp 696 726
all 727
all 728
all 729
+ 51 116
+ 731 723
= 732 382
imp 482 733
imp 696 734
all 735
all 736
all 737
all 738
= 612 20
+ 731 486
= 741 382
imp 482 742
imp 740 743
all 744
all 745
all 746
all 747
all 748
spec 496 1 526
spec 749 54 750
spec 739 649 751
spec 730 653 752
spec 713 54 753
spec 695 643 754
spec 678 0 755
spec 6 54 526
mp 659 756 757
+ 648 652
= 759 642
+ 54 1
= 761 54
+ 663 665
= 763 669
+ 55 663
+ 51 665
+ 765 766
+ 55 669
= 767 768
imp 764 769
imp 762 770
+ 682 684
= 772 8
+ 55 682
+ 51 684
+ 774 775
= 776 691
imp 773 777
imp 762 778
all 779
= 761 20
+ 700 702
= 782 8
+ 55 700
+ 51 702
+ 784 785
= 786 382
imp 783 787
imp 781 788
all 789
all 790
+ 718 101
= 792 8
+ 55 718
+ 51 101
+ 794 795
= 796 382
imp 793 797
imp 781 798
all 799
all 800
all 801
+ 55 116
+ 803 795
= 804 382
imp 482 805
imp 781 806
all 807
all 808
all 809
all 810
+ 54 297
= 812 20
+ 803 486
= 814 382
imp 482 815
imp 813 816
all 817
all 818
all 819
all 820
all 821
spec 496 54 526
spec 822 1 823
spec 811 648 824
spec 802 652 825
spec 791 54 826
spec 780 642 827
spec 771 8 828
spec 3 54 526
mp 762 829 830
+ 647 647
= 832 641
+ 662 662
= 834 668
+ 55 662
+ 51 662
+ 836 837
+ 55 668
= 838 839
imp 835 840
imp 762 841
+ 681 681
= 843 8
+ 55 681
+ 51 681
+ 845 846
= 847 691
imp 844 848
imp 762 849
all 850
+ 699 699
= 852 8
+ 55 699
+ 51 699
+ 854 855
= 856 382
imp 853 857
imp 781 858
all 859
all 860
+ 717 101
= 862 8
+ 55 717
+ 864 795
= 865 382
imp 863 866
imp 781 867
all 868
all 869
all 870
spec 811 647 824
spec 871 647 872
spec 861 54 873
spec 851 641 874
spec 842 20 875
mp 762 876 830
+ 54 54
= 878 506
+ 1 1
= 880 1
+ 51 54
+ 882 882
+ 51 506
= 883 884
imp 879 885
imp 881 886
= 878 8
+ 51 8
= 883 889
imp 888 890
imp 881 891
all 892
= 880 20
= 883 382
imp 888 895
imp 894 896
all 897
all 898
= 590 8
+ 882 795
= 901 382
imp 900 902
imp 894 903
all 904
all 905
all 906
+ 731 795
= 908 382
imp 482 909
imp 894 910
all 911
all 912
all 913
all 914
spec 749 1 750
spec 915 54 916
spec 907 54 917
spec 899 1 918
spec 893 506 919
spec 887 101 920
spec 3 1 526
mp 881 921 922
= 878 0
s 761
= 925 173
refl 925
law 927
subst 926 761 54 830 928
addS 54 1
law 930
subst 924 925 506 929 931
mp 879 923 932
mp 833 877 933
mp 760 831 934
mp 657 758 935
= 173 654
= 627 650
+ 651 664
= 579 939
= 9 0
+ 939 0
= 580 942
imp 941 943
imp 940 944
= 594 8
= 148 0
= 595 11
imp 947 948
imp 946 949
all 950
+ 116 298
= 952 8
+ 952 20
= 954 11
imp 340 955
imp 953 956
all 957
all 958
spec 467 627 526
spec 959 173 960
spec 951 650 961
spec 945 654 962
= 579 0
+ 640 1
+ 471 965
+ 638 966
+ 51 967
+ 651 648
+ 51 969
+ 968 970
+ 967 969
= 972 649
+ 661 1
+ 640 974
+ 639 975
+ 471 663
+ 976 977
= 978 664
+ 51 976
+ 51 977
+ 980 981
= 982 672
imp 979 983
imp 881 984
+ 680 1
+ 661 986
+ 660 987
+ 640 682
+ 988 989
= 990 8
+ 51 988
+ 51 989
+ 992 993
= 994 889
imp 991 995
imp 881 996
all 997
+ 698 1
+ 680 999
+ 679 1000
+ 661 700
+ 1001 1002
= 1003 8
+ 51 1001
+ 51 1002
+ 1005 1006
= 1007 382
imp 1004 1008
imp 894 1009
all 1010
all 1011
+ 716 1
+ 698 1013
+ 697 1014
+ 1015 101
= 1016 8
+ 51 1015
+ 1018 795
= 1019 382
imp 1017 1020
imp 894 1021
all 1022
all 1023
all 1024
spec 915 967 916
spec 1025 969 1026
spec 1012 1 1027
spec 998 649 1028
spec 985 0 1029
mp 881 1030 922
+ 966 648
= 1032 648
+ 975 663
= 1034 663
+ 55 975
+ 51 663
+ 1036 1037
= 1038 765
imp 1035 1039
imp 762 1040
+ 987 682
= 1042 8
+ 55 987
+ 51 682
+ 1044 1045
= 1046 691
imp 1043 1047
imp 762 1048
all 1049
+ 1000 700
= 1051 8
+ 55 1000
+ 51 700
+ 1053 1054
= 1055 382
imp 1052 1056
imp 781 1057
all 1058
all 1059
+ 1014 101
= 1061 8
+ 55 1014
+ 1063 795
= 1064 382
imp 1062 1065
imp 781 1066
all 1067
all 1068
all 1069
spec 811 966 824
spec 1070 648 1071
spec 1060 54 1072
spec 1050 648 1073
spec 1041 8 1074
mp 762 1075 830
+ 965 647
= 1077 647
+ 974 662
= 1079 662
+ 51 974
+ 1081 836
= 1082 836
imp 1080 1083
imp 659 1084
+ 986 681
= 1086 8
+ 51 986
+ 1088 845
= 1089 691
imp 1087 1090
imp 659 1091
all 1092
+ 999 699
= 1094 8
+ 51 999
+ 1096 854
= 1097 382
imp 1095 1098
imp 696 1099
all 1100
all 1101
+ 1013 101
= 1103 8
+ 51 1013
+ 1105 723
= 1106 382
imp 1104 1107
imp 696 1108
all 1109
all 1110
all 1111
spec 739 965 751
spec 1112 647 1113
spec 1102 54 1114
spec 1093 647 1115
spec 1085 20 1116
mp 659 1117 757
+ 51 1
+ 1119 882
= 1120 882
imp 659 1121
imp 881 1122
= 658 8
= 1120 889
imp 1124 1125
imp 881 1126
all 1127
= 1120 382
imp 1124 1129
imp 894 1130
all 1131
all 1132
= 536 8
+ 1119 795
= 1135 382
imp 1134 1136
imp 894 1137
all 1138
all 1139
all 1140
spec 915 1 916
spec 1141 54 1142
spec 1133 1 1143
spec 1128 54 1144
spec 1123 101 1145
mp 881 1146 922
mp 659 1147 757
mp 1078 1118 1148
mp 1033 1076 1149
mp 973 1031 1150
= 148 970
= 8 968
+ 651 976
= 20 1154
= 208 0
+ 1154 0
= 579 1157
imp 1156 1158
imp 1155 1159
= 295 0
= 594 11
imp 1161 1162
imp 339 1163
all 1164
= 116 8
= 122 11
imp 340 1167
imp 1166 1168
all 1169
all 1170
spec 467 8 526
spec 1171 148 1172
spec 1165 968 1173
spec 1160 970 1174
= 0 1154
= 1154 0
+ 1 8
spec 6 8 526
+ 1 967
+ 1 976
= 1181 5
= 976 0
+ 8 1
add0 8
law 1185
+ 8 966
+ 20 975
= 1188 28
= 975 0
add0 1
law 1191
+ 1 965
+ 1 974
= 1194 5
= 974 0
= 974 2
spec 52 101 526
refl 965
law 1199
subst 1197 640 1 1198 1200
subst 1196 880 1 1192 1201
refl 1193
law 1203
subst 1195 965 1 1202 1204
+ 0 974
= 975 1206
spec 52 20 526
refl 966
law 1209
subst 1207 471 1 1208 1210
subst 1190 1193 880 1205 1211
subst 1190 880 1 1192 1212
refl 1187
law 1214
subst 1189 966 1 1213 1215
+ 0 975
= 976 1217
spec 56 8 526
refl 967
law 1220
subst 1218 638 8 1219 1221
subst 1183 1187 1184 1216 1222
subst 1183 1184 8 1186 1223
refl 1180
law 1225
subst 1182 967 8 1224 1226
+ 0 976
= 1154 1228
spec 52 0 526
refl 968
law 1231
subst 1229 51 1 1230 1232
subst 1177 1180 1178 1227 1233
subst 1177 1178 8 1179 1234
subst 1176 968 8 1235 1232
mp 1153 1175 1236
= 590 0
+ 51 653
+ 639 965
+ 651 1240
+ 51 1241
+ 1239 1242
+ 653 1241
= 1244 969
+ 660 974
+ 471 1246
+ 666 1247
= 1248 977
+ 51 666
+ 51 1247
+ 1250 1251
= 1252 981
imp 1249 1253
imp 881 1254
+ 679 986
+ 640 1256
+ 685 1257
= 1258 8
+ 51 685
+ 51 1257
+ 1260 1261
= 1262 889
imp 1259 1263
imp 881 1264
all 1265
+ 697 999
+ 661 1267
+ 703 1268
= 1269 8
+ 51 703
+ 51 1268
+ 1271 1272
= 1273 382
imp 1270 1274
imp 894 1275
all 1276
all 1277
+ 698 717
+ 680 1279
+ 1280 101
= 1281 8
+ 51 1280
+ 1283 795
= 1284 382
imp 1282 1285
imp 894 1286
all 1287
all 1288
all 1289
spec 915 653 916
spec 1290 1241 1291
spec 1278 1 1292
spec 1266 969 1293
spec 1255 0 1294
mp 881 1295 922
+ 652 1240
= 1297 648
+ 665 1246
= 1299 663
+ 51 1246
+ 766 1301
= 1302 1037
imp 1300 1303
imp 881 1304
+ 684 1256
= 1306 8
+ 51 1256
+ 775 1308
= 1309 889
imp 1307 1310
imp 881 1311
all 1312
+ 702 1267
= 1314 8
+ 51 1267
+ 785 1316
= 1317 382
imp 1315 1318
imp 894 1319
all 1320
all 1321
+ 1279 101
= 1323 8
+ 51 1279
+ 1325 795
= 1326 382
imp 1324 1327
imp 894 1328
all 1329
all 1330
all 1331
spec 915 652 916
spec 1332 1240 1333
spec 1322 1 1334
spec 1313 648 1335
spec 1305 8 1336
mp 881 1337 922
+ 647 965
= 1339 647
+ 662 974
= 1341 662
+ 55 974
+ 837 1343
= 1344 836
imp 1342 1345
imp 659 1346
+ 681 986
= 1348 8
+ 55 986
+ 846 1350
= 1351 691
imp 1349 1352
imp 659 1353
all 1354
+ 699 999
= 1356 8
+ 55 999
+ 855 1358
= 1359 382
imp 1357 1360
imp 696 1361
all 1362
all 1363
+ 51 717
+ 1365 723
= 1366 382
imp 863 1367
imp 696 1368
all 1369
all 1370
all 1371
spec 739 647 751
spec 1372 965 1373
spec 1364 54 1374
spec 1355 647 1375
spec 1347 20 1376
mp 659 1377 757
+ 882 1119
= 1379 882
imp 762 1380
imp 881 1381
= 761 8
= 1379 889
imp 1383 1384
imp 881 1385
all 1386
= 1379 382
imp 1383 1388
imp 894 1389
all 1390
all 1391
spec 907 1 917
spec 1392 1 1393
spec 1387 54 1394
spec 1382 101 1395
mp 881 1396 922
mp 762 1397 830
mp 1340 1378 1398
mp 1298 1338 1399
mp 1245 1296 1400
= 20 1242
= 54 1239
+ 651 666
= 54 1404
= 101 0
+ 1404 0
= 590 1407
imp 1406 1408
imp 1405 1409
= 54 8
= 116 0
= 611 11
imp 1412 1413
imp 1411 1414
all 1415
= 568 11
imp 340 1417
imp 1411 1418
all 1419
all 1420
spec 467 54 526
spec 1421 20 1422
spec 1416 1239 1423
spec 1410 1242 1424
= 54 653
= 54 0
+ 651 0
= 54 1428
imp 1427 1429
spec 476 0 526
spec 475 54 1431
spec 1430 653 1432
= 54 652
= 54 472
imp 1427 1435
+ 640 0
= 8 1437
imp 93 1438
all 1439
spec 476 8 526
spec 1440 54 1441
spec 1436 652 1442
= 54 647
= 54 1437
imp 1427 1445
+ 661 0
= 8 1447
imp 93 1448
all 1449
spec 476 20 526
spec 1450 54 1451
spec 1446 647 1452
= 54 54
= 54 1447
imp 1427 1455
+ 680 0
= 8 1457
imp 93 1458
all 1459
spec 476 101 526
spec 1460 54 1461
spec 1456 54 1462
refl 54
law 1464
mp 1454 1463 1465
mp 1444 1453 1466
mp 1434 1443 1467
mp 1426 1433 1468
mp 1403 1425 1469
+ 651 1247
= 0 1471
= 1471 0
spec 6 20 526
+ 1 1241
+ 1 1247
= 1476 5
= 1247 0
+ 1 1240
+ 1 1246
= 1480 5
= 1246 0
+ 20 1
add0 20
law 1484
+ 20 965
+ 101 974
= 1487 102
refl 1486
law 1489
subst 1488 965 1 1202 1490
= 1246 1206
spec 56 20 526
refl 1240
law 1494
subst 1492 639 20 1493 1495
subst 1482 1486 1483 1491 1496
subst 1482 1483 20 1485 1497
refl 1479
law 1499
subst 1481 1240 20 1498 1500
+ 0 1246
= 1247 1502
spec 52 8 526
refl 1241
law 1505
subst 1503 651 1 1504 1506
subst 1478 1479 527 1501 1507
subst 1478 527 20 1474 1508
refl 1475
law 1510
subst 1477 1241 20 1509 1511
+ 0 1247
= 1471 1513
refl 1242
law 1515
subst 1514 51 1 1230 1516
subst 1473 1475 527 1512 1517
subst 1473 527 20 1474 1518
subst 1472 1242 20 1519 1516
mp 1402 1470 1520
subst 1238 1243 970 1401 1521
spec 469 20 526
subst 1156 568 970 1522 1523
mp 1152 1237 1524
subst 964 971 650 1151 1525
mp 938 963 1526
= 576 0
+ 651 966
+ 55 1529
+ 1239 1530
+ 653 1529
= 1532 653
+ 471 975
+ 666 1534
= 1535 666
+ 55 1534
+ 1250 1537
= 1538 673
imp 1536 1539
imp 659 1540
+ 640 987
+ 685 1542
= 1543 8
+ 55 1542
+ 1260 1545
= 1546 691
imp 1544 1547
imp 659 1548
all 1549
+ 661 1000
+ 703 1551
= 1552 8
+ 55 1551
+ 1271 1554
= 1555 382
imp 1553 1556
imp 696 1557
all 1558
all 1559
+ 1283 723
= 1561 382
imp 1282 1562
imp 696 1563
all 1564
all 1565
all 1566
spec 739 653 751
spec 1567 1529 1568
spec 1560 54 1569
spec 1550 653 1570
spec 1541 0 1571
mp 659 1572 757
+ 652 966
= 1574 652
+ 665 975
= 1576 665
+ 51 975
+ 766 1578
= 1579 766
imp 1577 1580
imp 881 1581
+ 684 987
= 1583 8
+ 51 987
+ 775 1585
= 1586 889
imp 1584 1587
imp 881 1588
all 1589
+ 702 1000
= 1591 8
+ 51 1000
+ 785 1593
= 1594 382
imp 1592 1595
imp 894 1596
all 1597
all 1598
spec 1332 966 1333
spec 1599 1 1600
spec 1590 652 1601
spec 1582 8 1602
mp 881 1603 922
+ 837 1081
= 1605 837
imp 1342 1606
imp 881 1607
+ 846 1088
= 1609 889
imp 1349 1610
imp 881 1611
all 1612
+ 855 1096
= 1614 382
imp 1357 1615
imp 894 1616
all 1617
all 1618
+ 1365 795
= 1620 382
imp 863 1621
imp 894 1622
all 1623
all 1624
all 1625
spec 915 647 916
spec 1626 965 1627
spec 1619 1 1628
spec 1613 647 1629
spec 1608 20 1630
mp 881 1631 922
mp 1340 1632 1398
mp 1575 1604 1633
mp 1533 1573 1634
= 0 1530
= 576 1407
imp 93 1637
imp 1405 1638
spec 1421 0 1422
spec 1420 1239 1640
spec 1639 1530 1641
mp 1403 1642 1469
+ 638 1534
= 0 1644
= 1644 0
add0 0
law 1647
+ 0 1529
+ 8 1534
= 1650 11
= 1534 0
+ 1 966
+ 1 975
= 1654 5
refl 1653
law 1656
subst 1655 966 1 1213 1657
= 1534 1217
refl 1529
law 1660
subst 1659 651 1 1504 1661
subst 1652 1653 880 1658 1662
subst 1652 880 1 1192 1663
refl 1649
law 1665
subst 1651 1529 1 1664 1666
+ 0 1534
= 1644 1668
spec 56 0 526
refl 1530
law 1671
subst 1669 55 0 1670 1672
subst 1646 1649 2 1667 1673
subst 1646 2 0 1648 1674
subst 1645 1530 0 1675 1672
mp 1636 1643 1676
subst 1528 1531 654 1635 1677
spec 469 0 526
subst 941 196 654 1678 1679
mp 937 1527 1680
subst 646 655 644 936 1681
refl 628
law 1683
subst 645 628 644 1682 1684
+ 51 643
+ 1686 1530
+ 643 1529
= 1688 643
+ 670 1534
= 1690 670
+ 51 670
+ 1692 1537
= 1693 675
imp 1691 1694
imp 659 1695
+ 680 506
+ 679 1697
+ 660 1698
+ 1699 1542
= 1700 8
+ 51 1699
+ 1702 1545
= 1703 691
imp 1701 1704
imp 659 1705
all 1706
+ 698 506
+ 697 1708
+ 679 1709
+ 1710 1551
= 1711 8
+ 51 1710
+ 1713 1554
= 1714 382
imp 1712 1715
imp 696 1716
all 1717
all 1718
+ 716 506
+ 714 1720
+ 697 1721
+ 1722 101
= 1723 8
+ 51 1722
+ 1725 723
= 1726 382
imp 1724 1727
imp 696 1728
all 1729
all 1730
all 1731
spec 739 643 751
spec 1732 1529 1733
spec 1719 54 1734
spec 1707 643 1735
spec 1696 0 1736
mp 659 1737 757
+ 642 966
= 1739 642
+ 669 975
= 1741 669
+ 768 1578
= 1743 768
imp 1742 1744
imp 762 1745
+ 1698 987
= 1747 8
+ 55 1698
+ 1749 1585
= 1750 691
imp 1748 1751
imp 762 1752
all 1753
+ 1709 1000
= 1755 8
+ 55 1709
+ 1757 1593
= 1758 382
imp 1756 1759
imp 781 1760
all 1761
all 1762
+ 1721 101
= 1764 8
+ 55 1721
+ 1766 795
= 1767 382
imp 1765 1768
imp 781 1769
all 1770
all 1771
all 1772
spec 811 642 824
spec 1773 966 1774
spec 1763 54 1775
spec 1754 642 1776
spec 1746 8 1777
mp 762 1778 830
+ 641 965
= 1780 641
+ 668 974
= 1782 668
+ 839 1081
= 1784 839
imp 1783 1785
imp 762 1786
+ 1697 986
= 1788 8
+ 55 1697
+ 1790 1088
= 1791 691
imp 1789 1792
imp 762 1793
all 1794
+ 1708 999
= 1796 8
+ 55 1708
+ 1798 1096
= 1799 382
imp 1797 1800
imp 781 1801
all 1802
all 1803
+ 1720 101
= 1805 8
+ 55 1720
+ 1807 795
= 1808 382
imp 1806 1809
imp 781 1810
all 1811
all 1812
all 1813
spec 811 641 824
spec 1814 965 1815
spec 1804 54 1816
spec 1795 641 1817
spec 1787 20 1818
mp 762 1819 830
+ 506 1
= 1821 506
+ 884 1119
= 1823 884
imp 1822 1824
imp 881 1825
= 1821 8
= 1823 889
imp 1827 1828
imp 881 1829
all 1830
= 1823 382
imp 1827 1832
imp 894 1833
all 1834
all 1835
+ 506 101
= 1837 8
+ 884 795
= 1839 382
imp 1838 1840
imp 894 1841
all 1842
all 1843
all 1844
spec 915 506 916
spec 1845 1 1846
spec 1836 1 1847
spec 1831 506 1848
spec 1826 101 1849
mp 881 1850 922
spec 3 506 526
mp 1822 1851 1852
mp 1781 1820 1853
mp 1740 1779 1854
mp 1689 1738 1855
= 629 1686
+ 651 670
= 570 1858
+ 1858 0
= 636 1860
imp 93 1861
imp 1859 1862
= 592 8
+ 592 20
= 1865 11
imp 340 1866
imp 1864 1867
all 1868
= 614 8
+ 614 20
= 1871 11
imp 340 1872
imp 1870 1873
all 1874
all 1875
spec 467 629 526
spec 1876 0 1877
spec 1869 1686 1878
spec 1863 1530 1879
= 570 0
+ 54 577
+ 54 569
= 1883 0
+ 1239 650
+ 653 649
= 1886 643
+ 666 664
= 1888 670
+ 1250 672
= 1890 1692
imp 1889 1891
imp 881 1892
+ 685 683
= 1894 8
+ 1260 688
= 1896 889
imp 1895 1897
imp 881 1898
all 1899
+ 703 701
= 1901 8
+ 1271 706
= 1903 382
imp 1902 1904
imp 894 1905
all 1906
all 1907
spec 1290 649 1291
spec 1908 1 1909
spec 1900 643 1910
spec 1893 0 1911
mp 881 1912 922
+ 652 648
= 1914 642
+ 665 663
= 1916 669
+ 766 765
= 1918 768
imp 1917 1919
imp 659 1920
+ 684 682
= 1922 8
+ 775 774
= 1924 691
imp 1923 1925
imp 659 1926
all 1927
+ 702 700
= 1929 8
+ 785 784
= 1931 382
imp 1930 1932
imp 696 1933
all 1934
all 1935
+ 1325 723
= 1937 382
imp 1324 1938
imp 696 1939
all 1940
all 1941
all 1942
spec 739 652 751
spec 1943 648 1944
spec 1936 54 1945
spec 1928 642 1946
spec 1921 8 1947
mp 659 1948 757
+ 837 836
= 1950 839
imp 835 1951
imp 659 1952
+ 846 845
= 1954 691
imp 844 1955
imp 659 1956
all 1957
+ 855 854
= 1959 382
imp 853 1960
imp 696 1961
all 1962
all 1963
spec 1372 647 1373
spec 1964 54 1965
spec 1958 641 1966
spec 1953 20 1967
mp 659 1968 757
mp 833 1969 933
mp 1915 1949 1970
mp 1887 1913 1971
= 577 650
= 569 0
= 1883 1407
imp 1974 1975
imp 1405 1976
= 591 0
+ 54 591
= 1979 11
imp 1978 1980
imp 1411 1981
all 1982
spec 1421 577 1422
spec 1983 1239 1984
spec 1977 650 1985
mp 1403 1986 1469
+ 638 652
+ 51 1988
+ 1989 1242
+ 1988 1241
= 1991 649
+ 639 665
+ 1993 1247
= 1994 664
+ 51 1993
+ 1996 1251
= 1997 672
imp 1995 1998
imp 881 1999
+ 660 684
+ 2001 1257
= 2002 8
+ 51 2001
+ 2004 1261
= 2005 889
imp 2003 2006
imp 881 2007
all 2008
+ 679 702
+ 2010 1268
= 2011 8
+ 51 2010
+ 2013 1272
= 2014 382
imp 2012 2015
imp 894 2016
all 2017
all 2018
+ 697 1279
+ 2020 101
= 2021 8
+ 51 2020
+ 2023 795
= 2024 382
imp 2022 2025
imp 894 2026
all 2027
all 2028
all 2029
spec 915 1988 916
spec 2030 1241 2031
spec 2019 1 2032
spec 2009 649 2033
spec 2000 0 2034
mp 881 2035 922
+ 55 665
+ 2037 1301
= 2038 765
imp 1300 2039
imp 762 2040
+ 55 684
+ 2042 1308
= 2043 691
imp 1307 2044
imp 762 2045
all 2046
+ 55 702
+ 2048 1316
= 2049 382
imp 1315 2050
imp 781 2051
all 2052
all 2053
+ 55 1279
+ 2055 795
= 2056 382
imp 1324 2057
imp 781 2058
all 2059
all 2060
all 2061
spec 811 652 824
spec 2062 1240 2063
spec 2054 54 2064
spec 2047 648 2065
spec 2041 8 2066
mp 762 2067 830
mp 1298 2068 1399
mp 1992 2036 2069
= 527 1242
= 576 1989
+ 651 1993
= 568 2073
+ 2073 0
= 569 2075
imp 556 2076
imp 2074 2077
= 546 0
= 591 11
imp 2079 2080
imp 900 2081
all 2082
= 611 8
+ 611 20
= 2085 11
imp 340 2086
imp 2084 2087
all 2088
all 2089
spec 467 576 526
spec 2090 527 2091
spec 2083 1989 2092
spec 2078 1242 2093
= 568 0
+ 1239 968
+ 653 967
= 2097 1988
+ 666 976
= 2099 1993
+ 1250 980
= 2101 1996
imp 2100 2102
imp 881 2103
+ 685 988
= 2105 8
+ 1260 992
= 2107 889
imp 2106 2108
imp 881 2109
all 2110
+ 703 1001
= 2112 8
+ 1271 1005
= 2114 382
imp 2113 2115
imp 894 2116
all 2117
all 2118
spec 1290 967 1291
spec 2119 1 2120
spec 2111 1988 2121
spec 2104 0 2122
mp 881 2123 922
+ 766 1036
= 2125 2037
imp 1577 2126
imp 659 2127
+ 775 1044
= 2129 691
imp 1584 2130
imp 659 2131
all 2132
+ 785 1053
= 2134 382
imp 1592 2135
imp 696 2136
all 2137
all 2138
spec 1943 966 1944
spec 2139 54 2140
spec 2133 652 2141
spec 2128 8 2142
mp 659 2143 757
mp 1575 2144 1633
mp 2098 2124 2145
= 568 1407
imp 340 2147
imp 1405 2148
= 590 11
imp 1406 2150
imp 1411 2151
all 2152
spec 1421 8 1422
spec 2153 1239 2154
spec 2149 968 2155
mp 1403 2156 1469
mp 1153 2157 1236
subst 2095 2096 1989 2146 2158
mp 2072 2094 2159
+ 51 1529
+ 2161 1242
+ 1529 1241
= 2163 1241
+ 1534 1247
= 2165 1247
+ 51 1534
+ 2167 1251
= 2168 1251
imp 2166 2169
imp 881 2170
+ 1542 1257
= 2172 8
+ 51 1542
+ 2174 1261
= 2175 889
imp 2173 2176
imp 881 2177
all 2178
+ 1551 1268
= 2180 8
+ 51 1551
+ 2182 1272
= 2183 382
imp 2181 2184
imp 894 2185
all 2186
all 2187
+ 680 1014
+ 2189 101
= 2190 8
+ 51 2189
+ 2192 795
= 2193 382
imp 2191 2194
imp 894 2195
all 2196
all 2197
all 2198
spec 915 1529 916
spec 2199 1241 2200
spec 2188 1 2201
spec 2179 1241 2202
spec 2171 0 2203
mp 881 2204 922
+ 966 1240
= 2206 1240
+ 975 1246
= 2208 1246
+ 1578 1301
= 2210 1301
imp 2209 2211
imp 881 2212
+ 987 1256
= 2214 8
+ 1585 1308
= 2216 889
imp 2215 2217
imp 881 2218
all 2219
+ 1000 1267
= 2221 8
+ 1593 1316
= 2223 382
imp 2222 2224
imp 894 2225
all 2226
all 2227
+ 51 1014
+ 2229 795
= 2230 382
imp 1062 2231
imp 894 2232
all 2233
all 2234
all 2235
spec 915 966 916
spec 2236 1240 2237
spec 2228 1 2238
spec 2220 1240 2239
spec 2213 8 2240
mp 881 2241 922
+ 965 965
= 2243 965
+ 974 974
= 2245 974
+ 1081 1343
= 2247 1343
imp 2246 2248
imp 659 2249
+ 986 986
= 2251 8
+ 1088 1350
= 2253 691
imp 2252 2254
imp 659 2255
all 2256
+ 999 999
= 2258 8
+ 1096 1358
= 2260 382
imp 2259 2261
imp 696 2262
all 2263
all 2264
spec 1112 965 1113
spec 2265 54 2266
spec 2257 965 2267
spec 2250 20 2268
mp 659 2269 757
+ 1119 1119
= 2271 1119
imp 881 2272
imp 881 2273
= 880 8
= 2271 889
imp 2275 2276
imp 881 2277
all 2278
= 2271 382
imp 2275 2280
imp 894 2281
all 2282
all 2283
spec 1141 1 1142
spec 2284 1 2285
spec 2279 1 2286
spec 2274 101 2287
mp 881 2288 922
mp 881 2289 922
mp 2244 2270 2290
mp 2207 2242 2291
mp 2164 2205 2292
= 1 2161
+ 651 1534
= 1 2295
+ 2295 0
= 536 2297
imp 1406 2298
imp 2296 2299
= 1 8
= 546 11
imp 1412 2302
imp 2301 2303
all 2304
= 527 11
imp 340 2306
imp 2301 2307
all 2308
all 2309
spec 467 1 526
spec 2310 20 2311
spec 2305 2161 2312
spec 2300 1242 2313
= 1 1529
= 1 0
= 1 1428
imp 2316 2317
spec 475 1 1431
spec 2318 1529 2319
= 1 966
= 1 472
imp 2316 2322
spec 1440 1 1441
spec 2323 966 2324
= 1 965
= 1 1437
imp 2316 2327
spec 1450 1 1451
spec 2328 965 2329
= 1 1
= 1 1447
imp 2316 2332
spec 1460 1 1461
spec 2333 1 2334
refl 1
law 2336
mp 2331 2335 2337
mp 2326 2330 2338
mp 2321 2325 2339
mp 2315 2320 2340
mp 2294 2314 2341
mp 1402 2342 1520
subst 556 2162 1242 2293 2343
mp 2071 2160 2344
subst 1974 1990 650 2070 2345
mp 1973 1987 2346
subst 1884 1885 1686 1972 2347
spec 469 577 526
subst 1881 1882 1686 2348 2349
mp 1857 1880 2350
mp 1636 2351 1676
subst 637 1687 644 1856 2352
subst 637 644 628 1685 2353
mp 634 635 2354
intro 2355
mp 589 632 2356
+ 579 0
= 2358 568
imp 2359 83
all 2360
imp 2361 83
+ 594 0
= 2363 590
imp 2364 83
all 2365
imp 2366 83
+ 590 8
= 600 2368
imp 2369 83
all 2370
imp 2371 83
imp 166 2372
imp 2367 2373
+ 952 0
= 2375 611
imp 2376 83
all 2377
imp 2378 83
+ 954 0
+ 611 8
= 2380 2381
imp 2382 83
all 2383
imp 2384 83
imp 97 2385
imp 2379 2386
all 2387
s 478
+ 297 2389
+ 2390 0
= 2391 101
imp 2392 83
all 2393
imp 2394 83
+ 2390 20
+ 2396 0
= 2397 124
imp 2398 83
all 2399
imp 2400 83
imp 97 2401
imp 2395 2402
all 2403
all 2404
spec 133 627 526
spec 2405 576 2406
spec 2388 173 2407
spec 2374 527 2408
= 102 54
imp 2410 83
all 2411
imp 2412 83
= 296 8
imp 2414 83
all 2415
imp 2416 83
= 2363 576
imp 2418 83
all 2419
imp 2420 83
imp 2417 2421
imp 2413 2422
= 117 54
imp 2424 83
all 2425
imp 2426 83
= 123 576
imp 2428 83
all 2429
imp 2430 83
imp 97 2431
imp 2427 2432
all 2433
+ 297 0
= 2435 101
imp 2436 83
all 2437
imp 2438 83
+ 297 20
+ 2440 0
= 2441 124
imp 2442 83
all 2443
imp 2444 83
imp 97 2445
imp 2439 2446
all 2447
all 2448
spec 133 8 526
spec 2449 54 2450
spec 2434 148 2451
spec 2423 8 2452
mp 501 2453 526
mp 523 2454 526
mp 2362 2409 2455
mp 564 2456 526
mp 585 2357 2457
mp 575 578 2458
intro 2459
mp 565 567 2460
mp 545 560 2461
s 536
+ 2463 0
= 2464 8
imp 2465 83
all 2466
imp 2467 83
imp 2468 83
s 546
+ 2470 0
= 2471 8
imp 2472 83
all 2473
imp 2474 83
imp 2475 83
imp 2476 555
spec 459 527 526
spec 2477 0 2478
s 1178
+ 2480 0
= 2481 1178
imp 2482 83
all 2483
imp 2484 83
spec 161 5 526
+ 8 2463
+ 2487 0
= 2488 1178
imp 2489 83
all 2490
imp 2491 83
= 2481 2487
imp 2493 83
all 2494
imp 2495 83
s 527
+ 2497 0
+ 20 2470
= 2498 2499
imp 2500 83
all 2501
imp 2502 83
+ 2499 0
= 2504 8
imp 2505 83
all 2506
imp 2507 83
= 2498 8
imp 2509 83
all 2510
imp 2511 83
imp 2508 2512
imp 2503 2513
= 2464 20
imp 2515 83
all 2516
imp 2517 83
imp 97 2468
imp 2518 2519
all 2520
+ 0 2497
s 5
spec 114 2523 526
spec 2521 2522 2524
spec 2514 5 2525
+ 2523 20
= 2527 2522
spec 2494 20 526
+ 2480 101
= 2530 0
+ 55 969
= 0 2487
= 2487 0
+ 1530 970
+ 1529 969
= 2536 969
+ 1534 977
= 2538 977
+ 1537 981
+ 55 977
= 2540 2541
imp 2539 2542
imp 762 2543
+ 1542 989
= 2545 8
+ 1545 993
= 2547 691
imp 2546 2548
imp 762 2549
all 2550
+ 1551 1002
= 2552 8
+ 1554 1006
= 2554 382
imp 2553 2555
imp 781 2556
all 2557
all 2558
+ 55 2189
+ 2560 795
= 2561 382
imp 2191 2562
imp 781 2563
all 2564
all 2565
all 2566
spec 811 1529 824
spec 2567 969 2568
spec 2559 54 2569
spec 2551 969 2570
spec 2544 0 2571
mp 762 2572 830
+ 1578 1037
= 2574 1037
imp 1035 2575
imp 881 2576
+ 1585 1045
= 2578 889
imp 1043 2579
imp 881 2580
all 2581
+ 1593 1054
= 2583 382
imp 1052 2584
imp 894 2585
all 2586
all 2587
spec 2236 648 2237
spec 2588 1 2589
spec 2582 648 2590
spec 2577 8 2591
mp 881 2592 922
mp 1033 2593 1149
mp 2537 2573 2594
= 2497 970
= 8 1644
= 2463 0
+ 1644 0
= 2487 2599
imp 2598 2600
imp 2597 2601
= 2470 0
= 2499 11
imp 2603 2604
imp 40 2605
all 2606
spec 467 0 526
spec 466 2497 2608
spec 2607 1530 2609
spec 2602 970 2610
mp 1636 2611 1676
+ 54 527
+ 54 536
= 2614 0
= 2614 1407
imp 556 2616
imp 1405 2617
+ 54 546
= 2619 11
imp 2079 2620
imp 1411 2621
all 2622
spec 1421 527 1422
spec 2623 1239 2624
spec 2618 1242 2625
mp 1403 2626 1469
mp 2071 2627 2344
subst 2615 1243 970 1401 2628
spec 469 527 526
subst 2598 2613 970 2629 2630
mp 2596 2612 2631
subst 2534 2535 2532 2595 2632
refl 2522
law 2634
subst 2533 2522 2532 2633 2635
+ 654 1242
+ 673 1251
= 2638 2541
imp 1249 2639
imp 762 2640
+ 689 1261
= 2642 691
imp 1259 2643
imp 762 2644
all 2645
+ 707 1272
= 2647 382
imp 1270 2648
imp 781 2649
all 2650
all 2651
+ 55 1280
+ 2653 795
= 2654 382
imp 1282 2655
imp 781 2656
all 2657
all 2658
all 2659
spec 811 653 824
spec 2660 1241 2661
spec 2652 54 2662
spec 2646 969 2663
spec 2641 0 2664
mp 762 2665 830
mp 1245 2666 1400
= 2523 654
+ 638 666
= 2480 2669
+ 2669 0
= 2530 2671
imp 1406 2672
imp 2670 2673
= 2497 8
+ 2497 116
= 2676 11
imp 1412 2677
imp 2675 2678
all 2679
= 2463 8
+ 2463 20
= 2682 11
imp 340 2683
imp 2681 2684
all 2685
all 2686
spec 467 2523 526
spec 2687 20 2688
spec 2680 654 2689
spec 2674 1242 2690
= 2480 0
+ 54 5
+ 54 1178
= 2694 0
= 5 1530
= 1178 0
= 2694 1407
imp 2697 2698
imp 1405 2699
= 2613 11
imp 528 2701
imp 1411 2702
all 2703
spec 1421 5 1422
spec 2704 1239 2705
spec 2700 1530 2706
mp 1403 2707 1469
+ 2161 1530
+ 1529 1529
= 2710 1529
+ 1534 1534
= 2712 1534
+ 2167 1537
= 2714 1537
imp 2713 2715
imp 659 2716
+ 1542 1542
= 2718 8
+ 2174 1545
= 2720 691
imp 2719 2721
imp 659 2722
all 2723
+ 1551 1551
= 2725 8
+ 2182 1554
= 2727 382
imp 2726 2728
imp 696 2729
all 2730
all 2731
+ 2192 723
= 2733 382
imp 2191 2734
imp 696 2735
all 2736
all 2737
all 2738
spec 739 1529 751
spec 2739 1529 2740
spec 2732 54 2741
spec 2724 1529 2742
spec 2717 0 2743
mp 659 2744 757
+ 966 966
= 2746 966
+ 975 975
= 2748 975
+ 1578 1578
= 2750 1578
imp 2749 2751
imp 881 2752
+ 987 987
= 2754 8
+ 1585 1585
= 2756 889
imp 2755 2757
imp 881 2758
all 2759
+ 1000 1000
= 2761 8
+ 1593 1593
= 2763 382
imp 2762 2764
imp 894 2765
all 2766
all 2767
spec 2236 966 2237
spec 2768 1 2769
spec 2760 966 2770
spec 2753 8 2771
mp 881 2772 922
+ 1081 1081
= 2774 1081
imp 2246 2775
imp 881 2776
+ 1088 1088
= 2778 889
imp 2252 2779
imp 881 2780
all 2781
+ 1096 1096
= 2783 382
imp 2259 2784
imp 894 2785
all 2786
all 2787
+ 1105 795
= 2789 382
imp 1104 2790
imp 894 2791
all 2792
all 2793
all 2794
spec 915 965 916
spec 2795 965 2796
spec 2788 1 2797
spec 2782 965 2798
spec 2777 20 2799
mp 881 2800 922
mp 2244 2801 2290
mp 2747 2773 2802
mp 2711 2745 2803
= 1178 2297
imp 93 2805
imp 2296 2806
spec 2310 0 2311
spec 2309 2161 2808
spec 2807 1530 2809
mp 2294 2810 2341
mp 1636 2811 1676
subst 2697 2709 1530 2804 2812
mp 2696 2708 2813
subst 2695 1531 654 1635 2814
spec 469 5 526
subst 2692 2693 654 2815 2816
mp 2668 2691 2817
mp 1402 2818 1520
subst 2531 2637 2532 2667 2819
subst 2531 2532 2522 2636 2820
mp 2528 2529 2821
intro 2822
mp 2496 2526 2823
= 2504 1178
imp 2825 83
all 2826
imp 2827 83
imp 2475 2828
imp 448 2829
= 102 1
imp 2831 83
all 2832
imp 2833 83
+ 461 0
= 2835 1178
imp 2836 83
all 2837
imp 2838 83
imp 97 2839
imp 2834 2840
all 2841
spec 133 0 526
spec 132 1 2843
spec 2842 2497 2844
spec 2830 0 2845
mp 505 2846 526
mp 2468 2847 526
mp 2492 2824 2848
mp 2485 2486 2849
intro 2850
mp 2469 2479 2851
mp 540 2462 2852
intro 2853
mp 529 526 2854
= 5 101
imp 2856 83
all 2857
imp 2858 83
= 117 8
imp 2860 83
all 2861
imp 2862 83
= 11 116
imp 2864 83
all 2865
imp 2866 83
imp 2867 1406
imp 2863 2868
spec 194 20 526
spec 2869 1 2870
imp 251 83
imp 200 83
imp 2873 505
spec 459 1 526
spec 2874 20 2875
+ 568 101
s 2877
+ 2878 0
= 2879 2877
imp 2880 83
all 2881
imp 2882 83
+ 576 20
spec 161 2884 526
+ 579 54
+ 2886 0
= 2887 2877
imp 2888 83
all 2889
imp 2890 83
= 2879 2886
imp 2892 83
all 2893
imp 2894 83
+ 590 116
s 2896
+ 2897 0
+ 594 54
= 2898 2899
imp 2900 83
all 2901
imp 2902 83
+ 2899 0
= 2904 8
imp 2905 83
all 2906
imp 2907 83
= 2898 8
imp 2909 83
all 2910
imp 2911 83
imp 2908 2912
imp 2903 2913
+ 611 297
s 2915
+ 2916 0
= 2917 20
imp 2918 83
all 2919
imp 2920 83
= 2917 8
imp 2922 83
all 2923
imp 2924 83
imp 97 2925
imp 2921 2926
all 2927
+ 627 54
s 2884
spec 114 2930 526
spec 2928 2929 2931
spec 2914 2884 2932
+ 2930 1
= 2934 2929
spec 2893 1 526
+ 2878 1
= 2937 0
= 0 2886
= 2886 0
+ 650 1239
+ 672 1250
= 2942 1692
imp 671 2943
imp 881 2944
+ 688 1260
= 2946 889
imp 687 2947
imp 881 2948
all 2949
+ 706 1271
= 2951 382
imp 705 2952
imp 894 2953
all 2954
all 2955
+ 722 795
= 2957 382
imp 721 2958
imp 894 2959
all 2960
all 2961
all 2962
spec 915 649 916
spec 2963 653 2964
spec 2956 1 2965
spec 2950 643 2966
spec 2945 0 2967
mp 881 2968 922
mp 657 2969 935
= 2886 942
imp 1427 2971
imp 940 2972
= 2899 11
imp 1427 2974
imp 946 2975
all 2976
spec 959 54 960
spec 2977 650 2978
spec 2973 1239 2979
mp 938 2980 1526
= 761 0
+ 1239 2161
+ 1250 2167
= 2984 1250
imp 1536 2985
imp 881 2986
+ 1260 2174
= 2988 889
imp 1544 2989
imp 881 2990
all 2991
+ 1271 2182
= 2993 382
imp 1553 2994
imp 894 2995
all 2996
all 2997
spec 1290 1529 1291
spec 2998 1 2999
spec 2992 653 3000
spec 2987 0 3001
mp 881 3002 922
mp 1533 3003 1634
= 761 1407
imp 2316 3005
imp 1405 3006
= 761 11
imp 2316 3008
imp 1411 3009
all 3010
spec 1421 1 1422
spec 3011 1239 3012
spec 3007 2161 3013
mp 1403 3014 1469
mp 2294 3015 2341
subst 2982 2983 1239 3004 3016
spec 469 1 526
subst 1427 761 1239 3017 3018
mp 1403 2981 3019
subst 2940 2941 1686 2970 3020
refl 2929
law 3022
subst 2939 2929 1686 3021 3023
+ 1686 2161
+ 1692 2167
= 3026 1692
imp 1691 3027
imp 881 3028
+ 1702 2174
= 3030 889
imp 1701 3031
imp 881 3032
all 3033
+ 1713 2182
= 3035 382
imp 1712 3036
imp 894 3037
all 3038
all 3039
+ 1725 795
= 3041 382
imp 1724 3042
imp 894 3043
all 3044
all 3045
all 3046
spec 915 643 916
spec 3047 1529 3048
spec 3040 1 3049
spec 3034 643 3050
spec 3029 0 3051
mp 881 3052 922
mp 1689 3053 1855
= 2930 1686
= 2878 1858
= 2937 1860
imp 2316 3057
imp 3056 3058
= 2897 8
+ 2897 1
= 3061 11
imp 2316 3062
imp 3060 3063
all 3064
= 2916 8
+ 2916 20
= 3067 11
imp 340 3068
imp 3066 3069
all 3070
all 3071
spec 467 2930 526
spec 3072 1 3073
spec 3065 1686 3074
spec 3059 2161 3075
= 2878 0
+ 54 2884
+ 54 2877
= 3079 0
= 2884 650
= 2877 0
= 3079 1407
imp 3082 3083
imp 1405 3084
= 2896 0
+ 54 2896
= 3087 11
imp 3086 3088
imp 1411 3089
all 3090
spec 1421 2884 1422
spec 3091 1239 3092
spec 3085 650 3093
mp 1403 3094 1469
= 2877 2075
imp 1406 3096
imp 2074 3097
= 2896 11
imp 1412 3099
imp 900 3100
all 3101
spec 2090 20 2091
spec 3102 1989 3103
spec 3098 1242 3104
mp 2072 3105 2159
mp 1402 3106 1520
subst 3082 1990 650 2070 3107
mp 3081 3095 3108
subst 3080 1885 1686 1972 3109
spec 469 2884 526
subst 3077 3078 1686 3110 3111
mp 3055 3076 3112
mp 2294 3113 2341
subst 2938 3025 1686 3054 3114
subst 2938 1686 2929 3024 3115
mp 2935 2936 3116
intro 3117
mp 2895 2933 3118
= 2904 2368
imp 3120 83
all 3121
imp 3122 83
imp 200 3123
imp 2367 3124
spec 2388 54 2407
spec 3125 20 3126
mp 2362 3127 2455
mp 251 3128 526
mp 2891 3119 3129
mp 2883 2885 3130
intro 3131
mp 2872 2876 3132
mp 2834 2871 3133
= 318 1
imp 3135 83
all 3136
imp 3137 83
imp 3138 83
imp 2417 83
imp 3140 2867
spec 459 20 526
spec 3141 1 3142
= 196 1
imp 3144 83
all 3145
imp 3146 83
spec 161 1 526
= 196 208
imp 3149 83
all 3150
imp 3151 83
= 196 295
imp 3153 83
all 3154
imp 3155 83
imp 2417 200
imp 3156 3157
imp 97 200
imp 278 3159
all 3160
spec 114 54 526
spec 3161 148 3162
spec 3158 1 3163
= 568 148
spec 3150 20 526
= 0 208
refl 148
law 3168
subst 3167 148 970 1524 3169
mp 1403 1425 3019
mp 1402 3171 1520
subst 1238 1243 970 1401 3172
subst 1238 970 148 3170 3173
mp 3165 3166 3174
intro 3175
mp 3152 3164 3176
mp 3138 3177 526
mp 3147 3148 3178
intro 3179
mp 3139 3143 3180
mp 2859 3134 3181
intro 3182
mp 530 2855 3183
intro 3184
mp 533 535 3185
intro 3186
mp 525 526 3187
+ 101 506
= 3189 1
imp 3190 513
= 149 508
imp 3192 83
all 3193
imp 3194 83
* 508 0
+ 3196 20
= 3197 54
imp 3198 83
all 3199
imp 3200 83
imp 3201 83
imp 3195 3202
imp 3203 83
imp 518 3204
imp 3190 171
= 10 508
imp 3207 83
all 3208
imp 3209 83
+ 3196 8
= 3211 1
imp 3212 83
all 3213
imp 3214 83
imp 3215 83
imp 3210 3216
imp 3217 83
imp 518 3218
= 28 101
imp 3220 83
all 3221
imp 3222 83
imp 3223 83
imp 110 83
imp 3225 230
spec 293 8 526
spec 3226 20 3227
+ 1178 20
+ 3229 101
s 3230
+ 3231 0
= 3232 3230
imp 3233 83
all 3234
imp 3235 83
+ 5 8
+ 3237 20
spec 161 3238 526
+ 8 101
+ 3240 54
+ 3241 20
+ 3242 0
= 3243 3230
imp 3244 83
all 3245
imp 3246 83
= 3232 3242
imp 3248 83
all 3249
imp 3250 83
+ 527 101
+ 3252 116
s 3253
+ 3254 0
+ 20 116
+ 3256 54
+ 3257 101
= 3255 3258
imp 3259 83
all 3260
imp 3261 83
+ 3258 0
= 3263 8
imp 3264 83
all 3265
imp 3266 83
= 3255 8
imp 3268 83
all 3269
imp 3270 83
imp 3267 3271
imp 3262 3272
+ 536 116
+ 3274 297
s 3275
+ 3276 0
= 3277 20
imp 3278 83
all 3279
imp 3280 83
= 3277 8
imp 3282 83
all 3283
imp 3284 83
imp 97 3285
imp 3281 3286
all 3287
+ 45 54
+ 3289 8
s 3238
spec 114 3291 526
spec 3288 3290 3292
spec 3273 3238 3293
+ 3291 1
= 3295 3290
spec 3249 1 526
+ 3231 1
= 3298 0
+ 55 649
= 0 3242
= 3242 0
+ 2532 968
+ 969 967
= 3304 649
+ 977 976
= 3306 664
+ 2541 980
+ 55 664
= 3308 3309
imp 3307 3310
imp 762 3311
+ 989 988
= 3313 8
+ 55 989
+ 3315 992
= 3316 691
imp 3314 3317
imp 762 3318
all 3319
+ 1002 1001
= 3321 8
+ 55 1002
+ 3323 1005
= 3324 382
imp 3322 3325
imp 781 3326
all 3327
all 3328
+ 680 718
+ 3330 101
= 3331 8
+ 55 3330
+ 3333 795
= 3334 382
imp 3332 3335
imp 781 3336
all 3337
all 3338
all 3339
spec 811 969 824
spec 3340 967 3341
spec 3329 54 3342
spec 3320 649 3343
spec 3312 0 3344
mp 762 3345 830
+ 648 966
= 3347 648
+ 663 975
= 3349 663
+ 1037 1036
= 3351 765
imp 3350 3352
imp 659 3353
+ 682 987
= 3355 8
+ 1045 1044
= 3357 691
imp 3356 3358
imp 659 3359
all 3360
+ 700 1000
= 3362 8
+ 1054 1053
= 3364 382
imp 3363 3365
imp 696 3366
all 3367
all 3368
+ 51 718
+ 3370 723
= 3371 382
imp 793 3372
imp 696 3373
all 3374
all 3375
all 3376
spec 739 648 751
spec 3377 966 3378
spec 3369 54 3379
spec 3361 648 3380
spec 3354 8 3381
mp 659 3382 757
+ 836 1081
= 3384 836
imp 1342 3385
imp 762 3386
+ 845 1088
= 3388 691
imp 1349 3389
imp 762 3390
all 3391
+ 854 1096
= 3393 382
imp 1357 3394
imp 781 3395
all 3396
all 3397
spec 871 965 872
spec 3398 54 3399
spec 3392 647 3400
spec 3387 20 3401
mp 762 3402 830
mp 1340 3403 1398
mp 3348 3383 3404
mp 3305 3346 3405
= 3289 2532
+ 638 977
= 3241 3408
+ 3408 0
= 3242 3410
imp 340 3411
imp 3409 3412
= 3257 8
= 3258 11
imp 1406 3415
imp 3414 3416
all 3417
+ 101 297
+ 3419 54
= 3420 8
+ 3420 20
= 3422 11
imp 340 3423
imp 3421 3424
all 3425
all 3426
spec 467 3289 526
spec 3427 8 3428
spec 3418 2532 3429
spec 3413 968 3430
= 3241 0
+ 55 1241
+ 3433 1239
+ 1241 653
= 3435 969
+ 1247 666
= 3437 977
+ 55 1247
+ 3439 1250
= 3440 2541
imp 3438 3441
imp 762 3442
+ 1257 685
= 3444 8
+ 55 1257
+ 3446 1260
= 3447 691
imp 3445 3448
imp 762 3449
all 3450
+ 1268 703
= 3452 8
+ 55 1268
+ 3454 1271
= 3455 382
imp 3453 3456
imp 781 3457
all 3458
all 3459
+ 714 1013
+ 680 3461
+ 3462 101
= 3463 8
+ 55 3462
+ 3465 795
= 3466 382
imp 3464 3467
imp 781 3468
all 3469
all 3470
all 3471
spec 811 1241 824
spec 3472 653 3473
spec 3460 54 3474
spec 3451 969 3475
spec 3443 0 3476
mp 762 3477 830
+ 1240 652
= 3479 648
+ 1246 665
= 3481 663
+ 1301 766
= 3483 1037
imp 3482 3484
imp 881 3485
+ 1256 684
= 3487 8
+ 1308 775
= 3489 889
imp 3488 3490
imp 881 3491
all 3492
+ 1267 702
= 3494 8
+ 1316 785
= 3496 382
imp 3495 3497
imp 894 3498
all 3499
all 3500
+ 3461 101
= 3502 8
+ 51 3461
+ 3504 795
= 3505 382
imp 3503 3506
imp 894 3507
all 3508
all 3509
all 3510
spec 915 1240 916
spec 3511 652 3512
spec 3501 1 3513
spec 3493 648 3514
spec 3486 8 3515
mp 881 3516 922
+ 1343 837
= 3518 836
imp 1080 3519
imp 762 3520
+ 1350 846
= 3522 691
imp 1087 3523
imp 762 3524
all 3525
+ 1358 855
= 3527 382
imp 1095 3528
imp 781 3529
all 3530
all 3531
+ 55 1013
+ 3533 795
= 3534 382
imp 1104 3535
imp 781 3536
all 3537
all 3538
all 3539
spec 811 965 824
spec 3540 647 3541
spec 3532 54 3542
spec 3526 647 3543
spec 3521 20 3544
mp 762 3545 830
mp 1078 3546 1148
mp 3480 3517 3547
mp 3436 3478 3548
= 45 3433
+ 638 1247
= 3240 3551
+ 3551 0
= 3241 3553
imp 1427 3554
imp 3552 3555
= 3256 8
= 3257 11
imp 1427 3558
imp 3557 3559
all 3560
= 3419 8
+ 3419 20
= 3563 11
imp 340 3564
imp 3562 3565
all 3566
all 3567
spec 467 45 526
spec 3568 54 3569
spec 3561 3433 3570
spec 3556 1239 3571
= 3240 0
+ 1530 1242
+ 1537 1251
= 3575 3439
imp 2166 3576
imp 762 3577
+ 1545 1261
= 3579 691
imp 2173 3580
imp 762 3581
all 3582
+ 1554 1272
= 3584 382
imp 2181 3585
imp 781 3586
all 3587
all 3588
spec 2567 1241 2568
spec 3589 54 3590
spec 3583 1241 3591
spec 3578 0 3592
mp 762 3593 830
mp 2164 3594 2292
= 3240 2599
imp 1406 3596
imp 2597 3597
= 3256 11
imp 1412 3599
imp 40 3600
all 3601
spec 466 20 2608
spec 3602 1530 3603
spec 3598 1242 3604
mp 1636 3605 1676
mp 1402 3606 1520
subst 3573 3574 3433 3595 3607
mp 3550 3572 3608
mp 1403 3609 1469
subst 3432 3434 2532 3549 3610
mp 3407 3431 3611
mp 1153 3612 1236
subst 3302 3303 3300 3406 3613
refl 3290
law 3615
subst 3301 3290 3300 3614 3616
+ 3300 2161
+ 649 1529
= 3619 649
+ 664 1534
= 3621 664
+ 3309 2167
= 3623 3309
imp 3622 3624
imp 762 3625
+ 683 1542
= 3627 8
+ 55 683
+ 3629 2174
= 3630 691
imp 3628 3631
imp 762 3632
all 3633
+ 701 1551
= 3635 8
+ 55 701
+ 3637 2182
= 3638 382
imp 3636 3639
imp 781 3640
all 3641
all 3642
+ 55 719
+ 3644 795
= 3645 382
imp 721 3646
imp 781 3647
all 3648
all 3649
all 3650
spec 811 649 824
spec 3651 1529 3652
spec 3643 54 3653
spec 3634 649 3654
spec 3626 0 3655
mp 762 3656 830
+ 765 1578
= 3658 765
imp 3350 3659
imp 762 3660
+ 774 1585
= 3662 691
imp 3356 3663
imp 762 3664
all 3665
+ 784 1593
= 3667 382
imp 3363 3668
imp 781 3669
all 3670
all 3671
spec 802 966 825
spec 3672 54 3673
spec 3666 648 3674
spec 3661 8 3675
mp 762 3676 830
mp 3348 3677 3404
mp 3620 3657 3678
= 3291 3300
+ 638 664
= 3231 3681
+ 3681 0
= 3298 3683
imp 2316 3684
imp 3682 3685
= 3254 8
+ 3254 1
= 3688 11
imp 2316 3689
imp 3687 3690
all 3691
= 3276 8
+ 3276 20
= 3694 11
imp 340 3695
imp 3693 3696
all 3697
all 3698
spec 467 3291 526
spec 3699 1 3700
spec 3692 3300 3701
spec 3686 2161 3702
= 3231 0
+ 54 3238
+ 54 3230
= 3706 0
+ 638 1240
+ 55 3708
+ 1239 3709
+ 653 3708
= 3711 649
+ 639 1246
+ 666 3713
= 3714 664
+ 55 3713
+ 1250 3716
= 3717 3309
imp 3715 3718
imp 659 3719
+ 660 1256
+ 685 3721
= 3722 8
+ 55 3721
+ 1260 3724
= 3725 691
imp 3723 3726
imp 659 3727
all 3728
+ 679 1267
+ 703 3730
= 3731 8
+ 55 3730
+ 1271 3733
= 3734 382
imp 3732 3735
imp 696 3736
all 3737
all 3738
spec 1567 3708 1568
spec 3739 54 3740
spec 3729 649 3741
spec 3720 0 3742
mp 659 3743 757
+ 55 1246
+ 766 3745
= 3746 765
imp 1300 3747
imp 659 3748
+ 55 1256
+ 775 3750
= 3751 691
imp 1307 3752
imp 659 3753
all 3754
+ 55 1267
+ 785 3756
= 3757 382
imp 1315 3758
imp 696 3759
all 3760
all 3761
spec 1943 1240 1944
spec 3762 54 3763
spec 3755 648 3764
spec 3749 8 3765
mp 659 3766 757
mp 1298 3767 1399
mp 3712 3744 3768
= 3238 3709
= 3230 0
= 3706 1407
imp 3771 3772
imp 1405 3773
= 3253 0
+ 54 3253
= 3776 11
imp 3775 3777
imp 1411 3778
all 3779
spec 1421 3238 1422
spec 3780 1239 3781
spec 3774 3709 3782
mp 1403 3783 1469
+ 55 967
+ 3785 1242
+ 967 1241
= 3787 3708
+ 976 1247
= 3789 3713
+ 55 976
+ 3791 1251
= 3792 3716
imp 3790 3793
imp 762 3794
+ 988 1257
= 3796 8
+ 55 988
+ 3798 1261
= 3799 691
imp 3797 3800
imp 762 3801
all 3802
+ 1001 1268
= 3804 8
+ 55 1001
+ 3806 1272
= 3807 382
imp 3805 3808
imp 781 3809
all 3810
all 3811
+ 55 1015
+ 3813 795
= 3814 382
imp 1017 3815
imp 781 3816
all 3817
all 3818
all 3819
spec 811 967 824
spec 3820 1241 3821
spec 3812 54 3822
spec 3803 3708 3823
spec 3795 0 3824
mp 762 3825 830
+ 1036 1301
= 3827 3745
imp 2209 3828
imp 762 3829
+ 1044 1308
= 3831 691
imp 2215 3832
imp 762 3833
all 3834
+ 1053 1316
= 3836 382
imp 2222 3837
imp 781 3838
all 3839
all 3840
spec 1070 1240 1071
spec 3841 54 3842
spec 3835 1240 3843
spec 3830 8 3844
mp 762 3845 830
mp 2207 3846 2291
mp 3788 3826 3847
= 3237 3785
+ 638 976
= 3229 3850
+ 3850 0
= 3230 3852
imp 1406 3853
imp 3851 3854
= 3252 8
= 3253 11
imp 1412 3857
imp 3856 3858
all 3859
= 3274 8
+ 3274 20
= 3862 11
imp 340 3863
imp 3861 3864
all 3865
all 3866
spec 467 3237 526
spec 3867 20 3868
spec 3860 3785 3869
spec 3855 1242 3870
= 3229 0
+ 1530 968
+ 1529 967
= 3874 967
+ 1534 976
= 3876 976
+ 1537 980
= 3878 3791
imp 3877 3879
imp 762 3880
+ 1542 988
= 3882 8
+ 1545 992
= 3884 691
imp 3883 3885
imp 762 3886
all 3887
+ 1551 1001
= 3889 8
+ 1554 1005
= 3891 382
imp 3890 3892
imp 781 3893
all 3894
all 3895
spec 2567 967 2568
spec 3896 54 3897
spec 3888 967 3898
spec 3881 0 3899
mp 762 3900 830
+ 1578 1036
= 3902 1036
imp 2749 3903
imp 659 3904
+ 1585 1044
= 3906 691
imp 2755 3907
imp 659 3908
all 3909
+ 1593 1053
= 3911 382
imp 2762 3912
imp 696 3913
all 3914
all 3915
+ 2229 723
= 3917 382
imp 1062 3918
imp 696 3919
all 3920
all 3921
all 3922
spec 739 966 751
spec 3923 966 3924
spec 3916 54 3925
spec 3910 966 3926
spec 3905 8 3927
mp 659 3928 757
mp 2747 3929 2802
mp 3875 3901 3930
= 1178 1644
= 3229 2599
imp 340 3933
imp 3932 3934
= 527 8
= 3252 11
imp 1406 3937
imp 3936 3938
all 3939
+ 536 20
= 3941 11
imp 340 3942
imp 1134 3943
all 3944
all 3945
spec 467 5 526
spec 3946 8 3947
spec 3940 1530 3948
spec 3935 968 3949
mp 2696 3950 2813
mp 1153 3951 1236
subst 3872 3873 3785 3931 3952
mp 3849 3871 3953
mp 1402 3954 1520
subst 3771 3786 3709 3848 3955
mp 3770 3784 3956
subst 3707 3710 3300 3769 3957
spec 469 3238 526
subst 3704 3705 3300 3958 3959
mp 3680 3703 3960
mp 2294 3961 2341
subst 3299 3618 3300 3679 3962
subst 3299 3300 3290 3617 3963
mp 3296 3297 3964
intro 3965
mp 3251 3294 3966
+ 3241 0
= 3968 3229
imp 3969 83
all 3970
imp 3971 83
+ 3257 0
= 3973 3252
imp 3974 83
all 3975
imp 3976 83
+ 3252 8
= 3263 3978
imp 3979 83
all 3980
imp 3981 83
imp 110 3982
imp 3977 3983
+ 3420 0
= 3985 3274
imp 3986 83
all 3987
imp 3988 83
+ 3422 0
+ 3274 8
= 3990 3991
imp 3992 83
all 3993
imp 3994 83
imp 97 3995
imp 3989 3996
all 3997
+ 116 478
+ 3999 54
+ 4000 0
= 4001 101
imp 4002 83
all 4003
imp 4004 83
+ 4000 20
+ 4006 0
= 4007 124
imp 4008 83
all 4009
imp 4010 83
imp 97 4011
imp 4005 4012
all 4013
all 4014
spec 133 3289 526
spec 4015 3237 4016
spec 3998 8 4017
spec 3984 20 4018
+ 3240 0
= 4020 1178
imp 4021 83
all 4022
imp 4023 83
+ 3256 0
= 4025 527
imp 4026 83
all 4027
imp 4028 83
+ 527 8
= 3973 4030
imp 4031 83
all 4032
imp 4033 83
imp 200 4034
imp 4029 4035
+ 3419 0
= 4037 536
imp 4038 83
all 4039
imp 4040 83
+ 3563 0
+ 536 8
= 4042 4043
imp 4044 83
all 4045
imp 4046 83
imp 97 4047
imp 4041 4048
all 4049
+ 3999 0
= 4051 101
imp 4052 83
all 4053
imp 4054 83
+ 3999 20
+ 4056 0
= 4057 124
imp 4058 83
all 4059
imp 4060 83
imp 97 4061
imp 4055 4062
all 4063
all 4064
spec 133 45 526
spec 4065 5 4066
spec 4050 54 4067
spec 4036 8 4068
= 4025 1178
imp 4070 83
all 4071
imp 4072 83
imp 2863 4073
imp 448 4074
spec 2842 20 2844
spec 4075 0 4076
mp 505 4077 526
imp 1406 2863
spec 99 20 526
spec 4079 0 4080
mp 340 4081 526
mp 110 4078 4082
mp 4024 4069 4083
imp 1427 200
spec 99 54 526
spec 4085 8 4086
refl 8
law 4088
subst 380 8 54 526 4089
mp 1411 4087 4090
mp 278 4084 4091
mp 3972 4019 4092
mp 3223 4093 526
mp 3247 3967 4094
mp 3236 3239 4095
intro 4096
mp 3224 3228 4097
intro 4098
+ 508 0
= 4100 54
imp 4101 83
all 4102
imp 4103 83
imp 4104 83
+ 297 506
+ 4106 0
= 4107 8
imp 4108 83
all 4109
imp 4110 83
imp 4111 83
= 10 4106
imp 4113 83
all 4114
imp 4115 83
imp 4112 4116
spec 293 3189 526
spec 4117 54 4118
= 507 54
imp 4120 83
all 4121
imp 4122 83
spec 161 54 526
= 507 4106
imp 4125 83
all 4126
imp 4127 83
= 507 8
imp 4129 83
all 4130
imp 4131 83
imp 4111 4132
imp 4128 4133
= 507 20
imp 4135 83
all 4136
imp 4137 83
imp 97 4132
imp 4138 4139
all 4140
spec 114 506 526
spec 4141 3189 4142
spec 4134 54 4143
= 1837 3189
spec 510 101 526
+ 506 116
= 4147 0
+ 660 506
+ 471 4149
+ 651 4150
+ 51 4151
= 0 508
= 508 0
+ 660 1
+ 471 4155
+ 651 4156
+ 51 4157
+ 471 641
+ 651 4159
+ 51 4160
+ 4158 4161
+ 4157 4160
= 4163 4151
+ 679 1
+ 640 4165
+ 471 4166
+ 640 668
+ 471 4168
+ 4167 4169
+ 679 506
+ 640 4171
+ 471 4172
= 4170 4173
+ 51 4167
+ 51 4169
+ 4175 4176
+ 51 4173
= 4177 4178
imp 4174 4179
imp 881 4180
+ 697 1
+ 661 4182
+ 640 4183
+ 661 1697
+ 640 4185
+ 4184 4186
= 4187 8
+ 51 4184
+ 51 4186
+ 4189 4190
= 4191 889
imp 4188 4192
imp 881 4193
all 4194
+ 714 1
+ 680 4196
+ 661 4197
+ 680 1708
+ 661 4199
+ 4198 4200
= 4201 8
+ 51 4198
+ 51 4200
+ 4203 4204
= 4205 382
imp 4202 4206
imp 894 4207
all 4208
all 4209
* 54 715
+ 4211 1
+ 698 4212
+ 680 4213
+ 4214 101
= 4215 8
+ 51 4214
+ 4217 795
= 4218 382
imp 4216 4219
imp 894 4220
all 4221
all 4222
all 4223
spec 915 4157 916
spec 4224 4160 4225
spec 4210 1 4226
spec 4195 4151 4227
spec 4181 0 4228
mp 881 4229 922
+ 4156 4159
= 4231 4150
+ 4166 4168
= 4233 4172
+ 51 4166
+ 51 4168
+ 4235 4236
+ 51 4172
= 4237 4238
imp 4234 4239
imp 881 4240
+ 4183 4185
= 4242 8
+ 51 4183
+ 51 4185
+ 4244 4245
= 4246 889
imp 4243 4247
imp 881 4248
all 4249
+ 4197 4199
= 4251 8
+ 51 4197
+ 51 4199
+ 4253 4254
= 4255 382
imp 4252 4256
imp 894 4257
all 4258
all 4259
+ 4213 101
= 4261 8
+ 51 4213
+ 4263 795
= 4264 382
imp 4262 4265
imp 894 4266
all 4267
all 4268
all 4269
spec 915 4156 916
spec 4270 4159 4271
spec 4260 1 4272
spec 4250 4150 4273
spec 4241 8 4274
mp 881 4275 922
+ 4155 641
= 4277 4149
+ 4165 668
= 4279 4171
+ 51 4165
+ 51 668
+ 4281 4282
+ 51 4171
= 4283 4284
imp 4280 4285
imp 881 4286
+ 4182 1697
= 4288 8
+ 51 4182
+ 51 1697
+ 4290 4291
= 4292 889
imp 4289 4293
imp 881 4294
all 4295
+ 4196 1708
= 4297 8
+ 51 4196
+ 51 1708
+ 4299 4300
= 4301 382
imp 4298 4302
imp 894 4303
all 4304
all 4305
+ 4212 101
= 4307 8
+ 51 4212
+ 4309 795
= 4310 382
imp 4308 4311
imp 894 4312
all 4313
all 4314
all 4315
spec 915 4155 916
spec 4316 641 4317
spec 4306 1 4318
spec 4296 4149 4319
spec 4287 20 4320
mp 881 4321 922
+ 1 506
= 4323 506
+ 55 1
+ 4325 884
+ 55 506
= 4326 4327
imp 4324 4328
imp 762 4329
= 4323 8
= 4326 691
imp 4331 4332
imp 762 4333
all 4334
= 4326 382
imp 4331 4336
imp 781 4337
all 4338
all 4339
+ 4325 795
= 4341 382
imp 1134 4342
imp 781 4343
all 4344
all 4345
all 4346
spec 811 1 824
spec 4347 506 4348
spec 4340 54 4349
spec 4335 506 4350
spec 4330 101 4351
mp 762 4352 830
spec 6 506 526
mp 4324 4353 4354
mp 4278 4322 4355
mp 4232 4276 4356
mp 4164 4230 4357
= 506 4161
= 101 4158
+ 651 4167
= 116 4361
= 506 0
+ 4361 0
= 508 4364
imp 4363 4365
imp 4362 4366
= 297 8
= 4106 11
imp 4363 4369
imp 4368 4370
all 4371
= 478 8
+ 478 20
= 4374 11
imp 340 4375
imp 4373 4376
all 4377
all 4378
spec 467 101 526
spec 4379 506 4380
spec 4372 4158 4381
spec 4367 4161 4382
= 0 4361
= 4361 0
spec 6 101 526
+ 1 4157
+ 1 4167
= 4388 5
= 4167 0
+ 1 4156
+ 1 4166
= 4392 5
= 4166 0
+ 1 4155
+ 1 4165
= 4396 5
= 4165 0
+ 101 1
add0 101
law 4400
= 4165 2
spec 56 101 526
refl 4155
law 4404
subst 4402 660 101 4403 4405
subst 4398 4399 101 4401 4406
refl 4395
law 4408
subst 4397 4155 101 4407 4409
+ 0 4165
= 4166 4411
refl 4156
law 4413
subst 4412 471 1 1208 4414
subst 4394 4395 536 4410 4415
subst 4394 536 101 4386 4416
refl 4391
law 4418
subst 4393 4156 101 4417 4419
+ 0 4166
= 4167 4421
refl 4157
law 4423
subst 4422 651 1 1504 4424
subst 4390 4391 536 4420 4425
subst 4390 536 101 4386 4426
refl 4387
law 4428
subst 4389 4157 101 4427 4429
+ 0 4167
= 4361 4431
refl 4158
law 4433
subst 4432 51 1 1230 4434
subst 4385 4387 536 4430 4435
subst 4385 536 101 4386 4436
subst 4384 4158 101 4437 4434
mp 4360 4383 4438
= 506 4160
= 506 1428
imp 4363 4441
spec 475 506 1431
spec 4442 4160 4443
= 506 4159
= 506 472
imp 4363 4446
spec 1440 506 1441
spec 4447 4159 4448
= 506 641
= 506 1437
imp 4363 4451
spec 1450 506 1451
spec 4452 641 4453
= 506 506
= 506 1447
imp 4363 4456
spec 1460 506 1461
spec 4457 506 4458
refl 506
law 4460
mp 4455 4459 4461
mp 4450 4454 4462
mp 4445 4449 4463
mp 4440 4444 4464
mp 4359 4439 4465
subst 4154 4162 4152 4358 4466
refl 3189
law 4468
subst 4153 3189 4152 4467 4469
+ 4161 4158
+ 4160 4157
= 4472 4151
+ 4169 4167
= 4474 4173
+ 4176 4175
= 4476 4178
imp 4475 4477
imp 881 4478
+ 4186 4184
= 4480 8
+ 4190 4189
= 4482 889
imp 4481 4483
imp 881 4484
all 4485
+ 4200 4198
= 4487 8
+ 4204 4203
= 4489 382
imp 4488 4490
imp 894 4491
all 4492
all 4493
+ 698 1720
+ 680 4495
+ 4496 101
= 4497 8
+ 51 4496
+ 4499 795
= 4500 382
imp 4498 4501
imp 894 4502
all 4503
all 4504
all 4505
spec 915 4160 916
spec 4506 4157 4507
spec 4494 1 4508
spec 4486 4151 4509
spec 4479 0 4510
mp 881 4511 922
+ 4159 4156
= 4513 4150
+ 4168 4166
= 4515 4172
+ 4236 4235
= 4517 4238
imp 4516 4518
imp 881 4519
+ 4185 4183
= 4521 8
+ 4245 4244
= 4523 889
imp 4522 4524
imp 881 4525
all 4526
+ 4199 4197
= 4528 8
+ 4254 4253
= 4530 382
imp 4529 4531
imp 894 4532
all 4533
all 4534
+ 4495 101
= 4536 8
+ 51 4495
+ 4538 795
= 4539 382
imp 4537 4540
imp 894 4541
all 4542
all 4543
all 4544
spec 915 4159 916
spec 4545 4156 4546
spec 4535 1 4547
spec 4527 4150 4548
spec 4520 8 4549
mp 881 4550 922
+ 641 4155
= 4552 4149
+ 668 4165
= 4554 4171
+ 4282 4281
= 4556 4284
imp 4555 4557
imp 881 4558
+ 1697 4182
= 4560 8
+ 4291 4290
= 4562 889
imp 4561 4563
imp 881 4564
all 4565
+ 1708 4196
= 4567 8
+ 4300 4299
= 4569 382
imp 4568 4570
imp 894 4571
all 4572
all 4573
+ 51 1720
+ 4575 795
= 4576 382
imp 1806 4577
imp 894 4578
all 4579
all 4580
all 4581
spec 915 641 916
spec 4582 4155 4583
spec 4574 1 4584
spec 4566 4149 4585
spec 4559 20 4586
mp 881 4587 922
+ 884 4325
= 4589 4327
imp 1822 4590
imp 659 4591
= 4589 691
imp 1827 4593
imp 659 4594
all 4595
= 4589 382
imp 1827 4597
imp 696 4598
all 4599
all 4600
+ 884 723
= 4602 382
imp 1838 4603
imp 696 4604
all 4605
all 4606
all 4607
spec 739 506 751
spec 4608 1 4609
spec 4601 54 4610
spec 4596 506 4611
spec 4592 101 4612
mp 659 4613 757
mp 1822 4614 1852
mp 4553 4588 4615
mp 4514 4551 4616
mp 4473 4512 4617
+ 651 4169
= 506 4619
+ 4619 0
= 4147 4621
imp 1412 4622
imp 4620 4623
= 506 8
= 297 0
+ 506 297
= 4627 11
imp 4626 4628
imp 4625 4629
all 4630
+ 506 20
= 4632 11
imp 340 4633
imp 4625 4634
all 4635
all 4636
spec 467 506 526
spec 4637 101 4638
spec 4631 4161 4639
spec 4624 4158 4640
+ 1239 1239
+ 653 653
= 4643 4160
+ 666 666
= 4645 4169
+ 1250 1250
= 4647 4176
imp 4646 4648
imp 881 4649
+ 685 685
= 4651 8
+ 1260 1260
= 4653 889
imp 4652 4654
imp 881 4655
all 4656
+ 703 703
= 4658 8
+ 1271 1271
= 4660 382
imp 4659 4661
imp 894 4662
all 4663
all 4664
spec 1290 653 1291
spec 4665 1 4666
spec 4657 4160 4667
spec 4650 0 4668
mp 881 4669 922
+ 652 652
= 4671 4159
+ 665 665
= 4673 4168
+ 766 766
= 4675 4236
imp 4674 4676
imp 881 4677
+ 684 684
= 4679 8
+ 775 775
= 4681 889
imp 4680 4682
imp 881 4683
all 4684
+ 702 702
= 4686 8
+ 785 785
= 4688 382
imp 4687 4689
imp 894 4690
all 4691
all 4692
spec 1332 652 1333
spec 4693 1 4694
spec 4685 4159 4695
spec 4678 8 4696
mp 881 4697 922
+ 837 837
= 4699 4282
imp 835 4700
imp 881 4701
+ 846 846
= 4703 889
imp 844 4704
imp 881 4705
all 4706
+ 855 855
= 4708 382
imp 853 4709
imp 894 4710
all 4711
all 4712
spec 1626 647 1627
spec 4713 1 4714
spec 4707 641 4715
spec 4702 20 4716
mp 881 4717 922
mp 833 4718 933
mp 4672 4698 4719
mp 4644 4670 4720
= 878 1407
imp 1427 4722
imp 1405 4723
= 878 11
imp 1427 4725
imp 1411 4726
all 4727
spec 1421 54 1422
spec 4728 1239 4729
spec 4724 1239 4730
mp 1403 4731 1469
mp 1403 4732 1469
subst 924 4642 4161 4721 4733
spec 469 54 526
subst 4363 878 4161 4734 4735
mp 4359 4641 4736
mp 4360 4737 4438
subst 4148 4471 4152 4618 4738
subst 4148 4152 3189 4470 4739
mp 4145 4146 4740
intro 4741
mp 512 4144 4742
mp 4104 4743 526
mp 4123 4124 4744
intro 4745
mp 4105 4119 4746
mp 512 526 4747
mp 513 4099 4748
intro 4749
imp 3219 83
imp 3206 4751
mp 3219 526 526
intro 4753
intro 4754
mp 4752 526 4755
intro 4756
dne 4757
mp 3219 4750 4758
intro 4759
mp 3206 526 526
intro 4761
intro 4762
mp 4752 526 4763
intro 4764
dne 4765
mp 3206 4760 4766
intro 4767
imp 3205 83
imp 3191 4769
mp 3205 526 526
intro 4771
intro 4772
mp 4770 526 4773
intro 4774
dne 4775
mp 3205 4768 4776
intro 4777
mp 3191 526 526
intro 4779
intro 4780
mp 4770 526 4781
intro 4782
dne 4783
mp 3191 4778 4784
intro 4785
mp 524 3188 4786
intro 4787
intro 4788
imp 3190 2331
+ 3196 1
= 4791 1
imp 4792 83
all 4793
imp 4794 83
imp 4795 83
imp 518 4796
imp 4797 83
imp 518 4798
imp 4799 83
imp 4790 4800
imp 4801 83
imp 4752 83
= 508 1
imp 4804 246
= 196 4106
imp 4806 83
all 4807
imp 4808 83
= 149 4106
imp 4810 83
all 4811
imp 4812 83
* 4106 0
+ 4814 20
= 4815 1
imp 4816 83
all 4817
imp 4818 83
imp 4819 83
imp 4813 4820
imp 4821 83
imp 4809 4822
imp 4823 83
imp 4805 4824
imp 4825 83
imp 4804 171
+ 4814 8
= 4828 1
imp 4829 83
all 4830
imp 4831 83
imp 4832 83
imp 4116 4833
imp 4834 83
imp 4809 4835
imp 4836 83
imp 4827 4837
imp 4838 83
imp 4839 93
imp 4826 4840
= 4106 1
imp 4842 246
+ 478 506
= 196 4844
imp 4845 83
all 4846
imp 4847 83
= 149 4844
imp 4849 83
all 4850
imp 4851 83
* 4844 0
+ 4853 20
= 4854 1
imp 4855 83
all 4856
imp 4857 83
imp 4858 83
imp 4852 4859
imp 4860 83
imp 4848 4861
imp 4862 83
imp 4843 4863
imp 4864 83
imp 4842 171
= 10 4844
imp 4867 83
all 4868
imp 4869 83
+ 4853 8
= 4871 1
imp 4872 83
all 4873
imp 4874 83
imp 4875 83
imp 4870 4876
imp 4877 83
imp 4848 4878
imp 4879 83
imp 4866 4880
imp 4881 83
imp 4882 93
imp 4865 4883
all 4884
= 408 1
imp 4886 83
all 4887
imp 4888 83
imp 4889 83
imp 407 4890
imp 4891 83
imp 251 4892
imp 4893 83
imp 247 4894
imp 4895 83
imp 245 171
= 355 1
imp 4898 83
all 4899
imp 4900 83
imp 4901 83
imp 230 4902
imp 4903 83
imp 251 4904
imp 4905 83
imp 4897 4906
imp 4907 83
imp 4908 93
imp 4896 4909
all 4910
all 4911
spec 424 1 526
spec 4912 3189 4913
spec 4885 0 4914
spec 4841 1 4915
mp 4803 4916 526
intro 2337
mp 4790 526 4918
mp 518 526 526
* 3189 1
+ 4921 1
= 4922 1
spec 4793 1 526
* 508 1
+ 4925 1
= 4926 0
= 4926 2
= 4925 0
+ 54 590
* 4930 1
mul0 4930
law 4932
* 0 1
= 4925 4934
+ 101 878
+ 116 878
= 4937 0
+ 101 54
+ 54 4939
+ 116 54
+ 54 4941
= 4942 196
+ 0 116
= 117 4944
spec 18 101 526
spec 4945 54 4946
refl 4940
law 4948
subst 4943 4939 590 4947 4949
+ 116 196
+ 54 117
= 4951 4952
+ 297 11
+ 8 2435
= 4954 4955
all 4956
spec 37 101 526
spec 4957 54 4958
spec 4953 54 4959
subst 4938 4940 4930 4950 4960
= 508 117
= 0 878
add0 54
law 4964
subst 926 761 54 4965 928
subst 924 925 506 4966 931
refl 878
law 4968
subst 4963 878 506 4967 4969
subst 4962 506 878 4970 4469
subst 4154 4936 4930 4961 4971
refl 4921
law 4973
subst 4935 3189 4930 4972 4974
subst 4929 4931 1 4933 4975
refl 4922
law 4977
subst 4928 4921 1 4976 4978
subst 4927 880 1 1192 4979
mp 4923 4924 4980
intro 4981
mp 4795 4920 4982
intro 4983
intro 4984
mp 4799 4919 4985
intro 4986
mp 4802 4917 4987
intro 4988
mp 519 4789 4989
intro 4990
imp 4839 171
spec 438 3189 526
spec 4992 0 4993
mp 4803 4994 526
mp 171 4991 4995
intro 4996
imp 3190 1454
+ 3196 54
= 4999 54
imp 5000 83
all 5001
imp 5002 83
imp 5003 83
imp 512 5004
imp 5005 83
imp 518 5006
imp 5007 83
imp 4998 5008
imp 5009 83
imp 4770 83
= 20 54
imp 4804 5012
= 318 4106
imp 5014 83
all 5015
imp 5016 83
+ 4814 101
= 5018 54
imp 5019 83
all 5020
imp 5021 83
imp 5022 83
imp 5017 5023
imp 5024 83
imp 4809 5025
imp 5026 83
imp 5013 5027
imp 5028 83
= 0 54
imp 4804 5030
= 4828 54
imp 5032 83
all 5033
imp 5034 83
imp 5035 83
imp 4116 5036
imp 5037 83
imp 4809 5038
imp 5039 83
imp 5031 5040
imp 5041 83
imp 5042 340
imp 5029 5043
imp 4842 513
= 4854 54
imp 5046 83
all 5047
imp 5048 83
imp 5049 83
imp 4852 5050
imp 5051 83
imp 4848 5052
imp 5053 83
imp 5045 5054
imp 5055 83
imp 4842 5030
= 4871 54
imp 5058 83
all 5059
imp 5060 83
imp 5061 83
imp 4870 5062
imp 5063 83
imp 4848 5064
imp 5065 83
imp 5057 5066
imp 5067 83
imp 5068 93
imp 5056 5069
all 5070
imp 245 513
= 408 54
imp 5073 83
all 5074
imp 5075 83
imp 5076 83
imp 407 5077
imp 5078 83
imp 251 5079
imp 5080 83
imp 5072 5081
imp 5082 83
imp 245 5030
= 355 54
imp 5085 83
all 5086
imp 5087 83
imp 5088 83
imp 230 5089
imp 5090 83
imp 251 5091
imp 5092 83
imp 5084 5093
imp 5094 83
imp 5095 93
imp 5083 5096
all 5097
all 5098
spec 424 54 526
spec 5099 3189 5100
spec 5071 8 5101
spec 5044 54 5102
mp 5011 5103 526
intro 1465
mp 4998 526 5105
mp 512 526 526
+ 4921 54
= 5108 54
spec 5001 1 526
+ 4925 54
= 5111 0
+ 0 54
= 5111 5113
refl 5108
law 5115
subst 5114 4921 1 4976 5116
subst 5112 658 54 757 5117
mp 5109 5110 5118
intro 5119
mp 5003 5107 5120
intro 5121
intro 5122
mp 5007 5106 5123
intro 5124
mp 5010 5104 5125
intro 5126
mp 514 4997 5127
intro 5128
imp 4839 505
imp 436 505
all 5131
spec 400 1 526
spec 5132 3189 5133
spec 5130 0 5134
mp 4803 5135 526
mp 505 5129 5136
intro 5137
= 11 54
imp 5139 83
all 5140
imp 5141 83
imp 5042 5142
imp 246 5030
= 382 54
imp 5145 83
all 5146
imp 5147 83
imp 5148 83
imp 291 5149
imp 5150 83
imp 278 5151
imp 5152 83
imp 5144 5153
imp 5154 83
imp 5155 5142
all 5156
spec 400 54 526
spec 5157 3189 5158
spec 5143 8 5159
mp 5011 5160 526
mp 501 5138 5161
intro 5162
intro 5163
intro 5164
gen 5165
gen 5166
gen 5167
gen 5168
intro 5169
* 715 8
+ 5171 297
* 478 8
+ 5173 116
+ 5172 5174
= 5175 0
* 479 0
+ 5177 481
+ 715 478
* 5179 8
+ 297 116
+ 5180 5181
= 5182 0
+ 70 481
+ 137 5181
+ 137 0
= 5185 5186
refl 5184
law 5188
subst 5187 481 8 526 5189
+ 64 5181
= 5182 5191
refl 5178
law 5193
subst 5192 479 20 526 5194
subst 5183 5184 382 5190 5195
* 0 297
* 0 478
+ 101 116
+ 5198 5199
+ 5197 5200
= 0 5182
+ 5197 5198
+ 5203 5199
* 8 478
* 8 715
+ 5205 5206
+ 5207 0
+ 5206 0
+ 5205 5209
= 5208 5210
* 20 715
+ 5212 8
+ 5213 0
+ 5212 11
= 5214 5215
all 5216
spec 26 5197 526
spec 5217 5198 5218
spec 5211 5199 5219
+ 5203 481
+ 5207 5181
= 5222 5208
+ 0 297
= 2435 5224
spec 18 116 526
spec 5225 101 5226
refl 5221
law 5228
subst 5223 481 5199 5227 5229
+ 0 5181
= 5182 5231
= 5180 0
+ 297 478
* 5234 0
+ 478 715
* 5236 8
= 5237 0
+ 485 483
+ 5173 5171
= 5240 0
+ 5197 483
+ 5205 5171
+ 5205 0
= 5243 5244
* 715 0
* 0 715
= 5246 5247
spec 66 478 526
spec 5248 0 5249
refl 5242
law 5251
subst 5245 483 5198 5250 5252
+ 0 5171
= 5240 5254
= 483 5198
spec 66 297 526
spec 5256 0 5257
refl 5239
law 5259
subst 5255 485 5197 5258 5260
subst 5241 5242 5203 5253 5261
* 5236 0
+ 483 5246
= 5263 5264
+ 715 8
* 5266 0
+ 5246 59
= 5267 5268
all 5269
spec 80 297 526
spec 5270 478 5271
spec 5265 0 5272
subst 5238 5239 5203 5262 5273
= 5180 64
+ 715 0
+ 0 715
= 5276 5277
spec 18 478 526
spec 5278 297 5279
refl 5177
law 5281
subst 5275 479 5234 5280 5282
subst 5233 5235 5203 5274 5283
subst 5232 5177 5203 5284 5194
subst 5183 5221 5204 5230 5285
subst 5183 5204 5201 5220 5286
subst 5202 5178 5201 5287 5194
+ 5198 116
+ 5197 101
+ 5289 5290
+ 5206 297
+ 5205 116
+ 5292 5293
= 5294 0
+ 5197 5199
+ 5198 5296
+ 5206 5244
= 5298 5210
v n8
* 20 5300
+ 5301 11
+ 5301 0
+ 8 5303
= 5302 5304
all 5305
spec 37 5198 526
spec 5306 5197 5307
spec 5299 5199 5308
+ 116 5290
+ 5198 5310
+ 297 5293
+ 5206 5312
= 5313 5209
= 5312 0
+ 5197 481
+ 5205 5181
= 5317 5244
refl 5316
law 5319
subst 5318 481 5199 5227 5320
+ 297 5244
+ 5205 2435
= 5322 5323
+ 478 11
+ 478 0
+ 8 5326
= 5325 5327
all 5328
spec 37 116 526
spec 5329 5197 5330
spec 5324 101 5331
subst 5315 5316 5296 5321 5332
refl 5311
law 5334
subst 5314 5310 5296 5333 5335
+ 5292 0
+ 5206 2435
= 5337 5338
+ 5301 8
+ 5340 0
= 5341 5302
all 5342
spec 26 5198 526
spec 5343 116 5344
spec 5339 5290 5345
subst 5295 5311 5297 5336 5346
subst 5295 5297 5201 5309 5347
+ 5289 486
+ 5292 5174
= 5350 5337
= 5174 4944
refl 486
law 5353
subst 5352 485 5197 5258 5354
refl 5349
law 5356
subst 5351 486 5290 5355 5357
+ 0 5174
= 5175 5359
= 5172 5224
refl 484
law 5362
subst 5361 483 5198 5250 5363
refl 487
law 5365
subst 5360 484 5289 5364 5366
subst 5176 5349 5291 5358 5367
subst 5176 5291 5201 5348 5368
subst 5176 5201 5178 5288 5369
subst 5176 5178 382 5196 5370
intro 5371
intro 5372
gen 5373
gen 5374
gen 5375
gen 5376
gen 5377
gen 5378
gen 5379
mp 497 5170 5380
intro 5381
+ 640 8
= 0 5383
= 5383 0
spec 6 0 526
= 5383 16
refl 472
law 5388
subst 5387 471 1 1208 5389
subst 5385 5 0 5386 5390
subst 5384 472 0 5391 5389
subst 340 0 472 5392 526
intro 5393
gen 5394
gen 5395
gen 5396
mp 477 5382 5397
intro 5398
spec 18 0 526
spec 17 54 5400
+ 8 54
= 0 5402
= 5402 0
s 2
s 1184
= 5406 173
refl 5405
law 5408
subst 5407 2 0 1648 5409
addS 0 1
law 5411
subst 5404 5405 173 5410 5412
refl 5113
law 5414
subst 5403 5113 173 5413 5415
subst 941 5113 196 5401 5416
gen 5417
mp 470 5399 5418
intro 5419
= 481 0
+ 8 20
+ 20 101
= 5423 28
refl 5422
law 5425
subst 5424 20 0 526 5426
+ 0 101
= 481 5428
refl 461
law 5430
subst 5429 101 8 526 5431
subst 5421 5422 11 5427 5432
intro 5433
intro 5434
gen 5435
gen 5436
gen 5437
gen 5438
mp 468 5420 5439
intro 5440
imp 184 83
spec 293 0 526
spec 292 8 5443
mp 5442 5444 526
mp 166 526 5445
intro 5446
dne 5447
intro 5448
gen 5449
gen 5450
mp 460 5441 5451
intro 5452
mp 444 526 526
intro 5454
intro 5455
mp 451 526 5456
intro 5457
dne 5458
spec 91 8 526
mp 443 5459 5460
= 0 1178
refl 5
law 5463
subst 5462 5 0 5386 5464
subst 93 5 8 5461 5465
intro 5466
gen 5467
gen 5468
mp 456 5453 5469
intro 5470
imp 246 2331
+ 70 1
= 5473 1
imp 5474 83
all 5475
imp 5476 83
imp 5477 83
imp 278 5478
imp 5479 83
imp 278 5480
imp 5481 83
imp 5472 5482
imp 5483 83
= 101 1
imp 5485 246
= 196 116
imp 5487 83
all 5488
imp 5489 83
= 149 116
imp 5491 83
all 5492
imp 5493 83
* 116 0
+ 5495 20
= 5496 1
imp 5497 83
all 5498
imp 5499 83
imp 5500 83
imp 5494 5501
imp 5502 83
imp 5490 5503
imp 5504 83
imp 5486 5505
imp 5506 83
imp 5485 171
+ 5495 8
= 5509 1
imp 5510 83
all 5511
imp 5512 83
imp 5513 83
imp 255 5514
imp 5515 83
imp 5490 5516
imp 5517 83
imp 5508 5518
imp 5519 83
imp 5520 93
imp 5507 5521
all 5522
spec 4912 8 4913
spec 5523 0 5524
spec 4910 1 5525
mp 436 5526 526
mp 5472 526 4918
mp 278 526 526
* 8 1
+ 5530 1
= 5531 1
spec 5475 1 526
* 20 1
+ 5534 1
= 5535 0
= 5535 2
mul0 8
law 5538
refl 5531
law 5540
subst 5537 5530 1 5539 5541
subst 5536 880 1 1192 5542
mp 5532 5533 5543
intro 5544
mp 5477 5529 5545
intro 5546
intro 5547
mp 5481 5528 5548
intro 5549
mp 5484 5527 5550
intro 5551
gen 5552
gen 5553
mp 439 5471 5554
intro 5555
imp 245 83
= 318 116
imp 5558 83
all 5559
imp 5560 83
imp 5561 410
imp 5562 83
= 5496 297
imp 5564 83
all 5565
imp 5566 83
imp 5567 83
imp 5494 5568
imp 5569 83
= 101 20
imp 322 5565
imp 5572 83
imp 5571 83
imp 93 5574
= 296 297
imp 5576 83
all 5577
imp 5578 83
+ 333 101
= 5580 297
imp 5581 83
imp 5579 5582
imp 5583 83
+ 298 0
= 5585 478
imp 5586 83
all 5587
imp 5588 83
* 297 20
+ 5590 116
= 5591 478
imp 5592 83
imp 5589 5593
imp 5594 83
= 10 478
imp 5596 83
all 5597
imp 5598 83
* 297 8
+ 5600 0
= 5601 478
imp 5602 83
imp 5599 5603
imp 5604 83
imp 1412 83
imp 40 5606
imp 5607 83
imp 5605 5608
imp 5595 5609
+ 2389 0
= 5611 715
imp 5612 83
all 5613
imp 5614 83
* 478 101
+ 5616 297
= 5617 715
imp 5618 83
imp 5615 5619
imp 5620 83
= 10 715
imp 5622 83
all 5623
imp 5624 83
+ 5173 0
= 5626 715
imp 5627 83
imp 5625 5628
imp 5629 83
imp 4626 83
imp 339 5631
imp 5632 83
imp 5630 5633
imp 5621 5634
all 5635
= 318 5300
imp 5637 83
all 5638
imp 5639 83
* 715 116
+ 5641 20
= 5642 5300
imp 5643 83
imp 5640 5644
imp 5645 83
= 10 5300
imp 5647 83
all 5648
imp 5649 83
+ 5171 0
= 5651 5300
imp 5652 83
imp 5650 5653
imp 5654 83
imp 1166 341
imp 5656 83
imp 5655 5657
imp 5646 5658
all 5659
all 5660
v n9
= 318 5662
imp 5663 83
all 5664
imp 5665 83
* 5300 101
+ 5667 20
= 5668 5662
imp 5669 83
imp 5666 5670
imp 5671 83
= 10 5662
imp 5673 83
all 5674
imp 5675 83
* 5300 8
+ 5677 0
= 5678 5662
imp 5679 83
imp 5676 5680
imp 5681 83
imp 5682 343
imp 5672 5683
all 5684
all 5685
all 5686
v n10
= 324 5688
imp 5689 83
imp 322 5690
imp 5691 83
= 334 5688
imp 5693 83
imp 332 5694
imp 5695 83
imp 5696 343
imp 5692 5697
all 5698
all 5699
all 5700
all 5701
spec 350 297 526
spec 5702 116 5703
spec 5687 8 5704
spec 5661 101 5705
spec 5636 0 5706
spec 5610 20 5707
mp 5584 5708 526
mp 5573 5709 526
mp 5571 526 526
intro 5711
intro 5712
mp 5575 5710 5713
intro 5714
dne 5715
intro 5716
mp 322 526 526
mp 5564 5718 526
intro 5719
mp 5573 5717 5720
mp 5571 526 5721
intro 5722
gen 5723
mp 5566 526 5724
intro 5725
dne 5726
intro 5727
mp 5567 526 526
intro 5729
intro 5730
mp 5569 526 5731
intro 5732
dne 5733
mp 5567 5728 5734
intro 5735
mp 5494 526 526
intro 5737
intro 5738
mp 5569 526 5739
intro 5740
dne 5741
mp 5494 5736 5742
intro 5743
= 8 116
imp 5485 5745
imp 5490 5570
imp 5747 83
imp 5746 5748
mp 5747 526 526
intro 5750
intro 5751
mp 5749 526 5752
intro 5753
dne 5754
= 1 101
imp 5756 83
= 5 116
imp 5758 83
all 5759
imp 5760 83
imp 2316 83
imp 5762 200
imp 91 5763
spec 190 1 526
spec 5764 101 5765
spec 91 101 526
mp 5761 5766 5767
subst 171 1 101 526 2337
mp 5485 526 5769
intro 5770
mp 5757 5768 5771
mp 5490 5755 5772
mp 5570 5744 5773
intro 5774
mp 5561 526 526
mp 409 5776 526
intro 5777
mp 5563 5775 5778
mp 40 526 5779
intro 5780
gen 5781
mp 411 526 5782
intro 5783
dne 5784
intro 5785
mp 412 526 526
intro 5787
intro 5788
mp 414 526 5789
intro 5790
dne 5791
mp 412 5786 5792
intro 5793
mp 407 526 526
intro 5795
intro 5796
mp 414 526 5797
intro 5798
dne 5799
mp 407 5794 5800
intro 5801
mp 416 526 526
intro 5803
intro 5804
mp 418 526 5805
intro 5806
dne 5807
= 1 20
imp 5809 83
spec 5764 20 5765
spec 91 20 526
mp 2859 5811 5812
subst 171 1 20 526 2337
mp 245 526 5814
intro 5815
mp 5810 5813 5816
mp 251 5808 5817
mp 415 5802 5818
mp 93 526 5819
intro 5820
mp 353 526 526
intro 5822
intro 5823
mp 365 526 5824
intro 5825
dne 5826
mp 245 5827 526
refl 0
law 5829
subst 453 0 101 5828 5830
mp 403 526 526
intro 5832
intro 5833
mp 418 526 5834
intro 5835
dne 5836
mp 245 5837 526
subst 340 101 0 5831 5838
mp 93 526 5839
intro 5840
mp 5557 5821 5841
intro 5842
dne 5843
intro 5844
intro 5845
gen 5846
gen 5847
gen 5848
gen 5849
mp 425 5556 5850
intro 5851
= 5186 116
imp 5853 83
imp 255 5854
imp 5855 83
imp 5856 83
all 5857
imp 5858 83
imp 251 5859
imp 5860 83
imp 4897 5861
imp 5862 83
imp 5863 83
all 5864
= 231 297
imp 5866 83
imp 230 5867
imp 5868 83
imp 5869 83
all 5870
imp 5871 83
imp 278 5872
imp 5873 83
imp 274 5874
imp 5875 83
imp 5876 83
all 5877
imp 5878 83
spec 286 20 526
spec 5879 8 5880
= 28 116
imp 5882 83
all 5883
imp 5884 83
+ 8 70
= 5886 101
spec 5883 70 526
+ 20 137
= 5889 0
= 136 297
imp 5891 83
imp 332 5892
imp 5893 83
imp 5894 83
all 5895
imp 5896 83
imp 5490 5897
imp 5898 83
imp 5486 5899
imp 5900 83
= 0 116
imp 5485 5902
= 5509 297
imp 5904 83
all 5905
imp 5906 83
imp 5907 83
imp 255 5908
imp 5909 83
imp 5490 5910
imp 5911 83
imp 5903 5912
imp 5913 83
imp 5914 5853
imp 5901 5915
= 116 1
imp 5917 246
= 196 297
imp 5919 83
all 5920
imp 5921 83
+ 5590 0
= 5923 478
imp 5924 83
imp 5599 5925
imp 5926 83
imp 5927 83
all 5928
imp 5929 83
imp 5922 5930
imp 5931 83
imp 5918 5932
imp 5933 83
= 0 297
imp 5917 5935
+ 485 8
= 5937 478
imp 5938 83
all 5939
imp 5940 83
imp 5941 83
imp 332 5942
imp 5943 83
imp 5922 5944
imp 5945 83
imp 5936 5946
imp 5947 83
imp 5948 335
imp 5934 5949
all 5950
= 257 715
imp 5952 83
imp 255 5953
imp 5954 83
imp 5955 83
all 5956
imp 5957 83
imp 251 5958
imp 5959 83
imp 247 5960
imp 5961 83
= 0 478
imp 245 5963
= 355 715
imp 5965 83
all 5966
imp 5967 83
imp 5968 83
imp 230 5969
imp 5970 83
imp 251 5971
imp 5972 83
imp 5964 5973
imp 5974 83
= 231 478
imp 5975 5976
imp 5962 5977
all 5978
all 5979
spec 378 101 526
spec 5980 20 5981
spec 5951 0 5982
spec 5916 8 5983
mp 5863 5984 526
mp 419 5985 526
* 0 20
+ 5987 8
+ 137 20
= 0 5989
= 5989 45
* 0 101
= 354 5992
spec 66 20 526
spec 5993 0 5994
refl 382
law 5996
subst 5991 70 5987 5995 5997
subst 5990 382 5988 5998 5997
+ 8 5987
= 28 45
spec 18 8 526
spec 6001 5987 6002
= 5889 28
refl 5886
law 6005
subst 6004 70 5987 5995 6006
subst 5890 6000 5988 6003 6007
subst 5890 5988 382 5999 6008
subst 5890 382 101 5986 6009
mp 5887 5888 6010
intro 6011
mp 5885 526 6012
intro 6013
gen 6014
mp 5865 5881 6015
intro 6016
dne 6017
intro 6018
gen 6019
gen 6020
gen 6021
mp 401 5852 6022
intro 6023
imp 5485 245
+ 323 0
= 6026 297
imp 6027 83
imp 332 6028
imp 6029 83
imp 6030 83
all 6031
imp 6032 83
imp 5490 6033
imp 6034 83
imp 6025 6035
imp 6036 83
imp 5914 261
imp 6037 6038
imp 5490 6039
imp 5948 338
imp 5934 6041
imp 5922 6042
all 6043
imp 5976 83
imp 230 6045
imp 6046 83
imp 5975 6047
imp 5962 6048
imp 251 6049
all 6050
all 6051
spec 372 101 526
spec 6052 20 6053
spec 6044 8 6054
spec 6040 0 6055
mp 251 6056 5817
mp 268 6057 526
mp 366 6058 526
mp 232 526 526
intro 6060
intro 6061
mp 234 6059 6062
intro 6063
dne 6064
mp 232 526 6065
intro 6066
+ 256 8
= 6068 0
= 6068 16
= 256 0
= 256 5987
refl 69
law 6073
subst 6072 20 1 526 6074
subst 6071 651 1 1504 6075
refl 231
law 6077
subst 6070 69 1 6076 6078
subst 6069 5 0 5386 6079
subst 6069 0 101 5828 6080
mp 232 526 6081
intro 6082
mp 5557 6067 6083
intro 6084
dne 6085
intro 6086
intro 6087
gen 6088
gen 6089
gen 6090
gen 6091
mp 379 6024 6092
intro 6093
mp 265 526 526
intro 6095
intro 6096
mp 267 526 6097
intro 6098
dne 6099
mp 251 6100 526
= 6068 116
imp 6102 83
imp 5494 6103
imp 6104 83
* 297 116
+ 6106 0
= 6107 478
imp 6108 83
imp 5599 6109
imp 6110 83
= 8 20
imp 6112 83
imp 1406 6113
= 149 297
imp 6115 83
all 6116
imp 6117 83
+ 323 8
= 6119 297
imp 6120 83
imp 6118 6121
imp 6122 83
= 318 478
imp 6124 83
all 6125
imp 6126 83
+ 6106 20
= 6128 478
imp 6129 83
imp 6127 6130
imp 6131 83
imp 5605 5657
imp 6132 6133
= 296 715
imp 6135 83
all 6136
imp 6137 83
* 478 297
+ 6139 101
= 6140 715
imp 6141 83
imp 6138 6142
imp 6143 83
imp 1406 83
imp 4368 6145
imp 6146 83
imp 5630 6147
imp 6144 6148
all 6149
* 715 478
+ 6151 20
= 6152 5300
imp 6153 83
imp 5640 6154
imp 6155 83
imp 4373 341
imp 6157 83
imp 5655 6158
imp 6156 6159
all 6160
all 6161
spec 5687 101 5704
spec 6162 8 6163
spec 6150 0 6164
spec 6134 20 6165
mp 6123 6166 526
mp 5573 6167 526
mp 6112 526 526
intro 6169
intro 6170
mp 6114 6168 6171
intro 6172
dne 6173
subst 6111 8 20 6174 526
intro 6175
mp 5573 6176 5720
mp 328 526 6177
intro 6178
gen 6179
mp 5566 526 6180
intro 6181
dne 6182
intro 6183
mp 5567 6184 5734
intro 6185
mp 5494 6186 5742
intro 6187
mp 5490 5755 526
mp 5570 6188 6189
intro 6190
mp 258 526 526
intro 6192
intro 6193
mp 260 526 6194
intro 6195
dne 6196
mp 258 6191 6197
intro 6198
mp 255 526 526
intro 6200
intro 6201
mp 260 526 6202
intro 6203
dne 6204
mp 255 6199 6205
intro 6206
mp 261 6207 526
mp 6105 526 6208
intro 6209
gen 6210
mp 263 6101 6211
intro 6212
dne 6213
intro 6214
intro 6215
intro 6216
gen 6217
gen 6218
gen 6219
gen 6220
mp 373 6094 6221
intro 6222
= 297 173
imp 6224 83
all 6225
spec 201 116 526
spec 3158 116 3163
imp 91 206
spec 155 1 526
spec 6229 20 6230
mp 2859 6231 5812
mp 3152 6228 6232
intro 5718
intro 6234
mp 327 526 6235
intro 6236
dne 6237
mp 322 6233 6238
mp 5922 6227 6239
= 116 20
imp 339 83
imp 6241 6242
imp 6243 83
= 296 9
imp 6245 83
all 6246
imp 6247 83
* 173 116
+ 6249 101
= 6250 478
imp 6251 83
imp 6248 6252
imp 6253 83
* 173 20
+ 6255 8
= 6256 478
imp 6257 83
imp 153 6258
imp 6259 83
= 102 297
imp 6261 83
all 6262
imp 6263 83
= 5326 8
imp 6265 83
all 6266
imp 6267 83
= 11 478
imp 6269 83
all 6270
imp 6271 83
imp 6272 4626
imp 6268 6273
spec 194 116 526
spec 6274 20 6275
= 318 148
imp 6277 83
all 6278
imp 6279 83
* 9 101
+ 6281 20
= 6282 715
+ 58 116
= 6284 715
imp 6285 2867
imp 6283 6286
imp 6280 6287
= 296 208
imp 6289 83
all 6290
imp 6291 83
* 148 8
+ 6293 101
= 6294 5300
* 148 0
+ 6296 297
= 6297 5300
imp 6298 184
imp 6295 6299
imp 6292 6300
all 6301
= 5585 295
imp 6303 83
all 6304
imp 6305 83
* 208 8
+ 6307 116
= 6308 5662
+ 213 20
= 6310 5662
imp 6311 184
imp 6309 6312
imp 6306 6313
all 6314
all 6315
= 304 5688
= 307 5688
imp 6318 184
imp 6317 6319
imp 302 6320
all 6321
all 6322
all 6323
v n11
= 304 6325
= 307 6325
imp 6327 184
imp 6326 6328
imp 302 6329
all 6330
all 6331
all 6332
all 6333
spec 316 478 526
spec 6334 0 6335
spec 6324 8 6336
spec 6316 101 6337
spec 6302 20 6338
spec 6288 116 6339
mp 153 6340 526
mp 6257 6341 526
mp 6251 6342 526
mp 2439 6276 6343
= 5585 148
imp 6345 83
all 6346
imp 6347 83
* 9 297
+ 6349 116
= 6350 715
+ 58 20
= 6352 715
imp 6353 6272
imp 6351 6354
imp 6348 6355
= 5611 208
imp 6357 83
all 6358
imp 6359 83
+ 6293 297
= 6361 5300
+ 6296 101
= 6363 5300
imp 6364 184
imp 6362 6365
imp 6360 6366
all 6367
s 715
+ 6369 0
= 6370 295
imp 6371 83
all 6372
imp 6373 83
+ 6307 478
= 6375 5662
imp 6376 6312
imp 6374 6377
all 6378
all 6379
spec 6324 101 6336
spec 6380 8 6381
spec 6368 116 6382
spec 6356 20 6383
mp 6248 6384 526
mp 6251 6385 526
mp 6257 6386 526
mp 6264 6344 6387
mp 6241 526 6388
+ 6249 8
= 6250 6390
= 4944 45
imp 6392 6241
= 5224 16
imp 6394 4368
all 6395
spec 49 101 526
spec 6396 8 6397
spec 6393 6249 6398
= 6350 0
= 715 0
= 6282 6352
refl 116
law 6403
subst 5935 116 20 6388 6404
refl 6256
law 6406
subst 6402 20 116 6405 6407
= 0 6282
subst 6409 6256 478 526 6407
subst 6401 6256 6390 6408 6410
subst 6400 478 6390 6411 526
mp 6391 6399 6412
mp 339 6389 6413
intro 6414
intro 6415
mp 6257 526 526
intro 6417
intro 6418
mp 6259 526 6419
intro 6420
dne 6421
mp 6257 6416 6422
intro 6423
mp 153 526 526
intro 6425
intro 6426
mp 6259 526 6427
intro 6428
dne 6429
mp 153 6424 6430
intro 6431
= 318 8
imp 6433 83
all 6434
imp 6435 83
+ 5992 20
= 6437 715
imp 6438 83
imp 6436 6439
imp 6440 83
subst 6441 297 173 526 526
mp 6260 6432 6442
intro 6443
mp 6251 526 526
intro 6445
intro 6446
mp 6253 526 6447
intro 6448
dne 6449
mp 6251 6444 6450
intro 6451
mp 6248 526 526
intro 6453
intro 6454
mp 6253 526 6455
intro 6456
dne 6457
mp 6248 6452 6458
intro 6459
= 5585 8
imp 6461 83
all 6462
imp 6463 83
+ 5197 116
= 6465 715
imp 6466 83
imp 6464 6467
imp 6468 83
subst 6469 297 173 526 526
mp 6254 6460 6470
mp 6244 526 6471
intro 6472
gen 6473
mp 6226 6240 6474
intro 6475
dne 6476
intro 6477
intro 6478
gen 6479
gen 6480
gen 6481
gen 6482
gen 6483
gen 6484
mp 351 6223 6485
intro 6486
* 298 20
+ 6488 116
s 6489
+ 6490 0
= 6491 6489
imp 6492 83
all 6493
imp 6494 83
spec 161 304 526
* 298 8
+ 6497 101
+ 6498 0
= 6499 6489
imp 6500 83
all 6501
imp 6502 83
= 6491 6498
imp 6504 83
all 6505
imp 6506 83
* 2389 101
+ 6508 297
s 6509
+ 6510 0
* 2389 20
+ 6512 116
= 6511 6513
imp 6514 83
all 6515
imp 6516 83
+ 6513 0
= 6518 8
imp 6519 83
all 6520
imp 6521 83
= 6511 8
imp 6523 83
all 6524
imp 6525 83
imp 6522 6526
imp 6517 6527
* 6369 116
+ 6529 478
s 6530
+ 6531 0
= 6532 20
imp 6533 83
all 6534
imp 6535 83
= 6532 8
imp 6537 83
all 6538
imp 6539 83
imp 97 6540
imp 6536 6541
all 6542
s 304
spec 114 6544 526
spec 6543 307 6545
spec 6528 304 6546
+ 6488 298
+ 6548 0
= 6549 6498
imp 6550 83
all 6551
imp 6552 83
= 6491 6548
imp 6554 83
all 6555
imp 6556 83
+ 6508 2389
= 6511 6558
imp 6559 83
all 6560
imp 6561 83
+ 6558 0
= 6563 8
imp 6564 83
all 6565
imp 6566 83
imp 6567 6526
imp 6562 6568
+ 303 295
spec 6543 6570 6545
spec 6569 307 6571
+ 6488 295
+ 6573 0
= 6574 6548
imp 6575 83
all 6576
imp 6577 83
= 6491 6573
imp 6579 83
all 6580
imp 6581 83
+ 6508 298
= 6511 6583
imp 6584 83
all 6585
imp 6586 83
+ 6583 0
= 6588 8
imp 6589 83
all 6590
imp 6591 83
imp 6592 6526
imp 6587 6593
+ 303 208
spec 6543 6595 6545
spec 6594 6570 6596
= 6544 6595
= 6490 0
imp 6599 6526
spec 99 6544 526
spec 6600 6595 6601
= 0 6573
addS 303 101
law 6604
refl 6595
law 6606
subst 6603 6595 6544 6605 6607
mp 6598 6602 6608
mp 6582 6597 6609
+ 6488 0
= 6611 6488
imp 6612 83
all 6613
imp 6614 83
+ 6508 0
= 6616 6508
imp 6617 83
all 6618
imp 6619 83
+ 6508 8
= 6588 6621
imp 6622 83
all 6623
imp 6624 83
imp 6464 6625
imp 6620 6626
+ 6529 0
= 6628 6529
imp 6629 83
all 6630
imp 6631 83
+ 6529 20
+ 6633 0
+ 6529 8
= 6634 6635
imp 6636 83
all 6637
imp 6638 83
imp 97 6639
imp 6632 6640
all 6641
s 5300
* 6643 297
+ 6644 0
= 6645 101
imp 6646 83
all 6647
imp 6648 83
+ 6644 20
+ 6650 0
= 6651 124
imp 6652 83
all 6653
imp 6654 83
imp 97 6655
imp 6649 6656
all 6657
all 6658
spec 133 303 526
spec 6659 303 6660
spec 6642 208 6661
spec 6627 295 6662
spec 86 303 526
mp 6615 6663 6664
mp 302 6665 526
mp 6578 6610 6666
mp 6557 6572 6667
+ 6497 0
= 6669 6498
imp 6670 83
all 6671
imp 6672 83
= 6549 6497
imp 6674 83
all 6675
imp 6676 83
= 6563 6512
imp 6678 83
all 6679
imp 6680 83
+ 6512 0
= 6682 8
imp 6683 83
all 6684
imp 6685 83
imp 6686 6567
imp 6681 6687
+ 6529 6369
+ 6689 0
= 6690 20
imp 6691 83
all 6692
imp 6693 83
= 6690 8
imp 6695 83
all 6696
imp 6697 83
imp 97 6698
imp 6694 6699
all 6700
spec 114 6570 526
spec 6701 306 6702
spec 6688 307 6703
* 298 148
+ 6705 0
= 6706 6497
imp 6707 83
all 6708
imp 6709 83
= 6549 6705
imp 6711 83
all 6712
imp 6713 83
* 2389 208
= 6563 6715
imp 6716 83
all 6717
imp 6718 83
+ 6715 0
= 6720 8
imp 6721 83
all 6722
imp 6723 83
imp 6724 6567
imp 6719 6725
* 295 9
spec 6701 6727 6702
spec 6726 306 6728
= 6570 6727
= 6548 0
imp 6731 6567
spec 99 6570 526
spec 6732 6727 6733
= 0 6705
mulS 295 8
law 6736
refl 6727
law 6738
subst 6735 6727 6570 6737 6739
mp 6730 6734 6740
mp 6714 6729 6741
= 5585 298
imp 6743 83
all 6744
imp 6745 83
= 5611 2389
imp 6747 83
all 6748
imp 6749 83
* 2389 8
= 6720 6751
imp 6752 83
all 6753
imp 6754 83
imp 6436 6755
imp 6750 6756
= 6370 6369
imp 6758 83
all 6759
imp 6760 83
* 6369 20
+ 6762 0
* 6369 8
= 6763 6764
imp 6765 83
all 6766
imp 6767 83
imp 97 6768
imp 6761 6769
all 6770
+ 6643 0
= 6772 101
imp 6773 83
all 6774
imp 6775 83
* 6643 20
+ 6777 0
= 6778 137
imp 6779 83
all 6780
imp 6781 83
imp 97 6782
imp 6776 6783
all 6784
all 6785
spec 146 295 526
spec 6786 295 6787
spec 6771 9 6788
spec 6757 0 6789
spec 86 295 526
mp 6746 6790 6791
mp 166 6792 526
mp 6710 6742 6793
mp 6677 6704 6794
= 307 307
spec 6671 20 526
refl 307
law 6798
mp 6796 6797 6799
intro 6800
mp 6673 6795 6801
mp 6553 6668 6802
mp 6507 6547 6803
= 307 304
= 6498 0
imp 6806 6522
spec 99 307 526
spec 6807 304 6808
= 0 6489
refl 304
law 6811
subst 6810 304 297 526 6812
subst 6806 297 304 6813 526
mp 6805 6809 6814
mp 6503 6804 6815
mp 6495 6496 6816
intro 6817
mp 166 6818 5445
intro 6819
dne 6820
intro 6821
intro 6822
intro 6823
gen 6824
gen 6825
gen 6826
gen 6827
gen 6828
gen 6829
mp 317 6487 6830
intro 6831
imp 453 83
spec 190 0 526
spec 189 8 6834
imp 3225 397
spec 186 8 526
spec 6836 0 6837
mp 180 6838 526
mp 184 6835 6839
imp 340 110
spec 99 8 526
spec 6841 0 6842
subst 453 0 8 526 5830
mp 93 6843 6844
mp 97 526 6845
intro 6846
mp 6833 6840 6847
intro 6848
gen 6849
gen 6850
mp 294 6832 6851
intro 6852
= 231 116
imp 6854 83
imp 230 6855
imp 6856 83
imp 6857 83
all 6858
imp 6859 83
imp 6860 83
all 6861
imp 6862 83
imp 200 6863
spec 243 8 526
spec 6864 0 6865
spec 5764 0 5765
spec 91 0 526
mp 91 6867 6868
subst 171 1 0 526 2337
mp 171 526 6870
intro 6871
mp 5762 6869 6872
mp 200 6866 6873
imp 5865 83
imp 338 83
all 6876
imp 6877 83
imp 5490 6878
imp 6879 83
imp 5508 6880
imp 6881 83
imp 6882 83
all 6883
imp 6884 83
spec 6883 8 526
imp 261 6037
imp 338 5934
all 6888
imp 6047 5962
all 6890
all 6891
spec 272 101 526
spec 6892 20 6893
spec 6889 8 6894
spec 6887 0 6895
mp 235 6896 526
mp 268 6886 6897
intro 6898
mp 6885 526 6899
intro 6900
gen 6901
mp 237 526 6902
intro 6903
dne 6904
mp 6875 526 6905
intro 6906
gen 6907
mp 240 6874 6908
intro 6909
dne 6910
mp 285 526 6911
intro 6912
imp 171 2331
+ 5530 0
= 6915 20
imp 6916 83
imp 291 6917
imp 6918 83
imp 6919 83
all 6920
imp 6921 83
imp 200 6922
imp 6923 83
imp 6914 6924
imp 6925 83
spec 283 1 526
mp 6914 526 4918
imp 200 5762
spec 169 1 526
spec 6929 0 6930
mp 200 6931 526
subst 453 0 1 526 5830
mp 2316 6932 6933
intro 6934
dne 6935
intro 6936
mp 6923 6928 6937
intro 6938
mp 6926 6927 6939
intro 6940
mp 285 526 6941
intro 6942
mp 172 6913 6943
intro 6944
dne 6945
gen 6946
gen 6947
mp 287 6853 6948
intro 6949
spec 6929 20 6930
= 196 148
imp 6952 83
all 6953
imp 6954 83
imp 166 200
imp 6955 6956
spec 3161 173 3162
spec 6957 20 6958
spec 6229 0 6230
mp 91 6960 6868
mp 206 6959 6961
mp 230 526 526
intro 6963
intro 6964
mp 234 526 6965
intro 6966
dne 6967
mp 230 6962 6968
mp 251 6951 6969
refl 20
law 6971
subst 352 20 1 526 6972
mp 5809 6970 6973
intro 6974
dne 6975
intro 6976
mp 247 526 6977
spec 262 0 526
mp 235 6979 526
intro 6980
intro 6981
mp 265 6978 6982
intro 6983
intro 6984
gen 6985
gen 6986
gen 6987
gen 6988
mp 273 6950 6989
intro 6990
spec 201 0 526
mp 200 6992 526
imp 5859 83
all 6994
imp 6995 83
imp 5872 83
all 6997
imp 6998 83
subst 380 8 173 526 4089
= 10 148
imp 7001 83
all 7002
imp 7003 83
+ 6296 8
= 7005 116
imp 7006 83
all 7007
imp 7008 83
imp 7009 83
imp 7004 7010
imp 7011 83
imp 7012 83
all 7013
spec 225 0 526
spec 224 20 7015
= 10 295
imp 7017 83
all 7018
imp 7019 83
+ 6307 0
= 7021 297
imp 7022 83
imp 7020 7023
imp 7024 83
imp 7025 83
all 7026
imp 7027 83
imp 7028 83
all 7029
imp 7030 83
= 10 298
imp 7032 83
all 7033
imp 7034 83
+ 303 0
= 7036 478
imp 7037 83
imp 7035 7038
imp 7039 83
imp 7040 83
all 7041
imp 7042 83
imp 7043 83
all 7044
imp 7045 83
spec 7044 0 526
= 149 208
imp 7048 83
all 7049
imp 7050 83
imp 7051 7007
imp 7052 83
spec 7026 8 526
mp 7051 526 526
mp 7006 7055 526
intro 7056
mp 7053 7054 7057
intro 7058
mp 7028 7047 7059
intro 7060
mp 7046 526 7061
intro 7062
gen 7063
mp 7008 526 7064
intro 7065
dne 7066
intro 7067
mp 7009 526 526
intro 7069
intro 7070
mp 7011 526 7071
intro 7072
dne 7073
mp 7009 7068 7074
intro 7075
mp 7004 526 526
intro 7077
intro 7078
mp 7011 526 7079
intro 7080
dne 7081
mp 7004 7076 7082
intro 7083
mp 7012 7084 526
mp 7031 526 7085
intro 7086
gen 7087
mp 7014 7016 7088
intro 7089
dne 7090
subst 6999 173 8 7000 7091
mp 6996 526 7092
intro 7093
gen 7094
mp 176 6993 7095
intro 7096
dne 7097
intro 7098
gen 7099
gen 7100
mp 244 6991 7101
intro 7102
= 214 148
imp 7104 83
all 7105
imp 7106 83
imp 7107 83
imp 212 7108
imp 7109 83
imp 7110 83
all 7111
imp 7112 83
imp 224 7113
all 7114
= 7005 1
imp 7116 83
all 7117
imp 7118 83
imp 7119 83
imp 7004 7120
imp 7121 83
imp 7122 83
all 7123
imp 7124 83
ind 224
+ 58 1
= 7127 1
imp 7128 83
all 7129
imp 7130 83
imp 7131 83
imp 206 7132
imp 7133 83
spec 7123 1 526
spec 206 0 526
mp 206 526 7136
* 173 1
+ 7138 1
= 7139 1
spec 7129 1 526
* 9 1
+ 7142 1
= 7143 0
mul0 173
law 7145
add0 7138
law 7147
subst 7144 7138 1 7146 7148
mp 7140 7141 7149
intro 7150
mp 7131 7137 7151
intro 7152
mp 7134 7135 7153
intro 7154
mp 7125 7126 7155
+ 306 8
= 7157 208
imp 7158 83
all 7159
imp 7160 83
imp 7161 83
imp 7020 7162
imp 7163 83
imp 7164 83
all 7165
imp 7166 83
mp 218 526 526
intro 7168
intro 7169
mp 220 526 7170
intro 7171
dne 7172
* 298 0
+ 7174 8
= 7175 295
imp 7176 83
all 7177
imp 7178 83
imp 7179 83
imp 7035 7180
imp 7181 83
imp 7182 83
all 7183
imp 7184 83
= 9 208
imp 7186 83
s 148
+ 7188 0
= 7189 295
imp 7190 83
all 7191
imp 7192 83
+ 306 148
= 7194 208
imp 7195 83
all 7196
imp 7197 83
imp 7198 83
imp 7193 7199
imp 7200 83
spec 7183 9 526
= 149 295
imp 7203 83
all 7204
imp 7205 83
imp 947 83
s 208
+ 7208 0
= 7209 8
imp 7210 83
all 7211
imp 7212 83
imp 7207 7213
imp 6436 7214
spec 190 9 526
spec 7215 208 7216
mp 7206 7217 526
mp 7187 7218 526
mp 7193 526 7219
+ 213 9
= 7221 148
spec 7196 0 526
+ 303 148
= 7224 0
s 214
+ 303 20
s 7227
= 7228 173
refl 7226
law 7230
subst 7229 214 20 526 7231
addS 213 8
law 7233
subst 7225 7226 148 7232 7234
mp 7222 7223 7235
intro 7236
mp 7198 7220 7237
intro 7238
mp 7201 7202 7239
intro 7240
mp 7185 526 7241
intro 7242
+ 306 1
= 7244 208
imp 7245 83
all 7246
imp 7247 83
imp 7248 83
imp 3156 7249
imp 7250 83
spec 7183 1 526
spec 206 101 526
mp 3156 526 7253
* 208 173
+ 7255 1
= 7256 148
spec 7246 173 526
+ 6727 1
= 7259 0
+ 213 208
= 6570 0
+ 64 0
+ 64 148
= 7263 7264
= 0 295
= 0 148
refl 9
law 7268
subst 7267 9 208 526 7269
refl 208
law 7271
subst 7266 208 9 7270 7272
+ 58 9
refl 7274
law 7275
subst 7265 9 208 7273 7276
subst 7262 7221 148 7235 7277
mulS 208 0
law 7279
add0 7255
law 7281
subst 7260 7255 7261 7280 7282
subst 7260 7261 148 7278 7283
mp 7257 7258 7284
intro 7285
mp 7248 7254 7286
intro 7287
mp 7251 7252 7288
intro 7289
mp 7185 526 7290
intro 7291
mp 7187 7243 7292
intro 7293
dne 7294
mp 7185 526 7295
intro 7296
gen 7297
mp 217 7173 7298
intro 7299
dne 7300
intro 7301
mp 212 526 526
intro 7303
intro 7304
mp 220 526 7305
intro 7306
dne 7307
mp 212 7302 7308
mp 7167 526 7309
intro 7310
gen 7311
mp 223 526 7312
intro 7313
dne 7314
intro 7315
gen 7316
mp 7115 7156 7317
gen 7318
mp 226 7103 7319
intro 7320
gen 6961
mp 207 7321 7322
intro 7323
spec 178 0 526
mp 172 7325 6935
intro 7326
gen 7327
mp 202 7324 7328
intro 7329
= 149 20
imp 7331 83
all 7332
imp 7333 83
spec 161 8 526
imp 97 6436
imp 523 7336
= 296 20
imp 7338 83
all 7339
imp 7340 83
imp 97 2417
imp 7341 7342
all 7343
spec 114 9 526
spec 7344 0 7345
spec 7337 8 7346
imp 341 6436
imp 110 7348
spec 190 8 526
spec 7349 0 7350
mp 97 7351 526
mp 167 7352 526
mp 166 7347 7353
mp 184 7354 526
mp 7334 7335 7355
intro 7356
dne 7357
intro 7358
intro 7359
gen 7360
gen 7361
mp 195 7330 7362
intro 7363
mp 172 7325 526
= 296 101
imp 7366 83
all 7367
imp 7368 83
spec 7367 0 526
+ 295 8
= 7371 0
= 0 122
refl 124
law 7374
subst 7373 124 20 526 7375
subst 352 20 124 7376 6972
= 7371 117
+ 54 5428
+ 101 173
+ 116 9
= 0 7381
= 7381 0
+ 101 196
+ 116 576
= 7385 0
+ 54 102
+ 116 8
+ 54 7388
= 7389 196
spec 4945 0 4946
refl 7387
law 7392
subst 7390 102 5428 7391 7393
spec 4953 0 4959
subst 7386 7387 7379 7394 7395
= 7381 117
refl 7380
law 7398
subst 7397 173 196 5417 7399
subst 7383 7384 7379 7396 7400
subst 7382 7380 7379 7401 7399
+ 590 0
= 2381 0
+ 611 0
= 7405 4952
+ 576 0
+ 54 11
= 7407 7408
all 7409
spec 26 54 526
spec 7410 101 7411
spec 7406 0 7412
subst 7404 7387 7379 7394 7413
= 7371 16
= 0 4941
= 4941 0
s 4399
+ 116 1
s 7419
= 7420 173
refl 7418
law 7422
subst 7421 4399 101 4401 7423
addS 101 1
law 7425
subst 7417 7418 208 7424 7426
refl 4939
law 7428
subst 7416 4939 208 7427 7429
subst 1161 4939 590 4947 7430
refl 318
law 7432
subst 7415 208 590 7431 7433
subst 7372 7403 7379 7414 7434
subst 7372 7379 7380 7402 7435
subst 7378 173 8 7000 7436
subst 7372 124 20 7377 7437
mp 520 7370 7438
intro 7439
mp 7369 526 7440
intro 7441
gen 7442
mp 176 7365 7443
intro 7444
dne 7445
mp 523 526 7446
intro 7447
= 101 102
= 0 4399
refl 1483
law 7451
subst 7450 1483 20 1485 7452
subst 7449 1 0 6933 7453
subst 1406 28 8 526 7454
mp 40 526 7455
intro 7456
dne 7457
mp 523 526 7458
intro 7459
mp 172 7448 7460
intro 7461
dne 7462
mp 523 526 7463
intro 7464
gen 7465
mp 96 526 7466
intro 7467
dne 7468
intro 7469
intro 7470
gen 7471
gen 7472
mp 191 7364 7473
intro 7474
= 11 148
imp 7476 83
all 7477
imp 7478 83
imp 457 7479
all 7480
imp 186 7481
all 7482
imp 91 83
imp 7484 505
all 7485
ind 186
mp 91 526 6868
intro 7488
dne 7489
intro 7490
gen 7491
mp 7486 7487 7492
= 28 208
imp 7494 83
all 7495
imp 7496 83
= 11 295
imp 7498 83
all 7499
imp 7500 83
spec 155 0 526
spec 154 20 7502
imp 2863 83
imp 7504 2867
spec 7505 0 526
imp 2863 6248
spec 155 20 526
spec 7507 0 7508
mp 110 7509 526
subst 2417 173 8 7000 7510
mp 523 526 7511
intro 7512
mp 3225 7506 7513
mp 397 7503 7514
subst 7501 173 8 7000 7515
mp 7497 526 7516
intro 7517
gen 7518
mp 176 7365 7519
intro 7520
dne 7521
mp 7479 526 7522
intro 7523
= 11 208
imp 7525 83
all 7526
imp 7527 83
spec 91 9 526
subst 7528 1 0 6933 7529
mp 7479 526 7530
intro 7531
mp 172 7524 7532
intro 7533
dne 7534
intro 7535
gen 7536
intro 7537
gen 7538
mp 7483 7493 7539
mp 187 7475 7540
intro 7541
= 173 1
imp 7543 83
= 9 173
imp 7545 83
all 7546
imp 7547 83
imp 7544 7548
imp 178 7549
all 7550
imp 2331 83
= 1 173
imp 7553 83
all 7554
imp 7555 83
imp 7552 7556
ind 178
mp 2331 526 2337
intro 7559
dne 7560
intro 7561
mp 7557 7558 7562
= 173 173
spec 7546 0 526
refl 173
law 7566
mp 7564 7565 7567
intro 7568
intro 7569
intro 7570
gen 7571
mp 7551 7563 7572
mp 179 7542 7573
intro 7574
mp 166 7347 526
spec 99 0 526
spec 98 8 7577
subst 380 8 0 526 4089
mp 453 7578 7579
mp 184 7576 7580
mp 7334 7335 7581
intro 7582
intro 7583
gen 7584
gen 7585
mp 170 7575 7586
intro 7587
nz 0
law 7589
+ 8 173
= 7591 1184
+ 0 9
= 7593 2
= 9 1
imp 7594 7595
+ 0 148
= 7597 16
= 148 8
imp 7598 7599
all 7600
spec 49 173 526
spec 7601 1 7602
spec 7596 8 7603
+ 20 9
= 7605 0
+ 148 8
= 7607 0
= 0 1483
refl 1184
law 7610
subst 7609 1184 8 1186 7611
subst 7608 8 1184 7612 526
+ 54 16
= 0 7607
+ 568 8
= 7616 0
+ 54 21
= 7618 196
spec 6001 0 6002
refl 7408
law 7621
subst 7619 11 16 7620 7622
+ 568 0
+ 54 28
= 7624 7625
spec 7410 8 7411
spec 7626 0 7627
subst 7617 7408 7614 7623 7628
= 7607 16
spec 6001 54 6002
+ 20 54
= 0 7632
= 7632 0
s 1483
= 7635 173
refl 5406
law 7637
subst 7636 1184 8 1186 7638
addS 8 1
law 7640
subst 7634 5406 9 7639 7641
refl 5402
law 7643
subst 7633 5402 9 7642 7644
subst 947 5402 576 7631 7645
refl 10
law 7647
subst 7630 9 576 7646 7648
subst 7608 7407 7614 7629 7649
subst 7615 10 7614 7650 7648
+ 8 196
+ 20 576
= 7653 0
+ 20 196
= 7655 7625
+ 101 11
+ 8 102
= 7657 7658
all 7659
spec 37 8 526
spec 7660 54 7661
spec 7656 0 7662
subst 7654 7408 7614 7623 7663
= 7605 28
refl 7591
law 7666
subst 7665 173 196 5417 7667
subst 7606 7652 7614 7664 7668
subst 7606 7614 10 7651 7669
subst 7606 10 1184 7613 7670
mp 7592 7604 7671
mp 7543 7590 7672
mp 83 526 7673
intro 7674
gen 7675
mp 159 526 7676
intro 7677
dne 7678
intro 7679
gen 7680
mp 162 7588 7681
intro 7682
spec 6278 0 526
+ 208 8
= 7685 173
= 0 124
refl 28
law 7688
subst 7687 28 8 526 7689
subst 380 8 28 7690 4089
= 7685 0
+ 54 45
s 28
s 124
= 0 7695
= 7695 0
+ 0 568
= 7652 7408
spec 37 0 526
spec 36 54 7700
spec 7699 20 7701
+ 0 7632
+ 8 4939
= 7704 11
= 102 5428
spec 18 20 526
spec 7706 54 7707
refl 7703
law 7709
subst 7705 7632 568 7708 7710
= 4020 7658
spec 26 0 526
spec 25 20 7713
spec 7712 54 7714
subst 3432 7703 7698 7711 7715
subst 3432 7698 7693 7702 7716
s 45
= 0 3241
+ 45 1
s 7720
+ 3240 1
s 7722
= 7723 173
add0 45
law 7725
refl 7721
law 7727
subst 7724 7720 45 7726 7728
addS 45 1
law 7730
subst 3432 7721 7718 7729 7731
refl 3289
law 7733
subst 7719 3289 7718 7732 7734
= 7695 173
spec 7706 0 7707
refl 7694
law 7738
subst 7736 28 45 7737 7739
subst 7697 7718 3289 7735 7740
subst 7697 3289 7693 7717 7741
subst 7696 7694 7693 7742 7739
= 2368 0
+ 54 124
= 7745 196
refl 7625
law 7747
subst 7746 28 45 7737 7748
= 7403 7387
spec 7410 20 7411
spec 7750 0 7751
subst 7744 7625 7693 7749 7752
= 7685 16
= 0 4939
= 4939 0
= 7418 173
refl 7635
law 7758
subst 7757 1483 20 1485 7759
addS 20 1
law 7761
subst 7756 7635 148 7760 7762
refl 7632
law 7764
subst 7755 7632 148 7763 7765
subst 1156 7632 568 7708 7766
refl 149
law 7768
subst 7754 148 568 7767 7769
subst 7692 7624 7693 7753 7770
subst 7692 7693 7694 7743 7771
subst 7686 28 8 7691 7772
mp 150 7684 7773
intro 7774
mp 6280 526 7775
intro 7776
gen 7777
mp 96 526 7778
intro 7779
dne 7780
intro 7781
gen 7782
gen 7783
mp 156 7683 7784
intro 7785
* 297 101
+ 7787 0
= 7788 135
imp 7789 83
all 7790
imp 7791 83
* 478 116
+ 7793 0
= 7794 7787
imp 7795 83
all 7796
imp 7797 83
* 8 101
+ 7799 5495
+ 7787 7800
= 7801 135
spec 7796 7800 526
* 20 116
+ 7804 64
+ 7793 7805
= 7806 5992
+ 297 8
= 0 4374
refl 7808
law 7810
subst 7809 7808 116 526 7811
subst 5935 116 7808 7812 6404
* 4374 8
+ 7804 7814
+ 7793 7815
* 4374 0
= 7816 7817
= 0 7388
refl 102
law 7820
subst 7819 102 20 526 7821
subst 352 20 102 7822 6972
= 7816 0
* 101 297
+ 7799 7825
+ 5197 7826
+ 64 7827
* 7808 102
* 4374 7388
= 0 7830
= 7830 0
+ 8 297
* 7833 5428
+ 20 478
+ 8 116
* 7835 7836
= 7837 0
+ 64 7799
+ 5197 7825
+ 7839 7840
* 8 20
+ 7842 7804
* 116 478
+ 5205 7844
+ 7843 7845
= 7846 0
+ 7799 7840
+ 64 7848
+ 7804 7845
+ 7842 7850
+ 7842 0
= 7851 7852
+ 7804 5244
+ 7804 0
+ 5205 7855
= 7854 7856
+ 7825 11
+ 7825 0
+ 8 7859
= 7858 7860
all 7861
spec 37 7799 526
spec 7862 5197 7863
spec 7857 7825 7864
refl 7849
law 7866
subst 7853 7848 7827 7865 7867
+ 7843 0
+ 7842 7855
= 7869 7870
* 20 101
+ 7872 8
+ 7873 0
+ 7872 11
= 7874 7875
all 7876
spec 26 64 526
spec 7877 7799 7878
spec 7871 7840 7879
subst 7847 7849 7828 7868 7880
* 8 5428
* 297 5428
+ 7882 7883
* 20 7836
* 478 7836
+ 7885 7886
= 7887 0
+ 7839 7883
+ 7843 7886
= 7890 7869
= 7886 0
+ 485 7787
+ 5173 7793
= 7894 0
+ 5197 7787
+ 5205 7793
= 7897 5244
spec 5256 101 5257
refl 7896
law 7900
subst 7898 7787 7825 7899 7901
+ 0 7793
= 7894 7903
refl 7893
law 7905
subst 7904 485 5197 5258 7906
subst 7895 7896 7840 7902 7907
* 478 11
+ 5173 483
= 7909 7910
* 715 11
+ 5171 5246
= 7912 7913
all 7914
spec 74 297 526
spec 7915 0 7916
spec 7911 101 7917
subst 7892 7893 7840 7908 7918
refl 7889
law 7920
subst 7891 7883 7840 7919 7921
+ 0 7886
= 7887 7923
= 7885 0
+ 59 7799
+ 69 7804
+ 0 7804
= 7927 7928
= 70 5987
spec 66 8 526
spec 7930 0 7931
refl 7926
law 7933
subst 7929 59 64 7932 7934
* 101 11
+ 137 354
= 7936 7937
all 7938
spec 74 8 526
spec 7939 0 7940
spec 72 101 7941
subst 7925 7926 7839 7935 7942
refl 7884
law 7944
subst 7924 7882 7839 7943 7945
subst 7888 7889 7841 7922 7946
* 7835 0
+ 70 483
= 7948 7949
* 124 0
+ 354 59
= 7951 7952
all 7953
spec 80 8 526
spec 7954 297 7955
spec 7950 5428 7956
subst 7838 7884 7841 7947 7957
subst 7838 7841 7828 7881 7958
* 7833 102
* 7835 7388
= 7961 7948
refl 7960
law 7963
subst 7962 102 5428 7391 7964
* 0 7388
= 7830 7966
+ 0 478
= 5326 7968
spec 18 297 526
spec 7969 8 7970
refl 7829
law 7972
subst 7967 7808 7833 7971 7973
subst 7832 7960 7834 7965 7974
subst 7832 7834 7828 7959 7975
subst 7831 7829 7828 7976 7973
+ 5197 7799
+ 64 7978
+ 7825 7979
+ 5205 7804
+ 7842 7981
+ 7844 7982
= 7983 0
+ 7825 7978
+ 64 7985
+ 7844 7981
+ 7842 7987
= 7988 7852
= 7987 0
+ 7825 7799
+ 5197 7991
+ 7844 7804
+ 5205 7993
= 7994 5244
+ 7844 0
+ 0 7844
= 7996 7997
spec 18 7825 526
spec 7998 7799 7999
refl 7992
law 8001
subst 7995 7991 7826 8000 8002
+ 7844 5244
+ 5205 7996
= 8004 8005
* 297 715
+ 8007 11
+ 8007 0
+ 8 8009
= 8008 8010
all 8011
spec 37 7825 526
spec 8012 5197 8013
spec 8006 7799 8014
subst 7990 7992 7827 8003 8015
refl 7986
law 8017
subst 7989 7985 7827 8016 8018
+ 7844 7852
+ 7842 7996
= 8020 8021
spec 8012 64 8013
spec 8022 7978 8023
subst 7984 7986 7828 8019 8024
* 7808 0
+ 7799 8026
+ 7825 8027
+ 7844 7815
= 8029 7996
= 7815 0
+ 64 5197
+ 7799 8032
+ 7842 5205
+ 7804 8034
= 8035 0
+ 7799 5197
+ 64 8037
+ 7804 5205
+ 7842 8039
= 8040 7852
= 7855 7928
spec 18 7799 526
spec 8042 5197 8043
refl 8038
law 8045
subst 8041 8037 7978 8044 8046
+ 7804 7852
= 8048 7870
spec 7862 64 7863
spec 8049 5197 8050
subst 8036 8038 7979 8047 8051
= 7815 7855
= 7814 0
* 7833 0
* 7835 8
= 8056 0
+ 59 485
+ 69 5173
= 8059 0
+ 64 485
+ 7842 5173
= 8062 7852
refl 8061
law 8064
subst 8063 485 5197 5258 8065
+ 0 5173
= 8059 8067
refl 8058
law 8069
subst 8068 59 64 7932 8070
subst 8060 8061 8032 8066 8071
spec 7950 0 7956
subst 8057 8058 8032 8072 8073
= 7814 64
refl 8026
law 8076
subst 8075 7808 7833 7971 8077
subst 8054 8055 8032 8074 8078
refl 8027
law 8080
subst 8053 8026 8032 8079 8081
subst 8031 8033 7979 8052 8082
refl 8028
law 8084
subst 8030 8027 7979 8083 8085
+ 0 7815
= 7816 8087
+ 7787 8027
refl 8089
law 8090
subst 8088 7787 7825 7899 8091
subst 7824 8028 7980 8086 8092
subst 7824 7980 7828 8025 8093
subst 7824 7828 7829 7977 8094
subst 7818 102 20 7823 8095
subst 7807 7808 116 7813 8096
mp 7802 7803 8097
intro 8098
mp 7798 526 8099
intro 8100
gen 8101
mp 105 526 8102
intro 8103
dne 8104
mp 7792 526 8105
intro 8106
gen 8107
mp 120 526 8108
intro 8109
dne 8110
intro 8111
intro 8112
gen 8113
gen 8114
gen 8115
gen 8116
mp 147 7786 8117
intro 8118
+ 297 101
+ 8120 0
= 8121 122
imp 8122 83
all 8123
imp 8124 83
+ 478 116
+ 8126 0
= 8127 8120
imp 8128 83
all 8129
imp 8130 83
+ 8120 11
= 8132 122
spec 8129 11 526
+ 8126 21
= 8135 5428
+ 4374 0
= 8135 8137
= 8135 0
+ 8 3419
+ 0 8140
+ 7808 102
+ 4374 7388
= 0 8143
= 8143 0
+ 7833 5428
+ 7835 7836
= 8147 0
+ 0 3419
+ 8 8149
spec 7660 0 7661
spec 35 3419 8151
+ 297 5428
+ 8 8153
+ 478 7836
+ 20 8155
= 8156 28
= 8155 0
+ 0 8120
+ 8 8126
= 8160 11
spec 7969 101 7970
refl 8159
law 8163
subst 8161 8120 3419 8162 8164
+ 715 11
+ 8 5276
= 8166 8167
all 8168
spec 37 297 526
spec 8169 0 8170
spec 5328 101 8171
subst 8158 8159 8149 8165 8172
refl 8154
law 8174
subst 8157 8153 8149 8173 8175
+ 7835 0
+ 20 5326
= 8177 8178
+ 124 0
= 8180 7657
all 8181
spec 26 8 526
spec 8182 297 8183
spec 8179 5428 8184
subst 8148 8154 8150 8176 8185
subst 8148 8150 8141 8152 8186
+ 7833 102
+ 7835 7388
= 8189 8177
refl 8188
law 8191
subst 8190 102 5428 7391 8192
+ 0 7388
= 8143 8194
refl 8142
law 8196
subst 8195 7808 7833 7971 8197
subst 8145 8188 8146 8193 8198
subst 8145 8146 8141 8187 8199
subst 8144 8142 8141 8200 8197
+ 3419 16
+ 3999 5422
= 8203 0
+ 0 7833
+ 101 8205
+ 8 7835
+ 116 8207
= 8208 0
+ 101 7833
+ 0 8210
+ 116 7835
+ 8 8212
= 8213 11
+ 116 28
+ 20 117
= 8215 8216
spec 4957 8 4958
spec 8217 297 8218
refl 8211
law 8220
subst 8214 8210 8140 8219 8221
+ 116 11
+ 8 117
= 8223 8224
spec 4957 0 4958
spec 8225 7833 8226
subst 8209 8211 8141 8222 8227
+ 297 16
+ 101 8229
+ 478 5422
+ 116 8231
= 8232 117
= 8231 0
+ 0 7808
+ 8 4374
= 8236 11
refl 8235
law 8238
subst 8237 7808 7833 7971 8239
spec 5328 8 8171
subst 8234 8235 8205 8240 8241
refl 8230
law 8243
subst 8233 8229 8205 8242 8244
+ 116 5326
= 4051 8246
+ 7808 0
= 8248 4954
all 8249
spec 26 101 526
spec 8250 297 8251
spec 8247 16 8252
subst 8204 8230 8206 8245 8253
subst 8204 8206 8141 8228 8254
+ 3419 11
+ 3999 21
= 8257 4051
refl 8256
law 8259
subst 8258 11 16 7620 8260
+ 0 21
= 8135 8262
refl 8132
law 8264
subst 8263 8120 3419 8162 8265
subst 8139 8256 8202 8261 8266
subst 8139 8202 8141 8255 8267
subst 8139 8141 8142 8201 8268
subst 8138 102 20 7823 8269
subst 8136 7808 116 7813 8270
mp 8133 8134 8271
intro 8272
mp 8131 526 8273
intro 8274
gen 8275
mp 105 526 8276
intro 8277
dne 8278
mp 8125 526 8279
intro 8280
gen 8281
mp 120 526 8282
intro 8283
dne 8284
intro 8285
intro 8286
gen 8287
gen 8288
gen 8289
gen 8290
mp 134 8119 8291
intro 8292
= 117 20
imp 8294 83
all 8295
imp 8296 83
= 8223 20
spec 2437 11 526
+ 297 21
= 8300 0
= 8300 16
= 0 2440
refl 7388
law 8304
subst 8303 7388 101 526 8305
refl 101
law 8307
subst 5902 101 7388 8306 8308
+ 0 7836
+ 7388 0
+ 2440 8
= 0 8312
= 8312 0
+ 7836 0
+ 20 297
+ 8316 8
= 8317 0
+ 8 4944
spec 35 116 8151
+ 20 7808
= 8321 28
spec 5225 0 5226
refl 8224
law 8324
subst 8322 117 4944 8323 8325
+ 8316 0
+ 20 2435
= 8327 8328
spec 8182 116 8183
spec 8329 0 8330
subst 8318 8224 8319 8326 8331
subst 8318 8319 8310 8320 8332
= 8312 16
spec 5225 8 5226
refl 8311
law 8336
subst 8334 7388 7836 8335 8337
subst 8314 8315 8310 8333 8338
subst 8313 8311 8310 8339 8337
+ 116 16
+ 297 5422
= 8342 0
+ 8 2440
= 8344 11
refl 8194
law 8346
subst 8345 7388 7836 8335 8347
spec 5329 0 5330
spec 4956 8 8349
subst 8343 8194 8310 8348 8350
= 8300 2435
refl 8223
law 8353
subst 8352 11 16 7620 8354
subst 8301 8341 8310 8351 8355
subst 8301 8310 8311 8340 8356
subst 8302 7388 101 8309 8357
subst 8301 102 20 7823 8358
mp 8298 8299 8359
intro 8360
mp 2439 526 8361
intro 8362
gen 8363
mp 105 526 8364
intro 8365
dne 8366
mp 8297 526 8367
intro 8368
gen 8369
mp 105 526 8370
intro 8371
dne 8372
intro 8373
intro 8374
gen 8375
gen 8376
gen 8377
mp 115 8293 8378
intro 8379
= 1184 0
spec 95 1 526
= 1483 0
subst 8383 8 0 526 1186
mp 8381 8382 8384
intro 8385
intro 8386
gen 8387
gen 8388
mp 100 8380 8389
intro 8390
spec 89 0 526
mp 6 8392 5386
intro 8393
gen 8394
mp 92 8391 8395
intro 8396
spec 84 1 526
mp 3 8398 1648
intro 8399
gen 8400
mp 87 8397 8401
intro 8402
* 461 8
= 8404 0
* 0 21
* 8 461
= 8407 0
+ 5987 64
+ 7799 7842
= 8410 0
+ 70 64
+ 137 7842
= 8413 5186
spec 66 0 526
spec 65 8 8415
refl 8412
law 8417
subst 8414 64 59 8416 8418
+ 0 7842
= 8410 8420
spec 65 20 8415
refl 8409
law 8423
subst 8421 5987 70 8422 8424
subst 8411 8412 77 8419 8425
* 8 102
+ 7799 59
= 8427 8428
spec 74 0 526
spec 73 20 8430
spec 8429 8 8431
subst 8408 8409 77 8426 8432
* 461 0
* 0 461
= 8434 8435
spec 66 21 526
spec 8436 0 8437
subst 8405 8406 77 8433 8438
gen 8439
gen 8440
gen 8441
mp 81 8403 8442
intro 8443
* 20 7591
* 20 173
+ 69 8446
= 8445 8447
imp 72 8448
all 8449
* 8 2
+ 59 5530
= 8451 8452
ind 72
* 20 1184
= 8455 0
= 69 0
+ 59 1
+ 69 1
= 8459 231
= 0 5534
refl 5530
law 8462
subst 8461 5530 1 5539 8463
refl 8458
law 8465
subst 8460 1 5530 8464 8466
= 0 8459
add0 59
law 8469
subst 8468 8458 59 8470 8466
subst 8457 8458 8452 8467 8471
= 8455 70
refl 8451
law 8474
subst 8473 2 0 1648 8475
subst 8456 59 8452 8472 8476
mp 8453 8454 8477
* 101 7605
= 8479 0
* 20 12
s 21
* 101 8482
= 8483 0
+ 68 20
* 101 21
+ 8486 101
= 8487 0
+ 71 20
+ 256 137
+ 8490 101
= 8491 0
+ 70 20
+ 69 8493
+ 137 101
+ 256 8495
= 8496 257
* 101 9
= 0 8498
mulS 20 0
law 8500
refl 8446
law 8502
subst 8499 8446 8493 8501 8503
refl 8494
law 8505
subst 8497 8493 8446 8504 8506
+ 8490 0
+ 256 5186
= 8508 8509
+ 6119 0
+ 323 11
= 8511 8512
all 8513
spec 26 69 526
spec 8514 70 8515
spec 8510 20 8516
subst 8492 8494 8447 8507 8517
= 8487 5428
refl 8485
law 8520
subst 8519 68 71 526 8521
subst 8488 8489 8447 8518 8522
mulS 20 11
law 8524
subst 8484 8485 8447 8523 8525
= 8479 354
addS 8 0
law 8528
refl 8445
law 8530
subst 8527 7591 12 8529 8531
subst 8480 8481 8447 8526 8532
intro 8533
gen 8534
mp 8450 8478 8535
gen 8536
gen 8537
mp 75 8444 8538
intro 8539
* 8 173
* 173 8
= 8541 8542
imp 65 8543
all 8544
= 4934 51
ind 65
= 5530 0
= 0 651
refl 51
law 8550
subst 8549 51 1 1230 8551
mul0 0
law 8553
subst 8548 1 51 8552 8554
mp 8546 8547 8555
* 20 9
= 8557 0
+ 59 8
+ 69 20
= 8560 0
+ 64 8
* 9 20
= 0 8563
spec 62 0 526
spec 61 8 8565
refl 8542
law 8567
subst 8564 8542 8562 8566 8568
= 8560 45
refl 8559
law 8571
subst 8570 59 64 526 8572
subst 8561 8562 8542 8569 8573
mulS 8 0
law 8575
subst 8558 8559 8542 8574 8576
intro 8577
gen 8578
mp 8545 8556 8579
gen 8580
mp 67 8540 8581
intro 8582
* 9 173
+ 8541 173
= 8584 8585
imp 61 8586
all 8587
+ 4934 1
= 7138 8589
ind 61
= 7142 0
= 0 5531
add0 4934
law 8594
refl 8589
law 8596
subst 8593 8589 4934 8595 8597
= 0 5530
refl 4934
law 8600
subst 8599 4934 1 8554 8601
subst 2316 4934 8589 8598 8602
subst 8592 1 8589 8603 7146
mp 8590 8591 8604
* 148 9
= 8606 0
+ 6293 148
= 8608 0
+ 60 9
+ 69 8
+ 8611 148
= 8612 0
+ 60 8
s 8614
+ 8611 20
s 8616
= 8617 0
+ 8559 0
s 8619
+ 8560 8
s 8621
= 8622 0
+ 8559 173
+ 8560 9
= 8625 7593
= 0 8557
refl 8541
law 8628
subst 8627 8541 8559 8576 8629
refl 8624
law 8631
subst 8626 8559 8541 8630 8632
= 0 8625
addS 8559 0
law 8635
subst 8634 8624 8620 8636 8632
subst 8623 8624 8585 8633 8637
= 8617 173
+ 8611 0
+ 231 8
= 8640 8641
+ 6068 0
+ 257 8
= 8643 8644
all 8645
spec 32 59 526
spec 8646 0 8647
spec 8642 8 8648
refl 8615
law 8650
subst 8639 8614 8619 8649 8651
subst 8618 8620 8585 8638 8652
addS 60 8
law 8654
subst 8613 8615 8585 8653 8655
= 8608 7597
subst 8657 58 60 526 7276
subst 8609 8610 8585 8656 8658
mulS 9 0
law 8660
subst 8607 7274 8585 8659 8661
intro 8662
gen 8663
mp 8588 8605 8664
gen 8665
mp 63 8583 8666
intro 8667
* 54 173
= 8669 173
imp 56 8670
all 8671
* 54 1
= 8673 1
ind 56
mul0 54
law 8676
mp 8674 8675 8677
* 54 9
= 8679 0
+ 55 54
+ 638 54
= 8682 0
s 4325
+ 638 1
s 8685
= 8686 0
s 55
s 638
= 8689 173
refl 8688
law 8691
subst 8690 55 0 526 8692
= 8686 173
add0 55
law 8695
refl 8684
law 8697
subst 8694 4325 55 8696 8698
subst 8687 8688 173 8693 8699
addS 55 1
law 8701
subst 8683 8684 173 8700 8702
mulS 54 0
law 8704
subst 8680 8681 173 8703 8705
intro 8706
gen 8707
mp 8672 8678 8708
mp 57 8668 8709
intro 8710
* 1 173
= 8712 1
imp 52 8713
all 8714
* 1 1
= 8716 1
ind 52
mul0 1
law 8719
mp 8717 8718 8720
* 1 9
= 8722 0
+ 651 1
= 8724 0
add0 51
law 8726
subst 8725 51 1 526 8727
mulS 1 0
law 8729
subst 8723 1119 1 8728 8730
intro 8731
gen 8732
mp 8715 8721 8733
mp 53 8711 8734
intro 8735
= 102 28
imp 8737 5571
= 117 11
imp 8739 1166
all 8740
spec 43 20 526
spec 8741 8 8742
spec 8738 0 8743
= 124 0
spec 17 8 5400
subst 3573 16 11 8746 526
subst 8745 45 11 8747 7737
mp 39 8744 8748
intro 8749
gen 8750
gen 8751
gen 8752
mp 50 8736 8753
intro 8754
+ 20 173
= 8756 7591
imp 8757 40
imp 41 8758
all 8759
= 1184 2
imp 8761 93
ind 41
subst 8383 2 0 1648 526
subst 340 1184 0 8764 7612
intro 8765
mp 8762 8763 8766
= 7694 12
inj 28 11
law 8769
+ 101 9
= 8771 0
subst 8772 7591 12 8529 526
= 0 8771
addS 20 0
law 8775
refl 8756
law 8777
subst 8774 8756 7694 8776 8778
subst 7697 8756 12 8773 8779
mp 8768 8770 8780
mp 39 526 8781
intro 8782
intro 8783
gen 8784
mp 8760 8767 8785
gen 8786
gen 8787
mp 44 8755 8788
intro 8789
+ 101 21
= 8791 0
+ 461 8
= 8793 0
+ 5422 0
+ 5423 0
+ 20 102
= 8796 8797
spec 8182 20 8183
spec 8798 0 8799
= 8793 16
spec 7706 8 7707
refl 22
law 8803
subst 8801 21 5422 8802 8804
subst 8794 8795 34 8800 8805
= 0 8793
+ 101 28
= 2835 8808
= 8311 8223
all 8810
spec 26 20 526
spec 8811 8 8812
spec 8809 0 8813
subst 8807 22 23 8814 8804
subst 8792 22 34 8806 8815
gen 8816
gen 8817
gen 8818
mp 38 8790 8819
intro 8820
+ 20 16
+ 124 20
= 0 8823
spec 8811 0 8812
spec 8181 8 8825
refl 29
law 8827
subst 8824 29 8822 8826 8828
= 8791 102
refl 23
law 8831
subst 8830 11 16 7620 8832
subst 8792 8822 29 8829 8833
subst 8794 23 29 8834 8814
gen 8835
gen 8836
gen 8837
mp 33 8821 8838
intro 8839
+ 21 173
+ 20 7591
= 8841 8842
imp 24 8843
all 8844
+ 11 1
+ 8 2
= 8846 8847
ind 24
+ 21 1
= 8850 0
= 21 28
= 0 1184
refl 2
law 8854
subst 8853 2 0 1648 8855
refl 11
law 8857
subst 8852 0 2 8856 8858
add0 11
law 8860
subst 8851 11 8847 8859 8861
mp 8848 8849 8862
+ 461 9
= 8864 0
s 22
s 8793
= 8867 0
s 23
s 8791
= 8870 0
+ 20 12
+ 101 8482
= 8873 102
= 0 7605
subst 8875 7591 12 8529 7667
refl 8872
law 8877
subst 8874 12 7591 8876 8878
= 0 8873
addS 20 11
law 8881
subst 8880 8872 8869 8882 8878
subst 8871 8872 8842 8879 8883
= 8867 173
refl 8866
law 8886
subst 8885 22 23 526 8887
subst 8868 8869 8842 8884 8888
addS 21 0
law 8890
subst 8865 8866 8842 8889 8891
intro 8892
gen 8893
mp 8845 8863 8894
gen 8895
gen 8896
mp 27 8840 8897
intro 8898
+ 173 8
= 7591 8900
imp 17 8901
all 8902
= 2 5
ind 17
subst 8381 0 5 5465 1648
mp 8904 8905 8906
= 8482 0
s 16
+ 9 20
= 0 8910
spec 14 0 526
spec 13 8 8912
refl 8900
law 8914
subst 8911 8900 8909 8913 8915
= 8482 173
refl 12
law 8918
subst 8917 11 16 526 8919
subst 8908 8909 8900 8916 8920
subst 7606 12 8900 8921 8529
intro 8922
gen 8923
mp 8903 8907 8924
gen 8925
mp 19 8899 8926
intro 8927
+ 9 173
s 7591
= 8929 8930
imp 13 8931
all 8932
+ 173 1
= 8934 5405
ind 13
+ 9 1
= 8937 0
subst 7545 0 2 8856 7567
add0 173
law 8940
subst 8938 173 5405 8939 8941
mp 8935 8936 8942
+ 148 9
= 8944 0
s 10
s 7607
= 8947 0
s 12
s 8482
= 8950 173
refl 8949
law 8952
subst 8951 12 7591 8876 8953
= 8947 173
refl 8946
law 8956
subst 8955 10 12 526 8957
subst 8948 8949 8930 8954 8958
addS 9 0
law 8960
subst 8945 8946 8930 8959 8961
intro 8962
gen 8963
mp 8933 8943 8964
gen 8965
mp 15 8928 8966
intro 8967
+ 1 173
= 8969 173
imp 6 8970
all 8971
ind 6
mp 881 8973 1192
+ 1 9
= 8975 0
= 2480 173
refl 2523
law 8978
subst 8977 5 0 526 8979
addS 1 0
law 8981
subst 8976 2523 173 8980 8982
intro 8983
gen 8984
mp 8972 8974 8985
mp 7 8968 8986
intro 8987
gen 1648
mp 4 8988 8989"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 12 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((n0 + (Nat.succ (Nat.succ 0))) = 0) → (n2 = (Nat.succ 0))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n4 : Nat, (((((n0 + (Nat.succ (Nat.succ 0))) * n4) + n2) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → ((((((n0 + (Nat.succ (Nat.succ 0))) = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n4 : Nat, (((((n0 + (Nat.succ (Nat.succ 0))) * n4) + n3) = 0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n2) → False)) → False) → (n1 = n3)) → (((n1 = n3) → ((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n2) → False)) → False)) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 + (Nat.succ (Nat.succ 0))) = 0) → (n2 = (Nat.succ 0))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (n0 + (Nat.succ (Nat.succ 0))))) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (n0 + (Nat.succ (Nat.succ 0))))) ∧ (∃ n4 : Nat, ((((n0 + (Nat.succ (Nat.succ 0))) * n4) + n2) = (Nat.succ 0)))))) → (((((n0 + (Nat.succ (Nat.succ 0))) = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (n0 + (Nat.succ (Nat.succ 0))))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (n0 + (Nat.succ (Nat.succ 0))))) ∧ (∃ n4 : Nat, ((((n0 + (Nat.succ (Nat.succ 0))) * n4) + n3) = 0))))) → ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (n0 + (Nat.succ (Nat.succ 0))))) → (((∃ n4 : Nat, (((Nat.succ n1) + n4) = n2)) → (n1 = n3)) ∧ ((n1 = n3) → (∃ n4 : Nat, (((Nat.succ n1) + n4) = n2))))))))))) :=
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
