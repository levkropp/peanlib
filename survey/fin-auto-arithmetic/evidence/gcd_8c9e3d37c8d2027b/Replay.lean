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
v n1
= 6 2
imp 5 7
v n0
+ 2 9
v n3
+ 11 3
= 10 12
bot
imp 13 14
all 15
imp 16 14
s 0
+ 18 9
= 19 12
imp 20 14
all 21
imp 22 14
* 12 9
+ 24 0
= 25 2
imp 26 14
all 27
imp 28 14
imp 29 14
imp 23 30
imp 31 14
imp 17 32
imp 33 14
imp 8 34
imp 35 14
+ 4 2
= 37 1
= 9 3
imp 38 39
+ 12 2
= 10 41
imp 42 14
all 43
imp 44 14
s 6
+ 46 9
= 47 41
imp 48 14
all 49
imp 50 14
* 41 9
+ 52 6
= 53 3
imp 54 14
all 55
imp 56 14
imp 57 14
imp 51 58
imp 59 14
imp 45 60
imp 61 14
imp 40 62
imp 63 14
+ 6 2
= 65 9
imp 64 66
imp 36 67
all 68
all 69
all 70"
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
= 28 101
imp 426 83
all 427
imp 428 83
imp 429 181
imp 106 171
imp 431 83
imp 430 432
imp 433 83
imp 434 430
all 435
all 436
all 437
+ 101 20
= 439 11
imp 340 440
imp 339 441
all 442
all 443
all 444
all 445
= 173 196
all 447
* 1 20
+ 449 0
= 8 450
imp 93 451
all 452
all 453
all 454
v n6
+ 456 297
= 457 20
+ 116 101
= 459 8
* 456 0
+ 461 116
* 297 0
+ 463 101
+ 462 464
= 465 382
imp 460 466
imp 458 467
all 468
all 469
all 470
all 471
all 472
all 473
all 474
imp 166 83
imp 476 184
all 477
all 478
= 28 54
imp 480 83
all 481
imp 482 83
s 54
= 11 484
imp 485 83
all 486
imp 487 83
+ 484 0
+ 101 484
= 489 490
imp 491 83
all 492
imp 493 83
= 8 54
imp 494 495
s 484
+ 497 0
+ 490 54
= 498 499
imp 500 83
all 501
imp 502 83
= 0 484
imp 503 504
+ 8 54
= 506 0
imp 97 507
= 54 1
imp 184 509
imp 510 83
imp 508 511
imp 512 83
imp 106 94
imp 429 171
imp 515 83
imp 514 516
imp 517 83
imp 518 514
hyp
spec 437 0 520
spec 436 8 521
spec 519 54 522
+ 20 484
= 524 1
imp 525 495
= 196 490
imp 527 83
all 528
imp 529 83
= 149 490
imp 531 83
all 532
imp 533 83
* 490 0
+ 535 20
= 536 54
imp 537 83
all 538
imp 539 83
imp 540 83
imp 534 541
imp 542 83
imp 530 543
+ 524 54
= 545 1
imp 546 504
= 196 499
imp 548 83
all 549
imp 550 83
= 10 499
imp 552 83
all 553
imp 554 83
* 499 0
+ 556 8
= 557 484
imp 558 83
all 559
imp 560 83
imp 561 83
imp 555 562
imp 563 83
imp 551 564
+ 20 54
= 11 566
imp 567 83
all 568
imp 569 83
+ 566 0
= 571 8
imp 572 83
all 573
imp 574 83
+ 101 54
+ 576 0
= 577 8
imp 578 83
all 579
imp 580 83
= 11 576
imp 582 83
all 583
imp 584 83
= 566 0
imp 585 586
imp 581 587
spec 194 506 520
spec 588 0 589
= 10 566
imp 591 83
all 592
imp 593 83
imp 594 83
spec 478 0 520
spec 477 506 596
+ 54 8
+ 598 566
s 599
+ 600 0
= 601 599
imp 602 83
all 603
imp 604 83
+ 196 506
spec 161 606 520
+ 524 9
+ 608 0
= 609 599
imp 610 83
all 611
imp 612 83
= 601 608
imp 614 83
all 615
imp 616 83
+ 54 20
+ 618 576
s 619
+ 620 0
+ 490 148
= 621 622
imp 623 83
all 624
imp 625 83
+ 622 0
= 627 8
imp 628 83
all 629
imp 630 83
= 621 8
imp 632 83
all 633
imp 634 83
imp 631 635
imp 626 636
+ 54 101
+ 116 54
+ 638 639
s 640
+ 641 0
= 642 20
imp 643 83
all 644
imp 645 83
= 642 8
imp 647 83
all 648
imp 649 83
imp 97 650
imp 646 651
all 652
+ 8 484
+ 654 173
s 606
spec 114 656 520
spec 653 655 657
spec 637 606 658
+ 656 1
= 660 655
spec 615 1 520
+ 600 1
= 663 0
* 54 8
+ 449 497
+ 665 666
+ 55 667
= 0 608
= 608 0
+ 449 484
+ 665 671
+ 51 672
* 1 8
+ 449 54
+ 674 675
+ 55 676
+ 673 677
+ 672 676
= 679 667
+ 1 54
= 681 54
* 54 20
* 1 101
+ 684 484
+ 683 685
+ 684 54
+ 449 687
+ 686 688
+ 684 497
+ 683 690
= 689 691
+ 51 686
+ 55 688
+ 693 694
+ 55 691
= 695 696
imp 692 697
imp 682 698
* 54 101
* 1 116
+ 701 484
+ 700 702
+ 701 54
+ 684 704
+ 703 705
= 706 8
+ 51 703
+ 55 705
+ 708 709
+ 55 8
= 710 711
imp 707 712
imp 682 713
all 714
= 681 20
* 54 116
* 1 297
+ 718 484
+ 717 719
+ 718 54
+ 701 721
+ 720 722
= 723 8
+ 51 720
+ 55 722
+ 725 726
= 727 382
imp 724 728
imp 716 729
all 730
all 731
* 54 297
* 1 456
+ 734 484
+ 733 735
+ 736 101
= 737 8
+ 51 736
+ 55 101
+ 739 740
= 741 382
imp 738 742
imp 716 743
all 744
all 745
all 746
+ 51 116
+ 748 740
= 749 382
imp 460 750
imp 716 751
all 752
all 753
all 754
all 755
+ 1 297
= 757 20
+ 748 464
= 759 382
imp 460 760
imp 758 761
all 762
all 763
all 764
all 765
all 766
spec 474 1 520
spec 767 54 768
spec 756 672 769
spec 747 676 770
spec 732 54 771
spec 715 667 772
spec 699 0 773
spec 6 54 520
mp 682 774 775
+ 671 675
= 777 666
+ 54 1
= 779 54
+ 685 687
= 781 690
+ 55 685
+ 51 687
+ 783 784
+ 55 690
= 785 786
imp 782 787
imp 780 788
+ 702 704
= 790 8
+ 55 702
+ 51 704
+ 792 793
= 794 711
imp 791 795
imp 780 796
all 797
= 779 20
+ 719 721
= 800 8
+ 55 719
+ 51 721
+ 802 803
= 804 382
imp 801 805
imp 799 806
all 807
all 808
+ 735 101
= 810 8
+ 55 735
+ 51 101
+ 812 813
= 814 382
imp 811 815
imp 799 816
all 817
all 818
all 819
+ 55 116
+ 821 813
= 822 382
imp 460 823
imp 799 824
all 825
all 826
all 827
all 828
+ 54 297
= 830 20
+ 821 464
= 832 382
imp 460 833
imp 831 834
all 835
all 836
all 837
all 838
all 839
spec 474 54 520
spec 840 1 841
spec 829 671 842
spec 820 675 843
spec 809 54 844
spec 798 666 845
spec 789 8 846
spec 3 54 520
mp 780 847 848
+ 484 54
= 850 497
+ 1 1
= 852 1
+ 51 484
+ 51 54
+ 854 855
+ 51 497
= 856 857
imp 851 858
imp 853 859
= 850 8
+ 51 8
= 856 862
imp 861 863
imp 853 864
all 865
= 852 20
= 856 382
imp 861 868
imp 867 869
all 870
all 871
+ 484 101
= 873 8
+ 854 813
= 875 382
imp 874 876
imp 867 877
all 878
all 879
all 880
+ 748 813
= 882 382
imp 460 883
imp 867 884
all 885
all 886
all 887
all 888
spec 767 1 768
spec 889 484 890
spec 881 54 891
spec 872 1 892
spec 866 497 893
spec 860 20 894
spec 3 1 520
mp 853 895 896
= 850 0
+ 484 1
s 899
= 900 173
spec 3 484 520
refl 900
law 903
subst 901 899 484 902 904
addS 484 1
law 906
subst 898 900 497 905 907
mp 851 897 908
mp 778 849 909
mp 680 776 910
= 173 677
= 654 673
+ 674 686
= 524 914
= 9 0
+ 914 0
= 608 917
imp 916 918
imp 915 919
= 490 8
= 148 0
= 622 11
imp 922 923
imp 921 924
all 925
+ 116 484
= 927 8
+ 927 20
= 929 11
imp 340 930
imp 928 931
all 932
all 933
spec 445 654 520
spec 934 173 935
spec 926 673 936
spec 920 677 937
= 524 0
+ 449 1
+ 665 940
+ 51 941
+ 674 671
+ 51 943
+ 942 944
+ 941 943
= 946 672
+ 684 1
+ 683 948
+ 449 685
+ 949 950
= 951 686
+ 51 949
+ 51 950
+ 953 954
= 955 693
imp 952 956
imp 853 957
+ 701 1
+ 700 959
+ 684 702
+ 960 961
= 962 8
+ 51 960
+ 51 961
+ 964 965
= 966 862
imp 963 967
imp 853 968
all 969
+ 718 1
+ 717 971
+ 701 719
+ 972 973
= 974 8
+ 51 972
+ 51 973
+ 976 977
= 978 382
imp 975 979
imp 867 980
all 981
all 982
+ 734 1
+ 733 984
+ 985 101
= 986 8
+ 51 985
+ 988 813
= 989 382
imp 987 990
imp 867 991
all 992
all 993
all 994
spec 889 941 890
spec 995 943 996
spec 983 1 997
spec 970 672 998
spec 958 0 999
mp 853 1000 896
+ 940 671
= 1002 671
+ 948 685
= 1004 685
+ 55 948
+ 51 685
+ 1006 1007
= 1008 783
imp 1005 1009
imp 780 1010
+ 959 702
= 1012 8
+ 55 959
+ 51 702
+ 1014 1015
= 1016 711
imp 1013 1017
imp 780 1018
all 1019
+ 971 719
= 1021 8
+ 55 971
+ 51 719
+ 1023 1024
= 1025 382
imp 1022 1026
imp 799 1027
all 1028
all 1029
+ 984 101
= 1031 8
+ 55 984
+ 1033 813
= 1034 382
imp 1032 1035
imp 799 1036
all 1037
all 1038
all 1039
spec 829 940 842
spec 1040 671 1041
spec 1030 54 1042
spec 1020 671 1043
spec 1011 8 1044
mp 780 1045 848
+ 1 484
= 1047 484
+ 51 1
+ 1049 854
= 1050 854
imp 1048 1051
imp 853 1052
= 1047 8
= 1050 862
imp 1054 1055
imp 853 1056
all 1057
= 1050 382
imp 1054 1059
imp 867 1060
all 1061
all 1062
+ 1 101
= 1064 8
+ 1049 813
= 1066 382
imp 1065 1067
imp 867 1068
all 1069
all 1070
all 1071
spec 889 1 890
spec 1072 484 1073
spec 1063 1 1074
spec 1058 484 1075
spec 1053 20 1076
mp 853 1077 896
spec 6 484 520
mp 1048 1078 1079
mp 1003 1046 1080
mp 947 1001 1081
= 484 944
= 8 942
+ 674 949
= 20 1085
= 484 0
+ 1085 0
= 524 1088
imp 1087 1089
imp 1086 1090
= 490 11
imp 1087 1092
imp 339 1093
all 1094
= 116 8
= 122 11
imp 340 1097
imp 1096 1098
all 1099
all 1100
spec 445 8 520
spec 1101 484 1102
spec 1095 942 1103
spec 1091 944 1104
= 0 1085
= 1085 0
+ 1 8
spec 6 8 520
+ 1 941
+ 1 949
= 1111 5
= 949 0
+ 8 1
add0 8
law 1115
+ 8 940
+ 20 948
= 1118 28
= 948 0
add0 1
law 1121
= 948 2
spec 52 20 520
refl 940
law 1125
subst 1123 449 1 1124 1126
subst 1120 852 1 1122 1127
refl 1117
law 1129
subst 1119 940 1 1128 1130
+ 0 948
= 949 1132
spec 56 8 520
refl 941
law 1135
subst 1133 665 8 1134 1136
subst 1113 1117 1114 1131 1137
subst 1113 1114 8 1116 1138
refl 1110
law 1140
subst 1112 941 8 1139 1141
+ 0 949
= 1085 1143
spec 52 0 520
refl 942
law 1146
subst 1144 51 1 1145 1147
subst 1107 1110 1108 1142 1148
subst 1107 1108 8 1109 1149
subst 1106 942 8 1150 1147
mp 1084 1105 1151
= 484 943
+ 674 0
= 484 1154
imp 1087 1155
spec 454 0 520
spec 453 484 1157
spec 1156 943 1158
= 484 671
= 484 450
imp 1087 1161
+ 684 0
= 8 1163
imp 93 1164
all 1165
spec 454 8 520
spec 1166 484 1167
spec 1162 671 1168
= 484 484
= 484 1163
imp 1087 1171
+ 701 0
= 8 1173
imp 93 1174
all 1175
spec 454 20 520
spec 1176 484 1177
spec 1172 484 1178
refl 484
law 1180
mp 1170 1179 1181
mp 1160 1169 1182
mp 1153 1159 1183
mp 1083 1152 1184
subst 939 945 673 1082 1185
mp 913 938 1186
= 598 0
+ 51 676
+ 674 940
+ 55 1190
+ 1189 1191
+ 676 1190
= 1193 676
+ 449 948
+ 688 1195
= 1196 688
+ 51 688
+ 55 1195
+ 1198 1199
= 1200 694
imp 1197 1201
imp 682 1202
+ 684 959
+ 705 1204
= 1205 8
+ 51 705
+ 55 1204
+ 1207 1208
= 1209 711
imp 1206 1210
imp 682 1211
all 1212
+ 701 971
+ 722 1214
= 1215 8
+ 51 722
+ 55 1214
+ 1217 1218
= 1219 382
imp 1216 1220
imp 716 1221
all 1222
all 1223
+ 734 54
+ 718 1225
+ 1226 101
= 1227 8
+ 51 1226
+ 1229 740
= 1230 382
imp 1228 1231
imp 716 1232
all 1233
all 1234
all 1235
spec 756 676 769
spec 1236 1190 1237
spec 1224 54 1238
spec 1213 676 1239
spec 1203 0 1240
mp 682 1241 775
+ 675 940
= 1243 675
+ 687 948
= 1245 687
+ 51 948
+ 784 1247
= 1248 784
imp 1246 1249
imp 853 1250
+ 704 959
= 1252 8
+ 51 959
+ 793 1254
= 1255 862
imp 1253 1256
imp 853 1257
all 1258
+ 721 971
= 1260 8
+ 51 971
+ 803 1262
= 1263 382
imp 1261 1264
imp 867 1265
all 1266
all 1267
+ 1225 101
= 1269 8
+ 51 1225
+ 1271 813
= 1272 382
imp 1270 1273
imp 867 1274
all 1275
all 1276
all 1277
spec 889 675 890
spec 1278 940 1279
spec 1268 1 1280
spec 1259 675 1281
spec 1251 8 1282
mp 853 1283 896
+ 855 1049
= 1285 855
imp 780 1286
imp 853 1287
= 779 8
= 1285 862
imp 1289 1290
imp 853 1291
all 1292
= 1285 382
imp 1289 1294
imp 867 1295
all 1296
all 1297
= 638 8
+ 855 813
= 1300 382
imp 1299 1301
imp 867 1302
all 1303
all 1304
all 1305
spec 889 54 890
spec 1306 1 1307
spec 1298 1 1308
spec 1293 54 1309
spec 1288 20 1310
mp 853 1311 896
mp 780 1312 848
mp 1244 1284 1313
mp 1194 1242 1314
= 0 1191
= 54 1189
+ 674 688
= 54 1318
+ 1318 0
= 598 1320
imp 93 1321
imp 1319 1322
= 54 8
= 618 11
imp 340 1325
imp 1324 1326
all 1327
all 1328
spec 445 54 520
spec 1329 0 1330
spec 1328 1189 1331
spec 1323 1191 1332
= 54 676
= 54 0
= 54 1154
imp 1335 1336
spec 453 54 1157
spec 1337 676 1338
= 54 675
= 54 450
imp 1335 1341
spec 1166 54 1167
spec 1342 675 1343
= 54 54
= 54 1163
imp 1335 1346
spec 1176 54 1177
spec 1347 54 1348
refl 54
law 1350
mp 1345 1349 1351
mp 1340 1344 1352
mp 1334 1339 1353
mp 1317 1333 1354
+ 665 1195
= 0 1356
= 1356 0
add0 0
law 1359
+ 0 1190
+ 8 1195
= 1362 11
= 1195 0
+ 1 940
+ 1 948
= 1366 5
refl 1365
law 1368
subst 1367 940 1 1128 1369
= 1195 1132
spec 52 8 520
refl 1190
law 1373
subst 1371 674 1 1372 1374
subst 1364 1365 852 1370 1375
subst 1364 852 1 1122 1376
refl 1361
law 1378
subst 1363 1190 1 1377 1379
+ 0 1195
= 1356 1381
spec 56 0 520
refl 1191
law 1384
subst 1382 55 0 1383 1385
subst 1358 1361 2 1380 1386
subst 1358 2 0 1360 1387
subst 1357 1191 0 1388 1385
mp 1316 1355 1389
subst 1188 1192 677 1315 1390
spec 447 0 520
subst 916 196 677 1391 1392
mp 912 1187 1393
subst 670 678 668 911 1394
refl 655
law 1396
subst 669 655 668 1395 1397
+ 51 1190
+ 668 1399
+ 667 1190
= 1401 667
+ 691 1195
= 1403 691
+ 51 1195
+ 696 1405
= 1406 696
imp 1404 1407
imp 780 1408
+ 701 497
+ 700 1410
+ 1411 1204
= 1412 8
+ 55 1411
+ 51 1204
+ 1414 1415
= 1416 711
imp 1413 1417
imp 780 1418
all 1419
+ 718 497
+ 717 1421
+ 1422 1214
= 1423 8
+ 55 1422
+ 51 1214
+ 1425 1426
= 1427 382
imp 1424 1428
imp 799 1429
all 1430
all 1431
+ 734 497
+ 733 1433
+ 1434 101
= 1435 8
+ 55 1434
+ 1437 813
= 1438 382
imp 1436 1439
imp 799 1440
all 1441
all 1442
all 1443
spec 829 667 842
spec 1444 1190 1445
spec 1432 54 1446
spec 1420 667 1447
spec 1409 0 1448
mp 780 1449 848
+ 666 940
= 1451 666
+ 690 948
= 1453 690
+ 786 1247
= 1455 786
imp 1454 1456
imp 780 1457
+ 1410 959
= 1459 8
+ 55 1410
+ 1461 1254
= 1462 711
imp 1460 1463
imp 780 1464
all 1465
+ 1421 971
= 1467 8
+ 55 1421
+ 1469 1262
= 1470 382
imp 1468 1471
imp 799 1472
all 1473
all 1474
+ 1433 101
= 1476 8
+ 55 1433
+ 1478 813
= 1479 382
imp 1477 1480
imp 799 1481
all 1482
all 1483
all 1484
spec 829 666 842
spec 1485 940 1486
spec 1475 54 1487
spec 1466 666 1488
spec 1458 8 1489
mp 780 1490 848
+ 497 1
= 1492 497
+ 857 1049
= 1494 857
imp 1493 1495
imp 853 1496
= 1492 8
= 1494 862
imp 1498 1499
imp 853 1500
all 1501
= 1494 382
imp 1498 1503
imp 867 1504
all 1505
all 1506
+ 497 101
= 1508 8
+ 857 813
= 1510 382
imp 1509 1511
imp 867 1512
all 1513
all 1514
all 1515
spec 889 497 890
spec 1516 1 1517
spec 1507 1 1518
spec 1502 497 1519
spec 1497 20 1520
mp 853 1521 896
spec 3 497 520
mp 1493 1522 1523
mp 1452 1491 1524
mp 1402 1450 1525
= 1 1399
= 656 668
+ 665 691
= 600 1529
= 1 0
+ 1529 0
= 663 1532
imp 1531 1533
imp 1530 1534
= 620 8
+ 620 1
= 1537 11
imp 1531 1538
imp 1536 1539
all 1540
= 641 8
+ 641 20
= 1543 11
imp 340 1544
imp 1542 1545
all 1546
all 1547
spec 445 656 520
spec 1548 1 1549
spec 1541 668 1550
spec 1535 1399 1551
= 600 0
+ 54 606
+ 54 599
= 1555 0
+ 55 672
+ 1189 1557
+ 676 672
= 1559 667
+ 688 686
= 1561 691
+ 55 686
+ 1198 1563
= 1564 696
imp 1562 1565
imp 682 1566
+ 705 703
= 1568 8
+ 55 703
+ 1207 1570
= 1571 711
imp 1569 1572
imp 682 1573
all 1574
+ 722 720
= 1576 8
+ 55 720
+ 1217 1578
= 1579 382
imp 1577 1580
imp 716 1581
all 1582
all 1583
spec 1236 672 1237
spec 1584 54 1585
spec 1575 667 1586
spec 1567 0 1587
mp 682 1588 775
+ 675 671
= 1590 666
+ 687 685
= 1592 690
+ 784 783
= 1594 786
imp 1593 1595
imp 682 1596
+ 704 702
= 1598 8
+ 793 792
= 1600 711
imp 1599 1601
imp 682 1602
all 1603
+ 721 719
= 1605 8
+ 803 802
= 1607 382
imp 1606 1608
imp 716 1609
all 1610
all 1611
+ 1271 740
= 1613 382
imp 1270 1614
imp 716 1615
all 1616
all 1617
all 1618
spec 756 675 769
spec 1619 671 1620
spec 1612 54 1621
spec 1604 666 1622
spec 1597 8 1623
mp 682 1624 775
+ 54 484
= 1626 497
+ 855 854
= 1628 857
imp 1627 1629
imp 853 1630
= 1626 8
= 1628 862
imp 1632 1633
imp 853 1634
all 1635
= 1628 382
imp 1632 1637
imp 867 1638
all 1639
all 1640
spec 1306 484 1307
spec 1641 1 1642
spec 1636 497 1643
spec 1631 20 1644
mp 853 1645 896
= 1626 0
+ 0 54
= 196 1648
spec 18 54 520
spec 1649 484 1650
subst 1647 850 497 908 1651
mp 1627 1646 1652
mp 1591 1625 1653
mp 1560 1589 1654
= 606 1557
= 599 0
= 1555 1320
imp 1657 1658
imp 1319 1659
= 619 0
+ 54 619
= 1662 11
imp 1661 1663
imp 1324 1664
all 1665
spec 1329 606 1330
spec 1666 1189 1667
spec 1660 1557 1668
mp 1317 1669 1354
+ 665 675
+ 51 1671
+ 677 1672
+ 676 1671
= 1674 672
+ 683 687
+ 688 1676
= 1677 686
+ 51 1676
+ 694 1679
= 1680 1563
imp 1678 1681
imp 780 1682
+ 700 704
+ 705 1684
= 1685 8
+ 51 1684
+ 709 1687
= 1688 711
imp 1686 1689
imp 780 1690
all 1691
+ 717 721
+ 722 1693
= 1694 8
+ 51 1693
+ 726 1696
= 1697 382
imp 1695 1698
imp 799 1699
all 1700
all 1701
+ 55 1226
+ 1703 813
= 1704 382
imp 1228 1705
imp 799 1706
all 1707
all 1708
all 1709
spec 829 676 842
spec 1710 1671 1711
spec 1702 54 1712
spec 1692 672 1713
spec 1683 0 1714
mp 780 1715 848
+ 675 675
= 1717 671
+ 687 687
= 1719 685
+ 55 687
+ 784 1721
= 1722 783
imp 1720 1723
imp 682 1724
+ 704 704
= 1726 8
+ 55 704
+ 793 1728
= 1729 711
imp 1727 1730
imp 682 1731
all 1732
+ 721 721
= 1734 8
+ 55 721
+ 803 1736
= 1737 382
imp 1735 1738
imp 716 1739
all 1740
all 1741
spec 1619 675 1620
spec 1742 54 1743
spec 1733 671 1744
spec 1725 8 1745
mp 682 1746 775
+ 54 54
= 1748 484
+ 855 855
= 1750 854
imp 1749 1751
imp 853 1752
= 1748 8
= 1750 862
imp 1754 1755
imp 853 1756
all 1757
= 1750 382
imp 1754 1759
imp 867 1760
all 1761
all 1762
spec 1306 54 1307
spec 1763 1 1764
spec 1758 484 1765
spec 1753 20 1766
mp 853 1767 896
= 1748 0
s 779
= 1770 173
refl 1770
law 1772
subst 1771 779 54 848 1773
addS 54 1
law 1775
subst 1769 1770 484 1774 1776
mp 1749 1768 1777
mp 1718 1747 1778
mp 1675 1716 1779
= 506 1672
= 196 677
+ 665 688
= 598 1783
+ 1783 0
= 599 1785
imp 586 1786
imp 1784 1787
= 618 8
= 576 0
= 619 11
imp 1790 1791
imp 1789 1792
all 1793
+ 638 20
= 1795 11
imp 340 1796
imp 1299 1797
all 1798
all 1799
spec 445 196 520
spec 1800 506 1801
spec 1794 677 1802
spec 1788 1672 1803
mp 1782 1804 1391
+ 942 1189
+ 941 676
= 1807 1671
+ 949 688
= 1809 1676
+ 953 1198
= 1811 1679
imp 1810 1812
imp 853 1813
+ 960 705
= 1815 8
+ 964 1207
= 1817 862
imp 1816 1818
imp 853 1819
all 1820
+ 972 722
= 1822 8
+ 976 1217
= 1824 382
imp 1823 1825
imp 867 1826
all 1827
all 1828
spec 995 676 996
spec 1829 1 1830
spec 1821 1671 1831
spec 1814 0 1832
mp 853 1833 896
+ 940 675
= 1835 675
+ 948 687
= 1837 687
+ 1006 784
= 1839 1721
imp 1838 1840
imp 780 1841
+ 959 704
= 1843 8
+ 1014 793
= 1845 711
imp 1844 1846
imp 780 1847
all 1848
+ 971 721
= 1850 8
+ 1023 803
= 1852 382
imp 1851 1853
imp 799 1854
all 1855
all 1856
spec 1040 675 1041
spec 1857 54 1858
spec 1849 675 1859
spec 1842 8 1860
mp 780 1861 848
+ 1049 855
= 1863 855
imp 682 1864
imp 853 1865
= 681 8
= 1863 862
imp 1867 1868
imp 853 1869
all 1870
= 1863 382
imp 1867 1872
imp 867 1873
all 1874
all 1875
spec 1072 54 1073
spec 1876 1 1877
spec 1871 54 1878
spec 1866 20 1879
mp 853 1880 896
mp 682 1881 775
mp 1836 1862 1882
mp 1808 1834 1883
= 566 1088
imp 1335 1885
imp 1086 1886
= 576 11
imp 1335 1888
imp 339 1889
all 1890
spec 1101 54 1102
spec 1891 942 1892
spec 1887 1189 1893
mp 1084 1894 1151
mp 1317 1895 1354
subst 586 1806 1672 1884 1896
mp 1781 1805 1897
subst 1657 1673 1557 1780 1898
mp 1656 1670 1899
subst 1556 1558 668 1655 1900
spec 447 606 520
subst 1553 1554 668 1901 1902
mp 1528 1552 1903
= 1 1190
= 1 1154
imp 1531 1906
spec 453 1 1157
spec 1907 1190 1908
= 1 940
= 1 450
imp 1531 1911
spec 1166 1 1167
spec 1912 940 1913
= 1 1
= 1 1163
imp 1531 1916
spec 1176 1 1177
spec 1917 1 1918
refl 1
law 1920
mp 1915 1919 1921
mp 1910 1914 1922
mp 1905 1909 1923
mp 1527 1904 1924
subst 664 1400 668 1526 1925
subst 664 668 655 1398 1926
mp 661 662 1927
intro 1928
mp 617 659 1929
+ 524 0
= 1931 598
imp 1932 83
all 1933
imp 1934 83
+ 490 0
= 1936 618
imp 1937 83
all 1938
imp 1939 83
+ 618 8
= 627 1941
imp 1942 83
all 1943
imp 1944 83
imp 166 1945
imp 1940 1946
+ 927 0
= 1948 638
imp 1949 83
all 1950
imp 1951 83
+ 929 0
+ 638 8
= 1953 1954
imp 1955 83
all 1956
imp 1957 83
imp 97 1958
imp 1952 1959
all 1960
+ 297 484
+ 1962 0
= 1963 101
imp 1964 83
all 1965
imp 1966 83
+ 1962 20
+ 1968 0
= 1969 124
imp 1970 83
all 1971
imp 1972 83
imp 97 1973
imp 1967 1974
all 1975
all 1976
spec 133 654 520
spec 1977 196 1978
spec 1961 173 1979
spec 1947 506 1980
= 489 8
imp 1982 83
all 1983
imp 1984 83
= 102 54
imp 1986 83
all 1987
imp 1988 83
= 1936 598
imp 1990 83
all 1991
imp 1992 83
imp 1985 1993
imp 1989 1994
= 117 54
imp 1996 83
all 1997
imp 1998 83
= 123 598
imp 2000 83
all 2001
imp 2002 83
imp 97 2003
imp 1999 2004
all 2005
+ 297 0
= 2007 101
imp 2008 83
all 2009
imp 2010 83
+ 297 20
+ 2012 0
= 2013 124
imp 2014 83
all 2015
imp 2016 83
imp 97 2017
imp 2011 2018
all 2019
all 2020
spec 133 8 520
spec 2021 54 2022
spec 2006 484 2023
spec 1995 0 2024
mp 483 2025 520
imp 1087 1985
spec 99 484 520
spec 2027 0 2028
= 0 8
refl 0
law 2031
subst 2030 0 484 520 2032
mp 1087 2029 2033
mp 1985 2026 2034
mp 1935 1981 2035
mp 594 2036 520
mp 613 1930 2037
mp 605 607 2038
intro 2039
mp 595 597 2040
mp 575 590 2041
s 566
+ 2043 0
= 2044 8
imp 2045 83
all 2046
imp 2047 83
imp 2048 83
s 576
+ 2050 0
= 2051 8
imp 2052 83
all 2053
imp 2054 83
imp 2055 83
imp 2056 585
spec 478 506 520
spec 2057 0 2058
+ 484 20
+ 2060 8
s 2061
+ 2062 0
= 2063 2061
imp 2064 83
all 2065
imp 2066 83
+ 484 8
+ 2068 0
spec 161 2069 520
+ 506 2043
+ 2071 0
= 2072 2061
imp 2073 83
all 2074
imp 2075 83
= 2063 2071
imp 2077 83
all 2078
imp 2079 83
+ 873 20
s 2081
+ 2082 0
+ 566 2050
= 2083 2084
imp 2085 83
all 2086
imp 2087 83
+ 2084 0
= 2089 8
imp 2090 83
all 2091
imp 2092 83
= 2083 8
imp 2094 83
all 2095
imp 2096 83
imp 2093 2097
imp 2088 2098
+ 484 116
+ 2100 101
s 2101
+ 2102 0
= 2103 20
imp 2104 83
all 2105
imp 2106 83
= 2103 8
imp 2108 83
all 2109
imp 2110 83
imp 97 2111
imp 2107 2112
all 2113
s 506
+ 1648 2115
s 2069
spec 114 2117 520
spec 2114 2116 2118
spec 2099 2069 2119
+ 2117 1
= 2121 2116
spec 2078 1 520
+ 2062 1
= 2124 0
= 0 2071
= 2071 0
+ 677 673
+ 694 693
= 2129 696
imp 1562 2130
imp 780 2131
+ 709 708
= 2133 711
imp 1569 2134
imp 780 2135
all 2136
+ 726 725
= 2138 382
imp 1577 2139
imp 799 2140
all 2141
all 2142
spec 1710 672 1711
spec 2143 54 2144
spec 2137 667 2145
spec 2132 0 2146
mp 780 2147 848
mp 1560 2148 1654
= 2115 673
= 1648 677
= 506 1783
= 2043 0
= 2071 1785
imp 2153 2154
imp 2152 2155
= 566 8
= 2050 0
= 2084 11
imp 2158 2159
imp 2157 2160
all 2161
= 576 8
+ 576 20
= 2164 11
imp 340 2165
imp 2163 2166
all 2167
all 2168
spec 445 1648 520
spec 2169 2115 2170
spec 2162 677 2171
spec 2156 673 2172
+ 1191 1189
+ 1190 676
= 2175 676
+ 1195 688
= 2177 688
+ 1199 1198
= 2179 694
imp 2178 2180
imp 780 2181
+ 1204 705
= 2183 8
+ 1208 1207
= 2185 711
imp 2184 2186
imp 780 2187
all 2188
+ 1214 722
= 2190 8
+ 1218 1217
= 2192 382
imp 2191 2193
imp 799 2194
all 2195
all 2196
+ 718 984
+ 2198 101
= 2199 8
+ 55 2198
+ 2201 813
= 2202 382
imp 2200 2203
imp 799 2204
all 2205
all 2206
all 2207
spec 829 1190 842
spec 2208 676 2209
spec 2197 54 2210
spec 2189 676 2211
spec 2182 0 2212
mp 780 2213 848
+ 1247 784
= 2215 784
imp 1838 2216
imp 853 2217
+ 1254 793
= 2219 862
imp 1844 2220
imp 853 2221
all 2222
+ 1262 803
= 2224 382
imp 1851 2225
imp 867 2226
all 2227
all 2228
+ 51 984
+ 2230 813
= 2231 382
imp 1032 2232
imp 867 2233
all 2234
all 2235
all 2236
spec 889 940 890
spec 2237 675 2238
spec 2229 1 2239
spec 2223 675 2240
spec 2218 8 2241
mp 853 2242 896
mp 1836 2243 1882
mp 2176 2214 2244
= 8 1356
+ 1356 0
= 506 2247
imp 1335 2248
imp 2246 2249
= 566 11
imp 1335 2251
imp 40 2252
all 2253
spec 445 0 520
spec 444 54 2255
spec 2254 1191 2256
spec 2250 1189 2257
mp 1316 2258 1389
mp 1317 2259 1354
subst 507 2174 677 2245 2260
mp 2151 2173 2261
+ 54 506
+ 54 566
= 2264 0
+ 1189 1672
+ 1198 1679
= 2267 693
imp 1678 2268
imp 853 2269
+ 1207 1687
= 2271 862
imp 1686 2272
imp 853 2273
all 2274
+ 1217 1696
= 2276 382
imp 1695 2277
imp 867 2278
all 2279
all 2280
+ 1229 813
= 2282 382
imp 1228 2283
imp 867 2284
all 2285
all 2286
all 2287
spec 889 676 890
spec 2288 1671 2289
spec 2281 1 2290
spec 2275 672 2291
spec 2270 0 2292
mp 853 2293 896
mp 1675 2294 1779
= 2264 1320
imp 586 2296
imp 1319 2297
+ 54 576
= 2299 11
imp 1790 2300
imp 1324 2301
all 2302
spec 1329 506 1330
spec 2303 1189 2304
spec 2298 1672 2305
mp 1317 2306 1354
mp 1781 2307 1897
subst 2265 2266 673 2295 2308
spec 447 506 520
subst 2153 2263 673 2309 2310
mp 2150 2262 2311
subst 2127 2128 668 2149 2312
refl 2116
law 2314
subst 2126 2116 668 2313 2315
= 2117 668
= 2062 1529
= 2124 1532
imp 1531 2319
imp 2318 2320
= 2082 8
+ 2082 1
= 2323 11
imp 1531 2324
imp 2322 2325
all 2326
= 2102 8
+ 2102 20
= 2329 11
imp 340 2330
imp 2328 2331
all 2332
all 2333
spec 445 2117 520
spec 2334 1 2335
spec 2327 668 2336
spec 2321 1399 2337
= 2062 0
+ 54 2069
+ 54 2061
= 2341 0
= 2069 1557
= 2061 0
= 2341 1320
imp 2344 2345
imp 1319 2346
= 2081 0
+ 54 2081
= 2349 11
imp 2348 2350
imp 1324 2351
all 2352
spec 1329 2069 1330
spec 2353 1189 2354
spec 2347 1557 2355
mp 1317 2356 1354
+ 673 1191
+ 672 1190
= 2359 672
+ 686 1195
= 2361 686
+ 693 1199
= 2363 1563
imp 2362 2364
imp 682 2365
+ 703 1204
= 2367 8
+ 708 1208
= 2369 711
imp 2368 2370
imp 682 2371
all 2372
+ 720 1214
= 2374 8
+ 725 1218
= 2376 382
imp 2375 2377
imp 716 2378
all 2379
all 2380
spec 747 1190 770
spec 2381 54 2382
spec 2373 672 2383
spec 2366 0 2384
mp 682 2385 775
+ 671 940
= 2387 671
+ 685 948
= 2389 685
+ 783 1247
= 2391 783
imp 2390 2392
imp 780 2393
+ 702 959
= 2395 8
+ 792 1254
= 2397 711
imp 2396 2398
imp 780 2399
all 2400
+ 719 971
= 2402 8
+ 802 1262
= 2404 382
imp 2403 2405
imp 799 2406
all 2407
all 2408
spec 820 940 843
spec 2409 54 2410
spec 2401 671 2411
spec 2394 8 2412
mp 780 2413 848
= 899 484
+ 854 1049
= 2416 854
imp 2415 2417
imp 853 2418
= 899 8
= 2416 862
imp 2420 2421
imp 853 2422
all 2423
= 2416 382
imp 2420 2425
imp 867 2426
all 2427
all 2428
spec 881 1 891
spec 2429 1 2430
spec 2424 484 2431
spec 2419 20 2432
mp 853 2433 896
mp 2415 2434 902
mp 2388 2414 2435
mp 2360 2386 2436
= 2068 673
= 2060 914
= 2061 917
imp 93 2440
imp 2439 2441
= 2081 11
imp 340 2443
imp 874 2444
all 2445
= 2100 8
+ 2100 20
= 2448 11
imp 340 2449
imp 2447 2450
all 2451
all 2452
spec 445 2068 520
spec 2453 0 2454
spec 2446 673 2455
spec 2442 1191 2456
= 2060 0
+ 944 942
+ 943 941
= 2460 672
+ 950 949
= 2462 686
+ 954 953
= 2464 693
imp 2463 2465
imp 853 2466
+ 961 960
= 2468 8
+ 965 964
= 2470 862
imp 2469 2471
imp 853 2472
all 2473
+ 973 972
= 2475 8
+ 977 976
= 2477 382
imp 2476 2478
imp 867 2479
all 2480
all 2481
+ 718 735
+ 2483 101
= 2484 8
+ 51 2483
+ 2486 813
= 2487 382
imp 2485 2488
imp 867 2489
all 2490
all 2491
all 2492
spec 889 943 890
spec 2493 941 2494
spec 2482 1 2495
spec 2474 672 2496
spec 2467 0 2497
mp 853 2498 896
+ 1007 1006
= 2500 783
imp 2390 2501
imp 682 2502
+ 1015 1014
= 2504 711
imp 2396 2505
imp 682 2506
all 2507
+ 1024 1023
= 2509 382
imp 2403 2510
imp 716 2511
all 2512
all 2513
+ 51 735
+ 2515 740
= 2516 382
imp 811 2517
imp 716 2518
all 2519
all 2520
all 2521
spec 756 671 769
spec 2522 940 2523
spec 2514 54 2524
spec 2508 671 2525
spec 2503 8 2526
mp 682 2527 775
mp 2388 2528 2435
mp 2461 2499 2529
+ 674 950
= 484 2531
+ 2531 0
= 2060 2533
imp 340 2534
imp 2532 2535
= 484 8
= 101 0
= 873 11
imp 2538 2539
imp 2537 2540
all 2541
= 2060 11
imp 340 2543
imp 2537 2544
all 2545
all 2546
spec 445 484 520
spec 2547 8 2548
spec 2542 944 2549
spec 2536 942 2550
mp 1083 2551 1184
mp 1084 2552 1151
subst 2458 2459 673 2530 2553
mp 2438 2457 2554
mp 1316 2555 1389
subst 2344 2358 1557 2437 2556
mp 2343 2357 2557
subst 2342 1558 668 1655 2558
spec 447 2069 520
subst 2339 2340 668 2559 2560
mp 2317 2338 2561
mp 1527 2562 1924
subst 2125 1400 668 1526 2563
subst 2125 668 2116 2316 2564
mp 2122 2123 2565
intro 2566
mp 2080 2120 2567
+ 506 0
= 2569 2060
imp 2570 83
all 2571
imp 2572 83
= 571 873
imp 2574 83
all 2575
imp 2576 83
+ 873 8
= 2089 2578
imp 2579 83
all 2580
imp 2581 83
imp 2055 2582
imp 2577 2583
= 577 2100
imp 2585 83
all 2586
imp 2587 83
+ 2164 0
+ 2100 8
= 2589 2590
imp 2591 83
all 2592
imp 2593 83
imp 97 2594
imp 2588 2595
all 2596
+ 639 0
= 2598 101
imp 2599 83
all 2600
imp 2601 83
+ 639 20
+ 2603 0
= 2604 124
imp 2605 83
all 2606
imp 2607 83
imp 97 2608
imp 2602 2609
all 2610
all 2611
spec 133 1648 520
spec 2612 2068 2613
spec 2597 2115 2614
spec 2584 0 2615
= 28 484
imp 2617 83
all 2618
imp 2619 83
= 571 2068
imp 2621 83
all 2622
imp 2623 83
imp 200 2624
imp 2620 2625
= 102 484
imp 2627 83
all 2628
imp 2629 83
+ 439 0
= 2631 2068
imp 2632 83
all 2633
imp 2634 83
imp 97 2635
imp 2630 2636
all 2637
spec 133 0 520
spec 132 484 2639
spec 2638 54 2640
spec 2626 8 2641
mp 488 2642 520
imp 1335 200
spec 99 54 520
spec 2644 8 2645
refl 8
law 2647
subst 380 8 54 520 2648
mp 1324 2646 2649
mp 278 2643 2650
mp 2573 2616 2651
mp 2048 2652 520
mp 2076 2568 2653
mp 2067 2070 2654
intro 2655
mp 2049 2059 2656
mp 570 2042 2657
intro 2658
+ 499 0
= 2660 484
imp 2661 83
all 2662
imp 2663 83
imp 2664 83
+ 927 54
+ 2666 0
= 2667 8
imp 2668 83
all 2669
imp 2670 83
imp 2671 83
= 10 2666
imp 2673 83
all 2674
imp 2675 83
imp 2672 2676
spec 293 545 520
spec 2677 484 2678
= 498 484
imp 2680 83
all 2681
imp 2682 83
spec 161 484 520
= 498 2666
imp 2685 83
all 2686
imp 2687 83
= 498 8
imp 2689 83
all 2690
imp 2691 83
imp 2671 2692
imp 2688 2693
= 498 20
imp 2695 83
all 2696
imp 2697 83
imp 97 2692
imp 2698 2699
all 2700
spec 114 497 520
spec 2701 545 2702
spec 2694 484 2703
+ 497 20
= 2705 545
spec 501 20 520
= 1508 0
+ 683 497
+ 674 2709
+ 51 2710
= 0 499
= 499 0
+ 683 484
+ 674 2714
+ 51 2715
+ 2716 1189
+ 2715 676
= 2718 2710
+ 700 484
+ 449 2720
+ 2721 688
+ 700 497
+ 449 2723
= 2722 2724
+ 51 2721
+ 2726 1198
+ 51 2724
= 2727 2728
imp 2725 2729
imp 853 2730
+ 717 484
+ 684 2732
+ 2733 705
= 2734 8
+ 51 2733
+ 2736 1207
= 2737 862
imp 2735 2738
imp 853 2739
all 2740
+ 733 484
+ 701 2742
+ 2743 722
= 2744 8
+ 51 2743
+ 2746 1217
= 2747 382
imp 2745 2748
imp 867 2749
all 2750
all 2751
* 54 456
+ 2753 484
+ 718 2754
+ 2755 101
= 2756 8
+ 51 2755
+ 2758 813
= 2759 382
imp 2757 2760
imp 867 2761
all 2762
all 2763
all 2764
spec 889 2715 890
spec 2765 676 2766
spec 2752 1 2767
spec 2741 2710 2768
spec 2731 0 2769
mp 853 2770 896
+ 2714 675
= 2772 2709
+ 2720 687
= 2774 2723
+ 51 2720
+ 2776 784
+ 51 2723
= 2777 2778
imp 2775 2779
imp 853 2780
+ 2732 704
= 2782 8
+ 51 2732
+ 2784 793
= 2785 862
imp 2783 2786
imp 853 2787
all 2788
+ 2742 721
= 2790 8
+ 51 2742
+ 2792 803
= 2793 382
imp 2791 2794
imp 867 2795
all 2796
all 2797
+ 2754 101
= 2799 8
+ 51 2754
+ 2801 813
= 2802 382
imp 2800 2803
imp 867 2804
all 2805
all 2806
all 2807
spec 889 2714 890
spec 2808 675 2809
spec 2798 1 2810
spec 2789 2709 2811
spec 2781 8 2812
mp 853 2813 896
+ 55 484
+ 2815 855
+ 55 497
= 2816 2817
imp 851 2818
imp 780 2819
= 2816 711
imp 861 2821
imp 780 2822
all 2823
= 2816 382
imp 861 2825
imp 799 2826
all 2827
all 2828
+ 2815 813
= 2830 382
imp 874 2831
imp 799 2832
all 2833
all 2834
all 2835
spec 829 484 842
spec 2836 54 2837
spec 2829 54 2838
spec 2824 497 2839
spec 2820 20 2840
mp 780 2841 848
mp 851 2842 908
mp 2773 2814 2843
mp 2719 2771 2844
= 524 2716
+ 674 2721
= 490 2847
+ 2847 0
= 499 2849
imp 1335 2850
imp 2848 2851
= 2666 11
imp 1335 2853
imp 928 2854
all 2855
= 1962 8
= 1968 11
imp 340 2858
imp 2857 2859
all 2860
all 2861
spec 445 524 520
spec 2862 54 2863
spec 2856 2716 2864
spec 2852 1189 2865
= 490 0
+ 683 1
+ 674 2868
+ 51 2869
+ 2870 944
+ 2869 943
= 2872 2715
+ 700 1
+ 449 2874
+ 2875 950
= 2876 2721
+ 51 2875
+ 2878 954
= 2879 2726
imp 2877 2880
imp 853 2881
+ 717 1
+ 684 2883
+ 2884 961
= 2885 8
+ 51 2884
+ 2887 965
= 2888 862
imp 2886 2889
imp 853 2890
all 2891
+ 733 1
+ 701 2893
+ 2894 973
= 2895 8
+ 51 2894
+ 2897 977
= 2898 382
imp 2896 2899
imp 867 2900
all 2901
all 2902
+ 2753 1
+ 718 2904
+ 2905 101
= 2906 8
+ 51 2905
+ 2908 813
= 2909 382
imp 2907 2910
imp 867 2911
all 2912
all 2913
all 2914
spec 889 2869 890
spec 2915 943 2916
spec 2903 1 2917
spec 2892 2715 2918
spec 2882 0 2919
mp 853 2920 896
+ 2868 671
= 2922 2714
+ 2874 685
= 2924 2720
+ 51 2874
+ 2926 1007
= 2927 2776
imp 2925 2928
imp 853 2929
+ 2883 702
= 2931 8
+ 51 2883
+ 2933 1015
= 2934 862
imp 2932 2935
imp 853 2936
all 2937
+ 2893 719
= 2939 8
+ 51 2893
+ 2941 1024
= 2942 382
imp 2940 2943
imp 867 2944
all 2945
all 2946
+ 2904 101
= 2948 8
+ 51 2904
+ 2950 813
= 2951 382
imp 2949 2952
imp 867 2953
all 2954
all 2955
all 2956
spec 889 2868 890
spec 2957 671 2958
spec 2947 1 2959
spec 2938 2714 2960
spec 2930 8 2961
mp 853 2962 896
+ 55 1
+ 2964 854
= 2965 2815
imp 1048 2966
imp 780 2967
= 2965 711
imp 1054 2969
imp 780 2970
all 2971
= 2965 382
imp 1054 2973
imp 799 2974
all 2975
all 2976
+ 2964 813
= 2978 382
imp 1065 2979
imp 799 2980
all 2981
all 2982
all 2983
spec 829 1 842
spec 2984 484 2985
spec 2977 54 2986
spec 2972 484 2987
spec 2968 20 2988
mp 780 2989 848
mp 1048 2990 1079
mp 2923 2963 2991
mp 2873 2921 2992
= 20 2870
+ 674 2875
= 101 2995
+ 2995 0
= 490 2997
imp 1087 2998
imp 2996 2999
= 927 11
imp 1087 3001
imp 1096 3002
all 3003
= 297 8
= 2012 11
imp 340 3006
imp 3005 3007
all 3008
all 3009
spec 445 20 520
spec 3010 484 3011
spec 3004 2870 3012
spec 3000 944 3013
= 0 2995
= 2995 0
+ 1 20
spec 6 20 520
+ 1 2869
+ 1 2875
= 3020 5
= 2875 0
+ 1 2868
+ 1 2874
= 3024 5
= 2874 0
+ 20 1
add0 20
law 3028
= 2874 2
spec 56 20 520
refl 2868
law 3032
subst 3030 683 20 3031 3033
subst 3026 3027 20 3029 3034
refl 3023
law 3036
subst 3025 2868 20 3035 3037
+ 0 2874
= 2875 3039
refl 2869
law 3041
subst 3040 674 1 1372 3042
subst 3022 3023 3017 3038 3043
subst 3022 3017 20 3018 3044
refl 3019
law 3046
subst 3021 2869 20 3045 3047
+ 0 2875
= 2995 3049
refl 2870
law 3051
subst 3050 51 1 1145 3052
subst 3016 3019 3017 3048 3053
subst 3016 3017 20 3018 3054
subst 3015 2870 20 3055 3052
mp 2994 3014 3056
mp 1083 3057 1184
subst 2867 2871 2716 2993 3058
mp 2846 2866 3059
mp 1317 3060 1354
subst 2713 2717 2711 2845 3061
refl 545
law 3063
subst 2712 545 2711 3062 3064
+ 674 666
+ 51 3066
+ 3067 2870
+ 3066 2869
= 3069 2710
+ 449 690
+ 3071 2875
= 3072 2724
+ 51 3071
+ 3074 2878
= 3075 2728
imp 3073 3076
imp 853 3077
+ 684 1410
+ 3079 2884
= 3080 8
+ 51 3079
+ 3082 2887
= 3083 862
imp 3081 3084
imp 853 3085
all 3086
+ 701 1421
+ 3088 2894
= 3089 8
+ 51 3088
+ 3091 2897
= 3092 382
imp 3090 3093
imp 867 3094
all 3095
all 3096
+ 718 1433
+ 3098 101
= 3099 8
+ 51 3098
+ 3101 813
= 3102 382
imp 3100 3103
imp 867 3104
all 3105
all 3106
all 3107
spec 889 3066 890
spec 3108 2869 3109
spec 3097 1 3110
spec 3087 2710 3111
spec 3078 0 3112
mp 853 3113 896
+ 666 2868
= 3115 2709
+ 690 2874
= 3117 2723
+ 51 690
+ 3119 2926
= 3120 2778
imp 3118 3121
imp 853 3122
+ 1410 2883
= 3124 8
+ 51 1410
+ 3126 2933
= 3127 862
imp 3125 3128
imp 853 3129
all 3130
+ 1421 2893
= 3132 8
+ 51 1421
+ 3134 2941
= 3135 382
imp 3133 3136
imp 867 3137
all 3138
all 3139
+ 51 1433
+ 3141 813
= 3142 382
imp 1477 3143
imp 867 3144
all 3145
all 3146
all 3147
spec 889 666 890
spec 3148 2868 3149
spec 3140 1 3150
spec 3131 2709 3151
spec 3123 8 3152
mp 853 3153 896
+ 857 2964
= 3155 2817
imp 1493 3156
imp 682 3157
= 3155 711
imp 1498 3159
imp 682 3160
all 3161
= 3155 382
imp 1498 3163
imp 716 3164
all 3165
all 3166
+ 857 740
= 3168 382
imp 1509 3169
imp 716 3170
all 3171
all 3172
all 3173
spec 756 497 769
spec 3174 1 3175
spec 3167 54 3176
spec 3162 497 3177
spec 3158 20 3178
mp 682 3179 775
mp 1493 3180 1523
mp 3116 3154 3181
mp 3070 3114 3182
= 497 3067
+ 674 3071
= 497 3185
+ 3185 0
= 1508 3187
imp 2538 3188
imp 3186 3189
= 497 8
= 116 0
+ 497 116
= 3193 11
imp 3192 3194
imp 3191 3195
all 3196
= 2705 11
imp 340 3198
imp 3191 3199
all 3200
all 3201
spec 445 497 520
spec 3202 20 3203
spec 3197 3067 3204
spec 3190 2870 3205
= 497 0
+ 1189 944
+ 676 943
= 3209 3066
+ 688 950
= 3211 3071
+ 1198 954
= 3213 3074
imp 3212 3214
imp 853 3215
+ 705 961
= 3217 8
+ 1207 965
= 3219 862
imp 3218 3220
imp 853 3221
all 3222
+ 722 973
= 3224 8
+ 1217 977
= 3226 382
imp 3225 3227
imp 867 3228
all 3229
all 3230
spec 2288 943 2289
spec 3231 1 3232
spec 3223 3066 3233
spec 3216 0 3234
mp 853 3235 896
+ 784 1007
= 3237 3119
imp 1593 3238
imp 853 3239
+ 793 1015
= 3241 862
imp 1599 3242
imp 853 3243
all 3244
+ 803 1024
= 3246 382
imp 1606 3247
imp 867 3248
all 3249
all 3250
spec 1278 671 1279
spec 3251 1 3252
spec 3245 666 3253
spec 3240 8 3254
mp 853 3255 896
mp 1591 3256 1653
mp 3210 3236 3257
= 1626 1320
imp 1087 3259
imp 1319 3260
= 1626 11
imp 1087 3262
imp 1324 3263
all 3264
spec 1329 484 1330
spec 3265 1189 3266
spec 3261 944 3267
mp 1317 3268 1354
mp 1083 3269 1184
subst 1647 3208 3067 3258 3270
spec 447 484 520
subst 3207 1626 3067 3271 3272
mp 3184 3206 3273
mp 2994 3274 3056
subst 2708 3068 2711 3183 3275
subst 2708 2711 545 3065 3276
mp 2706 2707 3277
intro 3278
mp 503 2704 3279
mp 2664 3280 520
mp 2683 2684 3281
intro 3282
mp 2665 2679 3283
mp 503 520 3284
mp 504 2659 3285
intro 3286
= 1936 54
imp 3288 83
all 3289
imp 3290 83
imp 3291 83
= 1948 8
imp 3293 83
all 3294
imp 3295 83
imp 3296 83
= 10 927
imp 3298 83
all 3299
imp 3300 83
imp 3297 3301
spec 293 524 520
spec 3302 54 3303
= 489 54
imp 3305 83
all 3306
imp 3307 83
spec 161 54 520
= 489 927
imp 3310 83
all 3311
imp 3312 83
imp 3296 1985
imp 3313 3314
= 489 20
imp 3316 83
all 3317
imp 3318 83
imp 97 1985
imp 3319 3320
all 3321
spec 114 484 520
spec 3322 524 3323
spec 3315 54 3324
= 2060 524
spec 492 20 520
= 873 0
= 0 490
refl 524
law 3330
subst 3329 524 2716 3059 3331
+ 944 2870
+ 943 2869
= 3334 2715
+ 950 2875
= 3336 2721
+ 954 2878
= 3338 2726
imp 3337 3339
imp 853 3340
+ 961 2884
= 3342 8
+ 965 2887
= 3344 862
imp 3343 3345
imp 853 3346
all 3347
+ 973 2894
= 3349 8
+ 977 2897
= 3351 382
imp 3350 3352
imp 867 3353
all 3354
all 3355
spec 2493 2869 2494
spec 3356 1 3357
spec 3348 2715 3358
spec 3341 0 3359
mp 853 3360 896
+ 671 2868
= 3362 2714
+ 685 2874
= 3364 2720
+ 1007 2926
= 3366 2776
imp 3365 3367
imp 853 3368
+ 702 2883
= 3370 8
+ 1015 2933
= 3372 862
imp 3371 3373
imp 853 3374
all 3375
+ 719 2893
= 3377 8
+ 1024 2941
= 3379 382
imp 3378 3380
imp 867 3381
all 3382
all 3383
+ 2515 813
= 3385 382
imp 811 3386
imp 867 3387
all 3388
all 3389
all 3390
spec 889 671 890
spec 3391 2868 3392
spec 3384 1 3393
spec 3376 2714 3394
spec 3369 8 3395
mp 853 3396 896
+ 854 2964
= 3398 2815
imp 2415 3399
imp 682 3400
= 3398 711
imp 2420 3402
imp 682 3403
all 3404
= 3398 382
imp 2420 3406
imp 716 3407
all 3408
all 3409
+ 854 740
= 3411 382
imp 874 3412
imp 716 3413
all 3414
all 3415
all 3416
spec 756 484 769
spec 3417 1 3418
spec 3410 54 3419
spec 3405 484 3420
spec 3401 20 3421
mp 682 3422 775
mp 2415 3423 902
mp 3363 3397 3424
mp 3335 3361 3425
= 873 2533
imp 2538 3427
imp 2532 3428
= 2100 11
imp 3192 3430
imp 2537 3431
all 3432
spec 2547 20 2548
spec 3433 944 3434
spec 3429 2870 3435
+ 1189 1189
+ 676 676
= 3438 943
+ 688 688
= 3440 950
+ 1198 1198
= 3442 954
imp 3441 3443
imp 853 3444
+ 705 705
= 3446 8
+ 1207 1207
= 3448 862
imp 3447 3449
imp 853 3450
all 3451
+ 722 722
= 3453 8
+ 1217 1217
= 3455 382
imp 3454 3456
imp 867 3457
all 3458
all 3459
spec 2288 676 2289
spec 3460 1 3461
spec 3452 943 3462
spec 3445 0 3463
mp 853 3464 896
+ 784 784
= 3466 1007
imp 1720 3467
imp 853 3468
+ 793 793
= 3470 862
imp 1727 3471
imp 853 3472
all 3473
+ 803 803
= 3475 382
imp 1735 3476
imp 867 3477
all 3478
all 3479
spec 1278 675 1279
spec 3480 1 3481
spec 3474 671 3482
spec 3469 8 3483
mp 853 3484 896
mp 1718 3485 1778
mp 3439 3465 3486
= 1748 1320
imp 1335 3488
imp 1319 3489
= 1748 11
imp 1335 3491
imp 1324 3492
all 3493
spec 1329 54 1330
spec 3494 1189 3495
spec 3490 1189 3496
mp 1317 3497 1354
mp 1317 3498 1354
subst 1769 3437 944 3487 3499
spec 447 54 520
subst 1087 1748 944 3500 3501
mp 1083 3436 3502
mp 2994 3503 3056
subst 3328 3333 2716 3426 3504
subst 3328 2716 524 3332 3505
mp 3326 3327 3506
intro 3507
mp 494 3325 3508
mp 3291 3509 520
mp 3308 3309 3510
intro 3511
mp 3292 3304 3512
mp 494 520 3513
mp 495 3287 3514
intro 3515
imp 565 83
imp 547 3517
mp 565 520 520
intro 3519
intro 3520
mp 3518 520 3521
intro 3522
dne 3523
mp 565 3516 3524
intro 3525
mp 547 520 520
intro 3527
intro 3528
mp 3518 520 3529
intro 3530
dne 3531
mp 547 3526 3532
intro 3533
imp 544 83
imp 526 3535
mp 544 520 520
intro 3537
intro 3538
mp 3536 520 3539
intro 3540
dne 3541
mp 544 3534 3542
intro 3543
mp 526 520 520
intro 3545
intro 3546
mp 3536 520 3547
intro 3548
dne 3549
mp 526 3544 3550
intro 3551
mp 508 520 3552
= 5 54
imp 3554 83
all 3555
imp 3556 83
= 196 1
imp 3558 83
all 3559
imp 3560 83
= 11 54
imp 3562 83
all 3563
imp 3564 83
imp 3565 1335
imp 200 3566
spec 194 54 520
spec 3567 1 3568
= 196 54
imp 3570 83
all 3571
imp 3572 83
imp 3573 83
imp 200 83
= 11 1
imp 3576 83
all 3577
imp 3578 83
imp 3575 3579
spec 478 1 520
spec 3580 54 3581
s 1941
+ 3583 0
= 3584 1941
imp 3585 83
all 3586
imp 3587 83
+ 598 0
spec 161 3589 520
+ 21 484
+ 3591 0
= 3592 1941
imp 3593 83
all 3594
imp 3595 83
= 3584 3591
imp 3597 83
all 3598
imp 3599 83
s 1795
+ 3601 0
+ 439 484
= 3602 3603
imp 3604 83
all 3605
imp 3606 83
+ 3603 0
= 3608 8
imp 3609 83
all 3610
imp 3611 83
= 3602 8
imp 3613 83
all 3614
imp 3615 83
imp 3612 3616
imp 3607 3617
+ 54 116
+ 3619 101
s 3620
+ 3621 0
= 3622 20
imp 3623 83
all 3624
imp 3625 83
= 3622 8
imp 3627 83
all 3628
imp 3629 83
imp 97 3630
imp 3626 3631
all 3632
+ 11 484
s 3589
spec 114 3635 520
spec 3633 3634 3636
spec 3618 3589 3637
+ 3635 1
= 3639 3634
spec 3598 1 520
+ 3583 1
= 3642 0
= 0 3591
= 3591 0
+ 55 941
+ 3646 944
+ 55 949
+ 3648 954
= 3649 1563
imp 952 3650
imp 780 3651
+ 55 960
+ 3653 965
= 3654 711
imp 963 3655
imp 780 3656
all 3657
+ 55 972
+ 3659 977
= 3660 382
imp 975 3661
imp 799 3662
all 3663
all 3664
+ 55 985
+ 3666 813
= 3667 382
imp 987 3668
imp 799 3669
all 3670
all 3671
all 3672
spec 829 941 842
spec 3673 943 3674
spec 3665 54 3675
spec 3658 672 3676
spec 3652 0 3677
mp 780 3678 848
mp 947 3679 1081
= 11 3646
+ 665 949
= 21 3682
+ 3682 0
= 3591 3684
imp 1087 3685
imp 3683 3686
= 439 8
= 3603 11
imp 1087 3689
imp 3688 3690
all 3691
+ 459 20
= 3693 11
imp 340 3694
imp 460 3695
all 3696
all 3697
spec 445 11 520
spec 3698 484 3699
spec 3692 3646 3700
spec 3687 944 3701
= 21 0
+ 942 1191
+ 941 1190
= 3705 941
+ 949 1195
= 3707 949
+ 953 1199
= 3709 3648
imp 3708 3710
imp 682 3711
+ 960 1204
= 3713 8
+ 964 1208
= 3715 711
imp 3714 3716
imp 682 3717
all 3718
+ 972 1214
= 3720 8
+ 976 1218
= 3722 382
imp 3721 3723
imp 716 3724
all 3725
all 3726
+ 988 740
= 3728 382
imp 987 3729
imp 716 3730
all 3731
all 3732
all 3733
spec 756 941 769
spec 3734 1190 3735
spec 3727 54 3736
spec 3719 941 3737
spec 3712 0 3738
mp 682 3739 775
+ 940 940
= 3741 940
+ 948 948
= 3743 948
+ 1006 1247
= 3745 1006
imp 3744 3746
imp 780 3747
+ 959 959
= 3749 8
+ 1014 1254
= 3751 711
imp 3750 3752
imp 780 3753
all 3754
+ 971 971
= 3756 8
+ 1023 1262
= 3758 382
imp 3757 3759
imp 799 3760
all 3761
all 3762
spec 1040 940 1041
spec 3763 54 3764
spec 3755 940 3765
spec 3748 8 3766
mp 780 3767 848
+ 1049 1049
= 3769 1049
imp 853 3770
imp 853 3771
= 852 8
= 3769 862
imp 3773 3774
imp 853 3775
all 3776
= 3769 382
imp 3773 3778
imp 867 3779
all 3780
all 3781
spec 1072 1 1073
spec 3782 1 3783
spec 3777 1 3784
spec 3772 20 3785
mp 853 3786 896
mp 853 3787 896
mp 3742 3768 3788
mp 3706 3740 3789
= 21 1088
imp 93 3791
imp 1086 3792
spec 1101 0 1102
spec 443 942 3794
spec 3793 1191 3795
mp 1084 3796 1151
mp 1316 3797 1389
subst 3703 3704 3646 3790 3798
mp 3681 3702 3799
mp 1083 3800 1184
subst 3645 3647 1557 3680 3801
refl 3634
law 3803
subst 3644 3634 1557 3802 3804
+ 1557 1399
+ 1563 1405
= 3807 1563
imp 2362 3808
imp 780 3809
+ 1570 1415
= 3811 711
imp 2368 3812
imp 780 3813
all 3814
+ 1578 1426
= 3816 382
imp 2375 3817
imp 799 3818
all 3819
all 3820
+ 55 736
+ 3822 813
= 3823 382
imp 738 3824
imp 799 3825
all 3826
all 3827
all 3828
spec 829 672 842
spec 3829 1190 3830
spec 3821 54 3831
spec 3815 672 3832
spec 3810 0 3833
mp 780 3834 848
mp 2360 3835 2436
= 3635 1557
+ 665 686
= 3583 3838
+ 3838 0
= 3642 3840
imp 1531 3841
imp 3839 3842
= 3601 8
+ 3601 1
= 3845 11
imp 1531 3846
imp 3844 3847
all 3848
= 3621 8
+ 3621 20
= 3851 11
imp 340 3852
imp 3850 3853
all 3854
all 3855
spec 445 3635 520
spec 3856 1 3857
spec 3849 1557 3858
spec 3843 1399 3859
= 3583 0
+ 54 3589
+ 54 1941
= 3863 0
+ 55 1671
+ 1189 3865
+ 55 1676
+ 1198 3867
= 3868 1563
imp 1678 3869
imp 682 3870
+ 55 1684
+ 1207 3872
= 3873 711
imp 1686 3874
imp 682 3875
all 3876
+ 55 1693
+ 1217 3878
= 3879 382
imp 1695 3880
imp 716 3881
all 3882
all 3883
spec 1236 1671 1237
spec 3884 54 3885
spec 3877 672 3886
spec 3871 0 3887
mp 682 3888 775
mp 1675 3889 1779
= 3589 3865
= 1941 0
= 3863 1320
imp 3892 3893
imp 1319 3894
= 1795 0
+ 54 1795
= 3897 11
imp 3896 3898
imp 1324 3899
all 3900
spec 1329 3589 1330
spec 3901 1189 3902
spec 3895 3865 3903
mp 1317 3904 1354
+ 1672 1191
+ 1671 1190
= 3907 1671
+ 1676 1195
= 3909 1676
+ 1679 1199
= 3911 3867
imp 3910 3912
imp 682 3913
+ 1684 1204
= 3915 8
+ 1687 1208
= 3917 711
imp 3916 3918
imp 682 3919
all 3920
+ 1693 1214
= 3922 8
+ 1696 1218
= 3924 382
imp 3923 3925
imp 716 3926
all 3927
all 3928
+ 733 1225
+ 3930 101
= 3931 8
+ 51 3930
+ 3933 740
= 3934 382
imp 3932 3935
imp 716 3936
all 3937
all 3938
all 3939
spec 756 1671 769
spec 3940 1190 3941
spec 3929 54 3942
spec 3921 1671 3943
spec 3914 0 3944
mp 682 3945 775
+ 1721 1247
= 3947 1721
imp 1246 3948
imp 780 3949
+ 1728 1254
= 3951 711
imp 1253 3952
imp 780 3953
all 3954
+ 1736 1262
= 3956 382
imp 1261 3957
imp 799 3958
all 3959
all 3960
+ 55 1225
+ 3962 813
= 3963 382
imp 1270 3964
imp 799 3965
all 3966
all 3967
all 3968
spec 829 675 842
spec 3969 940 3970
spec 3961 54 3971
spec 3955 675 3972
spec 3950 8 3973
mp 780 3974 848
mp 1244 3975 1313
mp 3908 3946 3976
= 598 1672
+ 674 1676
= 618 3979
+ 3979 0
= 1941 3981
imp 93 3982
imp 3980 3983
= 3619 8
+ 3619 20
= 3986 11
imp 340 3987
imp 3985 3988
all 3989
all 3990
spec 445 598 520
spec 3991 0 3992
spec 1799 1672 3993
spec 3984 1191 3994
= 618 0
+ 1189 942
+ 676 941
= 3998 1671
+ 688 949
= 4000 1676
+ 1198 953
= 4002 1679
imp 4001 4003
imp 853 4004
+ 705 960
= 4006 8
+ 1207 964
= 4008 862
imp 4007 4009
imp 853 4010
all 4011
+ 722 972
= 4013 8
+ 1217 976
= 4015 382
imp 4014 4016
imp 867 4017
all 4018
all 4019
spec 2288 941 2289
spec 4020 1 4021
spec 4012 1671 4022
spec 4005 0 4023
mp 853 4024 896
+ 784 1006
= 4026 1721
imp 1246 4027
imp 682 4028
+ 793 1014
= 4030 711
imp 1253 4031
imp 682 4032
all 4033
+ 803 1023
= 4035 382
imp 1261 4036
imp 716 4037
all 4038
all 4039
spec 1619 940 1620
spec 4040 54 4041
spec 4034 675 4042
spec 4029 8 4043
mp 682 4044 775
mp 1244 4045 1313
mp 3999 4025 4046
= 618 1320
imp 340 4048
imp 1319 4049
= 638 11
imp 2538 4051
imp 1324 4052
all 4053
spec 1329 8 1330
spec 4054 1189 4055
spec 4050 942 4056
mp 1317 4057 1354
mp 1084 4058 1151
subst 3996 3997 1672 4047 4059
mp 3978 3995 4060
mp 1316 4061 1389
subst 3892 3906 3865 3977 4062
mp 3891 3905 4063
subst 3864 3866 1557 3890 4064
spec 447 3589 520
subst 3861 3862 1557 4065 4066
mp 3837 3860 4067
mp 1527 4068 1924
subst 3643 3806 1557 3836 4069
subst 3643 1557 3634 3805 4070
mp 3640 3641 4071
intro 4072
mp 3600 3638 4073
= 22 618
imp 4075 83
all 4076
imp 4077 83
= 2631 638
imp 4079 83
all 4080
imp 4081 83
= 3608 1954
imp 4083 83
all 4084
imp 4085 83
imp 1985 4086
imp 4082 4087
+ 459 0
= 4089 3619
imp 4090 83
all 4091
imp 4092 83
+ 3693 0
+ 3619 8
= 4094 4095
imp 4096 83
all 4097
imp 4098 83
imp 97 4099
imp 4093 4100
all 4101
+ 297 116
+ 4103 0
= 4104 101
imp 4105 83
all 4106
imp 4107 83
+ 4103 20
+ 4109 0
= 4110 124
imp 4111 83
all 4112
imp 4113 83
imp 97 4114
imp 4108 4115
all 4116
all 4117
spec 133 11 520
spec 4118 598 4119
spec 4102 484 4120
spec 4088 0 4121
= 2631 598
imp 4123 83
all 4124
imp 4125 83
imp 97 4126
imp 1989 4127
spec 2006 0 2023
spec 4128 8 4129
mp 483 4130 520
mp 184 4131 520
mp 4078 4122 4132
mp 1985 4133 2034
mp 3596 4074 4134
mp 3588 3590 4135
intro 4136
mp 3574 3582 4137
mp 3561 3569 4138
= 489 1
imp 4140 83
all 4141
imp 4142 83
imp 4143 83
imp 1985 83
imp 4145 3565
spec 478 54 520
spec 4146 1 4147
spec 161 1 520
= 196 484
imp 4150 83
all 4151
imp 4152 83
imp 1985 200
imp 4153 4154
imp 97 200
imp 278 4156
all 4157
spec 114 54 520
spec 4158 484 4159
spec 4155 1 4160
spec 4151 54 520
subst 504 484 944 3502 1181
= 779 0
+ 1189 1399
+ 1198 1405
= 4166 1198
imp 1197 4167
imp 853 4168
+ 1207 1415
= 4170 862
imp 1206 4171
imp 853 4172
all 4173
+ 1217 1426
= 4175 382
imp 1216 4176
imp 867 4177
all 4178
all 4179
spec 2288 1190 2289
spec 4180 1 4181
spec 4174 676 4182
spec 4169 0 4183
mp 853 4184 896
mp 1194 4185 1314
= 779 1320
imp 1531 4187
imp 1319 4188
= 779 11
imp 1531 4190
imp 1324 4191
all 4192
spec 1329 1 1330
spec 4193 1189 4194
spec 4189 1399 4195
mp 1317 4196 1354
mp 1527 4197 1924
subst 4164 4165 1189 4186 4198
spec 447 1 520
subst 1335 779 1189 4199 4200
mp 1317 3497 4201
mp 1317 4202 1354
subst 1769 3437 944 3487 4203
subst 1769 944 484 4163 4204
mp 1749 4162 4205
intro 4206
mp 4153 4161 4207
mp 4143 4208 520
mp 3561 4149 4209
intro 4210
mp 4144 4148 4211
mp 3557 4139 4212
intro 4213
mp 504 4214 3285
intro 4215
mp 495 4216 3514
intro 4217
mp 565 4218 3524
intro 4219
mp 547 4220 3532
intro 4221
mp 544 4222 3542
intro 4223
mp 526 4224 3550
intro 4225
mp 510 3553 4226
intro 4227
mp 513 523 4228
imp 291 83
spec 477 8 596
+ 598 20
s 4232
+ 4233 0
= 4234 4232
imp 4235 83
all 4236
imp 4237 83
+ 196 8
spec 161 4239 520
= 609 4232
imp 4241 83
all 4242
imp 4243 83
= 4234 608
imp 4245 83
all 4246
imp 4247 83
+ 618 101
s 4249
+ 4250 0
= 4251 622
imp 4252 83
all 4253
imp 4254 83
= 4251 8
imp 4256 83
all 4257
imp 4258 83
imp 631 4259
imp 4255 4260
+ 638 116
s 4262
+ 4263 0
= 4264 20
imp 4265 83
all 4266
imp 4267 83
= 4264 8
imp 4269 83
all 4270
imp 4271 83
imp 97 4272
imp 4268 4273
all 4274
s 4239
spec 114 4276 520
spec 4275 655 4277
spec 4261 4239 4278
+ 4276 54
= 4280 655
spec 4246 54 520
+ 4233 54
= 4283 0
+ 1557 1189
+ 1563 1198
= 4286 696
imp 692 4287
imp 780 4288
+ 1570 1207
= 4290 711
imp 707 4291
imp 780 4292
all 4293
+ 1578 1217
= 4295 382
imp 724 4296
imp 799 4297
all 4298
all 4299
spec 3829 676 3830
spec 4300 54 4301
spec 4294 667 4302
spec 4289 0 4303
mp 780 4304 848
mp 680 4305 910
= 4276 1557
= 4233 3838
= 4283 3840
imp 1335 4309
imp 4308 4310
= 4250 8
+ 4250 54
= 4313 11
imp 1335 4314
imp 4312 4315
all 4316
= 4263 8
+ 4263 20
= 4319 11
imp 340 4320
imp 4318 4321
all 4322
all 4323
spec 445 4276 520
spec 4324 54 4325
spec 4317 1557 4326
spec 4311 1189 4327
= 4233 0
+ 54 4239
+ 54 4232
= 4331 0
= 4239 3865
= 4232 0
= 4331 1320
imp 4334 4335
imp 1319 4336
= 4249 0
+ 54 4249
= 4339 11
imp 4338 4340
imp 1324 4341
all 4342
spec 1329 4239 1330
spec 4343 1189 4344
spec 4337 3865 4345
mp 1317 4346 1354
+ 677 942
+ 694 953
= 4349 3867
imp 4001 4350
imp 780 4351
+ 709 964
= 4353 711
imp 4007 4354
imp 780 4355
all 4356
+ 726 976
= 4358 382
imp 4014 4359
imp 799 4360
all 4361
all 4362
spec 1710 941 1711
spec 4363 54 4364
spec 4357 1671 4365
spec 4352 0 4366
mp 780 4367 848
mp 3999 4368 4046
= 4232 1785
imp 340 4370
imp 1784 4371
= 4249 11
imp 2538 4373
imp 1789 4374
all 4375
spec 1800 8 1801
spec 4376 677 4377
spec 4372 942 4378
mp 1782 4379 1391
mp 1084 4380 1151
subst 4334 4348 3865 4369 4381
mp 4333 4347 4382
subst 4332 3866 1557 3890 4383
spec 447 4239 520
subst 4329 4330 1557 4384 4385
mp 4307 4328 4386
mp 1317 4387 1354
subst 4284 4285 668 4306 4388
subst 4284 668 655 1398 4389
mp 4281 4282 4390
intro 4391
mp 4248 4279 4392
spec 1947 8 1980
mp 1935 4394 2035
mp 291 4395 520
mp 4244 4393 4396
mp 4238 4240 4397
intro 4398
mp 4230 4231 4399
intro 4400
mp 504 4401 3285
intro 4402
mp 495 4403 3514
intro 4404
mp 565 4405 3524
intro 4406
mp 547 4407 3532
intro 4408
mp 544 4409 3542
intro 4410
mp 526 4411 3550
mp 97 4229 4412
intro 4413
imp 546 1170
+ 556 484
= 4416 484
imp 4417 83
all 4418
imp 4419 83
imp 4420 83
imp 503 4421
imp 4422 83
imp 551 4423
imp 4424 83
imp 4415 4425
imp 4426 83
imp 3518 83
= 499 1
= 8 484
imp 4429 4430
= 196 2666
imp 4432 83
all 4433
imp 4434 83
= 149 2666
imp 4436 83
all 4437
imp 4438 83
* 2666 0
+ 4440 20
= 4441 484
imp 4442 83
all 4443
imp 4444 83
imp 4445 83
imp 4439 4446
imp 4447 83
imp 4435 4448
imp 4449 83
imp 4431 4450
imp 4451 83
imp 4429 504
+ 4440 8
= 4454 484
imp 4455 83
all 4456
imp 4457 83
imp 4458 83
imp 2676 4459
imp 4460 83
imp 4435 4461
imp 4462 83
imp 4453 4463
imp 4464 83
imp 4465 93
imp 4452 4466
= 2666 1
imp 4468 4430
+ 1962 54
= 196 4470
imp 4471 83
all 4472
imp 4473 83
= 149 4470
imp 4475 83
all 4476
imp 4477 83
* 4470 0
+ 4479 20
= 4480 484
imp 4481 83
all 4482
imp 4483 83
imp 4484 83
imp 4478 4485
imp 4486 83
imp 4474 4487
imp 4488 83
imp 4469 4489
imp 4490 83
imp 4468 504
= 10 4470
imp 4493 83
all 4494
imp 4495 83
+ 4479 8
= 4497 484
imp 4498 83
all 4499
imp 4500 83
imp 4501 83
imp 4496 4502
imp 4503 83
imp 4474 4504
imp 4505 83
imp 4492 4506
imp 4507 83
imp 4508 93
imp 4491 4509
all 4510
imp 245 4430
= 408 484
imp 4513 83
all 4514
imp 4515 83
imp 4516 83
imp 407 4517
imp 4518 83
imp 251 4519
imp 4520 83
imp 4512 4521
imp 4522 83
imp 245 504
= 355 484
imp 4525 83
all 4526
imp 4527 83
imp 4528 83
imp 230 4529
imp 4530 83
imp 251 4531
imp 4532 83
imp 4524 4533
imp 4534 83
imp 4535 93
imp 4523 4536
all 4537
all 4538
spec 424 484 520
spec 4539 545 4540
spec 4511 0 4541
spec 4467 484 4542
mp 4428 4543 520
intro 1181
mp 4415 520 4545
mp 503 520 520
* 545 1
+ 4548 484
= 4549 484
spec 4418 1 520
* 499 1
+ 4552 484
= 4553 0
= 0 1748
add0 54
law 4556
subst 1771 779 54 4557 1773
subst 1769 1770 484 4558 1776
refl 1748
law 4560
subst 4555 1748 484 4559 4561
subst 504 484 1748 4562 1181
+ 1 1748
spec 6 1748 520
= 1047 5
refl 1047
law 4567
subst 4566 484 1748 4562 4568
+ 0 484
= 4553 4570
= 4552 0
+ 54 618
+ 54 4573
* 4574 1
mul0 4574
law 4576
* 0 1
= 4552 4578
+ 4573 54
+ 54 638
+ 4581 54
= 4582 0
+ 618 54
+ 54 4584
+ 638 54
+ 54 4586
= 4587 196
= 4586 0
= 2299 196
+ 0 101
= 102 4591
spec 18 20 520
spec 4592 54 4593
refl 2264
law 4595
subst 4590 566 618 4594 4596
+ 638 0
+ 54 102
= 4598 4599
+ 54 11
= 3589 4601
all 4602
spec 26 54 520
spec 4603 20 4604
spec 4600 54 4605
subst 4589 2264 4573 4597 4606
refl 4585
law 4608
subst 4588 4584 4573 4607 4609
+ 4581 0
+ 54 4598
= 4611 4612
spec 4603 618 4604
spec 4613 54 4614
subst 4583 4585 4574 4610 4615
= 499 1648
+ 20 1748
+ 101 1748
= 4619 0
+ 101 196
= 4621 4599
+ 116 11
+ 8 117
= 4623 4624
all 4625
spec 37 20 520
spec 4626 54 4627
spec 4622 54 4628
subst 4620 2264 4573 4597 4629
= 490 102
subst 4631 484 1748 4562 3331
subst 2867 4618 4573 4630 4632
subst 4617 524 4573 4633 3064
subst 2713 4580 4574 4616 4634
refl 4548
law 4636
subst 4579 545 4574 4635 4637
subst 4572 4575 1 4577 4638
refl 4549
law 4640
subst 4571 4548 1 4639 4641
subst 4554 1047 4564 4569 4642
subst 4554 4564 1748 4565 4643
subst 4554 1748 484 4563 4644
mp 4550 4551 4645
intro 4646
mp 4420 4547 4647
intro 4648
intro 4649
mp 4424 4546 4650
intro 4651
mp 4427 4544 4652
intro 4653
mp 505 4414 4654
intro 4655
imp 525 1345
+ 535 54
= 4658 54
imp 4659 83
all 4660
imp 4661 83
imp 4662 83
imp 494 4663
imp 4664 83
imp 530 4665
imp 4666 83
imp 4657 4667
imp 4668 83
imp 3536 83
= 490 1
= 20 54
imp 4671 4672
= 196 927
imp 4674 83
all 4675
imp 4676 83
= 318 927
imp 4678 83
all 4679
imp 4680 83
* 927 0
+ 4682 101
= 4683 54
imp 4684 83
all 4685
imp 4686 83
imp 4687 83
imp 4681 4688
imp 4689 83
imp 4677 4690
imp 4691 83
imp 4673 4692
imp 4693 83
= 0 54
imp 4671 4695
+ 4682 8
= 4697 54
imp 4698 83
all 4699
imp 4700 83
imp 4701 83
imp 3301 4702
imp 4703 83
imp 4677 4704
imp 4705 83
imp 4696 4706
imp 4707 83
imp 4708 340
imp 4694 4709
= 927 1
imp 4711 495
= 196 1962
imp 4713 83
all 4714
imp 4715 83
= 149 1962
imp 4717 83
all 4718
imp 4719 83
* 1962 0
+ 4721 20
= 4722 54
imp 4723 83
all 4724
imp 4725 83
imp 4726 83
imp 4720 4727
imp 4728 83
imp 4716 4729
imp 4730 83
imp 4712 4731
imp 4732 83
imp 4711 4695
= 10 1962
imp 4735 83
all 4736
imp 4737 83
+ 4721 8
= 4739 54
imp 4740 83
all 4741
imp 4742 83
imp 4743 83
imp 4738 4744
imp 4745 83
imp 4716 4746
imp 4747 83
imp 4734 4748
imp 4749 83
imp 4750 93
imp 4733 4751
all 4752
imp 245 495
= 408 54
imp 4755 83
all 4756
imp 4757 83
imp 4758 83
imp 407 4759
imp 4760 83
imp 251 4761
imp 4762 83
imp 4754 4763
imp 4764 83
imp 245 4695
= 355 54
imp 4767 83
all 4768
imp 4769 83
imp 4770 83
imp 230 4771
imp 4772 83
imp 251 4773
imp 4774 83
imp 4766 4775
imp 4776 83
imp 4777 93
imp 4765 4778
all 4779
all 4780
spec 424 54 520
spec 4781 524 4782
spec 4753 8 4783
spec 4710 54 4784
mp 4670 4785 520
intro 1351
mp 4657 520 4787
mp 494 520 520
* 524 1
+ 4790 54
= 4791 54
spec 4660 1 520
* 490 1
+ 4794 54
= 4795 0
= 4795 1648
= 4794 0
* 4573 1
mul0 4573
law 4800
= 4794 4578
refl 4790
law 4803
subst 4802 524 4573 4633 4804
subst 4798 4799 1 4801 4805
refl 4791
law 4807
subst 4797 4790 1 4806 4808
subst 4796 681 54 775 4809
mp 4792 4793 4810
intro 4811
mp 4662 4789 4812
intro 4813
intro 4814
mp 4666 4788 4815
intro 4816
mp 4669 4786 4817
intro 4818
mp 496 4656 4819
intro 4820
imp 4465 488
imp 246 504
= 382 484
imp 4824 83
all 4825
imp 4826 83
imp 4827 83
imp 291 4828
imp 4829 83
imp 278 4830
imp 4831 83
imp 4823 4832
imp 4833 83
imp 4834 488
all 4835
spec 400 484 520
spec 4836 545 4837
spec 4822 0 4838
mp 4428 4839 520
mp 488 4821 4840
intro 4841
imp 4708 3565
imp 246 4695
= 382 54
imp 4845 83
all 4846
imp 4847 83
imp 4848 83
imp 291 4849
imp 4850 83
imp 278 4851
imp 4852 83
imp 4844 4853
imp 4854 83
imp 4855 3565
all 4856
spec 400 54 520
spec 4857 524 4858
spec 4843 8 4859
mp 4670 4860 520
mp 483 4842 4861
intro 4862
intro 4863
gen 4864
gen 4865
gen 4866
intro 4867
imp 184 83
spec 293 0 520
spec 292 8 4870
mp 4869 4871 520
mp 166 520 4872
intro 4873
dne 4874
intro 4875
gen 4876
gen 4877
mp 479 4868 4878
intro 4879
v n7
* 4881 8
+ 4882 297
* 456 8
+ 4884 116
+ 4883 4885
= 4886 0
* 457 0
+ 4888 459
+ 4881 456
* 4890 8
+ 4891 4103
= 4892 0
+ 70 459
+ 137 4103
+ 137 0
= 4895 4896
refl 4894
law 4898
subst 4897 459 8 520 4899
+ 64 4103
= 4892 4901
refl 4889
law 4903
subst 4902 457 20 520 4904
subst 4893 4894 382 4900 4905
* 0 297
* 0 456
+ 101 116
+ 4908 4909
+ 4907 4910
= 0 4892
+ 4907 4908
+ 4913 4909
* 8 456
* 8 4881
+ 4915 4916
+ 4917 0
+ 4916 0
+ 4915 4919
= 4918 4920
* 20 4881
+ 4922 8
+ 4923 0
+ 4922 11
= 4924 4925
all 4926
spec 26 4907 520
spec 4927 4908 4928
spec 4921 4909 4929
+ 4913 459
+ 4917 4103
= 4932 4918
+ 0 297
= 2007 4934
spec 18 116 520
spec 4935 101 4936
refl 4931
law 4938
subst 4933 459 4909 4937 4939
+ 0 4103
= 4892 4941
= 4891 0
+ 297 456
* 4944 0
+ 456 4881
* 4946 8
= 4947 0
+ 463 461
+ 4884 4882
= 4950 0
+ 4907 461
+ 4915 4882
+ 4915 0
= 4953 4954
* 4881 0
* 0 4881
= 4956 4957
spec 66 456 520
spec 4958 0 4959
refl 4952
law 4961
subst 4955 461 4908 4960 4962
+ 0 4882
= 4950 4964
= 461 4908
spec 66 297 520
spec 4966 0 4967
refl 4949
law 4969
subst 4965 463 4907 4968 4970
subst 4951 4952 4913 4963 4971
* 4946 0
+ 461 4956
= 4973 4974
+ 4881 8
* 4976 0
+ 4956 59
= 4977 4978
all 4979
spec 80 297 520
spec 4980 456 4981
spec 4975 0 4982
subst 4948 4949 4913 4972 4983
= 4891 64
+ 4881 0
+ 0 4881
= 4986 4987
spec 18 456 520
spec 4988 297 4989
refl 4888
law 4991
subst 4985 457 4944 4990 4992
subst 4943 4945 4913 4984 4993
subst 4942 4888 4913 4994 4904
subst 4893 4931 4914 4940 4995
subst 4893 4914 4911 4930 4996
subst 4912 4889 4911 4997 4904
+ 4908 116
+ 4907 101
+ 4999 5000
+ 4916 297
+ 4915 116
+ 5002 5003
= 5004 0
+ 4907 4909
+ 4908 5006
+ 4916 4954
= 5008 4920
v n8
* 20 5010
+ 5011 11
+ 5011 0
+ 8 5013
= 5012 5014
all 5015
spec 37 4908 520
spec 5016 4907 5017
spec 5009 4909 5018
+ 116 5000
+ 4908 5020
+ 297 5003
+ 4916 5022
= 5023 4919
= 5022 0
+ 4907 459
+ 4915 4103
= 5027 4954
refl 5026
law 5029
subst 5028 459 4909 4937 5030
+ 297 4954
+ 4915 2007
= 5032 5033
+ 456 11
+ 456 0
+ 8 5036
= 5035 5037
all 5038
spec 37 116 520
spec 5039 4907 5040
spec 5034 101 5041
subst 5025 5026 5006 5031 5042
refl 5021
law 5044
subst 5024 5020 5006 5043 5045
+ 5002 0
+ 4916 2007
= 5047 5048
+ 5011 8
+ 5050 0
= 5051 5012
all 5052
spec 26 4908 520
spec 5053 116 5054
spec 5049 5000 5055
subst 5005 5021 5007 5046 5056
subst 5005 5007 4911 5019 5057
+ 4999 464
+ 5002 4885
= 5060 5047
+ 0 116
= 4885 5062
refl 464
law 5064
subst 5063 463 4907 4968 5065
refl 5059
law 5067
subst 5061 464 5000 5066 5068
+ 0 4885
= 4886 5070
= 4883 4934
refl 462
law 5073
subst 5072 461 4908 4960 5074
refl 465
law 5076
subst 5071 462 4999 5075 5077
subst 4887 5059 5001 5069 5078
subst 4887 5001 4911 5058 5079
subst 4887 4911 4889 4998 5080
subst 4887 4889 382 4906 5081
intro 5082
intro 5083
gen 5084
gen 5085
gen 5086
gen 5087
gen 5088
gen 5089
gen 5090
mp 475 4880 5091
intro 5092
+ 684 8
= 0 5094
= 5094 0
spec 6 0 520
= 5094 16
refl 450
law 5099
subst 5098 449 1 1124 5100
subst 5096 5 0 5097 5101
subst 5095 450 0 5102 5100
subst 340 0 450 5103 520
intro 5104
gen 5105
gen 5106
gen 5107
mp 455 5093 5108
intro 5109
spec 18 0 520
spec 17 54 5111
= 0 506
s 2
s 1114
= 5115 173
refl 5114
law 5117
subst 5116 2 0 1360 5118
addS 0 1
law 5120
subst 507 5114 173 5119 5121
refl 1648
law 5123
subst 5113 1648 173 5122 5124
subst 916 1648 196 5112 5125
gen 5126
mp 448 5110 5127
intro 5128
= 459 0
+ 8 20
+ 20 101
= 5132 28
refl 5131
law 5134
subst 5133 20 0 520 5135
= 459 4591
refl 439
law 5138
subst 5137 101 8 520 5139
subst 5130 5131 11 5136 5140
intro 5141
intro 5142
gen 5143
gen 5144
gen 5145
gen 5146
mp 446 5129 5147
intro 5148
mp 430 520 520
intro 5150
intro 5151
mp 433 520 5152
intro 5153
dne 5154
mp 429 5155 520
intro 5156
intro 5157
gen 5158
gen 5159
gen 5160
mp 438 5149 5161
intro 5162
imp 245 83
= 318 116
imp 5165 83
all 5166
imp 5167 83
imp 5168 410
imp 5169 83
= 149 116
imp 5171 83
all 5172
imp 5173 83
* 116 0
+ 5175 20
= 5176 297
imp 5177 83
all 5178
imp 5179 83
imp 5180 83
imp 5174 5181
imp 5182 83
= 101 20
imp 322 5178
imp 5185 83
imp 5184 83
imp 93 5187
= 296 297
imp 5189 83
all 5190
imp 5191 83
+ 333 101
= 5193 297
imp 5194 83
imp 5192 5195
imp 5196 83
+ 298 0
= 5198 456
imp 5199 83
all 5200
imp 5201 83
* 297 20
+ 5203 116
= 5204 456
imp 5205 83
imp 5202 5206
imp 5207 83
= 10 456
imp 5209 83
all 5210
imp 5211 83
* 297 8
+ 5213 0
= 5214 456
imp 5215 83
imp 5212 5216
imp 5217 83
imp 3192 83
imp 40 5219
imp 5220 83
imp 5218 5221
imp 5208 5222
s 456
+ 5224 0
= 5225 4881
imp 5226 83
all 5227
imp 5228 83
* 456 101
+ 5230 297
= 5231 4881
imp 5232 83
imp 5229 5233
imp 5234 83
= 10 4881
imp 5236 83
all 5237
imp 5238 83
+ 4884 0
= 5240 4881
imp 5241 83
imp 5239 5242
imp 5243 83
= 297 0
imp 5245 83
imp 339 5246
imp 5247 83
imp 5244 5248
imp 5235 5249
all 5250
= 318 5010
imp 5252 83
all 5253
imp 5254 83
* 4881 116
+ 5256 20
= 5257 5010
imp 5258 83
imp 5255 5259
imp 5260 83
= 10 5010
imp 5262 83
all 5263
imp 5264 83
+ 4882 0
= 5266 5010
imp 5267 83
imp 5265 5268
imp 5269 83
imp 1096 341
imp 5271 83
imp 5270 5272
imp 5261 5273
all 5274
all 5275
v n9
= 318 5277
imp 5278 83
all 5279
imp 5280 83
* 5010 101
+ 5282 20
= 5283 5277
imp 5284 83
imp 5281 5285
imp 5286 83
= 10 5277
imp 5288 83
all 5289
imp 5290 83
* 5010 8
+ 5292 0
= 5293 5277
imp 5294 83
imp 5291 5295
imp 5296 83
imp 5297 343
imp 5287 5298
all 5299
all 5300
all 5301
v n10
= 324 5303
imp 5304 83
imp 322 5305
imp 5306 83
= 334 5303
imp 5308 83
imp 332 5309
imp 5310 83
imp 5311 343
imp 5307 5312
all 5313
all 5314
all 5315
all 5316
spec 350 297 520
spec 5317 116 5318
spec 5302 8 5319
spec 5276 101 5320
spec 5251 0 5321
spec 5223 20 5322
mp 5197 5323 520
mp 5186 5324 520
mp 5184 520 520
intro 5326
intro 5327
mp 5188 5325 5328
intro 5329
dne 5330
intro 5331
mp 322 520 520
mp 5177 5333 520
intro 5334
mp 5186 5332 5335
mp 5184 520 5336
intro 5337
gen 5338
mp 5179 520 5339
intro 5340
dne 5341
intro 5342
mp 5180 520 520
intro 5344
intro 5345
mp 5182 520 5346
intro 5347
dne 5348
mp 5180 5343 5349
intro 5350
mp 5174 520 520
intro 5352
intro 5353
mp 5182 520 5354
intro 5355
dne 5356
mp 5174 5351 5357
intro 5358
= 196 116
imp 5360 83
all 5361
imp 5362 83
= 101 1
= 8 116
imp 5364 5365
imp 5363 5183
imp 5367 83
imp 5366 5368
mp 5367 520 520
intro 5370
intro 5371
mp 5369 520 5372
intro 5373
dne 5374
= 1 101
imp 5376 83
= 5 116
imp 5378 83
all 5379
imp 5380 83
imp 1531 83
imp 5382 200
imp 91 5383
spec 190 1 520
spec 5384 101 5385
spec 91 101 520
mp 5381 5386 5387
subst 171 1 101 520 1921
mp 5364 520 5389
intro 5390
mp 5377 5388 5391
mp 5363 5375 5392
mp 5183 5359 5393
intro 5394
mp 5168 520 520
mp 409 5396 520
intro 5397
mp 5170 5395 5398
mp 40 520 5399
intro 5400
gen 5401
mp 411 520 5402
intro 5403
dne 5404
intro 5405
mp 412 520 520
intro 5407
intro 5408
mp 414 520 5409
intro 5410
dne 5411
mp 412 5406 5412
intro 5413
mp 407 520 520
intro 5415
intro 5416
mp 414 520 5417
intro 5418
dne 5419
mp 407 5414 5420
intro 5421
mp 416 520 520
intro 5423
intro 5424
mp 418 520 5425
intro 5426
dne 5427
= 1 20
imp 5429 83
= 5 101
imp 5431 83
all 5432
imp 5433 83
spec 5384 20 5385
spec 91 20 520
mp 5434 5435 5436
subst 171 1 20 520 1921
mp 245 520 5438
intro 5439
mp 5430 5437 5440
mp 251 5428 5441
mp 415 5422 5442
mp 93 520 5443
intro 5444
mp 353 520 520
intro 5446
intro 5447
mp 365 520 5448
intro 5449
dne 5450
mp 245 5451 520
subst 2030 0 101 5452 2032
mp 403 520 520
intro 5454
intro 5455
mp 418 520 5456
intro 5457
dne 5458
mp 245 5459 520
subst 340 101 0 5453 5460
mp 93 520 5461
intro 5462
mp 5164 5445 5463
intro 5464
dne 5465
intro 5466
intro 5467
gen 5468
gen 5469
gen 5470
gen 5471
mp 425 5163 5472
intro 5473
imp 245 171
= 4896 116
imp 5476 83
imp 255 5477
imp 5478 83
imp 5479 83
all 5480
imp 5481 83
imp 251 5482
imp 5483 83
imp 5475 5484
imp 5485 83
imp 5486 83
all 5487
= 231 297
imp 5489 83
imp 230 5490
imp 5491 83
imp 5492 83
all 5493
imp 5494 83
imp 278 5495
imp 5496 83
imp 274 5497
imp 5498 83
imp 5499 83
all 5500
imp 5501 83
spec 286 20 520
spec 5502 8 5503
= 28 116
imp 5505 83
all 5506
imp 5507 83
+ 8 70
= 5509 101
spec 5506 70 520
+ 20 137
= 5512 0
imp 5364 246
= 136 297
imp 5515 83
imp 332 5516
imp 5517 83
imp 5518 83
all 5519
imp 5520 83
imp 5363 5521
imp 5522 83
imp 5514 5523
imp 5524 83
= 0 116
imp 5364 5526
+ 5175 8
= 5528 297
imp 5529 83
all 5530
imp 5531 83
imp 5532 83
imp 255 5533
imp 5534 83
imp 5363 5535
imp 5536 83
imp 5527 5537
imp 5538 83
imp 5539 5476
imp 5525 5540
= 116 1
imp 5542 246
= 196 297
imp 5544 83
all 5545
imp 5546 83
+ 5203 0
= 5548 456
imp 5549 83
imp 5212 5550
imp 5551 83
imp 5552 83
all 5553
imp 5554 83
imp 5547 5555
imp 5556 83
imp 5543 5557
imp 5558 83
= 0 297
imp 5542 5560
+ 463 8
= 5562 456
imp 5563 83
all 5564
imp 5565 83
imp 5566 83
imp 332 5567
imp 5568 83
imp 5547 5569
imp 5570 83
imp 5561 5571
imp 5572 83
imp 5573 335
imp 5559 5574
all 5575
= 257 4881
imp 5577 83
imp 255 5578
imp 5579 83
imp 5580 83
all 5581
imp 5582 83
imp 251 5583
imp 5584 83
imp 247 5585
imp 5586 83
= 0 456
imp 245 5588
= 355 4881
imp 5590 83
all 5591
imp 5592 83
imp 5593 83
imp 230 5594
imp 5595 83
imp 251 5596
imp 5597 83
imp 5589 5598
imp 5599 83
= 231 456
imp 5600 5601
imp 5587 5602
all 5603
all 5604
spec 378 101 520
spec 5605 20 5606
spec 5576 0 5607
spec 5541 8 5608
mp 5486 5609 520
mp 419 5610 520
* 0 20
+ 5612 8
+ 137 20
= 0 5614
= 5614 45
* 0 101
= 354 5617
spec 66 20 520
spec 5618 0 5619
refl 382
law 5621
subst 5616 70 5612 5620 5622
subst 5615 382 5613 5623 5622
+ 8 5612
= 28 45
spec 18 8 520
spec 5626 5612 5627
= 5512 28
refl 5509
law 5630
subst 5629 70 5612 5620 5631
subst 5513 5625 5613 5628 5632
subst 5513 5613 382 5624 5633
subst 5513 382 101 5611 5634
mp 5510 5511 5635
intro 5636
mp 5508 520 5637
intro 5638
gen 5639
mp 5488 5504 5640
intro 5641
dne 5642
intro 5643
gen 5644
gen 5645
gen 5646
mp 401 5474 5647
intro 5648
imp 5364 245
+ 323 0
= 5651 297
imp 5652 83
imp 332 5653
imp 5654 83
imp 5655 83
all 5656
imp 5657 83
imp 5363 5658
imp 5659 83
imp 5650 5660
imp 5661 83
imp 5539 261
imp 5662 5663
imp 5363 5664
imp 5573 338
imp 5559 5666
imp 5547 5667
all 5668
imp 5601 83
imp 230 5670
imp 5671 83
imp 5600 5672
imp 5587 5673
imp 251 5674
all 5675
all 5676
spec 372 101 520
spec 5677 20 5678
spec 5669 8 5679
spec 5665 0 5680
mp 251 5681 5441
mp 268 5682 520
mp 366 5683 520
mp 232 520 520
intro 5685
intro 5686
mp 234 5684 5687
intro 5688
dne 5689
mp 232 520 5690
intro 5691
+ 256 8
= 5693 0
= 5693 16
= 256 0
= 256 5612
refl 69
law 5698
subst 5697 20 1 520 5699
subst 5696 674 1 1372 5700
refl 231
law 5702
subst 5695 69 1 5701 5703
subst 5694 5 0 5097 5704
subst 5694 0 101 5452 5705
mp 232 520 5706
intro 5707
mp 5164 5692 5708
intro 5709
dne 5710
intro 5711
intro 5712
gen 5713
gen 5714
gen 5715
gen 5716
mp 379 5649 5717
intro 5718
mp 265 520 520
intro 5720
intro 5721
mp 267 520 5722
intro 5723
dne 5724
mp 251 5725 520
= 5693 116
imp 5727 83
imp 5174 5728
imp 5729 83
* 297 116
+ 5731 0
= 5732 456
imp 5733 83
imp 5212 5734
imp 5735 83
= 8 20
imp 5737 83
imp 2538 5738
= 149 297
imp 5740 83
all 5741
imp 5742 83
+ 323 8
= 5744 297
imp 5745 83
imp 5743 5746
imp 5747 83
= 318 456
imp 5749 83
all 5750
imp 5751 83
+ 5731 20
= 5753 456
imp 5754 83
imp 5752 5755
imp 5756 83
imp 5218 5272
imp 5757 5758
= 296 4881
imp 5760 83
all 5761
imp 5762 83
* 456 297
+ 5764 101
= 5765 4881
imp 5766 83
imp 5763 5767
imp 5768 83
imp 2538 83
imp 3005 5770
imp 5771 83
imp 5244 5772
imp 5769 5773
all 5774
* 4881 456
+ 5776 20
= 5777 5010
imp 5778 83
imp 5255 5779
imp 5780 83
= 456 8
imp 5782 341
imp 5783 83
imp 5270 5784
imp 5781 5785
all 5786
all 5787
spec 5302 101 5319
spec 5788 8 5789
spec 5775 0 5790
spec 5759 20 5791
mp 5748 5792 520
mp 5186 5793 520
mp 5737 520 520
intro 5795
intro 5796
mp 5739 5794 5797
intro 5798
dne 5799
subst 5736 8 20 5800 520
intro 5801
mp 5186 5802 5335
mp 328 520 5803
intro 5804
gen 5805
mp 5179 520 5806
intro 5807
dne 5808
intro 5809
mp 5180 5810 5349
intro 5811
mp 5174 5812 5357
intro 5813
mp 5363 5375 520
mp 5183 5814 5815
intro 5816
mp 258 520 520
intro 5818
intro 5819
mp 260 520 5820
intro 5821
dne 5822
mp 258 5817 5823
intro 5824
mp 255 520 520
intro 5826
intro 5827
mp 260 520 5828
intro 5829
dne 5830
mp 255 5825 5831
intro 5832
mp 261 5833 520
mp 5730 520 5834
intro 5835
gen 5836
mp 263 5726 5837
intro 5838
dne 5839
intro 5840
intro 5841
intro 5842
gen 5843
gen 5844
gen 5845
gen 5846
mp 373 5719 5847
intro 5848
= 297 173
imp 5850 83
all 5851
spec 201 116 520
= 196 208
imp 5854 83
all 5855
imp 5856 83
= 196 295
imp 5858 83
all 5859
imp 5860 83
= 296 8
imp 5862 83
all 5863
imp 5864 83
imp 5865 200
imp 5861 5866
spec 4158 148 4159
spec 5867 116 5868
imp 91 206
spec 155 1 520
spec 5870 20 5871
mp 5434 5872 5436
mp 5857 5869 5873
intro 5333
intro 5875
mp 327 520 5876
intro 5877
dne 5878
mp 322 5874 5879
mp 5547 5853 5880
= 116 20
imp 339 83
imp 5882 5883
imp 5884 83
= 296 9
imp 5886 83
all 5887
imp 5888 83
* 173 116
+ 5890 101
= 5891 456
imp 5892 83
imp 5889 5893
imp 5894 83
* 173 20
+ 5896 8
= 5897 456
imp 5898 83
imp 153 5899
imp 5900 83
= 102 297
imp 5902 83
all 5903
imp 5904 83
= 5036 8
imp 5906 83
all 5907
imp 5908 83
= 11 456
imp 5910 83
all 5911
imp 5912 83
imp 5913 5245
imp 5909 5914
spec 194 116 520
spec 5915 20 5916
= 318 148
imp 5918 83
all 5919
imp 5920 83
* 9 101
+ 5922 20
= 5923 4881
+ 58 116
= 5925 4881
= 11 116
imp 5927 83
all 5928
imp 5929 83
imp 5926 5930
imp 5924 5931
imp 5921 5932
= 296 208
imp 5934 83
all 5935
imp 5936 83
* 148 8
+ 5938 101
= 5939 5010
* 148 0
+ 5941 297
= 5942 5010
imp 5943 184
imp 5940 5944
imp 5937 5945
all 5946
= 5198 295
imp 5948 83
all 5949
imp 5950 83
* 208 8
+ 5952 116
= 5953 5277
+ 213 20
= 5955 5277
imp 5956 184
imp 5954 5957
imp 5951 5958
all 5959
all 5960
= 304 5303
= 307 5303
imp 5963 184
imp 5962 5964
imp 302 5965
all 5966
all 5967
all 5968
v n11
= 304 5970
= 307 5970
imp 5972 184
imp 5971 5973
imp 302 5974
all 5975
all 5976
all 5977
all 5978
spec 316 456 520
spec 5979 0 5980
spec 5969 8 5981
spec 5961 101 5982
spec 5947 20 5983
spec 5933 116 5984
mp 153 5985 520
mp 5898 5986 520
mp 5892 5987 520
mp 2011 5917 5988
= 5198 148
imp 5990 83
all 5991
imp 5992 83
* 9 297
+ 5994 116
= 5995 4881
+ 58 20
= 5997 4881
imp 5998 5913
imp 5996 5999
imp 5993 6000
= 5225 208
imp 6002 83
all 6003
imp 6004 83
+ 5938 297
= 6006 5010
+ 5941 101
= 6008 5010
imp 6009 184
imp 6007 6010
imp 6005 6011
all 6012
s 4881
+ 6014 0
= 6015 295
imp 6016 83
all 6017
imp 6018 83
+ 5952 456
= 6020 5277
imp 6021 5957
imp 6019 6022
all 6023
all 6024
spec 5969 101 5981
spec 6025 8 6026
spec 6013 116 6027
spec 6001 20 6028
mp 5889 6029 520
mp 5892 6030 520
mp 5898 6031 520
mp 5905 5989 6032
mp 5882 520 6033
+ 5890 8
= 5891 6035
= 5062 45
imp 6037 5882
= 4934 16
imp 6039 3005
all 6040
spec 49 101 520
spec 6041 8 6042
spec 6038 5890 6043
= 5995 0
= 4881 0
= 5923 5997
refl 116
law 6048
subst 5560 116 20 6033 6049
refl 5897
law 6051
subst 6047 20 116 6050 6052
= 0 5923
subst 6054 5897 456 520 6052
subst 6046 5897 6035 6053 6055
subst 6045 456 6035 6056 520
mp 6036 6044 6057
mp 339 6034 6058
intro 6059
intro 6060
mp 5898 520 520
intro 6062
intro 6063
mp 5900 520 6064
intro 6065
dne 6066
mp 5898 6061 6067
intro 6068
mp 153 520 520
intro 6070
intro 6071
mp 5900 520 6072
intro 6073
dne 6074
mp 153 6069 6075
intro 6076
= 318 8
imp 6078 83
all 6079
imp 6080 83
+ 5617 20
= 6082 4881
imp 6083 83
imp 6081 6084
imp 6085 83
subst 6086 297 173 520 520
mp 5901 6077 6087
intro 6088
mp 5892 520 520
intro 6090
intro 6091
mp 5894 520 6092
intro 6093
dne 6094
mp 5892 6089 6095
intro 6096
mp 5889 520 520
intro 6098
intro 6099
mp 5894 520 6100
intro 6101
dne 6102
mp 5889 6097 6103
intro 6104
= 5198 8
imp 6106 83
all 6107
imp 6108 83
+ 4907 116
= 6110 4881
imp 6111 83
imp 6109 6112
imp 6113 83
subst 6114 297 173 520 520
mp 5895 6105 6115
mp 5885 520 6116
intro 6117
gen 6118
mp 5852 5881 6119
intro 6120
dne 6121
intro 6122
intro 6123
gen 6124
gen 6125
gen 6126
gen 6127
gen 6128
gen 6129
mp 351 5849 6130
intro 6131
* 298 20
+ 6133 116
s 6134
+ 6135 0
= 6136 6134
imp 6137 83
all 6138
imp 6139 83
spec 161 304 520
* 298 8
+ 6142 101
+ 6143 0
= 6144 6134
imp 6145 83
all 6146
imp 6147 83
= 6136 6143
imp 6149 83
all 6150
imp 6151 83
* 5224 101
+ 6153 297
s 6154
+ 6155 0
* 5224 20
+ 6157 116
= 6156 6158
imp 6159 83
all 6160
imp 6161 83
+ 6158 0
= 6163 8
imp 6164 83
all 6165
imp 6166 83
= 6156 8
imp 6168 83
all 6169
imp 6170 83
imp 6167 6171
imp 6162 6172
* 6014 116
+ 6174 456
s 6175
+ 6176 0
= 6177 20
imp 6178 83
all 6179
imp 6180 83
= 6177 8
imp 6182 83
all 6183
imp 6184 83
imp 97 6185
imp 6181 6186
all 6187
s 304
spec 114 6189 520
spec 6188 307 6190
spec 6173 304 6191
+ 6133 298
+ 6193 0
= 6194 6143
imp 6195 83
all 6196
imp 6197 83
= 6136 6193
imp 6199 83
all 6200
imp 6201 83
+ 6153 5224
= 6156 6203
imp 6204 83
all 6205
imp 6206 83
+ 6203 0
= 6208 8
imp 6209 83
all 6210
imp 6211 83
imp 6212 6171
imp 6207 6213
+ 303 295
spec 6188 6215 6190
spec 6214 307 6216
+ 6133 295
+ 6218 0
= 6219 6193
imp 6220 83
all 6221
imp 6222 83
= 6136 6218
imp 6224 83
all 6225
imp 6226 83
+ 6153 298
= 6156 6228
imp 6229 83
all 6230
imp 6231 83
+ 6228 0
= 6233 8
imp 6234 83
all 6235
imp 6236 83
imp 6237 6171
imp 6232 6238
+ 303 208
spec 6188 6240 6190
spec 6239 6215 6241
= 6189 6240
= 6135 0
imp 6244 6171
spec 99 6189 520
spec 6245 6240 6246
= 0 6218
addS 303 101
law 6249
refl 6240
law 6251
subst 6248 6240 6189 6250 6252
mp 6243 6247 6253
mp 6227 6242 6254
+ 6133 0
= 6256 6133
imp 6257 83
all 6258
imp 6259 83
+ 6153 0
= 6261 6153
imp 6262 83
all 6263
imp 6264 83
+ 6153 8
= 6233 6266
imp 6267 83
all 6268
imp 6269 83
imp 6109 6270
imp 6265 6271
+ 6174 0
= 6273 6174
imp 6274 83
all 6275
imp 6276 83
+ 6174 20
+ 6278 0
+ 6174 8
= 6279 6280
imp 6281 83
all 6282
imp 6283 83
imp 97 6284
imp 6277 6285
all 6286
s 5010
* 6288 297
+ 6289 0
= 6290 101
imp 6291 83
all 6292
imp 6293 83
+ 6289 20
+ 6295 0
= 6296 124
imp 6297 83
all 6298
imp 6299 83
imp 97 6300
imp 6294 6301
all 6302
all 6303
spec 133 303 520
spec 6304 303 6305
spec 6287 208 6306
spec 6272 295 6307
spec 86 303 520
mp 6260 6308 6309
mp 302 6310 520
mp 6223 6255 6311
mp 6202 6217 6312
+ 6142 0
= 6314 6143
imp 6315 83
all 6316
imp 6317 83
= 6194 6142
imp 6319 83
all 6320
imp 6321 83
= 6208 6157
imp 6323 83
all 6324
imp 6325 83
+ 6157 0
= 6327 8
imp 6328 83
all 6329
imp 6330 83
imp 6331 6212
imp 6326 6332
+ 6174 6014
+ 6334 0
= 6335 20
imp 6336 83
all 6337
imp 6338 83
= 6335 8
imp 6340 83
all 6341
imp 6342 83
imp 97 6343
imp 6339 6344
all 6345
spec 114 6215 520
spec 6346 306 6347
spec 6333 307 6348
* 298 148
+ 6350 0
= 6351 6142
imp 6352 83
all 6353
imp 6354 83
= 6194 6350
imp 6356 83
all 6357
imp 6358 83
* 5224 208
= 6208 6360
imp 6361 83
all 6362
imp 6363 83
+ 6360 0
= 6365 8
imp 6366 83
all 6367
imp 6368 83
imp 6369 6212
imp 6364 6370
* 295 9
spec 6346 6372 6347
spec 6371 306 6373
= 6215 6372
= 6193 0
imp 6376 6212
spec 99 6215 520
spec 6377 6372 6378
= 0 6350
mulS 295 8
law 6381
refl 6372
law 6383
subst 6380 6372 6215 6382 6384
mp 6375 6379 6385
mp 6359 6374 6386
= 5198 298
imp 6388 83
all 6389
imp 6390 83
= 5225 5224
imp 6392 83
all 6393
imp 6394 83
* 5224 8
= 6365 6396
imp 6397 83
all 6398
imp 6399 83
imp 6081 6400
imp 6395 6401
= 6015 6014
imp 6403 83
all 6404
imp 6405 83
* 6014 20
+ 6407 0
* 6014 8
= 6408 6409
imp 6410 83
all 6411
imp 6412 83
imp 97 6413
imp 6406 6414
all 6415
+ 6288 0
= 6417 101
imp 6418 83
all 6419
imp 6420 83
* 6288 20
+ 6422 0
= 6423 137
imp 6424 83
all 6425
imp 6426 83
imp 97 6427
imp 6421 6428
all 6429
all 6430
spec 146 295 520
spec 6431 295 6432
spec 6416 9 6433
spec 6402 0 6434
spec 86 295 520
mp 6391 6435 6436
mp 166 6437 520
mp 6355 6387 6438
mp 6322 6349 6439
= 307 307
spec 6316 20 520
refl 307
law 6443
mp 6441 6442 6444
intro 6445
mp 6318 6440 6446
mp 6198 6313 6447
mp 6152 6192 6448
= 307 304
= 6143 0
imp 6451 6167
spec 99 307 520
spec 6452 304 6453
= 0 6134
refl 304
law 6456
subst 6455 304 297 520 6457
subst 6451 297 304 6458 520
mp 6450 6454 6459
mp 6148 6449 6460
mp 6140 6141 6461
intro 6462
mp 166 6463 4872
intro 6464
dne 6465
intro 6466
intro 6467
intro 6468
gen 6469
gen 6470
gen 6471
gen 6472
gen 6473
gen 6474
mp 317 6132 6475
intro 6476
imp 2030 83
spec 190 0 520
spec 189 8 6479
imp 110 83
imp 6481 397
spec 186 8 520
spec 6482 0 6483
mp 180 6484 520
mp 184 6480 6485
imp 340 110
spec 99 8 520
spec 6487 0 6488
subst 2030 0 8 520 2032
mp 93 6489 6490
mp 97 520 6491
intro 6492
mp 6478 6486 6493
intro 6494
gen 6495
gen 6496
mp 294 6477 6497
intro 6498
= 231 116
imp 6500 83
imp 230 6501
imp 6502 83
imp 6503 83
all 6504
imp 6505 83
imp 6506 83
all 6507
imp 6508 83
imp 200 6509
spec 243 8 520
spec 6510 0 6511
spec 5384 0 5385
spec 91 0 520
mp 91 6513 6514
subst 171 1 0 520 1921
mp 171 520 6516
intro 6517
mp 5382 6515 6518
mp 200 6512 6519
imp 5488 83
imp 5364 171
imp 338 83
all 6523
imp 6524 83
imp 5363 6525
imp 6526 83
imp 6522 6527
imp 6528 83
imp 6529 83
all 6530
imp 6531 83
spec 6530 8 520
imp 261 5662
imp 338 5559
all 6535
imp 5672 5587
all 6537
all 6538
spec 272 101 520
spec 6539 20 6540
spec 6536 8 6541
spec 6534 0 6542
mp 235 6543 520
mp 268 6533 6544
intro 6545
mp 6532 520 6546
intro 6547
gen 6548
mp 237 520 6549
intro 6550
dne 6551
mp 6521 520 6552
intro 6553
gen 6554
mp 240 6520 6555
intro 6556
dne 6557
mp 285 520 6558
intro 6559
imp 171 1915
* 8 1
+ 6562 0
= 6563 20
imp 6564 83
imp 291 6565
imp 6566 83
imp 6567 83
all 6568
imp 6569 83
imp 200 6570
imp 6571 83
imp 6561 6572
imp 6573 83
spec 283 1 520
intro 1921
mp 6561 520 6576
imp 200 5382
spec 169 1 520
spec 6578 0 6579
mp 200 6580 520
subst 2030 0 1 520 2032
mp 1531 6581 6582
intro 6583
dne 6584
intro 6585
mp 6571 6577 6586
intro 6587
mp 6574 6575 6588
intro 6589
mp 285 520 6590
intro 6591
mp 172 6560 6592
intro 6593
dne 6594
gen 6595
gen 6596
mp 287 6499 6597
intro 6598
spec 6578 20 6579
= 196 148
imp 6601 83
all 6602
imp 6603 83
imp 166 200
imp 6604 6605
spec 4158 173 4159
spec 6606 20 6607
spec 5870 0 5871
mp 91 6609 6514
mp 206 6608 6610
mp 230 520 520
intro 6612
intro 6613
mp 234 520 6614
intro 6615
dne 6616
mp 230 6611 6617
mp 251 6600 6618
refl 20
law 6620
subst 352 20 1 520 6621
mp 5429 6619 6622
intro 6623
dne 6624
intro 6625
mp 247 520 6626
spec 262 0 520
mp 235 6628 520
intro 6629
intro 6630
mp 265 6627 6631
intro 6632
intro 6633
gen 6634
gen 6635
gen 6636
gen 6637
mp 273 6599 6638
intro 6639
spec 201 0 520
mp 200 6641 520
imp 5482 83
all 6643
imp 6644 83
imp 5495 83
all 6646
imp 6647 83
subst 380 8 173 520 2648
= 10 148
imp 6650 83
all 6651
imp 6652 83
+ 5941 8
= 6654 116
imp 6655 83
all 6656
imp 6657 83
imp 6658 83
imp 6653 6659
imp 6660 83
imp 6661 83
all 6662
spec 225 0 520
spec 224 20 6664
= 10 295
imp 6666 83
all 6667
imp 6668 83
+ 5952 0
= 6670 297
imp 6671 83
imp 6669 6672
imp 6673 83
imp 6674 83
all 6675
imp 6676 83
imp 6677 83
all 6678
imp 6679 83
= 10 298
imp 6681 83
all 6682
imp 6683 83
+ 303 0
= 6685 456
imp 6686 83
imp 6684 6687
imp 6688 83
imp 6689 83
all 6690
imp 6691 83
imp 6692 83
all 6693
imp 6694 83
spec 6693 0 520
= 149 208
imp 6697 83
all 6698
imp 6699 83
imp 6700 6656
imp 6701 83
spec 6675 8 520
mp 6700 520 520
mp 6655 6704 520
intro 6705
mp 6702 6703 6706
intro 6707
mp 6677 6696 6708
intro 6709
mp 6695 520 6710
intro 6711
gen 6712
mp 6657 520 6713
intro 6714
dne 6715
intro 6716
mp 6658 520 520
intro 6718
intro 6719
mp 6660 520 6720
intro 6721
dne 6722
mp 6658 6717 6723
intro 6724
mp 6653 520 520
intro 6726
intro 6727
mp 6660 520 6728
intro 6729
dne 6730
mp 6653 6725 6731
intro 6732
mp 6661 6733 520
mp 6680 520 6734
intro 6735
gen 6736
mp 6663 6665 6737
intro 6738
dne 6739
subst 6648 173 8 6649 6740
mp 6645 520 6741
intro 6742
gen 6743
mp 176 6642 6744
intro 6745
dne 6746
intro 6747
gen 6748
gen 6749
mp 244 6640 6750
intro 6751
= 214 148
imp 6753 83
all 6754
imp 6755 83
imp 6756 83
imp 212 6757
imp 6758 83
imp 6759 83
all 6760
imp 6761 83
imp 224 6762
all 6763
= 6654 1
imp 6765 83
all 6766
imp 6767 83
imp 6768 83
imp 6653 6769
imp 6770 83
imp 6771 83
all 6772
imp 6773 83
ind 224
+ 58 1
= 6776 1
imp 6777 83
all 6778
imp 6779 83
imp 6780 83
imp 206 6781
imp 6782 83
spec 6772 1 520
spec 206 0 520
mp 206 520 6785
* 173 1
+ 6787 1
= 6788 1
spec 6778 1 520
* 9 1
+ 6791 1
= 6792 0
mul0 173
law 6794
add0 6787
law 6796
subst 6793 6787 1 6795 6797
mp 6789 6790 6798
intro 6799
mp 6780 6786 6800
intro 6801
mp 6783 6784 6802
intro 6803
mp 6774 6775 6804
+ 306 8
= 6806 208
imp 6807 83
all 6808
imp 6809 83
imp 6810 83
imp 6669 6811
imp 6812 83
imp 6813 83
all 6814
imp 6815 83
mp 218 520 520
intro 6817
intro 6818
mp 220 520 6819
intro 6820
dne 6821
* 298 0
+ 6823 8
= 6824 295
imp 6825 83
all 6826
imp 6827 83
imp 6828 83
imp 6684 6829
imp 6830 83
imp 6831 83
all 6832
imp 6833 83
= 9 208
imp 6835 83
s 148
+ 6837 0
= 6838 295
imp 6839 83
all 6840
imp 6841 83
+ 306 148
= 6843 208
imp 6844 83
all 6845
imp 6846 83
imp 6847 83
imp 6842 6848
imp 6849 83
spec 6832 9 520
= 149 295
imp 6852 83
all 6853
imp 6854 83
imp 922 83
s 208
+ 6857 0
= 6858 8
imp 6859 83
all 6860
imp 6861 83
imp 6856 6862
imp 6081 6863
spec 190 9 520
spec 6864 208 6865
mp 6855 6866 520
mp 6836 6867 520
mp 6842 520 6868
+ 213 9
= 6870 148
spec 6845 0 520
+ 303 148
= 6873 0
s 214
+ 303 20
s 6876
= 6877 173
refl 6875
law 6879
subst 6878 214 20 520 6880
addS 213 8
law 6882
subst 6874 6875 148 6881 6883
mp 6871 6872 6884
intro 6885
mp 6847 6869 6886
intro 6887
mp 6850 6851 6888
intro 6889
mp 6834 520 6890
intro 6891
+ 306 1
= 6893 208
imp 6894 83
all 6895
imp 6896 83
imp 6897 83
imp 5861 6898
imp 6899 83
spec 6832 1 520
spec 206 101 520
mp 5861 520 6902
* 208 173
+ 6904 1
= 6905 148
spec 6895 173 520
+ 6372 1
= 6908 0
+ 213 208
= 6215 0
+ 64 0
+ 64 148
= 6912 6913
= 0 295
= 0 148
refl 9
law 6917
subst 6916 9 208 520 6918
refl 208
law 6920
subst 6915 208 9 6919 6921
+ 58 9
refl 6923
law 6924
subst 6914 9 208 6922 6925
subst 6911 6870 148 6884 6926
mulS 208 0
law 6928
add0 6904
law 6930
subst 6909 6904 6910 6929 6931
subst 6909 6910 148 6927 6932
mp 6906 6907 6933
intro 6934
mp 6897 6903 6935
intro 6936
mp 6900 6901 6937
intro 6938
mp 6834 520 6939
intro 6940
mp 6836 6892 6941
intro 6942
dne 6943
mp 6834 520 6944
intro 6945
gen 6946
mp 217 6822 6947
intro 6948
dne 6949
intro 6950
mp 212 520 520
intro 6952
intro 6953
mp 220 520 6954
intro 6955
dne 6956
mp 212 6951 6957
mp 6816 520 6958
intro 6959
gen 6960
mp 223 520 6961
intro 6962
dne 6963
intro 6964
gen 6965
mp 6764 6805 6966
gen 6967
mp 226 6752 6968
intro 6969
gen 6610
mp 207 6970 6971
intro 6972
spec 178 0 520
mp 172 6974 6584
intro 6975
gen 6976
mp 202 6973 6977
intro 6978
= 149 20
imp 6980 83
all 6981
imp 6982 83
spec 161 8 520
= 318 20
imp 6985 83
all 6986
imp 6987 83
imp 97 6081
imp 6988 6989
= 296 20
imp 6991 83
all 6992
imp 6993 83
imp 97 5865
imp 6994 6995
all 6996
spec 114 9 520
spec 6997 0 6998
spec 6990 8 6999
imp 341 6081
imp 110 7001
spec 190 8 520
spec 7002 0 7003
mp 97 7004 520
mp 167 7005 520
mp 166 7000 7006
mp 184 7007 520
mp 6983 6984 7008
intro 7009
dne 7010
intro 7011
intro 7012
gen 7013
gen 7014
mp 195 6979 7015
intro 7016
mp 172 6974 520
= 296 101
imp 7019 83
all 7020
imp 7021 83
spec 7020 0 520
+ 295 8
= 7024 0
= 0 122
refl 124
law 7027
subst 7026 124 20 520 7028
subst 352 20 124 7029 6621
= 7024 117
+ 54 4591
+ 101 173
+ 116 9
= 0 7034
= 7034 0
+ 116 598
= 7037 0
+ 116 8
+ 54 7039
= 7040 196
= 117 5062
spec 18 101 520
spec 7042 0 7043
refl 4599
law 7045
subst 7041 102 4591 7044 7046
+ 116 196
+ 54 117
= 7048 7049
+ 297 11
+ 8 2007
= 7051 7052
all 7053
spec 37 101 520
spec 7054 54 7055
spec 7050 0 7056
subst 7038 4599 7032 7047 7057
= 7034 117
refl 7033
law 7060
subst 7059 173 196 5126 7061
subst 7036 4621 7032 7058 7062
subst 7035 7033 7032 7063 7061
= 4095 0
+ 3619 0
= 7066 7049
spec 4603 101 4604
spec 7067 0 7068
subst 7065 4599 7032 7047 7069
= 7024 16
= 295 0
spec 7042 54 7043
= 0 639
= 639 0
+ 101 1
s 7076
+ 116 1
s 7078
= 7079 173
add0 101
law 7081
refl 7077
law 7083
subst 7080 7076 101 7082 7084
addS 101 1
law 7086
subst 7075 7077 208 7085 7087
refl 576
law 7089
subst 7074 576 208 7088 7090
subst 7072 576 638 7073 7091
refl 318
law 7093
subst 7071 208 638 7092 7094
subst 7025 4598 7032 7070 7095
subst 7025 7032 7033 7064 7096
subst 7031 173 8 6649 7097
subst 7025 124 20 7030 7098
mp 6985 7023 7099
intro 7100
mp 7022 520 7101
intro 7102
gen 7103
mp 176 7018 7104
intro 7105
dne 7106
mp 6988 520 7107
intro 7108
= 101 102
= 0 7076
refl 3027
law 7112
subst 7111 3027 20 3029 7113
subst 7110 1 0 6582 7114
subst 2538 28 8 520 7115
mp 40 520 7116
intro 7117
dne 7118
mp 6988 520 7119
intro 7120
mp 172 7109 7121
intro 7122
dne 7123
mp 6988 520 7124
intro 7125
gen 7126
mp 96 520 7127
intro 7128
dne 7129
intro 7130
intro 7131
gen 7132
gen 7133
mp 191 7017 7134
intro 7135
= 11 148
imp 7137 83
all 7138
imp 7139 83
imp 476 7140
all 7141
imp 186 7142
all 7143
imp 91 83
imp 7145 3579
all 7146
ind 186
mp 91 520 6514
intro 7149
dne 7150
intro 7151
gen 7152
mp 7147 7148 7153
= 28 208
imp 7155 83
all 7156
imp 7157 83
= 11 295
imp 7159 83
all 7160
imp 7161 83
spec 155 0 520
spec 154 20 7163
= 117 8
imp 7165 83
all 7166
imp 7167 83
imp 7168 83
imp 7169 5930
spec 7170 0 520
imp 7168 5889
spec 155 20 520
spec 7172 0 7173
mp 110 7174 520
subst 5865 173 8 6649 7175
mp 6988 520 7176
intro 7177
mp 6481 7171 7178
mp 397 7164 7179
subst 7162 173 8 6649 7180
mp 7158 520 7181
intro 7182
gen 7183
mp 176 7018 7184
intro 7185
dne 7186
mp 7140 520 7187
intro 7188
= 11 208
imp 7190 83
all 7191
imp 7192 83
spec 91 9 520
subst 7193 1 0 6582 7194
mp 7140 520 7195
intro 7196
mp 172 7189 7197
intro 7198
dne 7199
intro 7200
gen 7201
intro 7202
gen 7203
mp 7144 7154 7204
mp 187 7136 7205
intro 7206
= 173 1
imp 7208 83
= 9 173
imp 7210 83
all 7211
imp 7212 83
imp 7209 7213
imp 178 7214
all 7215
imp 1915 83
= 1 173
imp 7218 83
all 7219
imp 7220 83
imp 7217 7221
ind 178
mp 1915 520 1921
intro 7224
dne 7225
intro 7226
mp 7222 7223 7227
= 173 173
spec 7211 0 520
refl 173
law 7231
mp 7229 7230 7232
intro 7233
intro 7234
intro 7235
gen 7236
mp 7216 7228 7237
mp 179 7207 7238
intro 7239
mp 166 7000 520
spec 99 0 520
spec 98 8 7242
subst 380 8 0 520 2648
mp 2030 7243 7244
mp 184 7241 7245
mp 6983 6984 7246
intro 7247
intro 7248
gen 7249
gen 7250
mp 170 7240 7251
intro 7252
nz 0
law 7254
+ 8 173
= 7256 1114
+ 0 9
= 7258 2
= 9 1
imp 7259 7260
+ 0 148
= 7262 16
= 148 8
imp 7263 7264
all 7265
spec 49 173 520
spec 7266 1 7267
spec 7261 8 7268
+ 20 9
= 7270 0
+ 148 8
= 7272 0
= 0 3027
refl 1114
law 7275
subst 7274 1114 8 1116 7276
subst 7273 8 1114 7277 520
+ 54 16
= 0 7272
+ 54 21
= 7281 196
spec 5626 0 5627
refl 4601
law 7284
subst 7282 11 16 7283 7285
+ 618 0
+ 54 28
= 7287 7288
spec 4603 8 4604
spec 7289 0 7290
subst 3892 4601 7279 7286 7291
= 7272 16
spec 5626 54 5627
= 0 566
s 3027
= 7296 173
refl 5115
law 7298
subst 7297 1114 8 1116 7299
addS 8 1
law 7301
subst 586 5115 9 7300 7302
refl 506
law 7304
subst 7295 506 9 7303 7305
subst 922 506 598 7294 7306
refl 10
law 7308
subst 7293 9 598 7307 7309
subst 7273 3589 7279 7292 7310
subst 7280 10 7279 7311 7309
+ 8 196
+ 20 598
= 7314 0
+ 20 196
= 7316 7288
+ 101 11
+ 8 102
= 7318 7319
all 7320
spec 37 8 520
spec 7321 54 7322
spec 7317 0 7323
subst 7315 4601 7279 7286 7324
= 7270 28
refl 7256
law 7327
subst 7326 173 196 5126 7328
subst 7271 7313 7279 7325 7329
subst 7271 7279 10 7312 7330
subst 7271 10 1114 7278 7331
mp 7257 7269 7332
mp 7208 7255 7333
mp 83 520 7334
intro 7335
gen 7336
mp 159 520 7337
intro 7338
dne 7339
intro 7340
gen 7341
mp 162 7253 7342
intro 7343
spec 5919 0 520
+ 208 8
= 7346 173
= 0 124
refl 28
law 7349
subst 7348 28 8 520 7350
subst 380 8 28 7351 2648
= 7346 0
+ 54 45
s 28
s 124
= 0 7356
= 7356 0
+ 45 54
+ 8 101
+ 7360 54
= 7361 0
+ 0 618
= 7313 4601
spec 37 0 520
spec 36 54 7365
spec 7364 20 7366
+ 0 566
+ 8 576
= 7369 11
refl 7368
law 7371
subst 7370 566 618 4594 7372
+ 7360 0
= 7374 7319
spec 26 0 520
spec 25 20 7376
spec 7375 54 7377
subst 7362 7368 7363 7373 7378
subst 7362 7363 7354 7367 7379
s 45
= 0 7361
+ 45 1
s 7383
+ 7360 1
s 7385
= 7386 173
add0 45
law 7388
refl 7384
law 7390
subst 7387 7383 45 7389 7391
addS 45 1
law 7393
subst 7362 7384 7381 7392 7394
refl 7359
law 7396
subst 7382 7359 7381 7395 7397
= 7356 173
spec 4592 0 4593
refl 7355
law 7401
subst 7399 28 45 7400 7402
subst 7358 7381 7359 7398 7403
subst 7358 7359 7354 7380 7404
subst 7357 7355 7354 7405 7402
= 1954 0
+ 54 124
= 7408 196
refl 7288
law 7410
subst 7409 28 45 7400 7411
spec 4600 0 4605
subst 7407 7288 7354 7412 7413
= 7346 16
= 208 0
= 0 576
= 7077 173
refl 7296
law 7419
subst 7418 3027 20 3029 7420
addS 20 1
law 7422
subst 1790 7296 148 7421 7423
refl 566
law 7425
subst 7417 566 148 7424 7426
subst 7416 566 618 4594 7427
refl 149
law 7429
subst 7415 148 618 7428 7430
subst 7353 7287 7354 7414 7431
subst 7353 7354 7355 7406 7432
subst 7347 28 8 7352 7433
mp 150 7345 7434
intro 7435
mp 5921 520 7436
intro 7437
gen 7438
mp 96 520 7439
intro 7440
dne 7441
intro 7442
gen 7443
gen 7444
mp 156 7344 7445
intro 7446
* 297 101
+ 7448 0
= 7449 135
imp 7450 83
all 7451
imp 7452 83
* 456 116
+ 7454 0
= 7455 7448
imp 7456 83
all 7457
imp 7458 83
* 8 101
+ 7460 5175
+ 7448 7461
= 7462 135
spec 7457 7461 520
* 20 116
+ 7465 64
+ 7454 7466
= 7467 5617
+ 297 8
+ 456 20
= 0 7470
refl 7469
law 7472
subst 7471 7469 116 520 7473
subst 5560 116 7469 7474 6049
* 7470 8
+ 7465 7476
+ 7454 7477
* 7470 0
= 7478 7479
= 0 7039
refl 102
law 7482
subst 7481 102 20 520 7483
subst 352 20 102 7484 6621
= 7478 0
* 101 297
+ 7460 7487
+ 4907 7488
+ 64 7489
* 7469 102
* 7470 7039
= 0 7492
= 7492 0
+ 8 297
* 7495 4591
+ 20 456
+ 8 116
* 7497 7498
= 7499 0
+ 64 7460
+ 4907 7487
+ 7501 7502
* 8 20
+ 7504 7465
* 116 456
+ 4915 7506
+ 7505 7507
= 7508 0
+ 7460 7502
+ 64 7510
+ 7465 7507
+ 7504 7512
+ 7504 0
= 7513 7514
+ 7465 4954
+ 7465 0
+ 4915 7517
= 7516 7518
+ 7487 11
+ 7487 0
+ 8 7521
= 7520 7522
all 7523
spec 37 7460 520
spec 7524 4907 7525
spec 7519 7487 7526
refl 7511
law 7528
subst 7515 7510 7489 7527 7529
+ 7505 0
+ 7504 7517
= 7531 7532
* 20 101
+ 7534 8
+ 7535 0
+ 7534 11
= 7536 7537
all 7538
spec 26 64 520
spec 7539 7460 7540
spec 7533 7502 7541
subst 7509 7511 7490 7530 7542
* 8 4591
* 297 4591
+ 7544 7545
* 20 7498
* 456 7498
+ 7547 7548
= 7549 0
+ 7501 7545
+ 7505 7548
= 7552 7531
= 7548 0
+ 463 7448
+ 4884 7454
= 7556 0
+ 4907 7448
+ 4915 7454
= 7559 4954
spec 4966 101 4967
refl 7558
law 7562
subst 7560 7448 7487 7561 7563
+ 0 7454
= 7556 7565
refl 7555
law 7567
subst 7566 463 4907 4968 7568
subst 7557 7558 7502 7564 7569
* 456 11
+ 4884 461
= 7571 7572
* 4881 11
+ 4882 4956
= 7574 7575
all 7576
spec 74 297 520
spec 7577 0 7578
spec 7573 101 7579
subst 7554 7555 7502 7570 7580
refl 7551
law 7582
subst 7553 7545 7502 7581 7583
+ 0 7548
= 7549 7585
= 7547 0
+ 59 7460
+ 69 7465
+ 0 7465
= 7589 7590
= 70 5612
spec 66 8 520
spec 7592 0 7593
refl 7588
law 7595
subst 7591 59 64 7594 7596
* 101 11
+ 137 354
= 7598 7599
all 7600
spec 74 8 520
spec 7601 0 7602
spec 72 101 7603
subst 7587 7588 7501 7597 7604
refl 7546
law 7606
subst 7586 7544 7501 7605 7607
subst 7550 7551 7503 7584 7608
* 7497 0
+ 70 461
= 7610 7611
* 124 0
+ 354 59
= 7613 7614
all 7615
spec 80 8 520
spec 7616 297 7617
spec 7612 4591 7618
subst 7500 7546 7503 7609 7619
subst 7500 7503 7490 7543 7620
* 7495 102
* 7497 7039
= 7623 7610
refl 7622
law 7625
subst 7624 102 4591 7044 7626
* 0 7039
= 7492 7628
+ 0 456
= 5036 7630
spec 18 297 520
spec 7631 8 7632
refl 7491
law 7634
subst 7629 7469 7495 7633 7635
subst 7494 7622 7496 7627 7636
subst 7494 7496 7490 7621 7637
subst 7493 7491 7490 7638 7635
+ 4907 7460
+ 64 7640
+ 7487 7641
+ 4915 7465
+ 7504 7643
+ 7506 7644
= 7645 0
+ 7487 7640
+ 64 7647
+ 7506 7643
+ 7504 7649
= 7650 7514
= 7649 0
+ 7487 7460
+ 4907 7653
+ 7506 7465
+ 4915 7655
= 7656 4954
+ 7506 0
+ 0 7506
= 7658 7659
spec 18 7487 520
spec 7660 7460 7661
refl 7654
law 7663
subst 7657 7653 7488 7662 7664
+ 7506 4954
+ 4915 7658
= 7666 7667
* 297 4881
+ 7669 11
+ 7669 0
+ 8 7671
= 7670 7672
all 7673
spec 37 7487 520
spec 7674 4907 7675
spec 7668 7460 7676
subst 7652 7654 7489 7665 7677
refl 7648
law 7679
subst 7651 7647 7489 7678 7680
+ 7506 7514
+ 7504 7658
= 7682 7683
spec 7674 64 7675
spec 7684 7640 7685
subst 7646 7648 7490 7681 7686
* 7469 0
+ 7460 7688
+ 7487 7689
+ 7506 7477
= 7691 7658
= 7477 0
+ 64 4907
+ 7460 7694
+ 7504 4915
+ 7465 7696
= 7697 0
+ 7460 4907
+ 64 7699
+ 7465 4915
+ 7504 7701
= 7702 7514
= 7517 7590
spec 18 7460 520
spec 7704 4907 7705
refl 7700
law 7707
subst 7703 7699 7640 7706 7708
+ 7465 7514
= 7710 7532
spec 7524 64 7525
spec 7711 4907 7712
subst 7698 7700 7641 7709 7713
= 7477 7517
= 7476 0
* 7495 0
* 7497 8
= 7718 0
+ 59 463
+ 69 4884
= 7721 0
+ 64 463
+ 7504 4884
= 7724 7514
refl 7723
law 7726
subst 7725 463 4907 4968 7727
+ 0 4884
= 7721 7729
refl 7720
law 7731
subst 7730 59 64 7594 7732
subst 7722 7723 7694 7728 7733
spec 7612 0 7618
subst 7719 7720 7694 7734 7735
= 7476 64
refl 7688
law 7738
subst 7737 7469 7495 7633 7739
subst 7716 7717 7694 7736 7740
refl 7689
law 7742
subst 7715 7688 7694 7741 7743
subst 7693 7695 7641 7714 7744
refl 7690
law 7746
subst 7692 7689 7641 7745 7747
+ 0 7477
= 7478 7749
+ 7448 7689
refl 7751
law 7752
subst 7750 7448 7487 7561 7753
subst 7486 7690 7642 7748 7754
subst 7486 7642 7490 7687 7755
subst 7486 7490 7491 7639 7756
subst 7480 102 20 7485 7757
subst 7468 7469 116 7475 7758
mp 7463 7464 7759
intro 7760
mp 7459 520 7761
intro 7762
gen 7763
mp 105 520 7764
intro 7765
dne 7766
mp 7453 520 7767
intro 7768
gen 7769
mp 120 520 7770
intro 7771
dne 7772
intro 7773
intro 7774
gen 7775
gen 7776
gen 7777
gen 7778
mp 147 7447 7779
intro 7780
+ 297 101
+ 7782 0
= 7783 122
imp 7784 83
all 7785
imp 7786 83
+ 456 116
+ 7788 0
= 7789 7782
imp 7790 83
all 7791
imp 7792 83
+ 7782 11
= 7794 122
spec 7791 11 520
+ 7788 21
= 7797 4591
+ 7470 0
= 7797 7799
= 7797 0
+ 101 297
+ 8 7802
+ 0 7803
+ 7469 102
+ 7470 7039
= 0 7806
= 7806 0
+ 7495 4591
+ 7497 7498
= 7810 0
+ 0 7802
+ 8 7812
spec 7321 0 7322
spec 35 7802 7814
+ 297 4591
+ 8 7816
+ 456 7498
+ 20 7818
= 7819 28
= 7818 0
+ 0 7782
+ 8 7788
= 7823 11
spec 7631 101 7632
refl 7822
law 7826
subst 7824 7782 7802 7825 7827
+ 4881 11
+ 8 4986
= 7829 7830
all 7831
spec 37 297 520
spec 7832 0 7833
spec 5038 101 7834
subst 7821 7822 7812 7828 7835
refl 7817
law 7837
subst 7820 7816 7812 7836 7838
+ 7497 0
+ 20 5036
= 7840 7841
+ 124 0
= 7843 7318
all 7844
spec 26 8 520
spec 7845 297 7846
spec 7842 4591 7847
subst 7811 7817 7813 7839 7848
subst 7811 7813 7804 7815 7849
+ 7495 102
+ 7497 7039
= 7852 7840
refl 7851
law 7854
subst 7853 102 4591 7044 7855
+ 0 7039
= 7806 7857
refl 7805
law 7859
subst 7858 7469 7495 7633 7860
subst 7808 7851 7809 7856 7861
subst 7808 7809 7804 7850 7862
subst 7807 7805 7804 7863 7860
+ 7802 16
+ 116 456
+ 7866 5131
= 7867 0
+ 0 7495
+ 101 7869
+ 8 7497
+ 116 7871
= 7872 0
+ 101 7495
+ 0 7874
+ 116 7497
+ 8 7876
= 7877 11
+ 116 28
+ 20 117
= 7879 7880
spec 7054 8 7055
spec 7881 297 7882
refl 7875
law 7884
subst 7878 7874 7803 7883 7885
spec 7054 0 7055
spec 4625 7495 7887
subst 7873 7875 7804 7886 7888
+ 297 16
+ 101 7890
+ 456 5131
+ 116 7892
= 7893 117
= 7892 0
+ 0 7469
+ 8 7470
= 7897 11
refl 7896
law 7899
subst 7898 7469 7495 7633 7900
spec 5038 8 7834
subst 7895 7896 7869 7901 7902
refl 7891
law 7904
subst 7894 7890 7869 7903 7905
+ 7866 0
+ 116 5036
= 7907 7908
+ 7469 0
= 7910 7051
all 7911
spec 26 101 520
spec 7912 297 7913
spec 7909 16 7914
subst 7868 7891 7870 7906 7915
subst 7868 7870 7804 7889 7916
+ 7802 11
+ 7866 21
= 7919 7907
refl 7918
law 7921
subst 7920 11 16 7283 7922
+ 0 21
= 7797 7924
refl 7794
law 7926
subst 7925 7782 7802 7825 7927
subst 7801 7918 7865 7923 7928
subst 7801 7865 7804 7917 7929
subst 7801 7804 7805 7864 7930
subst 7800 102 20 7485 7931
subst 7798 7469 116 7475 7932
mp 7795 7796 7933
intro 7934
mp 7793 520 7935
intro 7936
gen 7937
mp 105 520 7938
intro 7939
dne 7940
mp 7787 520 7941
intro 7942
gen 7943
mp 120 520 7944
intro 7945
dne 7946
intro 7947
intro 7948
gen 7949
gen 7950
gen 7951
gen 7952
mp 134 7781 7953
intro 7954
= 117 20
imp 7956 83
all 7957
imp 7958 83
= 4623 20
spec 2009 11 520
+ 297 21
= 7962 0
= 7962 16
= 0 2012
refl 7039
law 7966
subst 7965 7039 101 520 7967
refl 101
law 7969
subst 5526 101 7039 7968 7970
+ 0 7498
+ 7039 0
+ 2012 8
= 0 7974
= 7974 0
+ 7498 0
+ 20 297
+ 7978 8
= 7979 0
+ 8 5062
spec 35 116 7814
+ 20 7469
= 7983 28
spec 4935 0 4936
refl 4624
law 7986
subst 7984 117 5062 7985 7987
+ 7978 0
+ 20 2007
= 7989 7990
spec 7845 116 7846
spec 7991 0 7992
subst 7980 4624 7981 7988 7993
subst 7980 7981 7972 7982 7994
= 7974 16
spec 4935 8 4936
refl 7973
law 7998
subst 7996 7039 7498 7997 7999
subst 7976 7977 7972 7995 8000
subst 7975 7973 7972 8001 7999
+ 116 16
+ 297 5131
= 8004 0
+ 8 2012
= 8006 11
refl 7857
law 8008
subst 8007 7039 7498 7997 8009
spec 5039 0 5040
spec 7053 8 8011
subst 8005 7857 7972 8010 8012
= 7962 2007
refl 4623
law 8015
subst 8014 11 16 7283 8016
subst 7963 8003 7972 8013 8017
subst 7963 7972 7973 8002 8018
subst 7964 7039 101 7971 8019
subst 7963 102 20 7485 8020
mp 7960 7961 8021
intro 8022
mp 2011 520 8023
intro 8024
gen 8025
mp 105 520 8026
intro 8027
dne 8028
mp 7959 520 8029
intro 8030
gen 8031
mp 105 520 8032
intro 8033
dne 8034
intro 8035
intro 8036
gen 8037
gen 8038
gen 8039
mp 115 7955 8040
intro 8041
= 1114 0
spec 95 1 520
= 3027 0
subst 8045 8 0 520 1116
mp 8043 8044 8046
intro 8047
intro 8048
gen 8049
gen 8050
mp 100 8042 8051
intro 8052
spec 89 0 520
mp 6 8054 5097
intro 8055
gen 8056
mp 92 8053 8057
intro 8058
spec 84 1 520
mp 3 8060 1360
intro 8061
gen 8062
mp 87 8059 8063
intro 8064
* 439 8
= 8066 0
* 0 21
* 8 439
= 8069 0
+ 5612 64
+ 7460 7504
= 8072 0
+ 70 64
+ 137 7504
= 8075 4896
spec 66 0 520
spec 65 8 8077
refl 8074
law 8079
subst 8076 64 59 8078 8080
+ 0 7504
= 8072 8082
spec 65 20 8077
refl 8071
law 8085
subst 8083 5612 70 8084 8086
subst 8073 8074 77 8081 8087
* 8 102
+ 7460 59
= 8089 8090
spec 74 0 520
spec 73 20 8092
spec 8091 8 8093
subst 8070 8071 77 8088 8094
* 439 0
* 0 439
= 8096 8097
spec 66 21 520
spec 8098 0 8099
subst 8067 8068 77 8095 8100
gen 8101
gen 8102
gen 8103
mp 81 8065 8104
intro 8105
* 20 7256
* 20 173
+ 69 8108
= 8107 8109
imp 72 8110
all 8111
* 8 2
+ 59 6562
= 8113 8114
ind 72
* 20 1114
= 8117 0
= 69 0
+ 59 1
+ 69 1
= 8121 231
* 20 1
= 0 8123
mul0 8
law 8125
refl 6562
law 8127
subst 8124 6562 1 8126 8128
refl 8120
law 8130
subst 8122 1 6562 8129 8131
= 0 8121
add0 59
law 8134
subst 8133 8120 59 8135 8131
subst 8119 8120 8114 8132 8136
= 8117 70
refl 8113
law 8139
subst 8138 2 0 1360 8140
subst 8118 59 8114 8137 8141
mp 8115 8116 8142
* 101 7270
= 8144 0
* 20 12
s 21
* 101 8147
= 8148 0
+ 68 20
* 101 21
+ 8151 101
= 8152 0
+ 71 20
+ 256 137
+ 8155 101
= 8156 0
+ 70 20
+ 69 8158
+ 137 101
+ 256 8160
= 8161 257
* 101 9
= 0 8163
mulS 20 0
law 8165
refl 8108
law 8167
subst 8164 8108 8158 8166 8168
refl 8159
law 8170
subst 8162 8158 8108 8169 8171
+ 8155 0
+ 256 4896
= 8173 8174
+ 5744 0
+ 323 11
= 8176 8177
all 8178
spec 26 69 520
spec 8179 70 8180
spec 8175 20 8181
subst 8157 8159 8109 8172 8182
= 8152 4591
refl 8150
law 8185
subst 8184 68 71 520 8186
subst 8153 8154 8109 8183 8187
mulS 20 11
law 8189
subst 8149 8150 8109 8188 8190
= 8144 354
addS 8 0
law 8193
refl 8107
law 8195
subst 8192 7256 12 8194 8196
subst 8145 8146 8109 8191 8197
intro 8198
gen 8199
mp 8112 8143 8200
gen 8201
gen 8202
mp 75 8106 8203
intro 8204
* 8 173
* 173 8
= 8206 8207
imp 65 8208
all 8209
= 4578 51
ind 65
= 6562 0
= 0 674
refl 51
law 8215
subst 8214 51 1 1145 8216
mul0 0
law 8218
subst 8213 1 51 8217 8219
mp 8211 8212 8220
* 20 9
= 8222 0
+ 59 8
+ 69 20
= 8225 0
+ 64 8
* 9 20
= 0 8228
spec 62 0 520
spec 61 8 8230
refl 8207
law 8232
subst 8229 8207 8227 8231 8233
= 8225 45
refl 8224
law 8236
subst 8235 59 64 520 8237
subst 8226 8227 8207 8234 8238
mulS 8 0
law 8240
subst 8223 8224 8207 8239 8241
intro 8242
gen 8243
mp 8210 8221 8244
gen 8245
mp 67 8205 8246
intro 8247
* 9 173
+ 8206 173
= 8249 8250
imp 61 8251
all 8252
+ 4578 1
= 6787 8254
ind 61
= 6791 0
+ 6562 1
= 0 8258
add0 4578
law 8260
refl 8254
law 8262
subst 8259 8254 4578 8261 8263
= 0 6562
refl 4578
law 8266
subst 8265 4578 1 8219 8267
subst 1531 4578 8254 8264 8268
subst 8257 1 8254 8269 6795
mp 8255 8256 8270
* 148 9
= 8272 0
+ 5938 148
= 8274 0
+ 60 9
+ 69 8
+ 8277 148
= 8278 0
+ 60 8
s 8280
+ 8277 20
s 8282
= 8283 0
+ 8224 0
s 8285
+ 8225 8
s 8287
= 8288 0
+ 8224 173
+ 8225 9
= 8291 7258
= 0 8222
refl 8206
law 8294
subst 8293 8206 8224 8241 8295
refl 8290
law 8297
subst 8292 8224 8206 8296 8298
= 0 8291
addS 8224 0
law 8301
subst 8300 8290 8286 8302 8298
subst 8289 8290 8250 8299 8303
= 8283 173
+ 8277 0
+ 231 8
= 8306 8307
+ 5693 0
+ 257 8
= 8309 8310
all 8311
spec 32 59 520
spec 8312 0 8313
spec 8308 8 8314
refl 8281
law 8316
subst 8305 8280 8285 8315 8317
subst 8284 8286 8250 8304 8318
addS 60 8
law 8320
subst 8279 8281 8250 8319 8321
= 8274 7262
subst 8323 58 60 520 6925
subst 8275 8276 8250 8322 8324
mulS 9 0
law 8326
subst 8273 6923 8250 8325 8327
intro 8328
gen 8329
mp 8253 8271 8330
gen 8331
mp 63 8248 8332
intro 8333
* 54 173
= 8335 173
imp 56 8336
all 8337
* 54 1
= 8339 1
ind 56
mul0 54
law 8342
mp 8340 8341 8343
* 54 9
= 8345 0
+ 55 54
+ 665 54
= 8348 0
s 2964
+ 665 1
s 8351
= 8352 0
s 55
s 665
= 8355 173
refl 8354
law 8357
subst 8356 55 0 520 8358
= 8352 173
add0 55
law 8361
refl 8350
law 8363
subst 8360 2964 55 8362 8364
subst 8353 8354 173 8359 8365
addS 55 1
law 8367
subst 8349 8350 173 8366 8368
mulS 54 0
law 8370
subst 8346 8347 173 8369 8371
intro 8372
gen 8373
mp 8338 8344 8374
mp 57 8334 8375
intro 8376
* 1 173
= 8378 1
imp 52 8379
all 8380
* 1 1
= 8382 1
ind 52
mul0 1
law 8385
mp 8383 8384 8386
* 1 9
= 8388 0
+ 674 1
= 8390 0
add0 51
law 8392
subst 8391 51 1 520 8393
mulS 1 0
law 8395
subst 8389 1049 1 8394 8396
intro 8397
gen 8398
mp 8381 8387 8399
mp 53 8377 8400
intro 8401
= 102 28
imp 8403 5184
= 117 11
imp 8405 1096
all 8406
spec 43 20 520
spec 8407 8 8408
spec 8404 0 8409
= 124 0
= 7360 0
spec 17 8 5111
subst 8412 16 11 8413 520
subst 8411 45 11 8414 7400
mp 39 8410 8415
intro 8416
gen 8417
gen 8418
gen 8419
mp 50 8402 8420
intro 8421
+ 20 173
= 8423 7256
imp 8424 40
imp 41 8425
all 8426
= 1114 2
imp 8428 93
ind 41
subst 8045 2 0 1360 520
subst 340 1114 0 8431 7277
intro 8432
mp 8429 8430 8433
= 7355 12
inj 28 11
law 8436
+ 101 9
= 8438 0
subst 8439 7256 12 8194 520
= 0 8438
addS 20 0
law 8442
refl 8423
law 8444
subst 8441 8423 7355 8443 8445
subst 7358 8423 12 8440 8446
mp 8435 8437 8447
mp 39 520 8448
intro 8449
intro 8450
gen 8451
mp 8427 8434 8452
gen 8453
gen 8454
mp 44 8422 8455
intro 8456
+ 101 21
= 8458 0
+ 439 8
= 8460 0
+ 5131 0
+ 5132 0
+ 20 102
= 8463 8464
spec 7845 20 7846
spec 8465 0 8466
= 8460 16
spec 4592 8 4593
refl 22
law 8470
subst 8468 21 5131 8469 8471
subst 8461 8462 34 8467 8472
= 0 8460
+ 101 28
= 2631 8475
= 7973 4623
all 8477
spec 26 20 520
spec 8478 8 8479
spec 8476 0 8480
subst 8474 22 23 8481 8471
subst 8459 22 34 8473 8482
gen 8483
gen 8484
gen 8485
mp 38 8457 8486
intro 8487
+ 20 16
+ 124 20
= 0 8490
spec 8478 0 8479
spec 7844 8 8492
refl 29
law 8494
subst 8491 29 8489 8493 8495
= 8458 102
refl 23
law 8498
subst 8497 11 16 7283 8499
subst 8459 8489 29 8496 8500
subst 8461 23 29 8501 8481
gen 8502
gen 8503
gen 8504
mp 33 8488 8505
intro 8506
+ 21 173
+ 20 7256
= 8508 8509
imp 24 8510
all 8511
+ 11 1
+ 8 2
= 8513 8514
ind 24
+ 21 1
= 8517 0
= 21 28
= 0 1114
refl 2
law 8521
subst 8520 2 0 1360 8522
refl 11
law 8524
subst 8519 0 2 8523 8525
add0 11
law 8527
subst 8518 11 8514 8526 8528
mp 8515 8516 8529
+ 439 9
= 8531 0
s 22
s 8460
= 8534 0
s 23
s 8458
= 8537 0
+ 20 12
+ 101 8147
= 8540 102
= 0 7270
subst 8542 7256 12 8194 7328
refl 8539
law 8544
subst 8541 12 7256 8543 8545
= 0 8540
addS 20 11
law 8548
subst 8547 8539 8536 8549 8545
subst 8538 8539 8509 8546 8550
= 8534 173
refl 8533
law 8553
subst 8552 22 23 520 8554
subst 8535 8536 8509 8551 8555
addS 21 0
law 8557
subst 8532 8533 8509 8556 8558
intro 8559
gen 8560
mp 8512 8530 8561
gen 8562
gen 8563
mp 27 8507 8564
intro 8565
+ 173 8
= 7256 8567
imp 17 8568
all 8569
= 2 5
ind 17
= 0 1108
refl 5
law 8574
subst 8573 5 0 5097 8575
subst 8043 0 5 8576 1360
mp 8571 8572 8577
= 8147 0
s 16
+ 9 20
= 0 8581
spec 14 0 520
spec 13 8 8583
refl 8567
law 8585
subst 8582 8567 8580 8584 8586
= 8147 173
refl 12
law 8589
subst 8588 11 16 520 8590
subst 8579 8580 8567 8587 8591
subst 7271 12 8567 8592 8194
intro 8593
gen 8594
mp 8570 8578 8595
gen 8596
mp 19 8566 8597
intro 8598
+ 9 173
s 7256
= 8600 8601
imp 13 8602
all 8603
+ 173 1
= 8605 5114
ind 13
+ 9 1
= 8608 0
subst 7210 0 2 8523 7232
add0 173
law 8611
subst 8609 173 5114 8610 8612
mp 8606 8607 8613
+ 148 9
= 8615 0
s 10
s 7272
= 8618 0
s 12
s 8147
= 8621 173
refl 8620
law 8623
subst 8622 12 7256 8543 8624
= 8618 173
refl 8617
law 8627
subst 8626 10 12 520 8628
subst 8619 8620 8601 8625 8629
addS 9 0
law 8631
subst 8616 8617 8601 8630 8632
intro 8633
gen 8634
mp 8604 8614 8635
gen 8636
mp 15 8599 8637
intro 8638
+ 1 173
= 8640 173
imp 6 8641
all 8642
ind 6
mp 853 8644 1122
+ 1 9
= 8646 0
s 5
s 1108
= 8649 173
refl 8648
law 8651
subst 8650 5 0 520 8652
addS 1 0
law 8654
subst 8647 8648 173 8653 8655
intro 8656
gen 8657
mp 8643 8645 8658
mp 7 8639 8659
intro 8660
gen 1360
mp 4 8661 8662"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((n0 + (Nat.succ (Nat.succ 0))) = 0) → (n1 = (Nat.succ 0))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n3 : Nat, (((((n0 + (Nat.succ (Nat.succ 0))) * n3) + n1) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → (((((((n0 + (Nat.succ (Nat.succ 0))) + (Nat.succ 0)) = 0) → (n2 = (Nat.succ (Nat.succ 0)))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = ((n0 + (Nat.succ (Nat.succ 0))) + (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = ((n0 + (Nat.succ (Nat.succ 0))) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, ((((((n0 + (Nat.succ (Nat.succ 0))) + (Nat.succ 0)) * n3) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → ((n1 + (Nat.succ 0)) = n2)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 + (Nat.succ (Nat.succ 0))) = 0) → (n1 = (Nat.succ 0))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (n0 + (Nat.succ (Nat.succ 0))))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = (n0 + (Nat.succ (Nat.succ 0))))) ∧ (∃ n3 : Nat, ((((n0 + (Nat.succ (Nat.succ 0))) * n3) + n1) = (Nat.succ 0)))))) → ((((((n0 + (Nat.succ (Nat.succ 0))) + (Nat.succ 0)) = 0) → (n2 = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = ((n0 + (Nat.succ (Nat.succ 0))) + (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = ((n0 + (Nat.succ (Nat.succ 0))) + (Nat.succ 0)))) ∧ (∃ n3 : Nat, (((((n0 + (Nat.succ (Nat.succ 0))) + (Nat.succ 0)) * n3) + n2) = (Nat.succ (Nat.succ 0))))))) → ((n1 + (Nat.succ 0)) = n2)))))) :=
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
