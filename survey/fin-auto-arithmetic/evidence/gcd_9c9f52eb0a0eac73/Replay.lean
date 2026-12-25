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
  peanis_table% "v n4
v n0
+ 0 1
z
s 3
+ 0 4
= 2 5
bot
imp 6 7
all 8
imp 9 7
v n3
v n2
+ 11 12
+ 11 4
= 13 14
imp 10 15
+ 5 1
= 17 0
imp 18 7
all 19
imp 20 7
= 12 3
imp 21 22
imp 23 7
imp 16 24
imp 25 7
= 14 3
v n1
= 28 12
imp 27 29
+ 4 1
= 31 5
imp 32 7
all 33
imp 34 7
s 12
+ 36 1
= 37 5
imp 38 7
all 39
imp 40 7
* 5 1
+ 42 12
= 43 11
imp 44 7
all 45
imp 46 7
imp 47 7
imp 41 48
imp 49 7
imp 35 50
imp 51 7
imp 30 52
imp 53 7
= 1 4
imp 27 55
s 28
+ 57 1
= 58 5
imp 59 7
all 60
imp 61 7
+ 42 28
= 63 4
imp 64 7
all 65
imp 66 7
imp 67 7
imp 62 68
imp 69 7
imp 35 70
imp 71 7
imp 56 72
imp 73 7
= 28 1
imp 74 75
imp 54 76
imp 26 77
all 78
all 79
all 80
all 81"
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
= 28 101
imp 196 83
all 197
imp 198 83
imp 199 181
imp 106 171
imp 201 83
imp 200 202
imp 203 83
= 11 101
imp 205 83
all 206
imp 207 83
imp 204 208
all 209
all 210
all 211
+ 54 0
= 213 8
imp 214 83
all 215
imp 216 83
imp 217 177
all 218
= 213 9
imp 220 83
all 221
imp 222 83
all 223
s 101
= 10 225
imp 226 83
all 227
imp 228 83
* 225 0
+ 230 8
= 231 20
imp 232 83
all 233
imp 234 83
imp 235 83
imp 229 236
imp 237 83
imp 238 83
all 239
imp 240 83
all 241
all 242
= 10 101
imp 244 83
all 245
imp 246 83
+ 69 0
= 248 101
imp 249 83
imp 247 250
imp 251 83
imp 252 83
all 253
imp 254 83
imp 255 83
all 256
imp 257 83
imp 217 258
all 259
all 260
= 20 1
= 8 1
imp 262 263
= 213 101
imp 265 83
all 266
imp 267 83
= 10 116
imp 269 83
all 270
imp 271 83
* 101 20
+ 273 0
= 274 116
imp 275 83
imp 272 276
imp 277 83
imp 278 83
all 279
imp 280 83
imp 268 281
imp 282 83
imp 264 283
imp 284 83
imp 252 285
all 286
all 287
all 288
all 289
imp 263 171
= 213 20
imp 292 83
all 293
imp 294 83
imp 295 255
imp 296 83
imp 291 297
imp 298 83
imp 299 83
all 300
imp 301 83
all 302
all 303
= 10 20
imp 305 83
all 306
imp 307 83
imp 180 308
all 309
all 310
s 116
+ 312 0
v n5
s 314
= 313 315
imp 316 83
all 317
imp 318 83
* 312 8
+ 320 101
= 321 314
* 312 0
+ 323 20
= 324 314
imp 325 184
imp 322 326
imp 319 327
all 328
all 329
all 330
all 331
all 332
all 333
+ 225 0
= 335 314
imp 336 83
all 337
imp 338 83
* 116 101
+ 340 20
= 341 314
imp 342 83
imp 339 343
imp 344 83
= 10 314
imp 346 83
all 347
imp 348 83
* 116 8
+ 350 0
= 351 314
imp 352 83
imp 349 353
imp 354 83
= 101 8
= 20 0
imp 357 83
imp 356 358
imp 359 83
imp 355 360
imp 345 361
all 362
all 363
all 364
all 365
all 366
all 367
= 0 101
imp 262 369
* 101 0
+ 371 8
= 372 116
imp 373 83
all 374
imp 375 83
imp 376 83
imp 247 377
imp 378 83
imp 268 379
imp 380 83
imp 370 381
imp 382 83
imp 383 252
imp 285 384
imp 268 385
all 386
all 387
all 388
all 389
imp 383 249
imp 285 391
all 392
all 393
all 394
all 395
= 0 20
imp 263 397
+ 70 8
= 399 101
imp 400 83
all 401
imp 402 83
imp 403 83
imp 308 404
imp 405 83
imp 295 406
imp 407 83
imp 398 408
imp 409 83
imp 410 208
all 411
all 412
all 413
= 8 101
imp 262 415
= 149 101
imp 417 83
all 418
imp 419 83
+ 371 20
= 421 116
imp 422 83
all 423
imp 424 83
imp 425 83
imp 420 426
imp 427 83
imp 268 428
imp 429 83
imp 416 430
imp 431 83
imp 383 93
imp 432 433
all 434
all 435
all 436
all 437
= 5 20
imp 439 83
all 440
imp 441 83
imp 442 88
= 28 1
imp 444 83
all 445
imp 446 83
imp 447 171
imp 448 83
imp 443 449
imp 450 83
= 0 8
imp 451 452
all 453
all 454
imp 166 83
imp 456 184
all 457
all 458
+ 101 20
= 460 11
imp 357 461
imp 356 462
all 463
all 464
all 465
all 466
= 173 213
all 468
* 1 20
+ 470 0
= 8 471
imp 93 472
all 473
all 474
all 475
v n6
+ 477 314
= 478 20
+ 116 101
= 480 8
* 477 0
+ 482 116
* 314 0
+ 484 101
+ 483 485
= 486 399
imp 481 487
imp 479 488
all 489
all 490
all 491
all 492
all 493
all 494
all 495
+ 116 54
= 102 497
imp 498 83
all 499
imp 500 83
= 11 54
imp 502 83
all 503
imp 504 83
= 335 497
imp 506 83
all 507
imp 508 83
= 8 20
imp 509 510
s 54
+ 512 0
= 513 497
imp 514 83
all 515
imp 516 83
= 0 54
imp 517 518
+ 1 8
= 520 0
imp 91 521
= 11 1
imp 523 83
all 524
imp 525 83
imp 526 263
imp 527 83
imp 522 528
imp 529 83
hyp
spec 454 0 531
spec 453 8 532
= 117 497
imp 534 83
all 535
imp 536 83
+ 101 54
= 460 538
imp 537 539
+ 497 0
= 541 116
imp 542 83
all 543
imp 544 83
imp 545 262
= 538 1
imp 547 510
= 213 497
imp 549 83
all 550
imp 551 83
= 149 497
imp 553 83
all 554
imp 555 83
* 497 0
+ 557 20
= 558 101
imp 559 83
all 560
imp 561 83
imp 562 83
imp 556 563
imp 564 83
imp 552 565
imp 547 518
= 10 497
imp 568 83
all 569
imp 570 83
+ 557 8
= 572 54
imp 573 83
all 574
imp 575 83
imp 576 83
imp 571 577
imp 578 83
imp 552 579
+ 1 20
= 581 8
+ 314 54
* 583 0
+ 584 20
= 585 54
imp 586 83
all 587
+ 1 101
= 589 20
+ 315 0
+ 477 54
= 591 592
imp 593 83
all 594
imp 595 83
imp 596 83
+ 592 0
= 598 314
imp 599 83
all 600
imp 601 83
+ 1 116
= 102 603
imp 604 83
all 605
imp 606 83
+ 603 0
= 608 101
imp 609 83
all 610
imp 611 83
+ 1 314
+ 613 0
= 614 8
imp 615 83
all 616
imp 617 83
= 11 613
imp 619 83
all 620
imp 621 83
= 603 0
imp 622 623
imp 618 624
spec 194 589 531
spec 625 20 626
= 335 603
imp 628 83
all 629
imp 630 83
imp 631 83
= 313 8
imp 633 83
all 634
imp 635 83
imp 636 83
= 11 116
imp 638 83
all 639
imp 640 83
imp 637 641
spec 458 20 531
spec 642 589 643
+ 592 592
+ 645 314
+ 646 603
s 647
+ 648 0
= 649 647
imp 650 83
all 651
imp 652 83
+ 583 583
+ 654 116
+ 655 589
spec 161 656 531
+ 478 312
+ 658 592
+ 659 225
+ 660 0
= 661 647
imp 662 83
all 663
imp 664 83
= 649 660
imp 666 83
all 667
imp 668 83
v n7
+ 670 54
+ 671 671
+ 672 477
+ 673 613
s 674
+ 675 0
+ 670 477
+ 677 315
+ 678 671
+ 679 312
= 676 680
imp 681 83
all 682
imp 683 83
+ 680 0
= 685 8
imp 686 83
all 687
imp 688 83
= 676 8
imp 690 83
all 691
imp 692 83
imp 689 693
imp 684 694
v n8
+ 696 54
+ 697 697
+ 698 670
+ 1 477
+ 699 700
s 701
+ 702 0
= 703 20
imp 704 83
all 705
imp 706 83
= 703 8
imp 708 83
all 709
imp 710 83
imp 97 711
imp 707 712
all 713
+ 314 116
+ 715 225
+ 716 583
+ 717 148
s 656
spec 114 719 531
spec 714 718 720
spec 695 656 721
+ 719 20
= 723 718
spec 667 20 531
+ 648 101
= 726 0
* 1 8
* 54 20
* 54 101
* 54 116
* 512 314
s 512
+ 732 733
+ 731 734
+ 730 735
+ 729 736
+ 728 737
+ 51 738
= 0 660
= 660 0
+ 732 512
+ 731 742
+ 730 743
+ 470 744
+ 728 745
+ 51 746
* 1 101
* 1 116
* 1 314
+ 750 54
+ 749 751
+ 748 752
+ 729 753
+ 728 754
+ 51 755
+ 747 756
+ 746 755
= 758 738
+ 1 1
= 760 1
* 54 314
* 512 477
+ 763 512
+ 762 764
+ 731 765
+ 748 766
+ 470 767
* 1 477
+ 769 54
+ 750 770
+ 749 771
+ 730 772
+ 470 773
+ 768 774
+ 763 733
+ 762 776
+ 731 777
+ 730 778
+ 470 779
= 775 780
+ 51 768
+ 51 774
+ 782 783
+ 51 780
= 784 785
imp 781 786
imp 761 787
* 54 477
* 512 670
+ 790 512
+ 789 791
+ 762 792
+ 749 793
+ 748 794
* 1 670
+ 796 54
+ 769 797
+ 750 798
+ 731 799
+ 748 800
+ 795 801
= 802 8
+ 51 795
+ 51 801
+ 804 805
+ 51 8
= 806 807
imp 803 808
imp 761 809
all 810
= 760 20
* 54 670
* 512 696
+ 814 512
+ 813 815
+ 789 816
+ 750 817
+ 749 818
* 1 696
+ 820 54
+ 796 821
+ 769 822
+ 762 823
+ 749 824
+ 819 825
= 826 8
+ 51 819
+ 51 825
+ 828 829
= 830 399
imp 827 831
imp 812 832
all 833
all 834
* 54 696
v n9
* 512 837
+ 838 512
+ 836 839
+ 813 840
+ 769 841
+ 750 842
+ 843 101
= 844 8
+ 51 843
+ 51 101
+ 846 847
= 848 399
imp 845 849
imp 812 850
all 851
all 852
all 853
+ 51 116
+ 855 847
= 856 399
imp 481 857
imp 812 858
all 859
all 860
all 861
all 862
= 613 20
+ 855 485
= 865 399
imp 481 866
imp 864 867
all 868
all 869
all 870
all 871
all 872
spec 495 1 531
spec 873 1 874
spec 863 746 875
spec 854 755 876
spec 835 1 877
spec 811 738 878
spec 788 0 879
spec 3 1 531
mp 761 880 881
+ 745 754
= 883 737
+ 767 773
= 885 779
+ 51 767
+ 51 773
+ 887 888
+ 51 779
= 889 890
imp 886 891
imp 761 892
+ 794 800
= 894 8
+ 51 794
+ 51 800
+ 896 897
= 898 807
imp 895 899
imp 761 900
all 901
+ 818 824
= 903 8
+ 51 818
+ 51 824
+ 905 906
= 907 399
imp 904 908
imp 812 909
all 910
all 911
+ 842 101
= 913 8
+ 51 842
+ 915 847
= 916 399
imp 914 917
imp 812 918
all 919
all 920
all 921
spec 863 745 875
spec 922 754 923
spec 912 1 924
spec 902 737 925
spec 893 8 926
mp 761 927 881
+ 744 753
= 929 736
+ 1 54
= 931 54
+ 766 772
= 933 778
+ 51 766
+ 55 772
+ 935 936
+ 55 778
= 937 938
imp 934 939
imp 932 940
+ 793 799
= 942 8
+ 51 793
+ 55 799
+ 944 945
+ 55 8
= 946 947
imp 943 948
imp 932 949
all 950
= 931 20
+ 817 823
= 953 8
+ 51 817
+ 55 823
+ 955 956
= 957 399
imp 954 958
imp 952 959
all 960
all 961
+ 841 101
= 963 8
+ 51 841
+ 55 101
+ 965 966
= 967 399
imp 964 968
imp 952 969
all 970
all 971
all 972
+ 855 966
= 974 399
imp 481 975
imp 952 976
all 977
all 978
all 979
all 980
spec 873 54 874
spec 981 744 982
spec 973 753 983
spec 962 54 984
spec 951 736 985
spec 941 20 986
spec 6 54 531
mp 932 987 988
+ 743 752
= 990 735
+ 54 1
= 992 54
+ 765 771
= 994 777
+ 55 765
+ 51 771
+ 996 997
+ 55 777
= 998 999
imp 995 1000
imp 993 1001
+ 792 798
= 1003 8
+ 55 792
+ 51 798
+ 1005 1006
= 1007 947
imp 1004 1008
imp 993 1009
all 1010
= 992 20
+ 816 822
= 1013 8
+ 55 816
+ 51 822
+ 1015 1016
= 1017 399
imp 1014 1018
imp 1012 1019
all 1020
all 1021
+ 840 101
= 1023 8
+ 55 840
+ 1025 847
= 1026 399
imp 1024 1027
imp 1012 1028
all 1029
all 1030
all 1031
+ 55 116
+ 1033 847
= 1034 399
imp 481 1035
imp 1012 1036
all 1037
all 1038
all 1039
all 1040
+ 54 314
= 1042 20
+ 1033 485
= 1044 399
imp 481 1045
imp 1043 1046
all 1047
all 1048
all 1049
all 1050
all 1051
spec 495 54 531
spec 1052 1 1053
spec 1041 743 1054
spec 1032 752 1055
spec 1022 54 1056
spec 1011 735 1057
spec 1002 101 1058
spec 3 54 531
mp 993 1059 1060
+ 742 751
= 1062 734
+ 764 770
= 1064 776
+ 55 764
+ 51 770
+ 1066 1067
+ 55 776
= 1068 1069
imp 1065 1070
imp 993 1071
+ 791 797
= 1073 8
+ 55 791
+ 51 797
+ 1075 1076
= 1077 947
imp 1074 1078
imp 993 1079
all 1080
+ 815 821
= 1082 8
+ 55 815
+ 51 821
+ 1084 1085
= 1086 399
imp 1083 1087
imp 1012 1088
all 1089
all 1090
+ 839 101
= 1092 8
+ 55 839
+ 1094 847
= 1095 399
imp 1093 1096
imp 1012 1097
all 1098
all 1099
all 1100
spec 1041 742 1054
spec 1101 751 1102
spec 1091 54 1103
spec 1081 734 1104
spec 1072 116 1105
mp 993 1106 1060
+ 512 54
= 1108 733
+ 512 1
= 1110 512
* 512 0
+ 1112 512
+ 51 54
+ 1113 1114
+ 1112 733
= 1115 1116
imp 1109 1117
imp 1111 1118
= 1108 8
+ 1112 8
= 1115 1121
imp 1120 1122
imp 1111 1123
all 1124
= 1110 20
= 1115 399
imp 1120 1127
imp 1126 1128
all 1129
all 1130
+ 512 101
= 1132 8
+ 1113 847
= 1134 399
imp 1133 1135
imp 1126 1136
all 1137
all 1138
all 1139
+ 1112 116
+ 1141 847
= 1142 399
imp 481 1143
imp 1126 1144
all 1145
all 1146
all 1147
all 1148
+ 512 314
= 1150 20
+ 1141 485
= 1152 399
imp 481 1153
imp 1151 1154
all 1155
all 1156
all 1157
all 1158
all 1159
spec 495 512 531
spec 1160 1 1161
spec 1149 512 1162
spec 1140 54 1163
spec 1131 512 1164
spec 1125 733 1165
spec 1119 314 1166
spec 3 512 531
mp 1111 1167 1168
= 1108 0
s 1110
= 1171 173
refl 1171
law 1173
subst 1172 1110 512 1168 1174
addS 512 1
law 1176
subst 1170 1171 733 1175 1177
mp 1109 1169 1178
mp 1063 1107 1179
mp 991 1061 1180
mp 930 989 1181
mp 884 928 1182
mp 759 882 1183
= 148 756
= 717 747
+ 728 768
= 659 1187
= 225 0
+ 1187 0
= 660 1190
imp 1189 1191
imp 1188 1192
= 679 8
= 312 0
= 680 11
imp 1195 1196
imp 1194 1197
all 1198
+ 696 670
s 477
+ 1200 1201
+ 1202 697
= 1203 8
+ 1203 20
= 1205 11
imp 357 1206
imp 1204 1207
all 1208
all 1209
spec 466 717 531
spec 1210 148 1211
spec 1199 747 1212
spec 1193 756 1213
= 659 0
+ 762 54
+ 731 1216
+ 730 1217
+ 470 1218
+ 728 1219
+ 51 1220
+ 749 1216
+ 748 1222
+ 470 1223
+ 728 1224
+ 51 1225
+ 1221 1226
+ 1220 1225
= 1228 746
+ 789 54
+ 762 1230
+ 731 1231
+ 748 1232
+ 470 1233
+ 750 1230
+ 749 1235
+ 748 1236
+ 470 1237
+ 1234 1238
= 1239 768
+ 51 1234
+ 51 1238
+ 1241 1242
= 1243 782
imp 1240 1244
imp 761 1245
+ 813 54
+ 789 1247
+ 762 1248
+ 749 1249
+ 748 1250
+ 769 1247
+ 750 1252
+ 749 1253
+ 748 1254
+ 1251 1255
= 1256 8
+ 51 1251
+ 51 1255
+ 1258 1259
= 1260 807
imp 1257 1261
imp 761 1262
all 1263
+ 836 54
+ 813 1265
+ 789 1266
+ 750 1267
+ 749 1268
+ 796 1265
+ 769 1270
+ 750 1271
+ 749 1272
+ 1269 1273
= 1274 8
+ 51 1269
+ 51 1273
+ 1276 1277
= 1278 399
imp 1275 1279
imp 812 1280
all 1281
all 1282
* 54 837
+ 1284 54
+ 836 1285
+ 813 1286
+ 769 1287
+ 750 1288
+ 1289 101
= 1290 8
+ 51 1289
+ 1292 847
= 1293 399
imp 1291 1294
imp 812 1295
all 1296
all 1297
all 1298
spec 863 1220 875
spec 1299 1225 1300
spec 1283 1 1301
spec 1264 746 1302
spec 1246 0 1303
mp 761 1304 881
+ 1219 1224
= 1306 745
+ 1233 1237
= 1308 767
+ 51 1233
+ 51 1237
+ 1310 1311
= 1312 887
imp 1309 1313
imp 761 1314
+ 1250 1254
= 1316 8
+ 51 1250
+ 51 1254
+ 1318 1319
= 1320 807
imp 1317 1321
imp 761 1322
all 1323
+ 1268 1272
= 1325 8
+ 51 1268
+ 51 1272
+ 1327 1328
= 1329 399
imp 1326 1330
imp 812 1331
all 1332
all 1333
+ 1288 101
= 1335 8
+ 51 1288
+ 1337 847
= 1338 399
imp 1336 1339
imp 812 1340
all 1341
all 1342
all 1343
spec 863 1219 875
spec 1344 1224 1345
spec 1334 1 1346
spec 1324 745 1347
spec 1315 8 1348
mp 761 1349 881
+ 1218 1223
= 1351 744
+ 1232 1236
= 1353 766
+ 51 1232
+ 51 1236
+ 1355 1356
= 1357 935
imp 1354 1358
imp 761 1359
+ 1249 1253
= 1361 8
+ 51 1249
+ 51 1253
+ 1363 1364
= 1365 807
imp 1362 1366
imp 761 1367
all 1368
+ 1267 1271
= 1370 8
+ 51 1267
+ 51 1271
+ 1372 1373
= 1374 399
imp 1371 1375
imp 812 1376
all 1377
all 1378
+ 1287 101
= 1380 8
+ 51 1287
+ 1382 847
= 1383 399
imp 1381 1384
imp 812 1385
all 1386
all 1387
all 1388
spec 863 1218 875
spec 1389 1223 1390
spec 1379 1 1391
spec 1369 744 1392
spec 1360 20 1393
mp 761 1394 881
+ 1217 1222
= 1396 743
+ 1231 1235
= 1398 765
+ 55 1231
+ 51 1235
+ 1400 1401
= 1402 996
imp 1399 1403
imp 993 1404
+ 1248 1252
= 1406 8
+ 55 1248
+ 51 1252
+ 1408 1409
= 1410 947
imp 1407 1411
imp 993 1412
all 1413
+ 1266 1270
= 1415 8
+ 55 1266
+ 51 1270
+ 1417 1418
= 1419 399
imp 1416 1420
imp 1012 1421
all 1422
all 1423
+ 1286 101
= 1425 8
+ 55 1286
+ 1427 847
= 1428 399
imp 1426 1429
imp 1012 1430
all 1431
all 1432
all 1433
spec 1041 1217 1054
spec 1434 1222 1435
spec 1424 54 1436
spec 1414 743 1437
spec 1405 101 1438
mp 993 1439 1060
+ 1216 1216
= 1441 742
+ 1230 1230
= 1443 764
+ 55 1230
+ 51 1230
+ 1445 1446
= 1447 1066
imp 1444 1448
imp 993 1449
+ 1247 1247
= 1451 8
+ 55 1247
+ 51 1247
+ 1453 1454
= 1455 947
imp 1452 1456
imp 993 1457
all 1458
+ 1265 1265
= 1460 8
+ 55 1265
+ 51 1265
+ 1462 1463
= 1464 399
imp 1461 1465
imp 1012 1466
all 1467
all 1468
+ 1285 101
= 1470 8
+ 55 1285
+ 1472 847
= 1473 399
imp 1471 1474
imp 1012 1475
all 1476
all 1477
all 1478
spec 1041 1216 1054
spec 1479 1216 1480
spec 1469 54 1481
spec 1459 742 1482
spec 1450 116 1483
mp 993 1484 1060
+ 54 54
= 1486 512
+ 55 54
+ 1488 1488
= 1489 1113
imp 1487 1490
imp 1487 1491
= 1486 8
= 1489 1121
imp 1493 1494
imp 1487 1495
all 1496
= 1486 20
= 1489 399
imp 1493 1499
imp 1498 1500
all 1501
all 1502
+ 54 101
= 1504 8
+ 1488 966
= 1506 399
imp 1505 1507
imp 1498 1508
all 1509
all 1510
all 1511
+ 1033 966
= 1513 399
imp 481 1514
imp 1498 1515
all 1516
all 1517
all 1518
all 1519
spec 1052 54 1053
spec 1520 54 1521
spec 1512 54 1522
spec 1503 512 1523
spec 1497 512 1524
spec 1492 314 1525
= 1486 0
s 992
= 1528 173
refl 1528
law 1530
subst 1529 992 54 1060 1531
addS 54 1
law 1533
subst 1527 1528 512 1532 1534
mp 1487 1526 1535
mp 1487 1536 1535
mp 1442 1485 1537
mp 1397 1440 1538
mp 1352 1395 1539
mp 1307 1350 1540
mp 1229 1305 1541
= 583 1226
= 716 1221
+ 728 1234
= 658 1545
= 592 0
+ 1545 0
= 659 1548
imp 1547 1549
imp 1546 1550
= 678 8
= 671 0
= 679 11
imp 1553 1554
imp 1552 1555
all 1556
= 1202 8
+ 1202 20
= 1559 11
imp 357 1560
imp 1558 1561
all 1562
all 1563
spec 466 716 531
spec 1564 583 1565
spec 1557 1221 1566
spec 1551 1226 1567
= 658 0
+ 762 1
+ 731 1570
+ 748 1571
+ 470 1572
+ 728 1573
+ 51 1574
+ 730 752
+ 470 1576
+ 728 1577
+ 51 1578
+ 1575 1579
+ 1574 1578
= 1581 1220
+ 789 1
+ 762 1583
+ 749 1584
+ 748 1585
+ 470 1586
+ 731 771
+ 748 1588
+ 470 1589
+ 1587 1590
= 1591 1234
+ 51 1587
+ 51 1590
+ 1593 1594
= 1595 1241
imp 1592 1596
imp 761 1597
+ 813 1
+ 789 1599
+ 750 1600
+ 749 1601
+ 748 1602
+ 762 798
+ 749 1604
+ 748 1605
+ 1603 1606
= 1607 8
+ 51 1603
+ 51 1606
+ 1609 1610
= 1611 807
imp 1608 1612
imp 761 1613
all 1614
+ 836 1
+ 813 1616
+ 769 1617
+ 750 1618
+ 749 1619
+ 789 822
+ 750 1621
+ 749 1622
+ 1620 1623
= 1624 8
+ 51 1620
+ 51 1623
+ 1626 1627
= 1628 399
imp 1625 1629
imp 812 1630
all 1631
all 1632
+ 1284 1
+ 836 1634
+ 796 1635
+ 769 1636
+ 750 1637
+ 1638 101
= 1639 8
+ 51 1638
+ 1641 847
= 1642 399
imp 1640 1643
imp 812 1644
all 1645
all 1646
all 1647
spec 863 1574 875
spec 1648 1578 1649
spec 1633 1 1650
spec 1615 1220 1651
spec 1598 0 1652
mp 761 1653 881
+ 1573 1577
= 1655 1219
+ 1586 1589
= 1657 1233
+ 51 1586
+ 51 1589
+ 1659 1660
= 1661 1310
imp 1658 1662
imp 761 1663
+ 1602 1605
= 1665 8
+ 51 1602
+ 51 1605
+ 1667 1668
= 1669 807
imp 1666 1670
imp 761 1671
all 1672
+ 1619 1622
= 1674 8
+ 51 1619
+ 51 1622
+ 1676 1677
= 1678 399
imp 1675 1679
imp 812 1680
all 1681
all 1682
+ 1637 101
= 1684 8
+ 51 1637
+ 1686 847
= 1687 399
imp 1685 1688
imp 812 1689
all 1690
all 1691
all 1692
spec 863 1573 875
spec 1693 1577 1694
spec 1683 1 1695
spec 1673 1219 1696
spec 1664 8 1697
mp 761 1698 881
+ 1572 1576
= 1700 1218
+ 1585 1588
= 1702 1232
+ 51 1585
+ 51 1588
+ 1704 1705
= 1706 1355
imp 1703 1707
imp 761 1708
+ 1601 1604
= 1710 8
+ 51 1601
+ 51 1604
+ 1712 1713
= 1714 807
imp 1711 1715
imp 761 1716
all 1717
+ 1618 1621
= 1719 8
+ 51 1618
+ 51 1621
+ 1721 1722
= 1723 399
imp 1720 1724
imp 812 1725
all 1726
all 1727
+ 1636 101
= 1729 8
+ 51 1636
+ 1731 847
= 1732 399
imp 1730 1733
imp 812 1734
all 1735
all 1736
all 1737
spec 863 1572 875
spec 1738 1576 1739
spec 1728 1 1740
spec 1718 1218 1741
spec 1709 20 1742
mp 761 1743 881
+ 1571 752
= 1745 1217
+ 1584 771
= 1747 1231
+ 51 1584
+ 55 771
+ 1749 1750
= 1751 1400
imp 1748 1752
imp 932 1753
+ 1600 798
= 1755 8
+ 51 1600
+ 55 798
+ 1757 1758
= 1759 947
imp 1756 1760
imp 932 1761
all 1762
+ 1617 822
= 1764 8
+ 51 1617
+ 55 822
+ 1766 1767
= 1768 399
imp 1765 1769
imp 952 1770
all 1771
all 1772
+ 1635 101
= 1774 8
+ 51 1635
+ 1776 966
= 1777 399
imp 1775 1778
imp 952 1779
all 1780
all 1781
all 1782
spec 981 1571 982
spec 1783 752 1784
spec 1773 54 1785
spec 1763 1217 1786
spec 1754 101 1787
mp 932 1788 988
+ 1570 751
= 1790 1216
+ 1583 770
= 1792 1230
+ 55 1583
+ 1794 1067
= 1795 1445
imp 1793 1796
imp 993 1797
+ 1599 797
= 1799 8
+ 55 1599
+ 1801 1076
= 1802 947
imp 1800 1803
imp 993 1804
all 1805
+ 1616 821
= 1807 8
+ 55 1616
+ 1809 1085
= 1810 399
imp 1808 1811
imp 1012 1812
all 1813
all 1814
+ 1634 101
= 1816 8
+ 55 1634
+ 1818 847
= 1819 399
imp 1817 1820
imp 1012 1821
all 1822
all 1823
all 1824
spec 1041 1570 1054
spec 1825 751 1826
spec 1815 54 1827
spec 1806 1216 1828
spec 1798 116 1829
mp 993 1830 1060
+ 55 1
+ 1832 1114
= 1833 1488
imp 932 1834
imp 993 1835
= 931 8
= 1833 947
imp 1837 1838
imp 993 1839
all 1840
= 1833 399
imp 1837 1842
imp 1012 1843
all 1844
all 1845
= 589 8
+ 1832 847
= 1848 399
imp 1847 1849
imp 1012 1850
all 1851
all 1852
all 1853
spec 1041 1 1054
spec 1854 54 1855
spec 1846 54 1856
spec 1841 54 1857
spec 1836 314 1858
mp 993 1859 1060
mp 932 1860 988
mp 1791 1831 1861
mp 1746 1789 1862
mp 1701 1744 1863
mp 1656 1699 1864
mp 1582 1654 1865
= 225 1579
= 715 1575
+ 728 1587
= 478 1869
+ 1869 0
= 658 1871
imp 1195 1872
imp 1870 1873
= 677 8
= 315 0
= 678 11
imp 1876 1877
imp 1875 1878
all 1879
= 1200 8
+ 1200 20
= 1882 11
imp 357 1883
imp 1881 1884
all 1885
all 1886
spec 466 715 531
spec 1887 225 1888
spec 1880 1575 1889
spec 1874 1579 1890
= 478 0
+ 749 1570
+ 748 1893
+ 470 1894
+ 728 1895
+ 51 1896
+ 750 1
+ 731 1898
+ 748 1899
+ 470 1900
+ 728 1901
+ 51 1902
+ 1897 1903
+ 1896 1902
= 1905 1574
+ 750 1583
+ 749 1907
+ 748 1908
+ 470 1909
+ 769 1
+ 762 1911
+ 749 1912
+ 748 1913
+ 470 1914
+ 1910 1915
= 1916 1587
+ 51 1910
+ 51 1915
+ 1918 1919
= 1920 1593
imp 1917 1921
imp 761 1922
+ 769 1599
+ 750 1924
+ 749 1925
+ 748 1926
+ 796 1
+ 789 1928
+ 750 1929
+ 749 1930
+ 748 1931
+ 1927 1932
= 1933 8
+ 51 1927
+ 51 1932
+ 1935 1936
= 1937 807
imp 1934 1938
imp 761 1939
all 1940
+ 796 1616
+ 769 1942
+ 750 1943
+ 749 1944
+ 820 1
+ 813 1946
+ 769 1947
+ 750 1948
+ 749 1949
+ 1945 1950
= 1951 8
+ 51 1945
+ 51 1950
+ 1953 1954
= 1955 399
imp 1952 1956
imp 812 1957
all 1958
all 1959
+ 820 1634
+ 796 1961
+ 769 1962
+ 750 1963
+ 1964 101
= 1965 8
+ 51 1964
+ 1967 847
= 1968 399
imp 1966 1969
imp 812 1970
all 1971
all 1972
all 1973
spec 863 1896 875
spec 1974 1902 1975
spec 1960 1 1976
spec 1941 1574 1977
spec 1923 0 1978
mp 761 1979 881
+ 1895 1901
= 1981 1573
+ 1909 1914
= 1983 1586
+ 51 1909
+ 51 1914
+ 1985 1986
= 1987 1659
imp 1984 1988
imp 761 1989
+ 1926 1931
= 1991 8
+ 51 1926
+ 51 1931
+ 1993 1994
= 1995 807
imp 1992 1996
imp 761 1997
all 1998
+ 1944 1949
= 2000 8
+ 51 1944
+ 51 1949
+ 2002 2003
= 2004 399
imp 2001 2005
imp 812 2006
all 2007
all 2008
+ 1963 101
= 2010 8
+ 51 1963
+ 2012 847
= 2013 399
imp 2011 2014
imp 812 2015
all 2016
all 2017
all 2018
spec 863 1895 875
spec 2019 1901 2020
spec 2009 1 2021
spec 1999 1573 2022
spec 1990 8 2023
mp 761 2024 881
+ 1894 1900
= 2026 1572
+ 1908 1913
= 2028 1585
+ 51 1908
+ 51 1913
+ 2030 2031
= 2032 1704
imp 2029 2033
imp 761 2034
+ 1925 1930
= 2036 8
+ 51 1925
+ 51 1930
+ 2038 2039
= 2040 807
imp 2037 2041
imp 761 2042
all 2043
+ 1943 1948
= 2045 8
+ 51 1943
+ 51 1948
+ 2047 2048
= 2049 399
imp 2046 2050
imp 812 2051
all 2052
all 2053
+ 1962 101
= 2055 8
+ 51 1962
+ 2057 847
= 2058 399
imp 2056 2059
imp 812 2060
all 2061
all 2062
all 2063
spec 863 1894 875
spec 2064 1900 2065
spec 2054 1 2066
spec 2044 1572 2067
spec 2035 20 2068
mp 761 2069 881
+ 1893 1899
= 2071 1571
+ 1907 1912
= 2073 1584
+ 51 1907
+ 51 1912
+ 2075 2076
= 2077 1749
imp 2074 2078
imp 761 2079
+ 1924 1929
= 2081 8
+ 51 1924
+ 51 1929
+ 2083 2084
= 2085 807
imp 2082 2086
imp 761 2087
all 2088
+ 1942 1947
= 2090 8
+ 51 1942
+ 51 1947
+ 2092 2093
= 2094 399
imp 2091 2095
imp 812 2096
all 2097
all 2098
+ 1961 101
= 2100 8
+ 51 1961
+ 2102 847
= 2103 399
imp 2101 2104
imp 812 2105
all 2106
all 2107
all 2108
spec 863 1893 875
spec 2109 1899 2110
spec 2099 1 2111
spec 2089 1571 2112
spec 2080 101 2113
mp 761 2114 881
+ 1570 1898
= 2116 1570
+ 1583 1911
= 2118 1583
+ 51 1583
+ 55 1911
+ 2120 2121
= 2122 1794
imp 2119 2123
imp 932 2124
+ 1599 1928
= 2126 8
+ 51 1599
+ 55 1928
+ 2128 2129
= 2130 947
imp 2127 2131
imp 932 2132
all 2133
+ 1616 1946
= 2135 8
+ 51 1616
+ 55 1946
+ 2137 2138
= 2139 399
imp 2136 2140
imp 952 2141
all 2142
all 2143
+ 51 1634
+ 2145 966
= 2146 399
imp 1817 2147
imp 952 2148
all 2149
all 2150
all 2151
spec 981 1570 982
spec 2152 1898 2153
spec 2144 54 2154
spec 2134 1570 2155
spec 2125 116 2156
mp 932 2157 988
+ 51 1
+ 1832 2159
= 2160 1832
imp 761 2161
imp 993 2162
= 760 8
= 2160 947
imp 2164 2165
imp 993 2166
all 2167
= 2160 399
imp 2164 2169
imp 1012 2170
all 2171
all 2172
spec 1854 1 1855
spec 2173 54 2174
spec 2168 1 2175
spec 2163 314 2176
mp 993 2177 1060
mp 761 2178 881
mp 2117 2158 2179
mp 2072 2115 2180
mp 2027 2070 2181
mp 1982 2025 2182
mp 1906 1980 2183
= 116 1903
= 314 1897
+ 728 1910
= 477 2187
= 314 0
+ 2187 0
= 478 2190
imp 2189 2191
imp 2188 2192
= 670 8
= 477 0
= 677 11
imp 2195 2196
imp 2194 2197
all 2198
= 696 8
+ 696 20
= 2201 11
imp 357 2202
imp 2200 2203
all 2204
all 2205
spec 466 314 531
spec 2206 116 2207
spec 2199 1897 2208
spec 2193 1903 2209
= 0 2187
= 2187 0
spec 6 314 531
+ 1 1896
+ 1 1910
= 2215 5
= 1910 0
+ 1 1895
+ 1 1909
= 2219 5
= 1909 0
+ 1 1894
+ 1 1908
= 2223 5
= 1908 0
+ 1 1893
+ 1 1907
= 2227 5
= 1907 0
+ 1 1570
+ 1 1583
= 2231 5
= 1583 0
+ 314 1
add0 314
law 2235
= 1583 2
spec 56 314 531
refl 1570
law 2239
subst 2237 762 314 2238 2240
subst 2233 2234 314 2236 2241
refl 2230
law 2243
subst 2232 1570 314 2242 2244
+ 0 1583
= 1907 2246
spec 52 116 531
refl 1893
law 2249
subst 2247 749 1 2248 2250
subst 2229 2230 613 2245 2251
subst 2229 613 314 2213 2252
refl 2226
law 2254
subst 2228 1893 314 2253 2255
+ 0 1907
= 1908 2257
spec 52 101 531
refl 1894
law 2260
subst 2258 748 1 2259 2261
subst 2225 2226 613 2256 2262
subst 2225 613 314 2213 2263
refl 2222
law 2265
subst 2224 1894 314 2264 2266
+ 0 1908
= 1909 2268
spec 52 20 531
refl 1895
law 2271
subst 2269 470 1 2270 2272
subst 2221 2222 613 2267 2273
subst 2221 613 314 2213 2274
refl 2218
law 2276
subst 2220 1895 314 2275 2277
+ 0 1909
= 1910 2279
spec 52 8 531
refl 1896
law 2282
subst 2280 728 1 2281 2283
subst 2217 2218 613 2278 2284
subst 2217 613 314 2213 2285
refl 2214
law 2287
subst 2216 1896 314 2286 2288
+ 0 1910
= 2187 2290
spec 52 0 531
refl 1897
law 2293
subst 2291 51 1 2292 2294
subst 2212 2214 613 2289 2295
subst 2212 613 314 2213 2296
subst 2211 1897 314 2297 2294
mp 2186 2210 2298
+ 728 1915
= 0 2300
= 2300 0
spec 6 116 531
+ 1 1902
+ 1 1915
= 2305 5
= 1915 0
+ 1 1901
+ 1 1914
= 2309 5
= 1914 0
+ 1 1900
+ 1 1913
= 2313 5
= 1913 0
+ 1 1899
+ 1 1912
= 2317 5
= 1912 0
+ 116 1
add0 116
law 2321
+ 116 1898
+ 314 1911
+ 314 0
= 2324 2325
= 1911 0
add0 1
law 2328
= 1911 2
spec 52 314 531
refl 1898
law 2332
subst 2330 750 1 2331 2333
subst 2327 760 1 2329 2334
refl 2323
law 2336
subst 2326 1898 1 2335 2337
+ 0 1911
= 1912 2339
spec 56 116 531
refl 1899
law 2342
subst 2340 731 116 2341 2343
subst 2319 2323 2320 2338 2344
subst 2319 2320 116 2322 2345
refl 2316
law 2347
subst 2318 1899 116 2346 2348
+ 0 1912
= 1913 2350
refl 1900
law 2352
subst 2351 748 1 2259 2353
subst 2315 2316 603 2349 2354
subst 2315 603 116 2303 2355
refl 2312
law 2357
subst 2314 1900 116 2356 2358
+ 0 1913
= 1914 2360
refl 1901
law 2362
subst 2361 470 1 2270 2363
subst 2311 2312 603 2359 2364
subst 2311 603 116 2303 2365
refl 2308
law 2367
subst 2310 1901 116 2366 2368
+ 0 1914
= 1915 2370
refl 1902
law 2372
subst 2371 728 1 2281 2373
subst 2307 2308 603 2369 2374
subst 2307 603 116 2303 2375
refl 2304
law 2377
subst 2306 1902 116 2376 2378
+ 0 1915
= 2300 2380
refl 1903
law 2382
subst 2381 51 1 2292 2383
subst 2302 2304 603 2379 2384
subst 2302 603 116 2303 2385
subst 2301 1903 116 2386 2383
mp 2185 2299 2387
subst 1892 1904 1575 2184 2388
mp 1868 1891 2389
+ 54 116
= 2391 0
+ 470 753
+ 728 2393
+ 51 2394
+ 749 1898
+ 730 2396
+ 470 2397
+ 728 2398
+ 51 2399
+ 2395 2400
+ 2394 2399
= 2402 1578
+ 748 772
+ 470 2404
+ 750 1911
+ 731 2406
+ 748 2407
+ 470 2408
+ 2405 2409
= 2410 1590
+ 51 2405
+ 51 2409
+ 2412 2413
= 2414 1594
imp 2411 2415
imp 761 2416
+ 749 799
+ 748 2418
+ 769 1928
+ 762 2420
+ 749 2421
+ 748 2422
+ 2419 2423
= 2424 8
+ 51 2419
+ 51 2423
+ 2426 2427
= 2428 807
imp 2425 2429
imp 761 2430
all 2431
+ 750 823
+ 749 2433
+ 796 1946
+ 789 2435
+ 750 2436
+ 749 2437
+ 2434 2438
= 2439 8
+ 51 2434
+ 51 2438
+ 2441 2442
= 2443 399
imp 2440 2444
imp 812 2445
all 2446
all 2447
* 1 837
+ 2449 54
+ 820 2450
+ 796 2451
+ 769 2452
+ 750 2453
+ 2454 101
= 2455 8
+ 51 2454
+ 2457 847
= 2458 399
imp 2456 2459
imp 812 2460
all 2461
all 2462
all 2463
spec 863 2394 875
spec 2464 2399 2465
spec 2448 1 2466
spec 2432 1578 2467
spec 2417 0 2468
mp 761 2469 881
+ 2393 2398
= 2471 1577
+ 2404 2408
= 2473 1589
+ 51 2404
+ 51 2408
+ 2475 2476
= 2477 1660
imp 2474 2478
imp 761 2479
+ 2418 2422
= 2481 8
+ 51 2418
+ 51 2422
+ 2483 2484
= 2485 807
imp 2482 2486
imp 761 2487
all 2488
+ 2433 2437
= 2490 8
+ 51 2433
+ 51 2437
+ 2492 2493
= 2494 399
imp 2491 2495
imp 812 2496
all 2497
all 2498
+ 2453 101
= 2500 8
+ 51 2453
+ 2502 847
= 2503 399
imp 2501 2504
imp 812 2505
all 2506
all 2507
all 2508
spec 863 2393 875
spec 2509 2398 2510
spec 2499 1 2511
spec 2489 1577 2512
spec 2480 8 2513
mp 761 2514 881
+ 753 2397
= 2516 1576
+ 772 2407
= 2518 1588
+ 51 772
+ 51 2407
+ 2520 2521
= 2522 1705
imp 2519 2523
imp 761 2524
+ 799 2421
= 2526 8
+ 51 799
+ 51 2421
+ 2528 2529
= 2530 807
imp 2527 2531
imp 761 2532
all 2533
+ 823 2436
= 2535 8
+ 51 823
+ 51 2436
+ 2537 2538
= 2539 399
imp 2536 2540
imp 812 2541
all 2542
all 2543
+ 2452 101
= 2545 8
+ 51 2452
+ 2547 847
= 2548 399
imp 2546 2549
imp 812 2550
all 2551
all 2552
all 2553
spec 863 753 875
spec 2554 2397 2555
spec 2544 1 2556
spec 2534 1576 2557
spec 2525 20 2558
mp 761 2559 881
+ 752 2396
= 2561 752
+ 771 2406
= 2563 771
+ 55 2406
+ 997 2565
= 2566 1750
imp 2564 2567
imp 932 2568
+ 798 2420
= 2570 8
+ 55 2420
+ 1006 2572
= 2573 947
imp 2571 2574
imp 932 2575
all 2576
+ 822 2435
= 2578 8
+ 55 2435
+ 1016 2580
= 2581 399
imp 2579 2582
imp 952 2583
all 2584
all 2585
+ 2451 101
= 2587 8
+ 51 2451
+ 2589 966
= 2590 399
imp 2588 2591
imp 952 2592
all 2593
all 2594
all 2595
spec 981 752 982
spec 2596 2396 2597
spec 2586 54 2598
spec 2577 752 2599
spec 2569 101 2600
mp 932 2601 988
+ 751 1898
= 2603 751
+ 770 1911
= 2605 770
+ 51 1911
+ 1067 2607
= 2608 1067
imp 2606 2609
imp 761 2610
+ 797 1928
= 2612 8
+ 51 1928
+ 1076 2614
= 2615 807
imp 2613 2616
imp 761 2617
all 2618
+ 821 1946
= 2620 8
+ 51 1946
+ 1085 2622
= 2623 399
imp 2621 2624
imp 812 2625
all 2626
all 2627
+ 2450 101
= 2629 8
+ 51 2450
+ 2631 847
= 2632 399
imp 2630 2633
imp 812 2634
all 2635
all 2636
all 2637
spec 863 751 875
spec 2638 1898 2639
spec 2628 1 2640
spec 2619 751 2641
spec 2611 116 2642
mp 761 2643 881
+ 1114 2159
= 2645 1114
imp 993 2646
imp 761 2647
= 992 8
= 2645 807
imp 2649 2650
imp 761 2651
all 2652
= 2645 399
imp 2649 2654
imp 812 2655
all 2656
all 2657
+ 1114 847
= 2659 399
imp 1505 2660
imp 812 2661
all 2662
all 2663
all 2664
spec 863 54 875
spec 2665 1 2666
spec 2658 1 2667
spec 2653 54 2668
spec 2648 314 2669
mp 761 2670 881
mp 993 2671 1060
mp 2604 2644 2672
mp 2562 2602 2673
mp 2517 2560 2674
mp 2472 2515 2675
mp 2403 2470 2676
= 101 2400
= 54 2395
+ 728 2405
= 54 2680
= 116 0
+ 2680 0
= 2391 2683
imp 2682 2684
imp 2681 2685
= 54 8
= 1042 11
imp 2189 2688
imp 2687 2689
all 2690
+ 54 20
= 2692 11
imp 357 2693
imp 2687 2694
all 2695
all 2696
spec 466 54 531
spec 2697 101 2698
spec 2691 2395 2699
spec 2686 2400 2700
= 54 2394
= 54 0
+ 728 0
= 54 2704
imp 2703 2705
spec 475 0 531
spec 474 54 2707
spec 2706 2394 2708
= 54 2393
= 54 471
imp 2703 2711
+ 748 0
= 8 2713
imp 93 2714
all 2715
spec 475 8 531
spec 2716 54 2717
spec 2712 2393 2718
= 54 753
= 54 2713
imp 2703 2721
+ 749 0
= 8 2723
imp 93 2724
all 2725
spec 475 20 531
spec 2726 54 2727
spec 2722 753 2728
= 54 752
= 54 2723
imp 2703 2731
+ 750 0
= 8 2733
imp 93 2734
all 2735
spec 475 101 531
spec 2736 54 2737
spec 2732 752 2738
= 54 751
= 54 2733
imp 2703 2741
+ 769 0
= 8 2743
imp 93 2744
all 2745
spec 475 116 531
spec 2746 54 2747
spec 2742 751 2748
= 54 54
= 54 2743
imp 2703 2751
+ 796 0
= 8 2753
imp 93 2754
all 2755
spec 475 314 531
spec 2756 54 2757
spec 2752 54 2758
refl 54
law 2760
mp 2750 2759 2761
mp 2740 2749 2762
mp 2730 2739 2763
mp 2720 2729 2764
mp 2710 2719 2765
mp 2702 2709 2766
mp 2679 2701 2767
+ 728 2409
= 0 2769
= 2769 0
spec 6 101 531
+ 1 2399
+ 1 2409
= 2774 5
= 2409 0
+ 1 2398
+ 1 2408
= 2778 5
= 2408 0
+ 1 2397
+ 1 2407
= 2782 5
= 2407 0
+ 101 1
add0 101
law 2786
+ 101 2396
+ 116 2406
= 2789 117
= 2406 0
+ 1 1898
+ 1 1911
= 2793 5
refl 2792
law 2795
subst 2794 1898 1 2335 2796
= 2406 2339
refl 2396
law 2799
subst 2798 749 1 2248 2800
subst 2791 2792 760 2797 2801
subst 2791 760 1 2329 2802
refl 2788
law 2804
subst 2790 2396 1 2803 2805
+ 0 2406
= 2407 2807
spec 56 101 531
refl 2397
law 2810
subst 2808 730 101 2809 2811
subst 2784 2788 2785 2806 2812
subst 2784 2785 101 2787 2813
refl 2781
law 2815
subst 2783 2397 101 2814 2816
+ 0 2407
= 2408 2818
refl 2398
law 2820
subst 2819 470 1 2270 2821
subst 2780 2781 589 2817 2822
subst 2780 589 101 2772 2823
refl 2777
law 2825
subst 2779 2398 101 2824 2826
+ 0 2408
= 2409 2828
refl 2399
law 2830
subst 2829 728 1 2281 2831
subst 2776 2777 589 2827 2832
subst 2776 589 101 2772 2833
refl 2773
law 2835
subst 2775 2399 101 2834 2836
+ 0 2409
= 2769 2838
refl 2400
law 2840
subst 2839 51 1 2292 2841
subst 2771 2773 589 2837 2842
subst 2771 589 101 2772 2843
subst 2770 2400 101 2844 2841
mp 2678 2768 2845
subst 2392 2401 1579 2677 2846
spec 468 101 531
subst 1195 1504 1579 2847 2848
mp 1867 2390 2849
subst 1569 1580 1221 1866 2850
mp 1544 1568 2851
+ 1897 2395
+ 1896 2394
= 2854 1225
+ 1910 2405
= 2856 1238
+ 1918 2412
= 2858 1242
imp 2857 2859
imp 761 2860
+ 1927 2419
= 2862 8
+ 1935 2426
= 2864 807
imp 2863 2865
imp 761 2866
all 2867
+ 1945 2434
= 2869 8
+ 1953 2441
= 2871 399
imp 2870 2872
imp 812 2873
all 2874
all 2875
spec 1974 2394 1975
spec 2876 1 2877
spec 2868 1225 2878
spec 2861 0 2879
mp 761 2880 881
+ 1895 2393
= 2882 1224
+ 1909 2404
= 2884 1237
+ 1985 2475
= 2886 1311
imp 2885 2887
imp 761 2888
+ 1926 2418
= 2890 8
+ 1993 2483
= 2892 807
imp 2891 2893
imp 761 2894
all 2895
+ 1944 2433
= 2897 8
+ 2002 2492
= 2899 399
imp 2898 2900
imp 812 2901
all 2902
all 2903
spec 2019 2393 2020
spec 2904 1 2905
spec 2896 1224 2906
spec 2889 8 2907
mp 761 2908 881
+ 1894 753
= 2910 1223
+ 1908 772
= 2912 1236
+ 2030 2520
= 2914 1356
imp 2913 2915
imp 761 2916
+ 1925 799
= 2918 8
+ 2038 2528
= 2920 807
imp 2919 2921
imp 761 2922
all 2923
+ 1943 823
= 2925 8
+ 2047 2537
= 2927 399
imp 2926 2928
imp 812 2929
all 2930
all 2931
spec 2064 753 2065
spec 2932 1 2933
spec 2924 1223 2934
spec 2917 20 2935
mp 761 2936 881
+ 1893 752
= 2938 1222
+ 1907 771
= 2940 1235
+ 2075 997
= 2942 1401
imp 2941 2943
imp 761 2944
+ 1924 798
= 2946 8
+ 2083 1006
= 2948 807
imp 2947 2949
imp 761 2950
all 2951
+ 1942 822
= 2953 8
+ 2092 1016
= 2955 399
imp 2954 2956
imp 812 2957
all 2958
all 2959
spec 2109 752 2110
spec 2960 1 2961
spec 2952 1222 2962
spec 2945 101 2963
mp 761 2964 881
+ 2120 1067
= 2966 1446
imp 1793 2967
imp 761 2968
+ 2128 1076
= 2970 807
imp 1800 2971
imp 761 2972
all 2973
+ 2137 1085
= 2975 399
imp 1808 2976
imp 812 2977
all 2978
all 2979
+ 2145 847
= 2981 399
imp 1817 2982
imp 812 2983
all 2984
all 2985
all 2986
spec 863 1570 875
spec 2987 751 2988
spec 2980 1 2989
spec 2974 1216 2990
spec 2969 116 2991
mp 761 2992 881
mp 1791 2993 1861
mp 2939 2965 2994
mp 2911 2937 2995
mp 2883 2909 2996
mp 2855 2881 2997
= 592 2190
imp 2703 2999
imp 2188 3000
= 671 11
imp 2703 3002
imp 2194 3003
all 3004
spec 2206 54 2207
spec 3005 1897 3006
spec 3001 2395 3007
mp 2186 3008 2298
mp 2679 3009 2767
subst 1547 2853 1226 2998 3010
mp 1543 2852 3011
subst 1215 1227 747 1542 3012
mp 1186 1214 3013
= 1504 0
+ 748 2396
+ 729 3016
+ 728 3017
+ 51 3018
+ 2395 3019
+ 2394 3018
= 3021 755
+ 749 2406
+ 730 3023
+ 470 3024
+ 2405 3025
= 3026 774
+ 51 3025
+ 2412 3028
= 3029 783
imp 3027 3030
imp 761 3031
+ 750 2420
+ 731 3033
+ 748 3034
+ 2419 3035
= 3036 8
+ 51 3035
+ 2426 3038
= 3039 807
imp 3037 3040
imp 761 3041
all 3042
+ 769 2435
+ 762 3044
+ 749 3045
+ 2434 3046
= 3047 8
+ 51 3046
+ 2441 3049
= 3050 399
imp 3048 3051
imp 812 3052
all 3053
all 3054
spec 2464 3018 2465
spec 3055 1 3056
spec 3043 755 3057
spec 3032 0 3058
mp 761 3059 881
+ 2393 3017
= 3061 754
+ 2404 3024
= 3063 773
+ 51 3024
+ 2475 3065
= 3066 888
imp 3064 3067
imp 761 3068
+ 2418 3034
= 3070 8
+ 51 3034
+ 2483 3072
= 3073 807
imp 3071 3074
imp 761 3075
all 3076
+ 2433 3045
= 3078 8
+ 51 3045
+ 2492 3080
= 3081 399
imp 3079 3082
imp 812 3083
all 3084
all 3085
spec 2509 3017 2510
spec 3086 1 3087
spec 3077 754 3088
spec 3069 8 3089
mp 761 3090 881
+ 753 3016
= 3092 753
+ 772 3023
= 3094 772
+ 55 3023
+ 2520 3096
= 3097 936
imp 3095 3098
imp 932 3099
+ 799 3033
= 3101 8
+ 55 3033
+ 2528 3103
= 3104 947
imp 3102 3105
imp 932 3106
all 3107
+ 823 3044
= 3109 8
+ 55 3044
+ 2537 3111
= 3112 399
imp 3110 3113
imp 952 3114
all 3115
all 3116
+ 2547 966
= 3118 399
imp 2546 3119
imp 952 3120
all 3121
all 3122
all 3123
spec 981 753 982
spec 3124 3016 3125
spec 3117 54 3126
spec 3108 753 3127
spec 3100 20 3128
mp 932 3129 988
+ 51 2406
+ 997 3131
= 3132 997
imp 2564 3133
imp 761 3134
+ 51 2420
+ 1006 3136
= 3137 807
imp 2571 3138
imp 761 3139
all 3140
+ 51 2435
+ 1016 3142
= 3143 399
imp 2579 3144
imp 812 3145
all 3146
all 3147
+ 2589 847
= 3149 399
imp 2588 3150
imp 812 3151
all 3152
all 3153
all 3154
spec 863 752 875
spec 3155 2396 3156
spec 3148 1 3157
spec 3141 752 3158
spec 3135 101 3159
mp 761 3160 881
mp 2562 3161 2673
mp 3093 3130 3162
mp 3062 3091 3163
mp 3022 3060 3164
= 20 3019
= 101 0
= 1504 2683
imp 3167 3168
imp 2681 3169
= 2391 11
imp 2682 3171
imp 2687 3172
all 3173
spec 2697 20 2698
spec 3174 2395 3175
spec 3170 3019 3176
mp 2679 3177 2767
+ 728 3025
= 0 3179
= 3179 0
spec 6 20 531
+ 1 3018
+ 1 3025
= 3184 5
= 3025 0
+ 1 3017
+ 1 3024
= 3188 5
= 3024 0
+ 20 1
add0 20
law 3192
+ 20 3016
+ 101 3023
= 3195 102
= 3023 0
+ 1 2396
+ 1 2406
= 3199 5
refl 3198
law 3201
subst 3200 2396 1 2803 3202
= 3023 2807
refl 3016
law 3205
subst 3204 748 1 2259 3206
subst 3197 3198 760 3203 3207
subst 3197 760 1 2329 3208
refl 3194
law 3210
subst 3196 3016 1 3209 3211
+ 0 3023
= 3024 3213
spec 56 20 531
refl 3017
law 3216
subst 3214 729 20 3215 3217
subst 3190 3194 3191 3212 3218
subst 3190 3191 20 3193 3219
refl 3187
law 3221
subst 3189 3017 20 3220 3222
+ 0 3024
= 3025 3224
refl 3018
law 3226
subst 3225 728 1 2281 3227
subst 3186 3187 581 3223 3228
subst 3186 581 20 3182 3229
refl 3183
law 3231
subst 3185 3018 20 3230 3232
+ 0 3025
= 3179 3234
refl 3019
law 3236
subst 3235 51 1 2292 3237
subst 3181 3183 581 3233 3238
subst 3181 581 20 3182 3239
subst 3180 3019 20 3240 3237
mp 3166 3178 3241
subst 3015 3020 756 3165 3242
spec 468 20 531
subst 1189 2692 756 3243 3244
mp 1185 3014 3245
subst 741 757 739 1184 3246
refl 718
law 3248
subst 740 718 739 3247 3249
+ 470 736
+ 728 3251
+ 51 3252
+ 3253 3019
+ 3252 3018
= 3255 738
+ 748 778
+ 470 3257
+ 3258 3025
= 3259 780
+ 51 3258
+ 3261 3028
= 3262 785
imp 3260 3263
imp 761 3264
+ 790 733
+ 789 3266
+ 762 3267
+ 749 3268
+ 748 3269
+ 3270 3035
= 3271 8
+ 51 3270
+ 3273 3038
= 3274 807
imp 3272 3275
imp 761 3276
all 3277
+ 814 733
+ 813 3279
+ 789 3280
+ 750 3281
+ 749 3282
+ 3283 3046
= 3284 8
+ 51 3283
+ 3286 3049
= 3287 399
imp 3285 3288
imp 812 3289
all 3290
all 3291
+ 838 733
+ 836 3293
+ 813 3294
+ 769 3295
+ 750 3296
+ 3297 101
= 3298 8
+ 51 3297
+ 3300 847
= 3301 399
imp 3299 3302
imp 812 3303
all 3304
all 3305
all 3306
spec 863 3252 875
spec 3307 3018 3308
spec 3292 1 3309
spec 3278 738 3310
spec 3265 0 3311
mp 761 3312 881
+ 3251 3017
= 3314 737
+ 3257 3024
= 3316 779
+ 51 3257
+ 3318 3065
= 3319 890
imp 3317 3320
imp 761 3321
+ 3269 3034
= 3323 8
+ 51 3269
+ 3325 3072
= 3326 807
imp 3324 3327
imp 761 3328
all 3329
+ 3282 3045
= 3331 8
+ 51 3282
+ 3333 3080
= 3334 399
imp 3332 3335
imp 812 3336
all 3337
all 3338
+ 3296 101
= 3340 8
+ 51 3296
+ 3342 847
= 3343 399
imp 3341 3344
imp 812 3345
all 3346
all 3347
all 3348
spec 863 3251 875
spec 3349 3017 3350
spec 3339 1 3351
spec 3330 737 3352
spec 3322 8 3353
mp 761 3354 881
+ 736 3016
= 3356 736
+ 778 3023
= 3358 778
+ 51 778
+ 3360 3096
= 3361 938
imp 3359 3362
imp 932 3363
+ 3268 3033
= 3365 8
+ 51 3268
+ 3367 3103
= 3368 947
imp 3366 3369
imp 932 3370
all 3371
+ 3281 3044
= 3373 8
+ 51 3281
+ 3375 3111
= 3376 399
imp 3374 3377
imp 952 3378
all 3379
all 3380
+ 3295 101
= 3382 8
+ 51 3295
+ 3384 966
= 3385 399
imp 3383 3386
imp 952 3387
all 3388
all 3389
all 3390
spec 981 736 982
spec 3391 3016 3392
spec 3381 54 3393
spec 3372 736 3394
spec 3364 20 3395
mp 932 3396 988
+ 735 2396
= 3398 735
+ 777 2406
= 3400 777
+ 999 3131
= 3402 999
imp 3401 3403
imp 993 3404
+ 3267 2420
= 3406 8
+ 55 3267
+ 3408 3136
= 3409 947
imp 3407 3410
imp 993 3411
all 3412
+ 3280 2435
= 3414 8
+ 55 3280
+ 3416 3142
= 3417 399
imp 3415 3418
imp 1012 3419
all 3420
all 3421
+ 3294 101
= 3423 8
+ 55 3294
+ 3425 847
= 3426 399
imp 3424 3427
imp 1012 3428
all 3429
all 3430
all 3431
spec 1041 735 1054
spec 3432 2396 3433
spec 3422 54 3434
spec 3413 735 3435
spec 3405 101 3436
mp 993 3437 1060
+ 734 1898
= 3439 734
+ 776 1911
= 3441 776
+ 1069 2607
= 3443 1069
imp 3442 3444
imp 993 3445
+ 3266 1928
= 3447 8
+ 55 3266
+ 3449 2614
= 3450 947
imp 3448 3451
imp 993 3452
all 3453
+ 3279 1946
= 3455 8
+ 55 3279
+ 3457 2622
= 3458 399
imp 3456 3459
imp 1012 3460
all 3461
all 3462
+ 3293 101
= 3464 8
+ 55 3293
+ 3466 847
= 3467 399
imp 3465 3468
imp 1012 3469
all 3470
all 3471
all 3472
spec 1041 734 1054
spec 3473 1898 3474
spec 3463 54 3475
spec 3454 734 3476
spec 3446 116 3477
mp 993 3478 1060
+ 733 1
= 3480 733
+ 1116 2159
= 3482 1116
imp 3481 3483
imp 1111 3484
= 3480 8
= 3482 1121
imp 3486 3487
imp 1111 3488
all 3489
= 3482 399
imp 3486 3491
imp 1126 3492
all 3493
all 3494
+ 733 101
= 3496 8
+ 1116 847
= 3498 399
imp 3497 3499
imp 1126 3500
all 3501
all 3502
all 3503
spec 1149 733 1162
spec 3504 1 3505
spec 3495 512 3506
spec 3490 733 3507
spec 3485 314 3508
mp 1111 3509 1168
spec 3 733 531
mp 3481 3510 3511
mp 3440 3479 3512
mp 3399 3438 3513
mp 3357 3397 3514
mp 3315 3355 3515
mp 3256 3313 3516
= 719 3253
+ 728 3258
= 648 3519
+ 3519 0
= 726 3521
imp 3167 3522
imp 3520 3523
= 675 8
+ 675 116
= 3526 11
imp 2682 3527
imp 3525 3528
all 3529
= 702 8
+ 702 20
= 3532 11
imp 357 3533
imp 3531 3534
all 3535
all 3536
spec 466 719 531
spec 3537 20 3538
spec 3530 3253 3539
spec 3524 3019 3540
= 648 0
+ 54 656
+ 54 647
= 3544 0
+ 2395 747
+ 2394 746
= 3547 3252
+ 2405 768
= 3549 3258
+ 2412 782
= 3551 3261
imp 3550 3552
imp 761 3553
+ 2419 795
= 3555 8
+ 2426 804
= 3557 807
imp 3556 3558
imp 761 3559
all 3560
+ 2434 819
= 3562 8
+ 2441 828
= 3564 399
imp 3563 3565
imp 812 3566
all 3567
all 3568
spec 2464 746 2465
spec 3569 1 3570
spec 3561 3252 3571
spec 3554 0 3572
mp 761 3573 881
+ 2393 745
= 3575 3251
+ 2404 767
= 3577 3257
+ 2475 887
= 3579 3318
imp 3578 3580
imp 761 3581
+ 2418 794
= 3583 8
+ 2483 896
= 3585 807
imp 3584 3586
imp 761 3587
all 3588
+ 2433 818
= 3590 8
+ 2492 905
= 3592 399
imp 3591 3593
imp 812 3594
all 3595
all 3596
spec 2509 745 2510
spec 3597 1 3598
spec 3589 3251 3599
spec 3582 8 3600
mp 761 3601 881
+ 753 744
= 3603 736
+ 772 766
= 3605 778
+ 2520 935
= 3607 3360
imp 3606 3608
imp 761 3609
+ 799 793
= 3611 8
+ 2528 944
= 3613 807
imp 3612 3614
imp 761 3615
all 3616
+ 823 817
= 3618 8
+ 2537 955
= 3620 399
imp 3619 3621
imp 812 3622
all 3623
all 3624
spec 2554 744 2555
spec 3625 1 3626
spec 3617 736 3627
spec 3610 20 3628
mp 761 3629 881
+ 752 743
= 3631 735
+ 771 765
= 3633 777
+ 997 996
= 3635 999
imp 3634 3636
imp 932 3637
+ 798 792
= 3639 8
+ 1006 1005
= 3641 947
imp 3640 3642
imp 932 3643
all 3644
+ 822 816
= 3646 8
+ 1016 1015
= 3648 399
imp 3647 3649
imp 952 3650
all 3651
all 3652
spec 2596 743 2597
spec 3653 54 3654
spec 3645 735 3655
spec 3638 101 3656
mp 932 3657 988
+ 751 742
= 3659 734
+ 770 764
= 3661 776
+ 1067 1066
= 3663 1069
imp 3662 3664
imp 932 3665
+ 797 791
= 3667 8
+ 1076 1075
= 3669 947
imp 3668 3670
imp 932 3671
all 3672
+ 821 815
= 3674 8
+ 1085 1084
= 3676 399
imp 3675 3677
imp 952 3678
all 3679
all 3680
+ 2631 966
= 3682 399
imp 2630 3683
imp 952 3684
all 3685
all 3686
all 3687
spec 981 751 982
spec 3688 742 3689
spec 3681 54 3690
spec 3673 734 3691
spec 3666 116 3692
mp 932 3693 988
+ 54 512
= 3695 733
+ 1 512
= 3697 512
+ 1114 1113
= 3699 1116
imp 3696 3700
imp 3698 3701
= 3695 8
= 3699 1121
imp 3703 3704
imp 3698 3705
all 3706
= 3697 20
= 3699 399
imp 3703 3709
imp 3708 3710
all 3711
all 3712
+ 1112 101
+ 1114 3714
= 3715 399
imp 1505 3716
imp 3708 3717
all 3718
all 3719
all 3720
+ 855 3714
= 3722 399
imp 481 3723
imp 3708 3724
all 3725
all 3726
all 3727
all 3728
spec 873 512 874
spec 3729 54 3730
spec 3721 512 3731
spec 3713 512 3732
spec 3707 733 3733
spec 3702 314 3734
spec 6 512 531
mp 3698 3735 3736
= 3695 0
+ 0 54
= 213 3739
spec 18 54 531
spec 3740 512 3741
subst 3738 1108 733 1178 3742
mp 3696 3737 3743
mp 3660 3694 3744
mp 3632 3658 3745
mp 3604 3630 3746
mp 3576 3602 3747
mp 3548 3574 3748
= 656 747
= 647 0
= 3544 2683
imp 3751 3752
imp 2681 3753
= 674 0
+ 54 674
= 3756 11
imp 3755 3757
imp 2687 3758
all 3759
spec 2697 656 2698
spec 3760 2395 3761
spec 3754 747 3762
mp 2679 3763 2767
+ 748 743
+ 470 3765
+ 728 3766
+ 51 3767
+ 3768 2400
+ 3767 2399
= 3770 746
+ 749 765
+ 748 3772
+ 470 3773
+ 3774 2409
= 3775 768
+ 51 3774
+ 3777 2413
= 3778 782
imp 3776 3779
imp 761 3780
+ 750 792
+ 749 3782
+ 748 3783
+ 3784 2423
= 3785 8
+ 51 3784
+ 3787 2427
= 3788 807
imp 3786 3789
imp 761 3790
all 3791
+ 769 816
+ 750 3793
+ 749 3794
+ 3795 2438
= 3796 8
+ 51 3795
+ 3798 2442
= 3799 399
imp 3797 3800
imp 812 3801
all 3802
all 3803
+ 796 840
+ 769 3805
+ 750 3806
+ 3807 101
= 3808 8
+ 51 3807
+ 3810 847
= 3811 399
imp 3809 3812
imp 812 3813
all 3814
all 3815
all 3816
spec 863 3767 875
spec 3817 2399 3818
spec 3804 1 3819
spec 3792 746 3820
spec 3781 0 3821
mp 761 3822 881
+ 3766 2398
= 3824 745
+ 3773 2408
= 3826 767
+ 51 3773
+ 3828 2476
= 3829 887
imp 3827 3830
imp 761 3831
+ 3783 2422
= 3833 8
+ 51 3783
+ 3835 2484
= 3836 807
imp 3834 3837
imp 761 3838
all 3839
+ 3794 2437
= 3841 8
+ 51 3794
+ 3843 2493
= 3844 399
imp 3842 3845
imp 812 3846
all 3847
all 3848
+ 3806 101
= 3850 8
+ 51 3806
+ 3852 847
= 3853 399
imp 3851 3854
imp 812 3855
all 3856
all 3857
all 3858
spec 863 3766 875
spec 3859 2398 3860
spec 3849 1 3861
spec 3840 745 3862
spec 3832 8 3863
mp 761 3864 881
+ 3765 2397
= 3866 744
+ 3772 2407
= 3868 766
+ 51 3772
+ 3870 2521
= 3871 935
imp 3869 3872
imp 761 3873
+ 3782 2421
= 3875 8
+ 51 3782
+ 3877 2529
= 3878 807
imp 3876 3879
imp 761 3880
all 3881
+ 3793 2436
= 3883 8
+ 51 3793
+ 3885 2538
= 3886 399
imp 3884 3887
imp 812 3888
all 3889
all 3890
+ 3805 101
= 3892 8
+ 51 3805
+ 3894 847
= 3895 399
imp 3893 3896
imp 812 3897
all 3898
all 3899
all 3900
spec 863 3765 875
spec 3901 2397 3902
spec 3891 1 3903
spec 3882 744 3904
spec 3874 20 3905
mp 761 3906 881
+ 743 2396
= 3908 743
+ 765 2406
= 3910 765
+ 51 765
+ 3912 2565
= 3913 996
imp 3911 3914
imp 932 3915
+ 792 2420
= 3917 8
+ 51 792
+ 3919 2572
= 3920 947
imp 3918 3921
imp 932 3922
all 3923
+ 816 2435
= 3925 8
+ 51 816
+ 3927 2580
= 3928 399
imp 3926 3929
imp 952 3930
all 3931
all 3932
+ 51 840
+ 3934 966
= 3935 399
imp 1024 3936
imp 952 3937
all 3938
all 3939
all 3940
spec 981 743 982
spec 3941 2396 3942
spec 3933 54 3943
spec 3924 743 3944
spec 3916 101 3945
mp 932 3946 988
+ 742 1898
= 3948 742
+ 764 1911
= 3950 764
+ 1066 2607
= 3952 1066
imp 3951 3953
imp 993 3954
+ 791 1928
= 3956 8
+ 1075 2614
= 3958 947
imp 3957 3959
imp 993 3960
all 3961
+ 815 1946
= 3963 8
+ 1084 2622
= 3965 399
imp 3964 3966
imp 1012 3967
all 3968
all 3969
spec 1101 1898 1102
spec 3970 54 3971
spec 3962 742 3972
spec 3955 116 3973
mp 993 3974 1060
+ 1113 2159
= 3976 1113
imp 1111 3977
imp 1111 3978
= 1110 8
= 3976 1121
imp 3980 3981
imp 1111 3982
all 3983
= 3976 399
imp 3980 3985
imp 1126 3986
all 3987
all 3988
spec 1140 1 1163
spec 3989 512 3990
spec 3984 512 3991
spec 3979 314 3992
mp 1111 3993 1168
mp 1111 3994 1168
mp 3949 3975 3995
mp 3909 3947 3996
mp 3867 3907 3997
mp 3825 3865 3998
mp 3771 3823 3999
= 589 2400
= 655 3768
+ 728 3774
= 646 4003
+ 4003 0
= 647 4005
imp 623 4006
imp 4004 4007
= 673 8
= 613 0
= 674 11
imp 4010 4011
imp 4009 4012
all 4013
= 699 8
+ 699 20
= 4016 11
imp 357 4017
imp 4015 4018
all 4019
all 4020
spec 466 655 531
spec 4021 589 4022
spec 4014 3768 4023
spec 4008 2400 4024
= 646 0
+ 749 742
+ 748 4027
+ 470 4028
+ 728 4029
+ 51 4030
+ 4031 1903
+ 4030 1902
= 4033 3767
+ 750 764
+ 749 4035
+ 748 4036
+ 470 4037
+ 4038 1915
= 4039 3774
+ 51 4038
+ 4041 1919
= 4042 3777
imp 4040 4043
imp 761 4044
+ 769 791
+ 750 4046
+ 749 4047
+ 748 4048
+ 4049 1932
= 4050 8
+ 51 4049
+ 4052 1936
= 4053 807
imp 4051 4054
imp 761 4055
all 4056
+ 796 815
+ 769 4058
+ 750 4059
+ 749 4060
+ 4061 1950
= 4062 8
+ 51 4061
+ 4064 1954
= 4065 399
imp 4063 4066
imp 812 4067
all 4068
all 4069
+ 820 839
+ 796 4071
+ 769 4072
+ 750 4073
+ 4074 101
= 4075 8
+ 51 4074
+ 4077 847
= 4078 399
imp 4076 4079
imp 812 4080
all 4081
all 4082
all 4083
spec 863 4030 875
spec 4084 1902 4085
spec 4070 1 4086
spec 4057 3767 4087
spec 4045 0 4088
mp 761 4089 881
+ 4029 1901
= 4091 3766
+ 4037 1914
= 4093 3773
+ 51 4037
+ 4095 1986
= 4096 3828
imp 4094 4097
imp 761 4098
+ 4048 1931
= 4100 8
+ 51 4048
+ 4102 1994
= 4103 807
imp 4101 4104
imp 761 4105
all 4106
+ 4060 1949
= 4108 8
+ 51 4060
+ 4110 2003
= 4111 399
imp 4109 4112
imp 812 4113
all 4114
all 4115
+ 4073 101
= 4117 8
+ 51 4073
+ 4119 847
= 4120 399
imp 4118 4121
imp 812 4122
all 4123
all 4124
all 4125
spec 863 4029 875
spec 4126 1901 4127
spec 4116 1 4128
spec 4107 3766 4129
spec 4099 8 4130
mp 761 4131 881
+ 4028 1900
= 4133 3765
+ 4036 1913
= 4135 3772
+ 51 4036
+ 4137 2031
= 4138 3870
imp 4136 4139
imp 761 4140
+ 4047 1930
= 4142 8
+ 51 4047
+ 4144 2039
= 4145 807
imp 4143 4146
imp 761 4147
all 4148
+ 4059 1948
= 4150 8
+ 51 4059
+ 4152 2048
= 4153 399
imp 4151 4154
imp 812 4155
all 4156
all 4157
+ 4072 101
= 4159 8
+ 51 4072
+ 4161 847
= 4162 399
imp 4160 4163
imp 812 4164
all 4165
all 4166
all 4167
spec 863 4028 875
spec 4168 1900 4169
spec 4158 1 4170
spec 4149 3765 4171
spec 4141 20 4172
mp 761 4173 881
+ 4027 1899
= 4175 743
+ 4035 1912
= 4177 765
+ 51 4035
+ 4179 2076
= 4180 3912
imp 4178 4181
imp 761 4182
+ 4046 1929
= 4184 8
+ 51 4046
+ 4186 2084
= 4187 807
imp 4185 4188
imp 761 4189
all 4190
+ 4058 1947
= 4192 8
+ 51 4058
+ 4194 2093
= 4195 399
imp 4193 4196
imp 812 4197
all 4198
all 4199
+ 4071 101
= 4201 8
+ 51 4071
+ 4203 847
= 4204 399
imp 4202 4205
imp 812 4206
all 4207
all 4208
all 4209
spec 863 4027 875
spec 4210 1899 4211
spec 4200 1 4212
spec 4191 743 4213
spec 4183 101 4214
mp 761 4215 881
+ 51 764
+ 4217 2121
= 4218 1066
imp 3951 4219
imp 932 4220
+ 51 791
+ 4222 2129
= 4223 947
imp 3957 4224
imp 932 4225
all 4226
+ 51 815
+ 4228 2138
= 4229 399
imp 3964 4230
imp 952 4231
all 4232
all 4233
+ 51 839
+ 4235 966
= 4236 399
imp 1093 4237
imp 952 4238
all 4239
all 4240
all 4241
spec 981 742 982
spec 4242 1898 4243
spec 4234 54 4244
spec 4227 742 4245
spec 4221 116 4246
mp 932 4247 988
mp 3949 4248 3995
mp 4176 4216 4249
mp 4134 4174 4250
mp 4092 4132 4251
mp 4034 4090 4252
= 654 4031
+ 728 4038
= 645 4255
+ 4255 0
= 646 4257
imp 2189 4258
imp 4256 4259
= 672 8
= 673 11
imp 2195 4262
imp 4261 4263
all 4264
= 698 8
+ 698 20
= 4267 11
imp 357 4268
imp 4266 4269
all 4270
all 4271
spec 466 654 531
spec 4272 116 4273
spec 4265 4031 4274
spec 4260 1903 4275
= 645 0
+ 1226 1226
+ 1225 1225
= 4279 4030
+ 1238 1238
= 4281 4038
+ 1242 1242
= 4283 4041
imp 4282 4284
imp 761 4285
+ 1255 1255
= 4287 8
+ 1259 1259
= 4289 807
imp 4288 4290
imp 761 4291
all 4292
+ 1273 1273
= 4294 8
+ 1277 1277
= 4296 399
imp 4295 4297
imp 812 4298
all 4299
all 4300
+ 820 1285
+ 796 4302
+ 769 4303
+ 750 4304
+ 4305 101
= 4306 8
+ 51 4305
+ 4308 847
= 4309 399
imp 4307 4310
imp 812 4311
all 4312
all 4313
all 4314
spec 863 1225 875
spec 4315 1225 4316
spec 4301 1 4317
spec 4293 4030 4318
spec 4286 0 4319
mp 761 4320 881
+ 1224 1224
= 4322 4029
+ 1237 1237
= 4324 4037
+ 1311 1311
= 4326 4095
imp 4325 4327
imp 761 4328
+ 1254 1254
= 4330 8
+ 1319 1319
= 4332 807
imp 4331 4333
imp 761 4334
all 4335
+ 1272 1272
= 4337 8
+ 1328 1328
= 4339 399
imp 4338 4340
imp 812 4341
all 4342
all 4343
+ 4304 101
= 4345 8
+ 51 4304
+ 4347 847
= 4348 399
imp 4346 4349
imp 812 4350
all 4351
all 4352
all 4353
spec 863 1224 875
spec 4354 1224 4355
spec 4344 1 4356
spec 4336 4029 4357
spec 4329 8 4358
mp 761 4359 881
+ 1223 1223
= 4361 4028
+ 1236 1236
= 4363 4036
+ 1356 1356
= 4365 4137
imp 4364 4366
imp 761 4367
+ 1253 1253
= 4369 8
+ 1364 1364
= 4371 807
imp 4370 4372
imp 761 4373
all 4374
+ 1271 1271
= 4376 8
+ 1373 1373
= 4378 399
imp 4377 4379
imp 812 4380
all 4381
all 4382
+ 4303 101
= 4384 8
+ 51 4303
+ 4386 847
= 4387 399
imp 4385 4388
imp 812 4389
all 4390
all 4391
all 4392
spec 863 1223 875
spec 4393 1223 4394
spec 4383 1 4395
spec 4375 4028 4396
spec 4368 20 4397
mp 761 4398 881
+ 1222 1222
= 4400 4027
+ 1235 1235
= 4402 4035
+ 1401 1401
= 4404 4179
imp 4403 4405
imp 761 4406
+ 1252 1252
= 4408 8
+ 1409 1409
= 4410 807
imp 4409 4411
imp 761 4412
all 4413
+ 1270 1270
= 4415 8
+ 1418 1418
= 4417 399
imp 4416 4418
imp 812 4419
all 4420
all 4421
+ 4302 101
= 4423 8
+ 51 4302
+ 4425 847
= 4426 399
imp 4424 4427
imp 812 4428
all 4429
all 4430
all 4431
spec 863 1222 875
spec 4432 1222 4433
spec 4422 1 4434
spec 4414 4027 4435
spec 4407 101 4436
mp 761 4437 881
+ 1446 1446
= 4439 4217
imp 1444 4440
imp 761 4441
+ 1454 1454
= 4443 807
imp 1452 4444
imp 761 4445
all 4446
+ 1463 1463
= 4448 399
imp 1461 4449
imp 812 4450
all 4451
all 4452
+ 51 1285
+ 4454 847
= 4455 399
imp 1471 4456
imp 812 4457
all 4458
all 4459
all 4460
spec 863 1216 875
spec 4461 1216 4462
spec 4453 1 4463
spec 4447 742 4464
spec 4442 116 4465
mp 761 4466 881
mp 1442 4467 1537
mp 4401 4438 4468
mp 4362 4399 4469
mp 4323 4360 4470
mp 4280 4321 4471
+ 728 1238
= 592 4473
+ 4473 0
= 645 4475
imp 1547 4476
imp 4474 4477
= 671 8
= 672 11
imp 1553 4480
imp 4479 4481
all 4482
= 697 8
+ 697 20
= 4485 11
imp 357 4486
imp 4484 4487
all 4488
all 4489
spec 466 583 531
spec 4490 583 4491
spec 4483 1226 4492
spec 4478 1226 4493
mp 1543 4494 3011
mp 1543 4495 3011
subst 4277 4278 4031 4472 4496
mp 4254 4276 4497
mp 2185 4498 2387
subst 4026 4032 3768 4253 4499
mp 4002 4025 4500
+ 470 3016
+ 728 4502
+ 51 4503
+ 4504 2400
+ 4503 2399
= 4506 2399
+ 748 3023
+ 470 4508
+ 4509 2409
= 4510 2409
+ 51 4509
+ 4512 2413
= 4513 2413
imp 4511 4514
imp 761 4515
+ 749 3033
+ 748 4517
+ 4518 2423
= 4519 8
+ 51 4518
+ 4521 2427
= 4522 807
imp 4520 4523
imp 761 4524
all 4525
+ 750 3044
+ 749 4527
+ 4528 2438
= 4529 8
+ 51 4528
+ 4531 2442
= 4532 399
imp 4530 4533
imp 812 4534
all 4535
all 4536
+ 2449 1
+ 820 4538
+ 796 4539
+ 769 4540
+ 750 4541
+ 4542 101
= 4543 8
+ 51 4542
+ 4545 847
= 4546 399
imp 4544 4547
imp 812 4548
all 4549
all 4550
all 4551
spec 863 4503 875
spec 4552 2399 4553
spec 4537 1 4554
spec 4526 2399 4555
spec 4516 0 4556
mp 761 4557 881
+ 4502 2398
= 4559 2398
+ 4508 2408
= 4561 2408
+ 51 4508
+ 4563 2476
= 4564 2476
imp 4562 4565
imp 761 4566
+ 4517 2422
= 4568 8
+ 51 4517
+ 4570 2484
= 4571 807
imp 4569 4572
imp 761 4573
all 4574
+ 4527 2437
= 4576 8
+ 51 4527
+ 4578 2493
= 4579 399
imp 4577 4580
imp 812 4581
all 4582
all 4583
+ 4541 101
= 4585 8
+ 51 4541
+ 4587 847
= 4588 399
imp 4586 4589
imp 812 4590
all 4591
all 4592
all 4593
spec 863 4502 875
spec 4594 2398 4595
spec 4584 1 4596
spec 4575 2398 4597
spec 4567 8 4598
mp 761 4599 881
+ 3016 2397
= 4601 2397
+ 3023 2407
= 4603 2407
+ 51 3023
+ 4605 2521
= 4606 2521
imp 4604 4607
imp 761 4608
+ 3033 2421
= 4610 8
+ 51 3033
+ 4612 2529
= 4613 807
imp 4611 4614
imp 761 4615
all 4616
+ 3044 2436
= 4618 8
+ 51 3044
+ 4620 2538
= 4621 399
imp 4619 4622
imp 812 4623
all 4624
all 4625
+ 4540 101
= 4627 8
+ 51 4540
+ 4629 847
= 4630 399
imp 4628 4631
imp 812 4632
all 4633
all 4634
all 4635
spec 863 3016 875
spec 4636 2397 4637
spec 4626 1 4638
spec 4617 2397 4639
spec 4609 20 4640
mp 761 4641 881
+ 2396 2396
= 4643 2396
+ 2406 2406
= 4645 2406
+ 3131 2565
= 4647 2565
imp 4646 4648
imp 932 4649
+ 2420 2420
= 4651 8
+ 3136 2572
= 4653 947
imp 4652 4654
imp 932 4655
all 4656
+ 2435 2435
= 4658 8
+ 3142 2580
= 4660 399
imp 4659 4661
imp 952 4662
all 4663
all 4664
+ 4539 101
= 4666 8
+ 51 4539
+ 4668 966
= 4669 399
imp 4667 4670
imp 952 4671
all 4672
all 4673
all 4674
spec 981 2396 982
spec 4675 2396 4676
spec 4665 54 4677
spec 4657 2396 4678
spec 4650 101 4679
mp 932 4680 988
+ 1898 1898
= 4682 1898
+ 1911 1911
= 4684 1911
+ 2607 2607
= 4686 2607
imp 4685 4687
imp 761 4688
+ 1928 1928
= 4690 8
+ 2614 2614
= 4692 807
imp 4691 4693
imp 761 4694
all 4695
+ 1946 1946
= 4697 8
+ 2622 2622
= 4699 399
imp 4698 4700
imp 812 4701
all 4702
all 4703
+ 4538 101
= 4705 8
+ 51 4538
+ 4707 847
= 4708 399
imp 4706 4709
imp 812 4710
all 4711
all 4712
all 4713
spec 863 1898 875
spec 4714 1898 4715
spec 4704 1 4716
spec 4696 1898 4717
spec 4689 116 4718
mp 761 4719 881
+ 2159 2159
= 4721 2159
imp 761 4722
imp 761 4723
= 4721 807
imp 2164 4725
imp 761 4726
all 4727
= 4721 399
imp 2164 4729
imp 812 4730
all 4731
all 4732
+ 2159 847
= 4734 399
imp 1847 4735
imp 812 4736
all 4737
all 4738
all 4739
spec 863 1 875
spec 4740 1 4741
spec 4733 1 4742
spec 4728 1 4743
spec 4724 314 4744
mp 761 4745 881
mp 761 4746 881
mp 4683 4720 4747
mp 4644 4681 4748
mp 4602 4642 4749
mp 4560 4600 4750
mp 4507 4558 4751
= 1 4504
+ 728 4509
= 1 4754
+ 4754 0
= 603 4756
imp 2682 4757
imp 4755 4758
= 1 8
= 613 11
imp 2189 4761
imp 4760 4762
all 4763
= 581 11
imp 357 4765
imp 4760 4766
all 4767
all 4768
spec 466 1 531
spec 4769 101 4770
spec 4764 4504 4771
spec 4759 2400 4772
= 1 4503
= 1 0
= 1 2704
imp 4775 4776
spec 474 1 2707
spec 4777 4503 4778
= 1 4502
= 1 471
imp 4775 4781
spec 2716 1 2717
spec 4782 4502 4783
= 1 3016
= 1 2713
imp 4775 4786
spec 2726 1 2727
spec 4787 3016 4788
= 1 2396
= 1 2723
imp 4775 4791
spec 2736 1 2737
spec 4792 2396 4793
= 1 1898
= 1 2733
imp 4775 4796
spec 2746 1 2747
spec 4797 1898 4798
= 1 1
= 1 2743
imp 4775 4801
spec 2756 1 2757
spec 4802 1 4803
refl 1
law 4805
mp 4800 4804 4806
mp 4795 4799 4807
mp 4790 4794 4808
mp 4785 4789 4809
mp 4780 4784 4810
mp 4774 4779 4811
mp 4753 4773 4812
mp 2678 4813 2845
subst 623 4505 2400 4752 4814
mp 4001 4501 4815
subst 3751 3769 747 4000 4816
mp 3750 3764 4817
subst 3545 3546 3253 3749 4818
spec 468 656 531
subst 3542 3543 3253 4819 4820
mp 3518 3541 4821
mp 3166 4822 3241
subst 727 3254 739 3517 4823
subst 727 739 718 3250 4824
mp 724 725 4825
intro 4826
mp 669 722 4827
+ 659 0
= 4829 646
imp 4830 83
all 4831
imp 4832 83
+ 679 0
= 4834 673
imp 4835 83
all 4836
imp 4837 83
+ 673 8
= 685 4839
imp 4840 83
all 4841
imp 4842 83
imp 636 4843
imp 4838 4844
+ 1203 0
= 4846 699
imp 4847 83
all 4848
imp 4849 83
+ 1205 0
+ 699 8
= 4851 4852
imp 4853 83
all 4854
imp 4855 83
imp 97 4856
imp 4850 4857
all 4858
+ 837 696
s 670
+ 4860 4861
+ 837 54
+ 4862 4863
+ 4864 0
= 4865 101
imp 4866 83
all 4867
imp 4868 83
+ 4864 20
+ 4870 0
= 4871 124
imp 4872 83
all 4873
imp 4874 83
imp 97 4875
imp 4869 4876
all 4877
all 4878
spec 133 717 531
spec 4879 655 4880
spec 4859 148 4881
spec 4845 589 4882
+ 658 0
= 4884 645
imp 4885 83
all 4886
imp 4887 83
+ 678 0
= 4889 672
imp 4890 83
all 4891
imp 4892 83
+ 671 0
= 4894 8
imp 4895 83
all 4896
imp 4897 83
+ 672 8
= 4834 4899
imp 4900 83
all 4901
imp 4902 83
imp 4898 4903
imp 4893 4904
+ 1202 0
= 4906 698
imp 4907 83
all 4908
imp 4909 83
+ 1559 0
+ 698 8
= 4911 4912
imp 4913 83
all 4914
imp 4915 83
imp 97 4916
imp 4910 4917
all 4918
+ 4862 0
= 4920 101
imp 4921 83
all 4922
imp 4923 83
+ 4862 20
+ 4925 0
= 4926 124
imp 4927 83
all 4928
imp 4929 83
imp 97 4930
imp 4924 4931
all 4932
all 4933
spec 133 716 531
spec 4934 654 4935
spec 4919 583 4936
spec 4905 116 4937
= 313 592
imp 4939 83
all 4940
imp 4941 83
+ 478 0
= 4943 592
imp 4944 83
all 4945
imp 4946 83
+ 677 0
= 4948 671
imp 4949 83
all 4950
imp 4951 83
= 591 8
imp 4953 83
all 4954
imp 4955 83
+ 671 8
= 4889 4957
imp 4958 83
all 4959
imp 4960 83
imp 4956 4961
imp 4952 4962
+ 1200 0
= 4964 697
imp 4965 83
all 4966
imp 4967 83
+ 1882 0
+ 697 8
= 4969 4970
imp 4971 83
all 4972
imp 4973 83
imp 97 4974
imp 4968 4975
all 4976
+ 4860 0
= 4978 101
imp 4979 83
all 4980
imp 4981 83
+ 4860 20
+ 4983 0
= 4984 124
imp 4985 83
all 4986
imp 4987 83
imp 97 4988
imp 4982 4989
all 4990
all 4991
spec 133 715 531
spec 4992 583 4993
spec 4977 225 4994
spec 4963 583 4995
= 715 583
= 4948 8
imp 4998 83
all 4999
imp 5000 83
imp 1892 5001
spec 99 715 531
spec 5002 583 5003
mp 4997 5004 531
mp 4947 4996 5005
mp 4942 5006 531
mp 4888 4938 5007
mp 602 5008 531
mp 4833 4883 5009
mp 631 5010 531
mp 665 4828 5011
mp 653 657 5012
intro 5013
mp 632 644 5014
mp 612 627 5015
s 603
+ 5017 0
= 5018 101
imp 5019 83
all 5020
imp 5021 83
imp 5022 83
s 613
+ 5024 0
= 5025 8
imp 5026 83
all 5027
imp 5028 83
imp 5029 83
imp 5030 622
spec 458 589 531
spec 5031 20 5032
+ 646 101
s 5034
+ 5035 0
= 5036 5034
imp 5037 83
all 5038
imp 5039 83
+ 655 20
spec 161 5041 531
+ 478 225
+ 5043 592
+ 5044 5017
+ 5045 0
= 5046 5034
imp 5047 83
all 5048
imp 5049 83
= 5036 5045
imp 5051 83
all 5052
imp 5053 83
+ 673 116
s 5055
+ 5056 0
+ 677 312
+ 5058 671
+ 5059 5024
= 5057 5060
imp 5061 83
all 5062
imp 5063 83
+ 5060 0
= 5065 8
imp 5066 83
all 5067
imp 5068 83
= 5057 8
imp 5070 83
all 5071
imp 5072 83
imp 5069 5073
imp 5064 5074
+ 699 314
s 5076
+ 5077 0
= 5078 20
imp 5079 83
all 5080
imp 5081 83
= 5078 8
imp 5083 83
all 5084
imp 5085 83
imp 97 5086
imp 5082 5087
all 5088
+ 715 148
+ 5090 583
s 589
+ 5091 5092
s 5041
spec 114 5094 531
spec 5089 5093 5095
spec 5075 5041 5096
+ 5094 101
= 5098 5093
spec 5052 101 531
+ 5035 116
= 5101 0
= 0 5045
= 5045 0
+ 729 3765
+ 728 5105
+ 51 5106
+ 5107 1579
+ 5106 1578
= 5109 738
+ 730 3772
+ 470 5111
+ 5112 1590
= 5113 780
+ 51 5112
+ 5115 1594
= 5116 785
imp 5114 5117
imp 761 5118
+ 731 3782
+ 748 5120
+ 5121 1606
= 5122 8
+ 51 5121
+ 5124 1610
= 5125 807
imp 5123 5126
imp 761 5127
all 5128
+ 762 3793
+ 749 5130
+ 5131 1623
= 5132 8
+ 51 5131
+ 5134 1627
= 5135 399
imp 5133 5136
imp 812 5137
all 5138
all 5139
+ 789 3805
+ 750 5141
+ 5142 101
= 5143 8
+ 51 5142
+ 5145 847
= 5146 399
imp 5144 5147
imp 812 5148
all 5149
all 5150
all 5151
spec 863 5106 875
spec 5152 1578 5153
spec 5140 1 5154
spec 5129 738 5155
spec 5119 0 5156
mp 761 5157 881
+ 5105 1577
= 5159 737
+ 5111 1589
= 5161 779
+ 51 5111
+ 5163 1660
= 5164 890
imp 5162 5165
imp 761 5166
+ 5120 1605
= 5168 8
+ 51 5120
+ 5170 1668
= 5171 807
imp 5169 5172
imp 761 5173
all 5174
+ 5130 1622
= 5176 8
+ 51 5130
+ 5178 1677
= 5179 399
imp 5177 5180
imp 812 5181
all 5182
all 5183
+ 5141 101
= 5185 8
+ 51 5141
+ 5187 847
= 5188 399
imp 5186 5189
imp 812 5190
all 5191
all 5192
all 5193
spec 863 5105 875
spec 5194 1577 5195
spec 5184 1 5196
spec 5175 737 5197
spec 5167 8 5198
mp 761 5199 881
+ 3765 1576
= 5201 736
+ 3772 1588
= 5203 778
+ 55 3772
+ 5205 1705
= 5206 938
imp 5204 5207
imp 993 5208
+ 3782 1604
= 5210 8
+ 55 3782
+ 5212 1713
= 5213 947
imp 5211 5214
imp 993 5215
all 5216
+ 3793 1621
= 5218 8
+ 55 3793
+ 5220 1722
= 5221 399
imp 5219 5222
imp 1012 5223
all 5224
all 5225
+ 55 3805
+ 5227 847
= 5228 399
imp 3893 5229
imp 1012 5230
all 5231
all 5232
all 5233
spec 1041 3765 1054
spec 5234 1576 5235
spec 5226 54 5236
spec 5217 736 5237
spec 5209 20 5238
mp 993 5239 1060
+ 3912 1750
= 5241 999
imp 995 5242
imp 932 5243
+ 3919 1758
= 5245 947
imp 1004 5246
imp 932 5247
all 5248
+ 3927 1767
= 5250 399
imp 1014 5251
imp 952 5252
all 5253
all 5254
spec 3941 752 3942
spec 5255 54 5256
spec 5249 735 5257
spec 5244 101 5258
mp 932 5259 988
mp 991 5260 1180
mp 5202 5240 5261
mp 5160 5200 5262
mp 5110 5158 5263
= 5092 1579
= 5091 5107
+ 728 5112
= 5044 5267
= 5017 0
+ 5267 0
= 5045 5270
imp 5269 5271
imp 5268 5272
= 5059 8
= 5024 0
= 5060 11
imp 5275 5276
imp 5274 5277
all 5278
+ 1200 315
+ 5280 697
= 5281 8
+ 5281 20
= 5283 11
imp 357 5284
imp 5282 5285
all 5286
all 5287
spec 466 5091 531
spec 5288 5092 5289
spec 5279 5107 5290
spec 5273 1579 5291
= 5044 0
+ 748 1217
+ 729 5294
+ 728 5295
+ 51 5296
+ 5297 1226
+ 5296 1225
= 5299 5106
+ 749 1231
+ 730 5301
+ 470 5302
+ 5303 1238
= 5304 5112
+ 51 5303
+ 5306 1242
= 5307 5115
imp 5305 5308
imp 761 5309
+ 750 1248
+ 731 5311
+ 748 5312
+ 5313 1255
= 5314 8
+ 51 5313
+ 5316 1259
= 5317 807
imp 5315 5318
imp 761 5319
all 5320
+ 769 1266
+ 762 5322
+ 749 5323
+ 5324 1273
= 5325 8
+ 51 5324
+ 5327 1277
= 5328 399
imp 5326 5329
imp 812 5330
all 5331
all 5332
+ 796 1286
+ 789 5334
+ 750 5335
+ 5336 101
= 5337 8
+ 51 5336
+ 5339 847
= 5340 399
imp 5338 5341
imp 812 5342
all 5343
all 5344
all 5345
spec 863 5296 875
spec 5346 1225 5347
spec 5333 1 5348
spec 5321 5106 5349
spec 5310 0 5350
mp 761 5351 881
+ 5295 1224
= 5353 5105
+ 5302 1237
= 5355 5111
+ 51 5302
+ 5357 1311
= 5358 5163
imp 5356 5359
imp 761 5360
+ 5312 1254
= 5362 8
+ 51 5312
+ 5364 1319
= 5365 807
imp 5363 5366
imp 761 5367
all 5368
+ 5323 1272
= 5370 8
+ 51 5323
+ 5372 1328
= 5373 399
imp 5371 5374
imp 812 5375
all 5376
all 5377
+ 5335 101
= 5379 8
+ 51 5335
+ 5381 847
= 5382 399
imp 5380 5383
imp 812 5384
all 5385
all 5386
all 5387
spec 863 5295 875
spec 5388 1224 5389
spec 5378 1 5390
spec 5369 5105 5391
spec 5361 8 5392
mp 761 5393 881
+ 5294 1223
= 5395 3765
+ 5301 1236
= 5397 3772
+ 55 5301
+ 5399 1356
= 5400 5205
imp 5398 5401
imp 993 5402
+ 5311 1253
= 5404 8
+ 55 5311
+ 5406 1364
= 5407 947
imp 5405 5408
imp 993 5409
all 5410
+ 5322 1271
= 5412 8
+ 55 5322
+ 5414 1373
= 5415 399
imp 5413 5416
imp 1012 5417
all 5418
all 5419
+ 5334 101
= 5421 8
+ 55 5334
+ 5423 847
= 5424 399
imp 5422 5425
imp 1012 5426
all 5427
all 5428
all 5429
spec 1041 5294 1054
spec 5430 1223 5431
spec 5420 54 5432
spec 5411 3765 5433
spec 5403 20 5434
mp 993 5435 1060
+ 51 1231
+ 5437 1401
= 5438 3912
imp 1399 5439
imp 761 5440
+ 51 1248
+ 5442 1409
= 5443 807
imp 1407 5444
imp 761 5445
all 5446
+ 51 1266
+ 5448 1418
= 5449 399
imp 1416 5450
imp 812 5451
all 5452
all 5453
+ 51 1286
+ 5455 847
= 5456 399
imp 1426 5457
imp 812 5458
all 5459
all 5460
all 5461
spec 863 1217 875
spec 5462 1222 5463
spec 5454 1 5464
spec 5447 743 5465
spec 5441 101 5466
mp 761 5467 881
mp 1397 5468 1538
mp 5396 5436 5469
mp 5354 5394 5470
mp 5300 5352 5471
= 5090 5297
+ 728 5303
= 5043 5474
+ 5474 0
= 5044 5476
imp 1547 5477
imp 5475 5478
= 5058 8
= 5059 11
imp 1553 5481
imp 5480 5482
all 5483
= 5280 8
+ 5280 20
= 5486 11
imp 357 5487
imp 5485 5488
all 5489
all 5490
spec 466 5090 531
spec 5491 583 5492
spec 5484 5297 5493
spec 5479 1226 5494
= 5043 0
+ 1575 756
+ 1574 755
= 5498 5296
+ 1587 774
= 5500 5303
+ 1593 783
= 5502 5306
imp 5501 5503
imp 761 5504
+ 1603 801
= 5506 8
+ 1609 805
= 5508 807
imp 5507 5509
imp 761 5510
all 5511
+ 1620 825
= 5513 8
+ 1626 829
= 5515 399
imp 5514 5516
imp 812 5517
all 5518
all 5519
spec 1648 755 1649
spec 5520 1 5521
spec 5512 5296 5522
spec 5505 0 5523
mp 761 5524 881
+ 1573 754
= 5526 5295
+ 1586 773
= 5528 5302
+ 1659 888
= 5530 5357
imp 5529 5531
imp 761 5532
+ 1602 800
= 5534 8
+ 1667 897
= 5536 807
imp 5535 5537
imp 761 5538
all 5539
+ 1619 824
= 5541 8
+ 1676 906
= 5543 399
imp 5542 5544
imp 812 5545
all 5546
all 5547
spec 1693 754 1694
spec 5548 1 5549
spec 5540 5295 5550
spec 5533 8 5551
mp 761 5552 881
+ 1572 753
= 5554 5294
+ 1585 772
= 5556 5301
+ 1704 936
= 5558 5399
imp 5557 5559
imp 932 5560
+ 1601 799
= 5562 8
+ 1712 945
= 5564 947
imp 5563 5565
imp 932 5566
all 5567
+ 1618 823
= 5569 8
+ 1721 956
= 5571 399
imp 5570 5572
imp 952 5573
all 5574
all 5575
+ 1731 966
= 5577 399
imp 1730 5578
imp 952 5579
all 5580
all 5581
all 5582
spec 981 1572 982
spec 5583 753 5584
spec 5576 54 5585
spec 5568 5294 5586
spec 5561 20 5587
mp 932 5588 988
+ 1749 997
= 5590 5437
imp 1748 5591
imp 761 5592
+ 1757 1006
= 5594 807
imp 1756 5595
imp 761 5596
all 5597
+ 1766 1016
= 5599 399
imp 1765 5600
imp 812 5601
all 5602
all 5603
+ 1776 847
= 5605 399
imp 1775 5606
imp 812 5607
all 5608
all 5609
all 5610
spec 863 1571 875
spec 5611 752 5612
spec 5604 1 5613
spec 5598 1217 5614
spec 5593 101 5615
mp 761 5616 881
mp 1746 5617 1862
mp 5555 5589 5618
mp 5527 5553 5619
mp 5499 5525 5620
= 5043 1871
imp 1189 5622
imp 1870 5623
= 5058 11
imp 1195 5625
imp 1875 5626
all 5627
spec 1887 148 1888
spec 5628 1575 5629
spec 5624 756 5630
mp 1868 5631 2389
mp 1185 5632 3245
subst 5496 5497 5297 5621 5633
mp 5473 5495 5634
mp 1543 5635 3011
subst 5293 5298 5107 5472 5636
mp 5266 5292 5637
+ 54 589
+ 54 603
= 5640 0
= 5640 2683
imp 623 5642
imp 2681 5643
+ 54 613
= 5645 11
imp 4010 5646
imp 2687 5647
all 5648
spec 2697 589 2698
spec 5649 2395 5650
spec 5644 2400 5651
mp 2679 5652 2767
mp 4001 5653 4815
subst 5641 2401 1579 2677 5654
spec 468 589 531
subst 5269 5639 1579 5655 5656
mp 5265 5638 5657
subst 5104 5108 739 5264 5658
refl 5093
law 5660
subst 5103 5093 739 5659 5661
+ 748 735
+ 729 5663
+ 728 5664
+ 51 5665
+ 5666 2400
+ 5665 2399
= 5668 738
+ 749 777
+ 730 5670
+ 470 5671
+ 5672 2409
= 5673 780
+ 51 5672
+ 5675 2413
= 5676 785
imp 5674 5677
imp 761 5678
+ 750 3267
+ 731 5680
+ 748 5681
+ 5682 2423
= 5683 8
+ 51 5682
+ 5685 2427
= 5686 807
imp 5684 5687
imp 761 5688
all 5689
+ 769 3280
+ 762 5691
+ 749 5692
+ 5693 2438
= 5694 8
+ 51 5693
+ 5696 2442
= 5697 399
imp 5695 5698
imp 812 5699
all 5700
all 5701
+ 796 3294
+ 789 5703
+ 750 5704
+ 5705 101
= 5706 8
+ 51 5705
+ 5708 847
= 5709 399
imp 5707 5710
imp 812 5711
all 5712
all 5713
all 5714
spec 863 5665 875
spec 5715 2399 5716
spec 5702 1 5717
spec 5690 738 5718
spec 5679 0 5719
mp 761 5720 881
+ 5664 2398
= 5722 737
+ 5671 2408
= 5724 779
+ 51 5671
+ 5726 2476
= 5727 890
imp 5725 5728
imp 761 5729
+ 5681 2422
= 5731 8
+ 51 5681
+ 5733 2484
= 5734 807
imp 5732 5735
imp 761 5736
all 5737
+ 5692 2437
= 5739 8
+ 51 5692
+ 5741 2493
= 5742 399
imp 5740 5743
imp 812 5744
all 5745
all 5746
+ 5704 101
= 5748 8
+ 51 5704
+ 5750 847
= 5751 399
imp 5749 5752
imp 812 5753
all 5754
all 5755
all 5756
spec 863 5664 875
spec 5757 2398 5758
spec 5747 1 5759
spec 5738 737 5760
spec 5730 8 5761
mp 761 5762 881
+ 5663 2397
= 5764 736
+ 5670 2407
= 5766 778
+ 55 5670
+ 5768 2521
= 5769 938
imp 5767 5770
imp 993 5771
+ 5680 2421
= 5773 8
+ 55 5680
+ 5775 2529
= 5776 947
imp 5774 5777
imp 993 5778
all 5779
+ 5691 2436
= 5781 8
+ 55 5691
+ 5783 2538
= 5784 399
imp 5782 5785
imp 1012 5786
all 5787
all 5788
+ 5703 101
= 5790 8
+ 55 5703
+ 5792 847
= 5793 399
imp 5791 5794
imp 1012 5795
all 5796
all 5797
all 5798
spec 1041 5663 1054
spec 5799 2397 5800
spec 5789 54 5801
spec 5780 736 5802
spec 5772 20 5803
mp 993 5804 1060
+ 51 777
+ 5806 2565
= 5807 999
imp 3401 5808
imp 932 5809
+ 51 3267
+ 5811 2572
= 5812 947
imp 3407 5813
imp 932 5814
all 5815
+ 51 3280
+ 5817 2580
= 5818 399
imp 3415 5819
imp 952 5820
all 5821
all 5822
+ 51 3294
+ 5824 966
= 5825 399
imp 3424 5826
imp 952 5827
all 5828
all 5829
all 5830
spec 981 735 982
spec 5831 2396 5832
spec 5823 54 5833
spec 5816 735 5834
spec 5810 101 5835
mp 932 5836 988
mp 3399 5837 3513
mp 5765 5805 5838
mp 5723 5763 5839
mp 5669 5721 5840
= 5094 5666
+ 728 5672
= 5035 5843
+ 5843 0
= 5101 5845
imp 2682 5846
imp 5844 5847
= 5056 8
+ 5056 314
= 5850 11
imp 2189 5851
imp 5849 5852
all 5853
= 5077 8
+ 5077 20
= 5856 11
imp 357 5857
imp 5855 5858
all 5859
all 5860
spec 466 5094 531
spec 5861 101 5862
spec 5854 5666 5863
spec 5848 2400 5864
= 5035 0
+ 54 5041
+ 54 5034
= 5868 0
+ 2395 5107
+ 2394 5106
= 5871 5665
+ 2405 5112
= 5873 5672
+ 2412 5115
= 5875 5675
imp 5874 5876
imp 761 5877
+ 2419 5121
= 5879 8
+ 2426 5124
= 5881 807
imp 5880 5882
imp 761 5883
all 5884
+ 2434 5131
= 5886 8
+ 2441 5134
= 5888 399
imp 5887 5889
imp 812 5890
all 5891
all 5892
spec 2464 5106 2465
spec 5893 1 5894
spec 5885 5665 5895
spec 5878 0 5896
mp 761 5897 881
+ 2393 5105
= 5899 5664
+ 2404 5111
= 5901 5671
+ 2475 5163
= 5903 5726
imp 5902 5904
imp 761 5905
+ 2418 5120
= 5907 8
+ 2483 5170
= 5909 807
imp 5908 5910
imp 761 5911
all 5912
+ 2433 5130
= 5914 8
+ 2492 5178
= 5916 399
imp 5915 5917
imp 812 5918
all 5919
all 5920
spec 2509 5105 2510
spec 5921 1 5922
spec 5913 5664 5923
spec 5906 8 5924
mp 761 5925 881
+ 753 3765
= 5927 5663
+ 772 3772
= 5929 5670
+ 2520 5205
= 5931 5768
imp 5930 5932
imp 932 5933
+ 799 3782
= 5935 8
+ 2528 5212
= 5937 947
imp 5936 5938
imp 932 5939
all 5940
+ 823 3793
= 5942 8
+ 2537 5220
= 5944 399
imp 5943 5945
imp 952 5946
all 5947
all 5948
spec 3124 3765 3125
spec 5949 54 5950
spec 5941 5663 5951
spec 5934 20 5952
mp 932 5953 988
+ 997 3912
= 5955 5806
imp 3634 5956
imp 761 5957
+ 1006 3919
= 5959 807
imp 3640 5960
imp 761 5961
all 5962
+ 1016 3927
= 5964 399
imp 3647 5965
imp 812 5966
all 5967
all 5968
spec 3155 743 3156
spec 5969 1 5970
spec 5963 735 5971
spec 5958 101 5972
mp 761 5973 881
mp 3632 5974 3745
mp 5928 5954 5975
mp 5900 5926 5976
mp 5872 5898 5977
= 5041 5107
= 5034 0
= 5868 2683
imp 5980 5981
imp 2681 5982
= 5055 0
+ 54 5055
= 5985 11
imp 5984 5986
imp 2687 5987
all 5988
spec 2697 5041 2698
spec 5989 2395 5990
spec 5983 5107 5991
mp 2679 5992 2767
+ 3768 3019
+ 3767 3018
= 5995 5106
+ 3774 3025
= 5997 5112
+ 3777 3028
= 5999 5115
imp 5998 6000
imp 761 6001
+ 3784 3035
= 6003 8
+ 3787 3038
= 6005 807
imp 6004 6006
imp 761 6007
all 6008
+ 3795 3046
= 6010 8
+ 3798 3049
= 6012 399
imp 6011 6013
imp 812 6014
all 6015
all 6016
spec 3817 3018 3818
spec 6017 1 6018
spec 6009 5106 6019
spec 6002 0 6020
mp 761 6021 881
+ 3766 3017
= 6023 5105
+ 3773 3024
= 6025 5111
+ 3828 3065
= 6027 5163
imp 6026 6028
imp 761 6029
+ 3783 3034
= 6031 8
+ 3835 3072
= 6033 807
imp 6032 6034
imp 761 6035
all 6036
+ 3794 3045
= 6038 8
+ 3843 3080
= 6040 399
imp 6039 6041
imp 812 6042
all 6043
all 6044
spec 3859 3017 3860
spec 6045 1 6046
spec 6037 5105 6047
spec 6030 8 6048
mp 761 6049 881
+ 3765 3016
= 6051 3765
+ 3772 3023
= 6053 3772
+ 3870 3096
= 6055 5205
imp 6054 6056
imp 932 6057
+ 3782 3033
= 6059 8
+ 3877 3103
= 6061 947
imp 6060 6062
imp 932 6063
all 6064
+ 3793 3044
= 6066 8
+ 3885 3111
= 6068 399
imp 6067 6069
imp 952 6070
all 6071
all 6072
+ 3894 966
= 6074 399
imp 3893 6075
imp 952 6076
all 6077
all 6078
all 6079
spec 981 3765 982
spec 6080 3016 6081
spec 6073 54 6082
spec 6065 3765 6083
spec 6058 20 6084
mp 932 6085 988
+ 3912 3131
= 6087 3912
imp 3911 6088
imp 761 6089
+ 3919 3136
= 6091 807
imp 3918 6092
imp 761 6093
all 6094
+ 3927 3142
= 6096 399
imp 3926 6097
imp 812 6098
all 6099
all 6100
+ 3934 847
= 6102 399
imp 1024 6103
imp 812 6104
all 6105
all 6106
all 6107
spec 863 743 875
spec 6108 2396 6109
spec 6101 1 6110
spec 6095 743 6111
spec 6090 101 6112
mp 761 6113 881
mp 3909 6114 3996
mp 6052 6086 6115
mp 6024 6050 6116
mp 5996 6022 6117
= 5034 4005
imp 3167 6119
imp 4004 6120
= 5055 11
imp 2682 6122
imp 4009 6123
all 6124
spec 4021 20 4022
spec 6125 3768 6126
spec 6121 3019 6127
mp 4002 6128 4500
mp 3166 6129 3241
subst 5980 5994 5107 6118 6130
mp 5979 5993 6131
subst 5869 5870 5666 5978 6132
spec 468 5041 531
subst 5866 5867 5666 6133 6134
mp 5842 5865 6135
mp 2678 6136 2845
subst 5102 5667 739 5841 6137
subst 5102 739 5093 5662 6138
mp 5099 5100 6139
intro 6140
mp 5054 5097 6141
+ 5044 0
= 6143 646
imp 6144 83
all 6145
imp 6146 83
+ 5059 0
= 6148 673
imp 6149 83
all 6150
imp 6151 83
= 5065 4839
imp 6153 83
all 6154
imp 6155 83
imp 5029 6156
imp 6152 6157
+ 5281 0
= 6159 699
imp 6160 83
all 6161
imp 6162 83
+ 5283 0
= 6164 4852
imp 6165 83
all 6166
imp 6167 83
imp 97 6168
imp 6163 6169
all 6170
+ 4860 1201
+ 6172 4863
+ 6173 0
= 6174 101
imp 6175 83
all 6176
imp 6177 83
+ 6173 20
+ 6179 0
= 6180 124
imp 6181 83
all 6182
imp 6183 83
imp 97 6184
imp 6178 6185
all 6186
all 6187
spec 133 5091 531
spec 6188 655 6189
spec 6171 5092 6190
spec 6158 20 6191
+ 5043 0
= 6193 645
imp 6194 83
all 6195
imp 6196 83
+ 5058 0
= 6198 672
imp 6199 83
all 6200
imp 6201 83
= 6148 4899
imp 6203 83
all 6204
imp 6205 83
imp 4898 6206
imp 6202 6207
+ 5280 0
= 6209 698
imp 6210 83
all 6211
imp 6212 83
+ 5486 0
= 6214 4912
imp 6215 83
all 6216
imp 6217 83
imp 97 6218
imp 6213 6219
all 6220
+ 6172 0
= 6222 101
imp 6223 83
all 6224
imp 6225 83
+ 6172 20
+ 6227 0
= 6228 124
imp 6229 83
all 6230
imp 6231 83
imp 97 6232
imp 6226 6233
all 6234
all 6235
spec 133 5090 531
spec 6236 654 6237
spec 6221 583 6238
spec 6208 116 6239
= 335 592
imp 6241 83
all 6242
imp 6243 83
= 6198 4957
imp 6245 83
all 6246
imp 6247 83
imp 636 6248
imp 4952 6249
spec 4977 148 4994
spec 6250 583 6251
mp 4947 6252 5005
mp 6244 6253 531
mp 6197 6240 6254
mp 602 6255 531
mp 6147 6192 6256
mp 5022 6257 531
mp 5050 6142 6258
mp 5040 5042 6259
intro 6260
mp 5023 5033 6261
mp 607 5016 6262
intro 6263
+ 1201 0
= 6265 8
imp 6266 83
all 6267
imp 6268 83
imp 6269 83
= 11 477
imp 6271 83
all 6272
imp 6273 83
imp 6270 6274
spec 458 116 531
spec 6275 583 6276
mp 597 6277 531
mp 602 6264 6278
mp 590 531 6279
intro 6280
= 101 116
= 20 54
+ 314 592
+ 6284 101
+ 6285 603
s 6286
+ 6287 0
= 6288 6286
imp 6289 83
all 6290
imp 6291 83
+ 116 583
+ 6293 20
+ 6294 589
spec 161 6295 531
+ 116 478
+ 6297 54
+ 6298 225
+ 6299 0
= 6300 6286
imp 6301 83
all 6302
imp 6303 83
= 6288 6299
imp 6305 83
all 6306
imp 6307 83
+ 477 671
+ 6309 116
+ 6310 613
s 6311
+ 6312 0
+ 314 677
+ 6314 54
+ 6315 312
= 6313 6316
imp 6317 83
all 6318
imp 6319 83
+ 6316 0
= 6321 8
imp 6322 83
all 6323
imp 6324 83
= 6313 8
imp 6326 83
all 6327
imp 6328 83
imp 6325 6329
imp 6320 6330
+ 670 697
+ 6332 314
+ 6333 700
s 6334
+ 6335 0
= 6336 20
imp 6337 83
all 6338
imp 6339 83
= 6336 8
imp 6341 83
all 6342
imp 6343 83
imp 97 6344
imp 6340 6345
all 6346
+ 101 715
+ 6348 54
+ 6349 148
s 6295
spec 114 6351 531
spec 6347 6350 6352
spec 6331 6295 6353
+ 6351 1
= 6355 6350
spec 6306 1 531
+ 6287 1
= 6358 0
+ 762 512
+ 731 6360
+ 730 6361
+ 729 6362
+ 728 6363
+ 51 6364
= 0 6299
= 6299 0
+ 1221 756
+ 1220 755
= 6369 6364
+ 1234 774
+ 789 512
+ 762 6372
+ 731 6373
+ 730 6374
+ 470 6375
= 6371 6376
+ 1241 783
+ 51 6376
= 6378 6379
imp 6377 6380
imp 761 6381
+ 1251 801
= 6383 8
+ 1258 805
= 6385 807
imp 6384 6386
imp 761 6387
all 6388
+ 1269 825
= 6390 8
+ 1276 829
= 6392 399
imp 6391 6393
imp 812 6394
all 6395
all 6396
spec 1299 755 1300
spec 6397 1 6398
spec 6389 6364 6399
spec 6382 0 6400
mp 761 6401 881
+ 1219 754
= 6403 6363
+ 1233 773
= 6405 6375
+ 1310 888
+ 51 6375
= 6407 6408
imp 6406 6409
imp 761 6410
+ 1250 800
= 6412 8
+ 1318 897
= 6414 807
imp 6413 6415
imp 761 6416
all 6417
+ 1268 824
= 6419 8
+ 1327 906
= 6421 399
imp 6420 6422
imp 812 6423
all 6424
all 6425
spec 1344 754 1345
spec 6426 1 6427
spec 6418 6363 6428
spec 6411 8 6429
mp 761 6430 881
+ 1218 753
= 6432 6362
+ 1232 772
= 6434 6374
+ 1355 936
+ 55 6374
= 6436 6437
imp 6435 6438
imp 932 6439
+ 1249 799
= 6441 8
+ 1363 945
= 6443 947
imp 6442 6444
imp 932 6445
all 6446
+ 1267 823
= 6448 8
+ 1372 956
= 6450 399
imp 6449 6451
imp 952 6452
all 6453
all 6454
+ 1382 966
= 6456 399
imp 1381 6457
imp 952 6458
all 6459
all 6460
all 6461
spec 981 1218 982
spec 6462 753 6463
spec 6455 54 6464
spec 6447 6362 6465
spec 6440 20 6466
mp 932 6467 988
+ 1217 752
= 6469 6361
+ 1231 771
= 6471 6373
+ 1400 997
+ 55 6373
= 6473 6474
imp 6472 6475
imp 993 6476
+ 1248 798
= 6478 8
+ 1408 1006
= 6480 947
imp 6479 6481
imp 993 6482
all 6483
+ 1266 822
= 6485 8
+ 1417 1016
= 6487 399
imp 6486 6488
imp 1012 6489
all 6490
all 6491
spec 1434 752 1435
spec 6492 54 6493
spec 6484 6361 6494
spec 6477 101 6495
mp 993 6496 1060
+ 1216 751
= 6498 6360
+ 1230 770
= 6500 6372
+ 1445 1067
+ 55 6372
= 6502 6503
imp 6501 6504
imp 993 6505
+ 1247 797
= 6507 8
+ 1453 1076
= 6509 947
imp 6508 6510
imp 993 6511
all 6512
+ 1265 821
= 6514 8
+ 1462 1085
= 6516 399
imp 6515 6517
imp 1012 6518
all 6519
all 6520
spec 1479 751 1480
spec 6521 54 6522
spec 6513 6360 6523
spec 6506 116 6524
mp 993 6525 1060
+ 1488 1114
+ 55 512
= 6527 6528
imp 1487 6529
imp 993 6530
= 6527 947
imp 1493 6532
imp 993 6533
all 6534
= 6527 399
imp 1493 6536
imp 1012 6537
all 6538
all 6539
+ 1488 847
= 6541 399
imp 1505 6542
imp 1012 6543
all 6544
all 6545
all 6546
spec 1041 54 1054
spec 6547 54 6548
spec 6540 54 6549
spec 6535 512 6550
spec 6531 314 6551
mp 993 6552 1060
mp 1487 6553 1535
mp 6499 6526 6554
mp 6470 6497 6555
mp 6433 6468 6556
mp 6404 6431 6557
mp 6370 6402 6558
= 6349 1221
= 6298 1545
= 6299 1548
imp 1189 6562
imp 6561 6563
= 6315 8
= 6316 11
imp 1195 6566
imp 6565 6567
all 6568
+ 477 1200
+ 6570 54
= 6571 8
+ 6571 20
= 6573 11
imp 357 6574
imp 6572 6575
all 6576
all 6577
spec 466 6349 531
spec 6578 148 6579
spec 6569 1221 6580
spec 6564 756 6581
= 6298 0
+ 730 1571
+ 470 6584
+ 728 6585
+ 51 6586
+ 6587 2395
+ 6586 2394
= 6589 1220
+ 731 1584
+ 748 6591
+ 470 6592
+ 6593 2405
= 6594 1234
+ 51 6593
+ 6596 2412
= 6597 1241
imp 6595 6598
imp 761 6599
+ 762 1600
+ 749 6601
+ 748 6602
+ 6603 2419
= 6604 8
+ 51 6603
+ 6606 2426
= 6607 807
imp 6605 6608
imp 761 6609
all 6610
+ 789 1617
+ 750 6612
+ 749 6613
+ 6614 2434
= 6615 8
+ 51 6614
+ 6617 2441
= 6618 399
imp 6616 6619
imp 812 6620
all 6621
all 6622
+ 813 1635
+ 769 6624
+ 750 6625
+ 6626 101
= 6627 8
+ 51 6626
+ 6629 847
= 6630 399
imp 6628 6631
imp 812 6632
all 6633
all 6634
all 6635
spec 863 6586 875
spec 6636 2394 6637
spec 6623 1 6638
spec 6611 1220 6639
spec 6600 0 6640
mp 761 6641 881
+ 6585 2393
= 6643 1219
+ 6592 2404
= 6645 1233
+ 51 6592
+ 6647 2475
= 6648 1310
imp 6646 6649
imp 761 6650
+ 6602 2418
= 6652 8
+ 51 6602
+ 6654 2483
= 6655 807
imp 6653 6656
imp 761 6657
all 6658
+ 6613 2433
= 6660 8
+ 51 6613
+ 6662 2492
= 6663 399
imp 6661 6664
imp 812 6665
all 6666
all 6667
+ 6625 101
= 6669 8
+ 51 6625
+ 6671 847
= 6672 399
imp 6670 6673
imp 812 6674
all 6675
all 6676
all 6677
spec 863 6585 875
spec 6678 2393 6679
spec 6668 1 6680
spec 6659 1219 6681
spec 6651 8 6682
mp 761 6683 881
+ 6584 753
= 6685 1218
+ 6591 772
= 6687 1232
+ 51 6591
+ 6689 2520
= 6690 1355
imp 6688 6691
imp 761 6692
+ 6601 799
= 6694 8
+ 51 6601
+ 6696 2528
= 6697 807
imp 6695 6698
imp 761 6699
all 6700
+ 6612 823
= 6702 8
+ 51 6612
+ 6704 2537
= 6705 399
imp 6703 6706
imp 812 6707
all 6708
all 6709
+ 6624 101
= 6711 8
+ 51 6624
+ 6713 847
= 6714 399
imp 6712 6715
imp 812 6716
all 6717
all 6718
all 6719
spec 863 6584 875
spec 6720 753 6721
spec 6710 1 6722
spec 6701 1218 6723
spec 6693 20 6724
mp 761 6725 881
+ 55 1584
+ 6727 997
= 6728 1400
imp 1748 6729
imp 993 6730
+ 55 1600
+ 6732 1006
= 6733 947
imp 1756 6734
imp 993 6735
all 6736
+ 55 1617
+ 6738 1016
= 6739 399
imp 1765 6740
imp 1012 6741
all 6742
all 6743
+ 55 1635
+ 6745 847
= 6746 399
imp 1775 6747
imp 1012 6748
all 6749
all 6750
all 6751
spec 1041 1571 1054
spec 6752 752 6753
spec 6744 54 6754
spec 6737 1217 6755
spec 6731 101 6756
mp 993 6757 1060
mp 1746 6758 1862
mp 6686 6726 6759
mp 6644 6684 6760
mp 6590 6642 6761
= 6348 6587
+ 728 6593
= 6297 6764
+ 6764 0
= 6298 6766
imp 2703 6767
imp 6765 6768
= 6314 8
= 6315 11
imp 2703 6771
imp 6770 6772
all 6773
= 6570 8
+ 6570 20
= 6776 11
imp 357 6777
imp 6775 6778
all 6779
all 6780
spec 466 6348 531
spec 6781 54 6782
spec 6774 6587 6783
spec 6769 2395 6784
= 6297 0
+ 2400 1575
+ 2399 1574
= 6788 6586
+ 2409 1587
= 6790 6593
+ 2413 1593
= 6792 6596
imp 6791 6793
imp 761 6794
+ 2423 1603
= 6796 8
+ 2427 1609
= 6798 807
imp 6797 6799
imp 761 6800
all 6801
+ 2438 1620
= 6803 8
+ 2442 1626
= 6805 399
imp 6804 6806
imp 812 6807
all 6808
all 6809
+ 813 4539
+ 769 6811
+ 750 6812
+ 6813 101
= 6814 8
+ 51 6813
+ 6816 847
= 6817 399
imp 6815 6818
imp 812 6819
all 6820
all 6821
all 6822
spec 863 2399 875
spec 6823 1574 6824
spec 6810 1 6825
spec 6802 6586 6826
spec 6795 0 6827
mp 761 6828 881
+ 2398 1573
= 6830 6585
+ 2408 1586
= 6832 6592
+ 2476 1659
= 6834 6647
imp 6833 6835
imp 761 6836
+ 2422 1602
= 6838 8
+ 2484 1667
= 6840 807
imp 6839 6841
imp 761 6842
all 6843
+ 2437 1619
= 6845 8
+ 2493 1676
= 6847 399
imp 6846 6848
imp 812 6849
all 6850
all 6851
+ 6812 101
= 6853 8
+ 51 6812
+ 6855 847
= 6856 399
imp 6854 6857
imp 812 6858
all 6859
all 6860
all 6861
spec 863 2398 875
spec 6862 1573 6863
spec 6852 1 6864
spec 6844 6585 6865
spec 6837 8 6866
mp 761 6867 881
+ 2397 1572
= 6869 6584
+ 2407 1585
= 6871 6591
+ 2521 1704
= 6873 6689
imp 6872 6874
imp 761 6875
+ 2421 1601
= 6877 8
+ 2529 1712
= 6879 807
imp 6878 6880
imp 761 6881
all 6882
+ 2436 1618
= 6884 8
+ 2538 1721
= 6886 399
imp 6885 6887
imp 812 6888
all 6889
all 6890
+ 6811 101
= 6892 8
+ 51 6811
+ 6894 847
= 6895 399
imp 6893 6896
imp 812 6897
all 6898
all 6899
all 6900
spec 863 2397 875
spec 6901 1572 6902
spec 6891 1 6903
spec 6883 6584 6904
spec 6876 20 6905
mp 761 6906 881
+ 2396 1571
= 6908 1571
+ 2406 1584
= 6910 1584
+ 2565 1749
= 6912 6727
imp 6911 6913
imp 993 6914
+ 2420 1600
= 6916 8
+ 2572 1757
= 6918 947
imp 6917 6919
imp 993 6920
all 6921
+ 2435 1617
= 6923 8
+ 2580 1766
= 6925 399
imp 6924 6926
imp 1012 6927
all 6928
all 6929
+ 55 4539
+ 6931 847
= 6932 399
imp 4667 6933
imp 1012 6934
all 6935
all 6936
all 6937
spec 1041 2396 1054
spec 6938 1571 6939
spec 6930 54 6940
spec 6922 1571 6941
spec 6915 101 6942
mp 993 6943 1060
+ 1898 1570
= 6945 1570
+ 1911 1583
= 6947 1583
+ 2607 1794
= 6949 1794
imp 6948 6950
imp 932 6951
+ 1928 1599
= 6953 8
+ 2614 1801
= 6955 947
imp 6954 6956
imp 932 6957
all 6958
+ 1946 1616
= 6960 8
+ 2622 1809
= 6962 399
imp 6961 6963
imp 952 6964
all 6965
all 6966
+ 4707 966
= 6968 399
imp 4706 6969
imp 952 6970
all 6971
all 6972
all 6973
spec 981 1898 982
spec 6974 1570 6975
spec 6967 54 6976
spec 6959 1570 6977
spec 6952 116 6978
mp 932 6979 988
+ 2159 1832
= 6981 1832
imp 761 6982
imp 932 6983
= 6981 947
imp 2164 6985
imp 932 6986
all 6987
= 6981 399
imp 2164 6989
imp 952 6990
all 6991
all 6992
+ 2159 966
= 6994 399
imp 1847 6995
imp 952 6996
all 6997
all 6998
all 6999
spec 981 1 982
spec 7000 1 7001
spec 6993 54 7002
spec 6988 1 7003
spec 6984 314 7004
mp 932 7005 988
mp 761 7006 881
mp 6946 6980 7007
mp 6909 6944 7008
mp 6870 6907 7009
mp 6831 6868 7010
mp 6789 6829 7011
= 116 2769
+ 2769 0
= 6297 7014
imp 1892 7015
imp 7013 7016
= 314 8
= 677 0
= 6314 11
imp 7019 7020
imp 7018 7021
all 7022
= 477 8
+ 477 20
= 7025 11
imp 357 7026
imp 7024 7027
all 7028
all 7029
spec 466 101 531
spec 7030 715 7031
spec 7023 2400 7032
spec 7017 1575 7033
mp 2678 7034 2845
mp 1868 7035 2389
subst 6786 6787 6587 7012 7036
mp 6763 6785 7037
mp 2679 7038 2767
subst 6583 6588 1221 6762 7039
mp 6560 6582 7040
mp 1185 7041 3245
subst 6367 6368 6365 6559 7042
refl 6350
law 7044
subst 6366 6350 6365 7043 7045
+ 6365 4504
+ 6364 4503
= 7048 6364
+ 6376 4509
= 7050 6376
+ 6379 4512
= 7052 6379
imp 7051 7053
imp 761 7054
+ 813 512
+ 789 7056
+ 762 7057
+ 731 7058
+ 748 7059
+ 7060 4518
= 7061 8
+ 51 7060
+ 7063 4521
= 7064 807
imp 7062 7065
imp 761 7066
all 7067
+ 836 512
+ 813 7069
+ 789 7070
+ 762 7071
+ 749 7072
+ 7073 4528
= 7074 8
+ 51 7073
+ 7076 4531
= 7077 399
imp 7075 7078
imp 812 7079
all 7080
all 7081
+ 1284 512
+ 836 7083
+ 813 7084
+ 789 7085
+ 750 7086
+ 7087 101
= 7088 8
+ 51 7087
+ 7090 847
= 7091 399
imp 7089 7092
imp 812 7093
all 7094
all 7095
all 7096
spec 863 6364 875
spec 7097 4503 7098
spec 7082 1 7099
spec 7068 6364 7100
spec 7055 0 7101
mp 761 7102 881
+ 6363 4502
= 7104 6363
+ 6375 4508
= 7106 6375
+ 6408 4563
= 7108 6408
imp 7107 7109
imp 761 7110
+ 7059 4517
= 7112 8
+ 51 7059
+ 7114 4570
= 7115 807
imp 7113 7116
imp 761 7117
all 7118
+ 7072 4527
= 7120 8
+ 51 7072
+ 7122 4578
= 7123 399
imp 7121 7124
imp 812 7125
all 7126
all 7127
+ 7086 101
= 7129 8
+ 51 7086
+ 7131 847
= 7132 399
imp 7130 7133
imp 812 7134
all 7135
all 7136
all 7137
spec 863 6363 875
spec 7138 4502 7139
spec 7128 1 7140
spec 7119 6363 7141
spec 7111 8 7142
mp 761 7143 881
+ 6362 3016
= 7145 6362
+ 6374 3023
= 7147 6374
+ 6437 4605
= 7149 6437
imp 7148 7150
imp 993 7151
+ 7058 3033
= 7153 8
+ 55 7058
+ 7155 4612
= 7156 947
imp 7154 7157
imp 993 7158
all 7159
+ 7071 3044
= 7161 8
+ 55 7071
+ 7163 4620
= 7164 399
imp 7162 7165
imp 1012 7166
all 7167
all 7168
+ 7085 101
= 7170 8
+ 55 7085
+ 7172 847
= 7173 399
imp 7171 7174
imp 1012 7175
all 7176
all 7177
all 7178
spec 1041 6362 1054
spec 7179 3016 7180
spec 7169 54 7181
spec 7160 6362 7182
spec 7152 20 7183
mp 993 7184 1060
+ 6361 2396
= 7186 6361
+ 6373 2406
= 7188 6373
+ 6474 3131
= 7190 6474
imp 7189 7191
imp 993 7192
+ 7057 2420
= 7194 8
+ 55 7057
+ 7196 3136
= 7197 947
imp 7195 7198
imp 993 7199
all 7200
+ 7070 2435
= 7202 8
+ 55 7070
+ 7204 3142
= 7205 399
imp 7203 7206
imp 1012 7207
all 7208
all 7209
+ 7084 101
= 7211 8
+ 55 7084
+ 7213 847
= 7214 399
imp 7212 7215
imp 1012 7216
all 7217
all 7218
all 7219
spec 1041 6361 1054
spec 7220 2396 7221
spec 7210 54 7222
spec 7201 6361 7223
spec 7193 101 7224
mp 993 7225 1060
+ 6360 1898
= 7227 6360
+ 6372 1911
= 7229 6372
+ 6503 2607
= 7231 6503
imp 7230 7232
imp 993 7233
+ 7056 1928
= 7235 8
+ 55 7056
+ 7237 2614
= 7238 947
imp 7236 7239
imp 993 7240
all 7241
+ 7069 1946
= 7243 8
+ 55 7069
+ 7245 2622
= 7246 399
imp 7244 7247
imp 1012 7248
all 7249
all 7250
+ 7083 101
= 7252 8
+ 55 7083
+ 7254 847
= 7255 399
imp 7253 7256
imp 1012 7257
all 7258
all 7259
all 7260
spec 1041 6360 1054
spec 7261 1898 7262
spec 7251 54 7263
spec 7242 6360 7264
spec 7234 116 7265
mp 993 7266 1060
+ 6528 2159
= 7268 6528
imp 1111 7269
imp 993 7270
= 7268 947
imp 3980 7272
imp 993 7273
all 7274
= 7268 399
imp 3980 7276
imp 1012 7277
all 7278
all 7279
+ 6528 847
= 7281 399
imp 1133 7282
imp 1012 7283
all 7284
all 7285
all 7286
spec 1041 512 1054
spec 7287 1 7288
spec 7280 54 7289
spec 7275 512 7290
spec 7271 314 7291
mp 993 7292 1060
mp 1111 7293 1168
mp 7228 7267 7294
mp 7187 7226 7295
mp 7146 7185 7296
mp 7105 7144 7297
mp 7049 7103 7298
= 6351 6365
+ 728 6376
= 6287 7301
+ 7301 0
= 6358 7303
imp 4775 7304
imp 7302 7305
= 6312 8
+ 6312 1
= 7308 11
imp 4775 7309
imp 7307 7310
all 7311
= 6335 8
+ 6335 20
= 7314 11
imp 357 7315
imp 7313 7316
all 7317
all 7318
spec 466 6351 531
spec 7319 1 7320
spec 7312 6365 7321
spec 7306 4504 7322
= 6287 0
+ 54 6295
+ 54 6286
= 7326 0
+ 729 1218
+ 728 7328
+ 51 7329
+ 2395 7330
+ 2394 7329
= 7332 6364
+ 730 1232
+ 470 7334
+ 2405 7335
= 7336 6376
+ 51 7335
+ 2412 7338
= 7339 6379
imp 7337 7340
imp 761 7341
+ 731 1249
+ 748 7343
+ 2419 7344
= 7345 8
+ 51 7344
+ 2426 7347
= 7348 807
imp 7346 7349
imp 761 7350
all 7351
+ 762 1267
+ 749 7353
+ 2434 7354
= 7355 8
+ 51 7354
+ 2441 7357
= 7358 399
imp 7356 7359
imp 812 7360
all 7361
all 7362
spec 2464 7329 2465
spec 7363 1 7364
spec 7352 6364 7365
spec 7342 0 7366
mp 761 7367 881
+ 2393 7328
= 7369 6363
+ 2404 7334
= 7371 6375
+ 51 7334
+ 2475 7373
= 7374 6408
imp 7372 7375
imp 761 7376
+ 2418 7343
= 7378 8
+ 51 7343
+ 2483 7380
= 7381 807
imp 7379 7382
imp 761 7383
all 7384
+ 2433 7353
= 7386 8
+ 51 7353
+ 2492 7388
= 7389 399
imp 7387 7390
imp 812 7391
all 7392
all 7393
spec 2509 7328 2510
spec 7394 1 7395
spec 7385 6363 7396
spec 7377 8 7397
mp 761 7398 881
+ 753 1218
= 7400 6362
+ 772 1232
= 7402 6374
+ 55 1232
+ 2520 7404
= 7405 6437
imp 7403 7406
imp 932 7407
+ 799 1249
= 7409 8
+ 55 1249
+ 2528 7411
= 7412 947
imp 7410 7413
imp 932 7414
all 7415
+ 823 1267
= 7417 8
+ 55 1267
+ 2537 7419
= 7420 399
imp 7418 7421
imp 952 7422
all 7423
all 7424
spec 3124 1218 3125
spec 7425 54 7426
spec 7416 6362 7427
spec 7408 20 7428
mp 932 7429 988
+ 752 1217
= 7431 6361
+ 771 1231
= 7433 6373
+ 997 1400
= 7435 6474
imp 7434 7436
imp 932 7437
+ 798 1248
= 7439 8
+ 1006 1408
= 7441 947
imp 7440 7442
imp 932 7443
all 7444
+ 822 1266
= 7446 8
+ 1016 1417
= 7448 399
imp 7447 7449
imp 952 7450
all 7451
all 7452
spec 2596 1217 2597
spec 7453 54 7454
spec 7445 6361 7455
spec 7438 101 7456
mp 932 7457 988
+ 751 1216
= 7459 6360
+ 770 1230
= 7461 6372
+ 1067 1445
= 7463 6503
imp 7462 7464
imp 932 7465
+ 797 1247
= 7467 8
+ 1076 1453
= 7469 947
imp 7468 7470
imp 932 7471
all 7472
+ 821 1265
= 7474 8
+ 1085 1462
= 7476 399
imp 7475 7477
imp 952 7478
all 7479
all 7480
spec 3688 1216 3689
spec 7481 54 7482
spec 7473 6360 7483
spec 7466 116 7484
mp 932 7485 988
+ 1114 1488
= 7487 6528
imp 1487 7488
imp 932 7489
= 7487 947
imp 1493 7491
imp 932 7492
all 7493
= 7487 399
imp 1493 7495
imp 952 7496
all 7497
all 7498
+ 1114 966
= 7500 399
imp 1505 7501
imp 952 7502
all 7503
all 7504
all 7505
spec 981 54 982
spec 7506 54 7507
spec 7499 54 7508
spec 7494 512 7509
spec 7490 314 7510
mp 932 7511 988
mp 1487 7512 1535
mp 7460 7486 7513
mp 7432 7458 7514
mp 7401 7430 7515
mp 7370 7399 7516
mp 7333 7368 7517
= 6295 7330
= 6286 0
= 7326 2683
imp 7520 7521
imp 2681 7522
= 6311 0
+ 54 6311
= 7525 11
imp 7524 7526
imp 2687 7527
all 7528
spec 2697 6295 2698
spec 7529 2395 7530
spec 7523 7330 7531
mp 2679 7532 2767
+ 5297 2400
+ 5296 2399
= 7535 7329
+ 5303 2409
= 7537 7335
+ 5306 2413
= 7539 7338
imp 7538 7540
imp 761 7541
+ 5313 2423
= 7543 8
+ 5316 2427
= 7545 807
imp 7544 7546
imp 761 7547
all 7548
+ 5324 2438
= 7550 8
+ 5327 2442
= 7552 399
imp 7551 7553
imp 812 7554
all 7555
all 7556
spec 5346 2399 5347
spec 7557 1 7558
spec 7549 7329 7559
spec 7542 0 7560
mp 761 7561 881
+ 5295 2398
= 7563 7328
+ 5302 2408
= 7565 7334
+ 5357 2476
= 7567 7373
imp 7566 7568
imp 761 7569
+ 5312 2422
= 7571 8
+ 5364 2484
= 7573 807
imp 7572 7574
imp 761 7575
all 7576
+ 5323 2437
= 7578 8
+ 5372 2493
= 7580 399
imp 7579 7581
imp 812 7582
all 7583
all 7584
spec 5388 2398 5389
spec 7585 1 7586
spec 7577 7328 7587
spec 7570 8 7588
mp 761 7589 881
+ 5294 2397
= 7591 1218
+ 5301 2407
= 7593 1232
+ 5399 2521
= 7595 7404
imp 7594 7596
imp 993 7597
+ 5311 2421
= 7599 8
+ 5406 2529
= 7601 947
imp 7600 7602
imp 993 7603
all 7604
+ 5322 2436
= 7606 8
+ 5414 2538
= 7608 399
imp 7607 7609
imp 1012 7610
all 7611
all 7612
spec 5430 2397 5431
spec 7613 54 7614
spec 7605 1218 7615
spec 7598 20 7616
mp 993 7617 1060
+ 1217 2396
= 7619 1217
+ 1231 2406
= 7621 1231
+ 5437 2565
= 7623 1400
imp 7622 7624
imp 932 7625
+ 1248 2420
= 7627 8
+ 5442 2572
= 7629 947
imp 7628 7630
imp 932 7631
all 7632
+ 1266 2435
= 7634 8
+ 5448 2580
= 7636 399
imp 7635 7637
imp 952 7638
all 7639
all 7640
+ 5455 966
= 7642 399
imp 1426 7643
imp 952 7644
all 7645
all 7646
all 7647
spec 981 1217 982
spec 7648 2396 7649
spec 7641 54 7650
spec 7633 1217 7651
spec 7626 101 7652
mp 932 7653 988
+ 1216 1898
= 7655 1216
+ 1230 1911
= 7657 1230
+ 1445 2607
= 7659 1445
imp 7658 7660
imp 993 7661
+ 1247 1928
= 7663 8
+ 1453 2614
= 7665 947
imp 7664 7666
imp 993 7667
all 7668
+ 1265 1946
= 7670 8
+ 1462 2622
= 7672 399
imp 7671 7673
imp 1012 7674
all 7675
all 7676
spec 1479 1898 1480
spec 7677 54 7678
spec 7669 1216 7679
spec 7662 116 7680
mp 993 7681 1060
+ 1488 2159
= 7683 1488
imp 993 7684
imp 993 7685
= 7683 947
imp 2649 7687
imp 993 7688
all 7689
= 7683 399
imp 2649 7691
imp 1012 7692
all 7693
all 7694
spec 6547 1 6548
spec 7695 54 7696
spec 7690 54 7697
spec 7686 314 7698
mp 993 7699 1060
mp 993 7700 1060
mp 7656 7682 7701
mp 7620 7654 7702
mp 7592 7618 7703
mp 7564 7590 7704
mp 7536 7562 7705
= 6294 5297
= 6285 5474
= 6286 5476
imp 623 7709
imp 7708 7710
= 6310 8
= 6311 11
imp 4010 7713
imp 7712 7714
all 7715
= 6333 8
+ 6333 20
= 7718 11
imp 357 7719
imp 7717 7720
all 7721
all 7722
spec 466 6294 531
spec 7723 589 7724
spec 7716 5297 7725
spec 7711 2400 7726
= 6285 0
+ 470 5294
+ 728 7729
+ 51 7730
+ 7731 3019
+ 7730 3018
= 7733 5296
+ 748 5301
+ 470 7735
+ 7736 3025
= 7737 5303
+ 51 7736
+ 7739 3028
= 7740 5306
imp 7738 7741
imp 761 7742
+ 749 5311
+ 748 7744
+ 7745 3035
= 7746 8
+ 51 7745
+ 7748 3038
= 7749 807
imp 7747 7750
imp 761 7751
all 7752
+ 750 5322
+ 749 7754
+ 7755 3046
= 7756 8
+ 51 7755
+ 7758 3049
= 7759 399
imp 7757 7760
imp 812 7761
all 7762
all 7763
+ 769 5334
+ 750 7765
+ 7766 101
= 7767 8
+ 51 7766
+ 7769 847
= 7770 399
imp 7768 7771
imp 812 7772
all 7773
all 7774
all 7775
spec 863 7730 875
spec 7776 3018 7777
spec 7764 1 7778
spec 7753 5296 7779
spec 7743 0 7780
mp 761 7781 881
+ 7729 3017
= 7783 5295
+ 7735 3024
= 7785 5302
+ 51 7735
+ 7787 3065
= 7788 5357
imp 7786 7789
imp 761 7790
+ 7744 3034
= 7792 8
+ 51 7744
+ 7794 3072
= 7795 807
imp 7793 7796
imp 761 7797
all 7798
+ 7754 3045
= 7800 8
+ 51 7754
+ 7802 3080
= 7803 399
imp 7801 7804
imp 812 7805
all 7806
all 7807
+ 7765 101
= 7809 8
+ 51 7765
+ 7811 847
= 7812 399
imp 7810 7813
imp 812 7814
all 7815
all 7816
all 7817
spec 863 7729 875
spec 7818 3017 7819
spec 7808 1 7820
spec 7799 5295 7821
spec 7791 8 7822
mp 761 7823 881
+ 5294 3016
= 7825 5294
+ 5301 3023
= 7827 5301
+ 51 5301
+ 7829 3096
= 7830 5399
imp 7828 7831
imp 932 7832
+ 5311 3033
= 7834 8
+ 51 5311
+ 7836 3103
= 7837 947
imp 7835 7838
imp 932 7839
all 7840
+ 5322 3044
= 7842 8
+ 51 5322
+ 7844 3111
= 7845 399
imp 7843 7846
imp 952 7847
all 7848
all 7849
+ 51 5334
+ 7851 966
= 7852 399
imp 5422 7853
imp 952 7854
all 7855
all 7856
all 7857
spec 981 5294 982
spec 7858 3016 7859
spec 7850 54 7860
spec 7841 5294 7861
spec 7833 20 7862
mp 932 7863 988
+ 5437 3131
= 7865 5437
imp 7622 7866
imp 761 7867
+ 5442 3136
= 7869 807
imp 7628 7870
imp 761 7871
all 7872
+ 5448 3142
= 7874 399
imp 7635 7875
imp 812 7876
all 7877
all 7878
spec 5462 2396 5463
spec 7879 1 7880
spec 7873 1217 7881
spec 7868 101 7882
mp 761 7883 881
mp 7620 7884 7702
mp 7826 7864 7885
mp 7784 7824 7886
mp 7734 7782 7887
= 6293 7731
+ 728 7736
= 6284 7890
+ 7890 0
= 6285 7892
imp 3167 7893
imp 7891 7894
= 6309 8
= 6310 11
imp 2682 7897
imp 7896 7898
all 7899
= 6332 8
+ 6332 20
= 7902 11
imp 357 7903
imp 7901 7904
all 7905
all 7906
spec 466 6293 531
spec 7907 20 7908
spec 7900 7731 7909
spec 7895 3019 7910
= 6284 0
+ 1903 1226
+ 1902 1225
= 7914 7730
+ 1915 1238
= 7916 7736
+ 1919 1242
= 7918 7739
imp 7917 7919
imp 761 7920
+ 1932 1255
= 7922 8
+ 1936 1259
= 7924 807
imp 7923 7925
imp 761 7926
all 7927
+ 1950 1273
= 7929 8
+ 1954 1277
= 7931 399
imp 7930 7932
imp 812 7933
all 7934
all 7935
+ 836 4538
+ 796 7937
+ 769 7938
+ 750 7939
+ 7940 101
= 7941 8
+ 51 7940
+ 7943 847
= 7944 399
imp 7942 7945
imp 812 7946
all 7947
all 7948
all 7949
spec 863 1902 875
spec 7950 1225 7951
spec 7936 1 7952
spec 7928 7730 7953
spec 7921 0 7954
mp 761 7955 881
+ 1901 1224
= 7957 7729
+ 1914 1237
= 7959 7735
+ 1986 1311
= 7961 7787
imp 7960 7962
imp 761 7963
+ 1931 1254
= 7965 8
+ 1994 1319
= 7967 807
imp 7966 7968
imp 761 7969
all 7970
+ 1949 1272
= 7972 8
+ 2003 1328
= 7974 399
imp 7973 7975
imp 812 7976
all 7977
all 7978
+ 7939 101
= 7980 8
+ 51 7939
+ 7982 847
= 7983 399
imp 7981 7984
imp 812 7985
all 7986
all 7987
all 7988
spec 863 1901 875
spec 7989 1224 7990
spec 7979 1 7991
spec 7971 7729 7992
spec 7964 8 7993
mp 761 7994 881
+ 1900 1223
= 7996 5294
+ 1913 1236
= 7998 5301
+ 2031 1356
= 8000 7829
imp 7999 8001
imp 761 8002
+ 1930 1253
= 8004 8
+ 2039 1364
= 8006 807
imp 8005 8007
imp 761 8008
all 8009
+ 1948 1271
= 8011 8
+ 2048 1373
= 8013 399
imp 8012 8014
imp 812 8015
all 8016
all 8017
+ 7938 101
= 8019 8
+ 51 7938
+ 8021 847
= 8022 399
imp 8020 8023
imp 812 8024
all 8025
all 8026
all 8027
spec 863 1900 875
spec 8028 1223 8029
spec 8018 1 8030
spec 8010 5294 8031
spec 8003 20 8032
mp 761 8033 881
+ 1899 1222
= 8035 1217
+ 1912 1235
= 8037 1231
+ 2076 1401
= 8039 5437
imp 8038 8040
imp 761 8041
+ 1929 1252
= 8043 8
+ 2084 1409
= 8045 807
imp 8044 8046
imp 761 8047
all 8048
+ 1947 1270
= 8050 8
+ 2093 1418
= 8052 399
imp 8051 8053
imp 812 8054
all 8055
all 8056
+ 7937 101
= 8058 8
+ 51 7937
+ 8060 847
= 8061 399
imp 8059 8062
imp 812 8063
all 8064
all 8065
all 8066
spec 863 1899 875
spec 8067 1222 8068
spec 8057 1 8069
spec 8049 1217 8070
spec 8042 101 8071
mp 761 8072 881
+ 1898 1216
= 8074 1216
+ 1911 1230
= 8076 1230
+ 2121 1446
= 8078 1445
imp 8077 8079
imp 993 8080
+ 1928 1247
= 8082 8
+ 2129 1454
= 8084 947
imp 8083 8085
imp 993 8086
all 8087
+ 1946 1265
= 8089 8
+ 2138 1463
= 8091 399
imp 8090 8092
imp 1012 8093
all 8094
all 8095
+ 55 4538
+ 8097 847
= 8098 399
imp 4706 8099
imp 1012 8100
all 8101
all 8102
all 8103
spec 1041 1898 1054
spec 8104 1216 8105
spec 8096 54 8106
spec 8088 1216 8107
spec 8081 116 8108
mp 993 8109 1060
+ 2159 1488
= 8111 1488
imp 932 8112
imp 932 8113
= 8111 947
imp 1837 8115
imp 932 8116
all 8117
= 8111 399
imp 1837 8119
imp 952 8120
all 8121
all 8122
spec 7000 54 7001
spec 8123 54 8124
spec 8118 54 8125
spec 8114 314 8126
mp 932 8127 988
mp 932 8128 988
mp 8075 8110 8129
mp 8036 8073 8130
mp 7997 8034 8131
mp 7958 7995 8132
mp 7915 7956 8133
= 314 2300
+ 2300 0
= 6284 8136
imp 1547 8137
imp 8135 8138
= 6309 11
imp 1553 8140
imp 7024 8141
all 8142
+ 670 20
= 8144 11
imp 357 8145
imp 2194 8146
all 8147
all 8148
spec 466 116 531
spec 8149 583 8150
spec 8143 1903 8151
spec 8139 1226 8152
mp 2185 8153 2387
mp 1543 8154 3011
subst 7912 7913 7731 8134 8155
mp 7889 7911 8156
mp 3166 8157 3241
subst 7728 7732 5297 7888 8158
mp 7707 7727 8159
mp 4001 8160 4815
subst 7520 7534 7330 7706 8161
mp 7519 7533 8162
subst 7327 7331 6365 7518 8163
spec 468 6295 531
subst 7324 7325 6365 8164 8165
mp 7300 7323 8166
mp 4753 8167 4812
subst 6359 7047 6365 7299 8168
subst 6359 6365 6350 7046 8169
mp 6356 6357 8170
intro 8171
mp 6308 6354 8172
+ 6298 0
= 8174 6285
imp 8175 83
all 8176
imp 8177 83
+ 6315 0
= 8179 6310
imp 8180 83
all 8181
imp 8182 83
+ 6310 8
= 6321 8184
imp 8185 83
all 8186
imp 8187 83
imp 636 8188
imp 8183 8189
+ 6571 0
= 8191 6333
imp 8192 83
all 8193
imp 8194 83
+ 6573 0
+ 6333 8
= 8196 8197
imp 8198 83
all 8199
imp 8200 83
imp 97 8201
imp 8195 8202
all 8203
+ 670 4860
+ 8205 54
+ 8206 0
= 8207 101
imp 8208 83
all 8209
imp 8210 83
+ 8206 20
+ 8212 0
= 8213 124
imp 8214 83
all 8215
imp 8216 83
imp 97 8217
imp 8211 8218
all 8219
all 8220
spec 133 6349 531
spec 8221 6294 8222
spec 8204 148 8223
spec 8190 589 8224
+ 6297 0
= 8226 6284
imp 8227 83
all 8228
imp 8229 83
+ 6314 0
= 8231 6309
imp 8232 83
all 8233
imp 8234 83
+ 6309 8
= 8179 8236
imp 8237 83
all 8238
imp 8239 83
imp 217 8240
imp 8235 8241
+ 6570 0
= 8243 6332
imp 8244 83
all 8245
imp 8246 83
+ 6776 0
+ 6332 8
= 8248 8249
imp 8250 83
all 8251
imp 8252 83
imp 97 8253
imp 8247 8254
all 8255
+ 8205 0
= 8257 101
imp 8258 83
all 8259
imp 8260 83
+ 8205 20
+ 8262 0
= 8263 124
imp 8264 83
all 8265
imp 8266 83
imp 97 8267
imp 8261 8268
all 8269
all 8270
spec 133 6348 531
spec 8271 6293 8272
spec 8256 54 8273
spec 8242 20 8274
= 117 314
imp 8276 83
all 8277
imp 8278 83
= 2325 477
imp 8280 83
all 8281
imp 8282 83
+ 477 8
= 8231 8284
imp 8285 83
all 8286
imp 8287 83
imp 5001 8288
imp 8283 8289
+ 477 0
= 8291 670
imp 8292 83
all 8293
imp 8294 83
+ 7025 0
+ 670 8
= 8296 8297
imp 8298 83
all 8299
imp 8300 83
imp 97 8301
imp 8295 8302
all 8303
+ 670 0
= 8305 101
imp 8306 83
all 8307
imp 8308 83
+ 8144 0
= 8310 124
imp 8311 83
all 8312
imp 8313 83
imp 97 8314
imp 8309 8315
all 8316
all 8317
spec 133 101 531
spec 8318 116 8319
spec 8304 715 8320
spec 8290 583 8321
mp 8279 8322 531
mp 4947 8323 5005
mp 8230 8275 8324
= 54 20
imp 2703 217
spec 99 54 531
spec 8327 20 8328
refl 20
law 8330
subst 369 20 54 531 8331
mp 8326 8329 8332
mp 268 8325 8333
mp 8178 8225 8334
mp 631 8335 531
mp 6304 8173 8336
mp 6292 6296 8337
intro 8338
mp 632 644 8339
mp 612 627 8340
+ 54 478
+ 8342 116
+ 8343 101
s 8344
+ 8345 0
= 8346 8344
imp 8347 83
all 8348
imp 8349 83
+ 54 715
+ 8351 101
+ 8352 20
spec 161 8353 531
+ 101 592
+ 8355 314
+ 8356 5017
+ 8357 0
= 8358 8344
imp 8359 83
all 8360
imp 8361 83
= 8346 8357
imp 8363 83
all 8364
imp 8365 83
+ 54 677
+ 8367 314
+ 8368 116
s 8369
+ 8370 0
+ 116 671
+ 8372 477
+ 8373 5024
= 8371 8374
imp 8375 83
all 8376
imp 8377 83
+ 8374 0
= 8379 8
imp 8380 83
all 8381
imp 8382 83
= 8371 8
imp 8384 83
all 8385
imp 8386 83
imp 8383 8387
imp 8378 8388
+ 54 1200
+ 8390 477
+ 8391 314
s 8392
+ 8393 0
= 8394 20
imp 8395 83
all 8396
imp 8397 83
= 8394 8
imp 8399 83
all 8400
imp 8401 83
imp 97 8402
imp 8398 8403
all 8404
+ 20 583
+ 8406 116
+ 8407 5092
s 8353
spec 114 8409 531
spec 8405 8408 8410
spec 8389 8353 8411
+ 8409 1
= 8413 8408
spec 8364 1 531
+ 8345 1
= 8416 0
= 0 8357
= 8357 0
+ 5297 1579
+ 5296 1578
= 8421 6364
+ 5303 1590
= 8423 6376
+ 5306 1594
= 8425 6379
imp 8424 8426
imp 761 8427
+ 5313 1606
= 8429 8
+ 5316 1610
= 8431 807
imp 8430 8432
imp 761 8433
all 8434
+ 5324 1623
= 8436 8
+ 5327 1627
= 8438 399
imp 8437 8439
imp 812 8440
all 8441
all 8442
spec 5346 1578 5347
spec 8443 1 8444
spec 8435 6364 8445
spec 8428 0 8446
mp 761 8447 881
+ 5295 1577
= 8449 6363
+ 5302 1589
= 8451 6375
+ 5357 1660
= 8453 6408
imp 8452 8454
imp 761 8455
+ 5312 1605
= 8457 8
+ 5364 1668
= 8459 807
imp 8458 8460
imp 761 8461
all 8462
+ 5323 1622
= 8464 8
+ 5372 1677
= 8466 399
imp 8465 8467
imp 812 8468
all 8469
all 8470
spec 5388 1577 5389
spec 8471 1 8472
spec 8463 6363 8473
spec 8456 8 8474
mp 761 8475 881
+ 5294 1576
= 8477 6362
+ 5301 1588
= 8479 6374
+ 5399 1705
= 8481 6437
imp 8480 8482
imp 993 8483
+ 5311 1604
= 8485 8
+ 5406 1713
= 8487 947
imp 8486 8488
imp 993 8489
all 8490
+ 5322 1621
= 8492 8
+ 5414 1722
= 8494 399
imp 8493 8495
imp 1012 8496
all 8497
all 8498
spec 5430 1576 5431
spec 8499 54 8500
spec 8491 6362 8501
spec 8484 20 8502
mp 993 8503 1060
+ 5437 1750
= 8505 6474
imp 6472 8506
imp 932 8507
+ 5442 1758
= 8509 947
imp 6479 8510
imp 932 8511
all 8512
+ 5448 1767
= 8514 399
imp 6486 8515
imp 952 8516
all 8517
all 8518
spec 7648 752 7649
spec 8519 54 8520
spec 8513 6361 8521
spec 8508 101 8522
mp 932 8523 988
mp 6470 8524 6555
mp 8478 8504 8525
mp 8450 8476 8526
mp 8422 8448 8527
= 8407 5297
= 8356 5474
= 8357 5476
imp 5269 8531
imp 8530 8532
= 8373 8
= 8374 11
imp 5275 8535
imp 8534 8536
all 8537
+ 314 697
+ 8539 670
= 8540 8
+ 8540 20
= 8542 11
imp 357 8543
imp 8541 8544
all 8545
all 8546
spec 466 8407 531
spec 8547 5092 8548
spec 8538 5297 8549
spec 8533 1579 8550
= 8356 0
+ 729 1223
+ 728 8553
+ 51 8554
+ 8555 1903
+ 8554 1902
= 8557 5296
+ 730 1236
+ 470 8559
+ 8560 1915
= 8561 5303
+ 51 8560
+ 8563 1919
= 8564 5306
imp 8562 8565
imp 761 8566
+ 731 1253
+ 748 8568
+ 8569 1932
= 8570 8
+ 51 8569
+ 8572 1936
= 8573 807
imp 8571 8574
imp 761 8575
all 8576
+ 762 1271
+ 749 8578
+ 8579 1950
= 8580 8
+ 51 8579
+ 8582 1954
= 8583 399
imp 8581 8584
imp 812 8585
all 8586
all 8587
+ 789 4303
+ 750 8589
+ 8590 101
= 8591 8
+ 51 8590
+ 8593 847
= 8594 399
imp 8592 8595
imp 812 8596
all 8597
all 8598
all 8599
spec 863 8554 875
spec 8600 1902 8601
spec 8588 1 8602
spec 8577 5296 8603
spec 8567 0 8604
mp 761 8605 881
+ 8553 1901
= 8607 5295
+ 8559 1914
= 8609 5302
+ 51 8559
+ 8611 1986
= 8612 5357
imp 8610 8613
imp 761 8614
+ 8568 1931
= 8616 8
+ 51 8568
+ 8618 1994
= 8619 807
imp 8617 8620
imp 761 8621
all 8622
+ 8578 1949
= 8624 8
+ 51 8578
+ 8626 2003
= 8627 399
imp 8625 8628
imp 812 8629
all 8630
all 8631
+ 8589 101
= 8633 8
+ 51 8589
+ 8635 847
= 8636 399
imp 8634 8637
imp 812 8638
all 8639
all 8640
all 8641
spec 863 8553 875
spec 8642 1901 8643
spec 8632 1 8644
spec 8623 5295 8645
spec 8615 8 8646
mp 761 8647 881
+ 1223 1900
= 8649 5294
+ 1236 1913
= 8651 5301
+ 55 1236
+ 8653 2031
= 8654 5399
imp 8652 8655
imp 993 8656
+ 1253 1930
= 8658 8
+ 55 1253
+ 8660 2039
= 8661 947
imp 8659 8662
imp 993 8663
all 8664
+ 1271 1948
= 8666 8
+ 55 1271
+ 8668 2048
= 8669 399
imp 8667 8670
imp 1012 8671
all 8672
all 8673
+ 55 4303
+ 8675 847
= 8676 399
imp 4385 8677
imp 1012 8678
all 8679
all 8680
all 8681
spec 1041 1223 1054
spec 8682 1900 8683
spec 8674 54 8684
spec 8665 5294 8685
spec 8657 20 8686
mp 993 8687 1060
+ 1222 1899
= 8689 1217
+ 1235 1912
= 8691 1231
+ 1401 2076
= 8693 5437
imp 8692 8694
imp 761 8695
+ 1252 1929
= 8697 8
+ 1409 2084
= 8699 807
imp 8698 8700
imp 761 8701
all 8702
+ 1270 1947
= 8704 8
+ 1418 2093
= 8706 399
imp 8705 8707
imp 812 8708
all 8709
all 8710
spec 4432 1899 4433
spec 8711 1 8712
spec 8703 1217 8713
spec 8696 101 8714
mp 761 8715 881
+ 1446 2121
= 8717 1445
imp 7658 8718
imp 932 8719
+ 1454 2129
= 8721 947
imp 7664 8722
imp 932 8723
all 8724
+ 1463 2138
= 8726 399
imp 7671 8727
imp 952 8728
all 8729
all 8730
+ 4454 966
= 8732 399
imp 1471 8733
imp 952 8734
all 8735
all 8736
all 8737
spec 981 1216 982
spec 8738 1898 8739
spec 8731 54 8740
spec 8725 1216 8741
spec 8720 116 8742
mp 932 8743 988
mp 7656 8744 7701
mp 8690 8716 8745
mp 8650 8688 8746
mp 8608 8648 8747
mp 8558 8606 8748
= 8406 8555
+ 728 8560
= 8355 8751
+ 8751 0
= 8356 8753
imp 2189 8754
imp 8752 8755
= 8372 8
= 8373 11
imp 2195 8758
imp 8757 8759
all 8760
= 8539 8
+ 8539 20
= 8763 11
imp 357 8764
imp 8762 8765
all 8766
all 8767
spec 466 8406 531
spec 8768 116 8769
spec 8761 8555 8770
spec 8756 1903 8771
= 8355 0
+ 3019 1226
+ 3018 1225
= 8775 8554
+ 3025 1238
= 8777 8560
+ 3028 1242
= 8779 8563
imp 8778 8780
imp 761 8781
+ 3035 1255
= 8783 8
+ 3038 1259
= 8785 807
imp 8784 8786
imp 761 8787
all 8788
+ 3046 1273
= 8790 8
+ 3049 1277
= 8792 399
imp 8791 8793
imp 812 8794
all 8795
all 8796
+ 789 4540
+ 750 8798
+ 8799 101
= 8800 8
+ 51 8799
+ 8802 847
= 8803 399
imp 8801 8804
imp 812 8805
all 8806
all 8807
all 8808
spec 863 3018 875
spec 8809 1225 8810
spec 8797 1 8811
spec 8789 8554 8812
spec 8782 0 8813
mp 761 8814 881
+ 3017 1224
= 8816 8553
+ 3024 1237
= 8818 8559
+ 3065 1311
= 8820 8611
imp 8819 8821
imp 761 8822
+ 3034 1254
= 8824 8
+ 3072 1319
= 8826 807
imp 8825 8827
imp 761 8828
all 8829
+ 3045 1272
= 8831 8
+ 3080 1328
= 8833 399
imp 8832 8834
imp 812 8835
all 8836
all 8837
+ 8798 101
= 8839 8
+ 51 8798
+ 8841 847
= 8842 399
imp 8840 8843
imp 812 8844
all 8845
all 8846
all 8847
spec 863 3017 875
spec 8848 1224 8849
spec 8838 1 8850
spec 8830 8553 8851
spec 8823 8 8852
mp 761 8853 881
+ 3016 1223
= 8855 1223
+ 3023 1236
= 8857 1236
+ 3096 1356
= 8859 8653
imp 8858 8860
imp 993 8861
+ 3033 1253
= 8863 8
+ 3103 1364
= 8865 947
imp 8864 8866
imp 993 8867
all 8868
+ 3044 1271
= 8870 8
+ 3111 1373
= 8872 399
imp 8871 8873
imp 1012 8874
all 8875
all 8876
+ 55 4540
+ 8878 847
= 8879 399
imp 4628 8880
imp 1012 8881
all 8882
all 8883
all 8884
spec 1041 3016 1054
spec 8885 1223 8886
spec 8877 54 8887
spec 8869 1223 8888
spec 8862 20 8889
mp 993 8890 1060
+ 2396 1222
= 8892 1222
+ 2406 1235
= 8894 1235
+ 3131 1401
= 8896 1401
imp 8895 8897
imp 761 8898
+ 2420 1252
= 8900 8
+ 3136 1409
= 8902 807
imp 8901 8903
imp 761 8904
all 8905
+ 2435 1270
= 8907 8
+ 3142 1418
= 8909 399
imp 8908 8910
imp 812 8911
all 8912
all 8913
+ 4668 847
= 8915 399
imp 4667 8916
imp 812 8917
all 8918
all 8919
all 8920
spec 863 2396 875
spec 8921 1222 8922
spec 8914 1 8923
spec 8906 1222 8924
spec 8899 101 8925
mp 761 8926 881
+ 2607 1446
= 8928 1446
imp 8077 8929
imp 761 8930
+ 2614 1454
= 8932 807
imp 8083 8933
imp 761 8934
all 8935
+ 2622 1463
= 8937 399
imp 8090 8938
imp 812 8939
all 8940
all 8941
spec 4714 1216 4715
spec 8942 1 8943
spec 8936 1216 8944
spec 8931 116 8945
mp 761 8946 881
mp 8075 8947 8129
mp 8893 8927 8948
mp 8856 8891 8949
mp 8817 8854 8950
mp 8776 8815 8951
= 101 3179
+ 3179 0
= 8355 8954
imp 1547 8955
imp 8953 8956
= 116 8
= 8372 11
imp 1553 8959
imp 8958 8960
all 8961
+ 314 20
= 8963 11
imp 357 8964
imp 7018 8965
all 8966
all 8967
spec 466 20 531
spec 8968 583 8969
spec 8962 3019 8970
spec 8957 1226 8971
mp 3166 8972 3241
mp 1543 8973 3011
subst 8773 8774 8555 8952 8974
mp 8750 8772 8975
mp 2185 8976 2387
subst 8552 8556 5297 8749 8977
mp 8529 8551 8978
mp 5265 8979 5657
subst 8419 8420 6365 8528 8980
refl 8408
law 8982
subst 8418 8408 6365 8981 8983
= 8409 6365
= 8345 7301
= 8416 7303
imp 4775 8987
imp 8986 8988
= 8370 8
+ 8370 1
= 8991 11
imp 4775 8992
imp 8990 8993
all 8994
= 8393 8
+ 8393 20
= 8997 11
imp 357 8998
imp 8996 8999
all 9000
all 9001
spec 466 8409 531
spec 9002 1 9003
spec 8995 6365 9004
spec 8989 4504 9005
= 8345 0
+ 54 8353
+ 54 8344
= 9009 0
= 8353 7330
= 8344 0
= 9009 2683
imp 9012 9013
imp 2681 9014
= 8369 0
+ 54 8369
= 9017 11
imp 9016 9018
imp 2687 9019
all 9020
spec 2697 8353 2698
spec 9021 2395 9022
spec 9015 7330 9023
mp 2679 9024 2767
+ 1221 3019
+ 1220 3018
= 9027 7329
+ 1234 3025
= 9029 7335
+ 1241 3028
= 9031 7338
imp 9030 9032
imp 761 9033
+ 1251 3035
= 9035 8
+ 1258 3038
= 9037 807
imp 9036 9038
imp 761 9039
all 9040
+ 1269 3046
= 9042 8
+ 1276 3049
= 9044 399
imp 9043 9045
imp 812 9046
all 9047
all 9048
spec 1299 3018 1300
spec 9049 1 9050
spec 9041 7329 9051
spec 9034 0 9052
mp 761 9053 881
+ 1219 3017
= 9055 7328
+ 1233 3024
= 9057 7334
+ 1310 3065
= 9059 7373
imp 9058 9060
imp 761 9061
+ 1250 3034
= 9063 8
+ 1318 3072
= 9065 807
imp 9064 9066
imp 761 9067
all 9068
+ 1268 3045
= 9070 8
+ 1327 3080
= 9072 399
imp 9071 9073
imp 812 9074
all 9075
all 9076
spec 1344 3017 1345
spec 9077 1 9078
spec 9069 7328 9079
spec 9062 8 9080
mp 761 9081 881
+ 1218 3016
= 9083 1218
+ 1232 3023
= 9085 1232
+ 1355 3096
= 9087 7404
imp 9086 9088
imp 932 9089
+ 1249 3033
= 9091 8
+ 1363 3103
= 9093 947
imp 9092 9094
imp 932 9095
all 9096
+ 1267 3044
= 9098 8
+ 1372 3111
= 9100 399
imp 9099 9101
imp 952 9102
all 9103
all 9104
spec 6462 3016 6463
spec 9105 54 9106
spec 9097 1218 9107
spec 9090 20 9108
mp 932 9109 988
+ 1400 3131
= 9111 1400
imp 7622 9112
imp 993 9113
+ 1408 3136
= 9115 947
imp 7628 9116
imp 993 9117
all 9118
+ 1417 3142
= 9120 399
imp 7635 9121
imp 1012 9122
all 9123
all 9124
spec 1434 2396 1435
spec 9125 54 9126
spec 9119 1217 9127
spec 9114 101 9128
mp 993 9129 1060
mp 7620 9130 7702
mp 9084 9110 9131
mp 9056 9082 9132
mp 9028 9054 9133
= 8352 1221
= 8343 1545
= 8344 1548
imp 3167 9137
imp 9136 9138
= 8368 8
= 8369 11
imp 2682 9141
imp 9140 9142
all 9143
= 8391 8
+ 8391 20
= 9146 11
imp 357 9147
imp 9145 9148
all 9149
all 9150
spec 466 8352 531
spec 9151 20 9152
spec 9144 1221 9153
spec 9139 3019 9154
= 8343 0
+ 7731 2400
+ 7730 2399
= 9158 1220
+ 7736 2409
= 9160 1234
+ 7739 2413
= 9162 1241
imp 9161 9163
imp 761 9164
+ 7745 2423
= 9166 8
+ 7748 2427
= 9168 807
imp 9167 9169
imp 761 9170
all 9171
+ 7755 2438
= 9173 8
+ 7758 2442
= 9175 399
imp 9174 9176
imp 812 9177
all 9178
all 9179
spec 7776 2399 7777
spec 9180 1 9181
spec 9172 1220 9182
spec 9165 0 9183
mp 761 9184 881
+ 7729 2398
= 9186 1219
+ 7735 2408
= 9188 1233
+ 7787 2476
= 9190 1310
imp 9189 9191
imp 761 9192
+ 7744 2422
= 9194 8
+ 7794 2484
= 9196 807
imp 9195 9197
imp 761 9198
all 9199
+ 7754 2437
= 9201 8
+ 7802 2493
= 9203 399
imp 9202 9204
imp 812 9205
all 9206
all 9207
spec 7818 2398 7819
spec 9208 1 9209
spec 9200 1219 9210
spec 9193 8 9211
mp 761 9212 881
+ 7829 2521
= 9214 1355
imp 7594 9215
imp 761 9216
+ 7836 2529
= 9218 807
imp 7600 9219
imp 761 9220
all 9221
+ 7844 2538
= 9223 399
imp 7607 9224
imp 812 9225
all 9226
all 9227
+ 7851 847
= 9229 399
imp 5422 9230
imp 812 9231
all 9232
all 9233
all 9234
spec 863 5294 875
spec 9235 2397 9236
spec 9228 1 9237
spec 9222 1218 9238
spec 9217 20 9239
mp 761 9240 881
mp 7592 9241 7703
mp 9187 9213 9242
mp 9159 9185 9243
= 8351 7731
= 8342 7890
= 8343 7892
imp 2682 9247
imp 9246 9248
= 8367 8
= 8368 11
imp 2189 9251
imp 9250 9252
all 9253
= 8390 8
+ 8390 20
= 9256 11
imp 357 9257
imp 9255 9258
all 9259
all 9260
spec 466 8351 531
spec 9261 101 9262
spec 9254 7731 9263
spec 9249 2400 9264
= 8342 0
+ 2395 1575
+ 2394 1574
= 9268 7730
+ 2405 1587
= 9270 7736
+ 2412 1593
= 9272 7739
imp 9271 9273
imp 761 9274
+ 2419 1603
= 9276 8
+ 2426 1609
= 9278 807
imp 9277 9279
imp 761 9280
all 9281
+ 2434 1620
= 9283 8
+ 2441 1626
= 9285 399
imp 9284 9286
imp 812 9287
all 9288
all 9289
spec 2464 1574 2465
spec 9290 1 9291
spec 9282 7730 9292
spec 9275 0 9293
mp 761 9294 881
+ 2393 1573
= 9296 7729
+ 2404 1586
= 9298 7735
+ 2475 1659
= 9300 7787
imp 9299 9301
imp 761 9302
+ 2418 1602
= 9304 8
+ 2483 1667
= 9306 807
imp 9305 9307
imp 761 9308
all 9309
+ 2433 1619
= 9311 8
+ 2492 1676
= 9313 399
imp 9312 9314
imp 812 9315
all 9316
all 9317
spec 2509 1573 2510
spec 9318 1 9319
spec 9310 7729 9320
spec 9303 8 9321
mp 761 9322 881
+ 753 1572
= 9324 5294
+ 772 1585
= 9326 5301
+ 2520 1704
= 9328 7829
imp 9327 9329
imp 761 9330
+ 799 1601
= 9332 8
+ 2528 1712
= 9334 807
imp 9333 9335
imp 761 9336
all 9337
+ 823 1618
= 9339 8
+ 2537 1721
= 9341 399
imp 9340 9342
imp 812 9343
all 9344
all 9345
spec 2554 1572 2555
spec 9346 1 9347
spec 9338 5294 9348
spec 9331 20 9349
mp 761 9350 881
+ 752 1571
= 9352 1217
+ 771 1584
= 9354 1231
+ 997 1749
= 9356 5437
imp 9355 9357
imp 761 9358
+ 798 1600
= 9360 8
+ 1006 1757
= 9362 807
imp 9361 9363
imp 761 9364
all 9365
+ 822 1617
= 9367 8
+ 1016 1766
= 9369 399
imp 9368 9370
imp 812 9371
all 9372
all 9373
spec 3155 1571 3156
spec 9374 1 9375
spec 9366 1217 9376
spec 9359 101 9377
mp 761 9378 881
+ 751 1570
= 9380 1216
+ 770 1583
= 9382 1230
+ 1067 1794
= 9384 1445
imp 9383 9385
imp 932 9386
+ 797 1599
= 9388 8
+ 1076 1801
= 9390 947
imp 9389 9391
imp 932 9392
all 9393
+ 821 1616
= 9395 8
+ 1085 1809
= 9397 399
imp 9396 9398
imp 952 9399
all 9400
all 9401
spec 3688 1570 3689
spec 9402 54 9403
spec 9394 1216 9404
spec 9387 116 9405
mp 932 9406 988
+ 1114 1832
= 9408 1488
imp 993 9409
imp 932 9410
= 9408 947
imp 2649 9412
imp 932 9413
all 9414
= 9408 399
imp 2649 9416
imp 952 9417
all 9418
all 9419
spec 7506 1 7507
spec 9420 54 9421
spec 9415 54 9422
spec 9411 314 9423
mp 932 9424 988
mp 993 9425 1060
mp 9381 9407 9426
mp 9353 9379 9427
mp 9325 9351 9428
mp 9297 9323 9429
mp 9269 9295 9430
= 8342 2683
imp 1892 9432
imp 2681 9433
= 8367 11
imp 7019 9435
imp 2687 9436
all 9437
spec 2697 715 2698
spec 9438 2395 9439
spec 9434 1575 9440
mp 2679 9441 2767
mp 1868 9442 2389
subst 9266 9267 7731 9431 9443
mp 9245 9265 9444
mp 2678 9445 2845
subst 9156 9157 1221 9244 9446
mp 9135 9155 9447
mp 3166 9448 3241
subst 9012 9026 7330 9134 9449
mp 9011 9025 9450
subst 9010 7331 6365 7518 9451
spec 468 8353 531
subst 9007 9008 6365 9452 9453
mp 8985 9006 9454
mp 4753 9455 4812
subst 8417 7047 6365 7299 9456
subst 8417 6365 8408 8984 9457
mp 8414 8415 9458
intro 9459
mp 8366 8412 9460
+ 8356 0
= 9462 8343
imp 9463 83
all 9464
imp 9465 83
+ 8373 0
= 9467 8368
imp 9468 83
all 9469
imp 9470 83
+ 8368 8
= 8379 9472
imp 9473 83
all 9474
imp 9475 83
imp 5029 9476
imp 9471 9477
+ 8540 0
= 9479 8391
imp 9480 83
all 9481
imp 9482 83
+ 8542 0
+ 8391 8
= 9484 9485
imp 9486 83
all 9487
imp 9488 83
imp 97 9489
imp 9483 9490
all 9491
+ 477 4863
+ 9493 696
+ 9494 0
= 9495 101
imp 9496 83
all 9497
imp 9498 83
+ 9494 20
+ 9500 0
= 9501 124
imp 9502 83
all 9503
imp 9504 83
imp 97 9505
imp 9499 9506
all 9507
all 9508
spec 133 8407 531
spec 9509 8352 9510
spec 9492 5092 9511
spec 9478 20 9512
= 2325 116
imp 9514 83
all 9515
imp 9516 83
+ 8355 0
= 9518 8342
imp 9519 83
all 9520
imp 9521 83
+ 8372 0
= 9523 8367
imp 9524 83
all 9525
imp 9526 83
= 8291 8
imp 9528 83
all 9529
imp 9530 83
+ 8367 8
= 9467 9532
imp 9533 83
all 9534
imp 9535 83
imp 9531 9536
imp 9527 9537
+ 8539 0
= 9539 8390
imp 9540 83
all 9541
imp 9542 83
+ 8763 0
+ 8390 8
= 9544 9545
imp 9546 83
all 9547
imp 9548 83
imp 97 9549
imp 9543 9550
all 9551
+ 9493 0
= 9553 101
imp 9554 83
all 9555
imp 9556 83
+ 9493 20
+ 9558 0
= 9559 124
imp 9560 83
all 9561
imp 9562 83
imp 97 9563
imp 9557 9564
all 9565
all 9566
spec 133 8406 531
spec 9567 8351 9568
spec 9552 116 9569
spec 9538 101 9570
= 598 478
imp 9572 83
all 9573
imp 9574 83
= 102 54
imp 9576 83
all 9577
imp 9578 83
= 117 54
imp 9580 83
all 9581
imp 9582 83
+ 54 8
= 9523 9584
imp 9585 83
all 9586
imp 9587 83
imp 4898 9588
imp 9583 9589
= 2325 54
imp 9591 83
all 9592
imp 9593 83
+ 8963 0
= 9595 9584
imp 9596 83
all 9597
imp 9598 83
imp 97 9599
imp 9594 9600
all 9601
= 8291 101
imp 9603 83
all 9604
imp 9605 83
= 8296 124
imp 9607 83
all 9608
imp 9609 83
imp 97 9610
imp 9606 9611
all 9612
all 9613
spec 133 20 531
spec 9614 54 9615
spec 9602 583 9616
spec 9590 715 9617
mp 9579 9618 531
= 583 715
imp 1547 4898
spec 99 583 531
spec 9621 715 9622
= 0 478
refl 715
law 9625
subst 9624 715 583 531 9626
mp 9620 9623 9627
mp 9575 9619 9628
mp 9522 9571 9629
= 116 101
imp 2189 9531
spec 99 116 531
spec 9632 101 9633
= 0 116
refl 101
law 9636
subst 9635 101 116 531 9637
mp 9631 9634 9638
mp 9517 9630 9639
mp 9466 9513 9640
mp 5022 9641 531
mp 8362 9461 9642
mp 8350 8354 9643
intro 9644
mp 5023 5033 9645
mp 607 8341 9646
intro 9647
= 513 592
imp 9649 83
all 9650
imp 9651 83
= 598 54
imp 9653 83
all 9654
imp 9655 83
imp 9656 83
imp 4898 83
= 10 671
imp 9659 83
all 9660
imp 9661 83
imp 9658 9662
spec 310 583 531
spec 9663 54 9664
+ 478 592
+ 9666 54
s 9667
+ 9668 0
= 9669 9667
imp 9670 83
all 9671
imp 9672 83
+ 715 583
+ 9674 54
spec 161 9675 531
+ 592 315
+ 9677 592
+ 9678 0
= 9679 9667
imp 9680 83
all 9681
imp 9682 83
= 9669 9678
imp 9684 83
all 9685
imp 9686 83
+ 677 671
+ 9688 54
s 9689
+ 9690 0
+ 671 1201
+ 9692 671
= 9691 9693
imp 9694 83
all 9695
imp 9696 83
+ 9693 0
= 9698 8
imp 9699 83
all 9700
imp 9701 83
= 9691 8
imp 9703 83
all 9704
imp 9705 83
imp 9702 9706
imp 9697 9707
+ 1200 697
+ 9709 54
s 9710
+ 9711 0
= 9712 20
imp 9713 83
all 9714
imp 9715 83
= 9712 8
imp 9717 83
all 9718
imp 9719 83
imp 97 9720
imp 9716 9721
all 9722
+ 583 312
+ 9724 583
s 9675
spec 114 9726 531
spec 9723 9725 9727
spec 9708 9675 9728
+ 9726 1
= 9730 9725
spec 9685 1 531
+ 9668 1
= 9733 0
+ 470 5663
+ 728 9735
+ 51 9736
= 0 9678
= 9678 0
+ 748 6361
+ 470 9740
+ 728 9741
+ 51 9742
+ 9743 1226
+ 9742 1225
= 9745 9736
+ 749 6373
+ 748 9747
+ 470 9748
+ 9749 1238
+ 748 5670
+ 470 9751
= 9750 9752
+ 51 9749
+ 9754 1242
+ 51 9752
= 9755 9756
imp 9753 9757
imp 761 9758
+ 750 7057
+ 749 9760
+ 748 9761
+ 9762 1255
= 9763 8
+ 51 9762
+ 9765 1259
= 9766 807
imp 9764 9767
imp 761 9768
all 9769
+ 769 7070
+ 750 9771
+ 749 9772
+ 9773 1273
= 9774 8
+ 51 9773
+ 9776 1277
= 9777 399
imp 9775 9778
imp 812 9779
all 9780
all 9781
+ 796 7084
+ 769 9783
+ 750 9784
+ 9785 101
= 9786 8
+ 51 9785
+ 9788 847
= 9789 399
imp 9787 9790
imp 812 9791
all 9792
all 9793
all 9794
spec 863 9742 875
spec 9795 1225 9796
spec 9782 1 9797
spec 9770 9736 9798
spec 9759 0 9799
mp 761 9800 881
+ 9741 1224
= 9802 9735
+ 9748 1237
= 9804 9751
+ 51 9748
+ 9806 1311
+ 51 9751
= 9807 9808
imp 9805 9809
imp 761 9810
+ 9761 1254
= 9812 8
+ 51 9761
+ 9814 1319
= 9815 807
imp 9813 9816
imp 761 9817
all 9818
+ 9772 1272
= 9820 8
+ 51 9772
+ 9822 1328
= 9823 399
imp 9821 9824
imp 812 9825
all 9826
all 9827
+ 9784 101
= 9829 8
+ 51 9784
+ 9831 847
= 9832 399
imp 9830 9833
imp 812 9834
all 9835
all 9836
all 9837
spec 863 9741 875
spec 9838 1224 9839
spec 9828 1 9840
spec 9819 9735 9841
spec 9811 8 9842
mp 761 9843 881
+ 9740 1223
= 9845 5663
+ 9747 1236
= 9847 5670
+ 51 9747
+ 9849 1356
+ 51 5670
= 9850 9851
imp 9848 9852
imp 761 9853
+ 9760 1253
= 9855 8
+ 51 9760
+ 9857 1364
= 9858 807
imp 9856 9859
imp 761 9860
all 9861
+ 9771 1271
= 9863 8
+ 51 9771
+ 9865 1373
= 9866 399
imp 9864 9867
imp 812 9868
all 9869
all 9870
+ 9783 101
= 9872 8
+ 51 9783
+ 9874 847
= 9875 399
imp 9873 9876
imp 812 9877
all 9878
all 9879
all 9880
spec 863 9740 875
spec 9881 1223 9882
spec 9871 1 9883
spec 9862 5663 9884
spec 9854 20 9885
mp 761 9886 881
+ 6361 1222
= 9888 735
+ 6373 1235
= 9890 777
+ 51 6373
+ 9892 1401
= 9893 5806
imp 9891 9894
imp 761 9895
+ 7057 1252
= 9897 8
+ 51 7057
+ 9899 1409
= 9900 807
imp 9898 9901
imp 761 9902
all 9903
+ 7070 1270
= 9905 8
+ 51 7070
+ 9907 1418
= 9908 399
imp 9906 9909
imp 812 9910
all 9911
all 9912
+ 51 7084
+ 9914 847
= 9915 399
imp 7212 9916
imp 812 9917
all 9918
all 9919
all 9920
spec 863 6361 875
spec 9921 1222 9922
spec 9913 1 9923
spec 9904 735 9924
spec 9896 101 9925
mp 761 9926 881
+ 6360 1216
= 9928 734
+ 6372 1230
= 9930 776
+ 6503 1446
= 9932 1069
imp 9931 9933
imp 993 9934
+ 7056 1247
= 9936 8
+ 7237 1454
= 9938 947
imp 9937 9939
imp 993 9940
all 9941
+ 7069 1265
= 9943 8
+ 7245 1463
= 9945 399
imp 9944 9946
imp 1012 9947
all 9948
all 9949
spec 7261 1216 7262
spec 9950 54 9951
spec 9942 734 9952
spec 9935 116 9953
mp 993 9954 1060
+ 6528 1488
= 9956 1116
imp 1109 9957
imp 1487 9958
= 9956 1121
imp 1120 9960
imp 1487 9961
all 9962
= 9956 399
imp 1120 9964
imp 1498 9965
all 9966
all 9967
+ 6528 966
= 9969 399
imp 1133 9970
imp 1498 9971
all 9972
all 9973
all 9974
spec 1520 512 1521
spec 9975 54 9976
spec 9968 512 9977
spec 9963 733 9978
spec 9959 314 9979
mp 1487 9980 1535
mp 1109 9981 1178
mp 9929 9955 9982
mp 9889 9927 9983
mp 9846 9887 9984
mp 9803 9844 9985
mp 9746 9801 9986
= 9724 9743
+ 728 9749
= 9677 9989
+ 9989 0
= 9678 9991
imp 1547 9992
imp 9990 9993
= 9692 8
= 9693 11
imp 1553 9996
imp 9995 9997
all 9998
+ 697 4861
= 10000 8
+ 10000 20
= 10002 11
imp 357 10003
imp 10001 10004
all 10005
all 10006
spec 466 9724 531
spec 10007 583 10008
spec 9999 9743 10009
spec 9994 1226 10010
= 9677 0
+ 731 751
+ 748 10013
+ 470 10014
+ 728 10015
+ 51 10016
+ 1226 10017
+ 1225 10016
= 10019 9742
+ 762 770
+ 749 10021
+ 748 10022
+ 470 10023
+ 1238 10024
= 10025 9749
+ 51 10024
+ 1242 10027
= 10028 9754
imp 10026 10029
imp 761 10030
+ 789 797
+ 750 10032
+ 749 10033
+ 748 10034
+ 1255 10035
= 10036 8
+ 51 10035
+ 1259 10038
= 10039 807
imp 10037 10040
imp 761 10041
all 10042
+ 813 821
+ 769 10044
+ 750 10045
+ 749 10046
+ 1273 10047
= 10048 8
+ 51 10047
+ 1277 10050
= 10051 399
imp 10049 10052
imp 812 10053
all 10054
all 10055
spec 4315 10016 4316
spec 10056 1 10057
spec 10043 9742 10058
spec 10031 0 10059
mp 761 10060 881
+ 1224 10015
= 10062 9741
+ 1237 10023
= 10064 9748
+ 51 10023
+ 1311 10066
= 10067 9806
imp 10065 10068
imp 761 10069
+ 1254 10034
= 10071 8
+ 51 10034
+ 1319 10073
= 10074 807
imp 10072 10075
imp 761 10076
all 10077
+ 1272 10046
= 10079 8
+ 51 10046
+ 1328 10081
= 10082 399
imp 10080 10083
imp 812 10084
all 10085
all 10086
spec 4354 10015 4355
spec 10087 1 10088
spec 10078 9741 10089
spec 10070 8 10090
mp 761 10091 881
+ 1223 10014
= 10093 9740
+ 1236 10022
= 10095 9747
+ 51 10022
+ 1356 10097
= 10098 9849
imp 10096 10099
imp 761 10100
+ 1253 10033
= 10102 8
+ 51 10033
+ 1364 10104
= 10105 807
imp 10103 10106
imp 761 10107
all 10108
+ 1271 10045
= 10110 8
+ 51 10045
+ 1373 10112
= 10113 399
imp 10111 10114
imp 812 10115
all 10116
all 10117
spec 4393 10014 4394
spec 10118 1 10119
spec 10109 9740 10120
spec 10101 20 10121
mp 761 10122 881
+ 1222 10013
= 10124 6361
+ 1235 10021
= 10126 6373
+ 51 10021
+ 1401 10128
= 10129 9892
imp 10127 10130
imp 761 10131
+ 1252 10032
= 10133 8
+ 51 10032
+ 1409 10135
= 10136 807
imp 10134 10137
imp 761 10138
all 10139
+ 1270 10044
= 10141 8
+ 51 10044
+ 1418 10143
= 10144 399
imp 10142 10145
imp 812 10146
all 10147
all 10148
spec 4432 10013 4433
spec 10149 1 10150
spec 10140 6361 10151
spec 10132 101 10152
mp 761 10153 881
+ 55 770
+ 1446 10155
= 10156 6503
imp 6501 10157
imp 932 10158
+ 55 797
+ 1454 10160
= 10161 947
imp 6508 10162
imp 932 10163
all 10164
+ 55 821
+ 1463 10166
= 10167 399
imp 6515 10168
imp 952 10169
all 10170
all 10171
spec 8738 751 8739
spec 10172 54 10173
spec 10165 6360 10174
spec 10159 116 10175
mp 932 10176 988
mp 6499 10177 6554
mp 10125 10154 10178
mp 10094 10123 10179
mp 10063 10092 10180
mp 10020 10061 10181
= 312 10017
= 9677 4475
imp 1876 10184
imp 4474 10185
= 1201 0
= 9692 11
imp 10187 10188
imp 4479 10189
all 10190
spec 4490 312 4491
spec 10191 1226 10192
spec 10186 10017 10193
mp 1543 10194 3011
= 1042 0
+ 2395 1903
+ 2394 1902
= 10198 10016
+ 2405 1915
= 10200 10024
+ 2412 1919
= 10202 10027
imp 10201 10203
imp 761 10204
+ 2419 1932
= 10206 8
+ 2426 1936
= 10208 807
imp 10207 10209
imp 761 10210
all 10211
+ 2434 1950
= 10213 8
+ 2441 1954
= 10215 399
imp 10214 10216
imp 812 10217
all 10218
all 10219
spec 2464 1902 2465
spec 10220 1 10221
spec 10212 10016 10222
spec 10205 0 10223
mp 761 10224 881
+ 2393 1901
= 10226 10015
+ 2404 1914
= 10228 10023
+ 2475 1986
= 10230 10066
imp 10229 10231
imp 761 10232
+ 2418 1931
= 10234 8
+ 2483 1994
= 10236 807
imp 10235 10237
imp 761 10238
all 10239
+ 2433 1949
= 10241 8
+ 2492 2003
= 10243 399
imp 10242 10244
imp 812 10245
all 10246
all 10247
spec 2509 1901 2510
spec 10248 1 10249
spec 10240 10015 10250
spec 10233 8 10251
mp 761 10252 881
+ 753 1900
= 10254 10014
+ 772 1913
= 10256 10022
+ 2520 2031
= 10258 10097
imp 10257 10259
imp 761 10260
+ 799 1930
= 10262 8
+ 2528 2039
= 10264 807
imp 10263 10265
imp 761 10266
all 10267
+ 823 1948
= 10269 8
+ 2537 2048
= 10271 399
imp 10270 10272
imp 812 10273
all 10274
all 10275
spec 2554 1900 2555
spec 10276 1 10277
spec 10268 10014 10278
spec 10261 20 10279
mp 761 10280 881
+ 752 1899
= 10282 10013
+ 771 1912
= 10284 10021
+ 997 2076
= 10286 10128
imp 10285 10287
imp 761 10288
+ 798 1929
= 10290 8
+ 1006 2084
= 10292 807
imp 10291 10293
imp 761 10294
all 10295
+ 822 1947
= 10297 8
+ 1016 2093
= 10299 399
imp 10298 10300
imp 812 10301
all 10302
all 10303
spec 3155 1899 3156
spec 10304 1 10305
spec 10296 10013 10306
spec 10289 101 10307
mp 761 10308 881
+ 1067 2121
= 10310 10155
imp 2606 10311
imp 932 10312
+ 1076 2129
= 10314 947
imp 2613 10315
imp 932 10316
all 10317
+ 1085 2138
= 10319 399
imp 2621 10320
imp 952 10321
all 10322
all 10323
spec 3688 1898 3689
spec 10324 54 10325
spec 10318 751 10326
spec 10313 116 10327
mp 932 10328 988
mp 2604 10329 2672
mp 10283 10309 10330
mp 10255 10281 10331
mp 10227 10253 10332
mp 10199 10225 10333
= 1042 2683
imp 2189 10335
imp 2681 10336
+ 54 477
= 10338 11
imp 2195 10339
imp 2687 10340
all 10341
spec 2697 116 2698
spec 10342 2395 10343
spec 10337 1903 10344
mp 2679 10345 2767
mp 2185 10346 2387
subst 10196 10197 10017 10334 10347
spec 468 116 531
subst 1876 2391 10017 10348 10349
mp 10183 10195 10350
subst 10012 10018 9743 10182 10351
mp 9988 10011 10352
mp 1543 10353 3011
subst 9739 9744 9737 9987 10354
refl 9725
law 10356
subst 9738 9725 9737 10355 10357
+ 9737 4504
+ 9736 4503
= 10360 9736
+ 9752 4509
= 10362 9752
+ 9756 4512
= 10364 9756
imp 10363 10365
imp 761 10366
+ 749 5680
+ 748 10368
+ 10369 4518
= 10370 8
+ 51 10369
+ 10372 4521
= 10373 807
imp 10371 10374
imp 761 10375
all 10376
+ 750 5691
+ 749 10378
+ 10379 4528
= 10380 8
+ 51 10379
+ 10382 4531
= 10383 399
imp 10381 10384
imp 812 10385
all 10386
all 10387
+ 769 5703
+ 750 10389
+ 10390 101
= 10391 8
+ 51 10390
+ 10393 847
= 10394 399
imp 10392 10395
imp 812 10396
all 10397
all 10398
all 10399
spec 863 9736 875
spec 10400 4503 10401
spec 10388 1 10402
spec 10377 9736 10403
spec 10367 0 10404
mp 761 10405 881
+ 9735 4502
= 10407 9735
+ 9751 4508
= 10409 9751
+ 9808 4563
= 10411 9808
imp 10410 10412
imp 761 10413
+ 10368 4517
= 10415 8
+ 51 10368
+ 10417 4570
= 10418 807
imp 10416 10419
imp 761 10420
all 10421
+ 10378 4527
= 10423 8
+ 51 10378
+ 10425 4578
= 10426 399
imp 10424 10427
imp 812 10428
all 10429
all 10430
+ 10389 101
= 10432 8
+ 51 10389
+ 10434 847
= 10435 399
imp 10433 10436
imp 812 10437
all 10438
all 10439
all 10440
spec 863 9735 875
spec 10441 4502 10442
spec 10431 1 10443
spec 10422 9735 10444
spec 10414 8 10445
mp 761 10446 881
+ 5663 3016
= 10448 5663
+ 5670 3023
= 10450 5670
+ 9851 4605
= 10452 9851
imp 10451 10453
imp 761 10454
+ 5680 3033
= 10456 8
+ 51 5680
+ 10458 4612
= 10459 807
imp 10457 10460
imp 761 10461
all 10462
+ 5691 3044
= 10464 8
+ 51 5691
+ 10466 4620
= 10467 399
imp 10465 10468
imp 812 10469
all 10470
all 10471
+ 51 5703
+ 10473 847
= 10474 399
imp 5791 10475
imp 812 10476
all 10477
all 10478
all 10479
spec 863 5663 875
spec 10480 3016 10481
spec 10472 1 10482
spec 10463 5663 10483
spec 10455 20 10484
mp 761 10485 881
+ 5806 3131
= 10487 5806
imp 3401 10488
imp 761 10489
+ 5811 3136
= 10491 807
imp 3407 10492
imp 761 10493
all 10494
+ 5817 3142
= 10496 399
imp 3415 10497
imp 812 10498
all 10499
all 10500
+ 5824 847
= 10502 399
imp 3424 10503
imp 812 10504
all 10505
all 10506
all 10507
spec 863 735 875
spec 10508 2396 10509
spec 10501 1 10510
spec 10495 735 10511
spec 10490 101 10512
mp 761 10513 881
mp 3399 10514 3513
mp 10449 10486 10515
mp 10408 10447 10516
mp 10361 10406 10517
= 9726 9737
+ 728 9752
= 9668 10520
+ 10520 0
= 9733 10522
imp 4775 10523
imp 10521 10524
= 9690 8
+ 9690 1
= 10527 11
imp 4775 10528
imp 10526 10529
all 10530
= 9711 8
+ 9711 20
= 10533 11
imp 357 10534
imp 10532 10535
all 10536
all 10537
spec 466 9726 531
spec 10538 1 10539
spec 10531 9737 10540
spec 10525 4504 10541
= 9668 0
+ 54 9675
+ 54 9667
= 10545 0
+ 2395 3768
+ 2394 3767
= 10548 9736
+ 2405 3774
= 10550 9752
+ 2412 3777
= 10552 9756
imp 10551 10553
imp 761 10554
+ 2419 3784
= 10556 8
+ 2426 3787
= 10558 807
imp 10557 10559
imp 761 10560
all 10561
+ 2434 3795
= 10563 8
+ 2441 3798
= 10565 399
imp 10564 10566
imp 812 10567
all 10568
all 10569
spec 2464 3767 2465
spec 10570 1 10571
spec 10562 9736 10572
spec 10555 0 10573
mp 761 10574 881
+ 2393 3766
= 10576 9735
+ 2404 3773
= 10578 9751
+ 2475 3828
= 10580 9808
imp 10579 10581
imp 761 10582
+ 2418 3783
= 10584 8
+ 2483 3835
= 10586 807
imp 10585 10587
imp 761 10588
all 10589
+ 2433 3794
= 10591 8
+ 2492 3843
= 10593 399
imp 10592 10594
imp 812 10595
all 10596
all 10597
spec 2509 3766 2510
spec 10598 1 10599
spec 10590 9735 10600
spec 10583 8 10601
mp 761 10602 881
+ 2520 3870
= 10604 9851
imp 5930 10605
imp 761 10606
+ 2528 3877
= 10608 807
imp 5936 10609
imp 761 10610
all 10611
+ 2537 3885
= 10613 399
imp 5943 10614
imp 812 10615
all 10616
all 10617
spec 2554 3765 2555
spec 10618 1 10619
spec 10612 5663 10620
spec 10607 20 10621
mp 761 10622 881
mp 5928 10623 5975
mp 10577 10603 10624
mp 10549 10575 10625
= 9675 3768
= 9667 0
= 10545 2683
imp 10628 10629
imp 2681 10630
= 9689 0
+ 54 9689
= 10633 11
imp 10632 10634
imp 2687 10635
all 10636
spec 2697 9675 2698
spec 10637 2395 10638
spec 10631 3768 10639
mp 2679 10640 2767
+ 732 54
+ 731 10642
+ 748 10643
+ 470 10644
+ 728 10645
+ 51 10646
+ 10647 2395
+ 10646 2394
= 10649 3767
+ 763 54
+ 762 10651
+ 749 10652
+ 748 10653
+ 470 10654
+ 10655 2405
= 10656 3774
+ 51 10655
+ 10658 2412
= 10659 3777
imp 10657 10660
imp 761 10661
+ 790 54
+ 789 10663
+ 750 10664
+ 749 10665
+ 748 10666
+ 10667 2419
= 10668 8
+ 51 10667
+ 10670 2426
= 10671 807
imp 10669 10672
imp 761 10673
all 10674
+ 814 54
+ 813 10676
+ 769 10677
+ 750 10678
+ 749 10679
+ 10680 2434
= 10681 8
+ 51 10680
+ 10683 2441
= 10684 399
imp 10682 10685
imp 812 10686
all 10687
all 10688
+ 838 54
+ 836 10690
+ 796 10691
+ 769 10692
+ 750 10693
+ 10694 101
= 10695 8
+ 51 10694
+ 10697 847
= 10698 399
imp 10696 10699
imp 812 10700
all 10701
all 10702
all 10703
spec 863 10646 875
spec 10704 2394 10705
spec 10689 1 10706
spec 10675 3767 10707
spec 10662 0 10708
mp 761 10709 881
+ 10645 2393
= 10711 3766
+ 10654 2404
= 10713 3773
+ 51 10654
+ 10715 2475
= 10716 3828
imp 10714 10717
imp 761 10718
+ 10666 2418
= 10720 8
+ 51 10666
+ 10722 2483
= 10723 807
imp 10721 10724
imp 761 10725
all 10726
+ 10679 2433
= 10728 8
+ 51 10679
+ 10730 2492
= 10731 399
imp 10729 10732
imp 812 10733
all 10734
all 10735
+ 10693 101
= 10737 8
+ 51 10693
+ 10739 847
= 10740 399
imp 10738 10741
imp 812 10742
all 10743
all 10744
all 10745
spec 863 10645 875
spec 10746 2393 10747
spec 10736 1 10748
spec 10727 3766 10749
spec 10719 8 10750
mp 761 10751 881
+ 10644 753
= 10753 3765
+ 10653 772
= 10755 3772
+ 51 10653
+ 10757 2520
= 10758 3870
imp 10756 10759
imp 761 10760
+ 10665 799
= 10762 8
+ 51 10665
+ 10764 2528
= 10765 807
imp 10763 10766
imp 761 10767
all 10768
+ 10678 823
= 10770 8
+ 51 10678
+ 10772 2537
= 10773 399
imp 10771 10774
imp 812 10775
all 10776
all 10777
+ 10692 101
= 10779 8
+ 51 10692
+ 10781 847
= 10782 399
imp 10780 10783
imp 812 10784
all 10785
all 10786
all 10787
spec 863 10644 875
spec 10788 753 10789
spec 10778 1 10790
spec 10769 3765 10791
spec 10761 20 10792
mp 761 10793 881
+ 10643 752
= 10795 743
+ 10652 771
= 10797 765
+ 51 10652
+ 10799 997
= 10800 3912
imp 10798 10801
imp 761 10802
+ 10664 798
= 10804 8
+ 51 10664
+ 10806 1006
= 10807 807
imp 10805 10808
imp 761 10809
all 10810
+ 10677 822
= 10812 8
+ 51 10677
+ 10814 1016
= 10815 399
imp 10813 10816
imp 812 10817
all 10818
all 10819
+ 10691 101
= 10821 8
+ 51 10691
+ 10823 847
= 10824 399
imp 10822 10825
imp 812 10826
all 10827
all 10828
all 10829
spec 863 10643 875
spec 10830 752 10831
spec 10820 1 10832
spec 10811 743 10833
spec 10803 101 10834
mp 761 10835 881
+ 10642 751
= 10837 742
+ 10651 770
= 10839 764
+ 55 10651
+ 10841 1067
= 10842 1066
imp 10840 10843
imp 993 10844
+ 10663 797
= 10846 8
+ 55 10663
+ 10848 1076
= 10849 947
imp 10847 10850
imp 993 10851
all 10852
+ 10676 821
= 10854 8
+ 55 10676
+ 10856 1085
= 10857 399
imp 10855 10858
imp 1012 10859
all 10860
all 10861
+ 10690 101
= 10863 8
+ 55 10690
+ 10865 847
= 10866 399
imp 10864 10867
imp 1012 10868
all 10869
all 10870
all 10871
spec 1041 10642 1054
spec 10872 751 10873
spec 10862 54 10874
spec 10853 742 10875
spec 10845 116 10876
mp 993 10877 1060
+ 1112 54
+ 10879 1114
= 10880 1113
imp 1487 10881
imp 1111 10882
= 10880 1121
imp 1493 10884
imp 1111 10885
all 10886
= 10880 399
imp 1493 10888
imp 1126 10889
all 10890
all 10891
+ 10879 847
= 10893 399
imp 1505 10894
imp 1126 10895
all 10896
all 10897
all 10898
spec 1149 54 1162
spec 10899 54 10900
spec 10892 512 10901
spec 10887 512 10902
spec 10883 314 10903
mp 1111 10904 1168
mp 1487 10905 1535
mp 10838 10878 10906
mp 10796 10836 10907
mp 10754 10794 10908
mp 10712 10752 10909
mp 10650 10710 10910
= 9674 10647
+ 728 10655
= 9666 10913
+ 10913 0
= 9667 10915
imp 2703 10916
imp 10914 10917
= 9688 8
= 9689 11
imp 2703 10920
imp 10919 10921
all 10922
= 9709 8
+ 9709 20
= 10925 11
imp 357 10926
imp 10924 10927
all 10928
all 10929
spec 466 9674 531
spec 10930 54 10931
spec 10923 10647 10932
spec 10918 2395 10933
= 9666 0
+ 1575 1226
+ 1574 1225
= 10937 10646
+ 1587 1238
= 10939 10655
+ 1593 1242
= 10941 10658
imp 10940 10942
imp 761 10943
+ 1603 1255
= 10945 8
+ 1609 1259
= 10947 807
imp 10946 10948
imp 761 10949
all 10950
+ 1620 1273
= 10952 8
+ 1626 1277
= 10954 399
imp 10953 10955
imp 812 10956
all 10957
all 10958
spec 1648 1225 1649
spec 10959 1 10960
spec 10951 10646 10961
spec 10944 0 10962
mp 761 10963 881
+ 1573 1224
= 10965 10645
+ 1586 1237
= 10967 10654
+ 1659 1311
= 10969 10715
imp 10968 10970
imp 761 10971
+ 1602 1254
= 10973 8
+ 1667 1319
= 10975 807
imp 10974 10976
imp 761 10977
all 10978
+ 1619 1272
= 10980 8
+ 1676 1328
= 10982 399
imp 10981 10983
imp 812 10984
all 10985
all 10986
spec 1693 1224 1694
spec 10987 1 10988
spec 10979 10645 10989
spec 10972 8 10990
mp 761 10991 881
+ 1572 1223
= 10993 10644
+ 1585 1236
= 10995 10653
+ 1704 1356
= 10997 10757
imp 10996 10998
imp 761 10999
+ 1601 1253
= 11001 8
+ 1712 1364
= 11003 807
imp 11002 11004
imp 761 11005
all 11006
+ 1618 1271
= 11008 8
+ 1721 1373
= 11010 399
imp 11009 11011
imp 812 11012
all 11013
all 11014
spec 1738 1223 1739
spec 11015 1 11016
spec 11007 10644 11017
spec 11000 20 11018
mp 761 11019 881
+ 1571 1222
= 11021 10643
+ 1584 1235
= 11023 10652
+ 1749 1401
= 11025 10799
imp 11024 11026
imp 761 11027
+ 1600 1252
= 11029 8
+ 1757 1409
= 11031 807
imp 11030 11032
imp 761 11033
all 11034
+ 1617 1270
= 11036 8
+ 1766 1418
= 11038 399
imp 11037 11039
imp 812 11040
all 11041
all 11042
spec 5611 1222 5612
spec 11043 1 11044
spec 11035 10643 11045
spec 11028 101 11046
mp 761 11047 881
+ 1570 1216
= 11049 10642
+ 1583 1230
= 11051 10651
+ 1794 1446
= 11053 10841
imp 11052 11054
imp 993 11055
+ 1599 1247
= 11057 8
+ 1801 1454
= 11059 947
imp 11058 11060
imp 993 11061
all 11062
+ 1616 1265
= 11064 8
+ 1809 1463
= 11066 399
imp 11065 11067
imp 1012 11068
all 11069
all 11070
spec 1825 1216 1826
spec 11071 54 11072
spec 11063 10642 11073
spec 11056 116 11074
mp 993 11075 1060
+ 1832 1488
= 11077 10879
imp 932 11078
imp 1487 11079
= 11077 1121
imp 1837 11081
imp 1487 11082
all 11083
= 11077 399
imp 1837 11085
imp 1498 11086
all 11087
all 11088
+ 1832 966
= 11090 399
imp 1847 11091
imp 1498 11092
all 11093
all 11094
all 11095
spec 1520 1 1521
spec 11096 54 11097
spec 11089 512 11098
spec 11084 54 11099
spec 11080 314 11100
mp 1487 11101 1535
mp 932 11102 988
mp 11050 11076 11103
mp 11022 11048 11104
mp 10994 11020 11105
mp 10966 10992 11106
mp 10938 10964 11107
= 9666 1871
imp 1547 11109
imp 1870 11110
= 9688 11
imp 1553 11112
imp 1875 11113
all 11114
spec 1887 583 1888
spec 11115 1575 11116
spec 11111 1226 11117
mp 1868 11118 2389
mp 1543 11119 3011
subst 10935 10936 10647 11108 11120
mp 10912 10934 11121
mp 2679 11122 2767
subst 10628 10648 3768 10911 11123
mp 10627 10641 11124
subst 10546 10547 9737 10626 11125
spec 468 9675 531
subst 10543 10544 9737 11126 11127
mp 10519 10542 11128
mp 4753 11129 4812
subst 9734 10359 9737 10518 11130
subst 9734 9737 9725 10358 11131
mp 9731 9732 11132
intro 11133
mp 9687 9729 11134
+ 9677 0
= 11136 9666
imp 11137 83
all 11138
imp 11139 83
+ 9692 0
= 11141 9688
imp 11142 83
all 11143
imp 11144 83
+ 9688 8
= 9698 11146
imp 11147 83
all 11148
imp 11149 83
imp 4898 11150
imp 11145 11151
+ 10000 0
= 11153 9709
imp 11154 83
all 11155
imp 11156 83
+ 10002 0
+ 9709 8
= 11158 11159
imp 11160 83
all 11161
imp 11162 83
imp 97 11163
imp 11157 11164
all 11165
s 696
+ 4863 11167
+ 11168 0
= 11169 101
imp 11170 83
all 11171
imp 11172 83
+ 11168 20
+ 11174 0
= 11175 124
imp 11176 83
all 11177
imp 11178 83
imp 97 11179
imp 11173 11180
all 11181
all 11182
spec 133 9724 531
spec 11183 9674 11184
spec 11166 583 11185
spec 11152 54 11186
= 4894 677
imp 11188 83
all 11189
imp 11190 83
+ 677 8
= 11141 11192
imp 11193 83
all 11194
imp 11195 83
imp 6269 11196
imp 11191 11197
+ 697 0
= 11199 1200
imp 11200 83
all 11201
imp 11202 83
+ 4485 0
+ 1200 8
= 11204 11205
imp 11206 83
all 11207
imp 11208 83
imp 97 11209
imp 11203 11210
all 11211
+ 4863 0
= 11213 101
imp 11214 83
all 11215
imp 11216 83
+ 4863 20
+ 11218 0
= 11219 124
imp 11220 83
all 11221
imp 11222 83
imp 97 11223
imp 11217 11224
all 11225
all 11226
spec 133 583 531
spec 11227 715 11228
spec 11212 312 11229
spec 11198 583 11230
mp 9575 11231 9628
mp 596 11232 531
mp 11140 11187 11233
mp 9656 11234 531
mp 9683 11135 11235
mp 9673 9676 11236
intro 11237
mp 9657 9665 11238
mp 9652 531 11239
mp 6283 9648 11240
intro 11241
imp 602 83
spec 9663 116 9664
+ 592 314
s 11245
+ 11246 0
= 11247 11245
imp 11248 83
all 11249
imp 11250 83
+ 583 116
spec 161 11252 531
+ 315 592
+ 11254 0
= 11255 11245
imp 11256 83
all 11257
imp 11258 83
= 11247 11254
imp 11260 83
all 11261
imp 11262 83
+ 671 477
s 11264
+ 11265 0
+ 1201 671
= 11266 11267
imp 11268 83
all 11269
imp 11270 83
+ 11267 0
= 11272 8
imp 11273 83
all 11274
imp 11275 83
= 11266 8
imp 11277 83
all 11278
imp 11279 83
imp 11276 11280
imp 11271 11281
+ 697 670
s 11283
+ 11284 0
= 11285 20
imp 11286 83
all 11287
imp 11288 83
= 11285 8
imp 11290 83
all 11291
imp 11292 83
imp 97 11293
imp 11289 11294
all 11295
+ 312 583
s 11252
spec 114 11298 531
spec 11296 11297 11299
spec 11282 11252 11300
+ 11298 1
= 11302 11297
spec 11261 1 531
+ 11246 1
= 11305 0
= 0 11254
= 11254 0
+ 10017 1226
+ 10016 1225
= 11310 9742
+ 10024 1238
= 11312 9749
+ 10027 1242
= 11314 9754
imp 11313 11315
imp 761 11316
+ 10035 1255
= 11318 8
+ 10038 1259
= 11320 807
imp 11319 11321
imp 761 11322
all 11323
+ 10047 1273
= 11325 8
+ 10050 1277
= 11327 399
imp 11326 11328
imp 812 11329
all 11330
all 11331
+ 836 2450
+ 796 11333
+ 769 11334
+ 750 11335
+ 11336 101
= 11337 8
+ 51 11336
+ 11339 847
= 11340 399
imp 11338 11341
imp 812 11342
all 11343
all 11344
all 11345
spec 863 10016 875
spec 11346 1225 11347
spec 11332 1 11348
spec 11324 9742 11349
spec 11317 0 11350
mp 761 11351 881
+ 10015 1224
= 11353 9741
+ 10023 1237
= 11355 9748
+ 10066 1311
= 11357 9806
imp 11356 11358
imp 761 11359
+ 10034 1254
= 11361 8
+ 10073 1319
= 11363 807
imp 11362 11364
imp 761 11365
all 11366
+ 10046 1272
= 11368 8
+ 10081 1328
= 11370 399
imp 11369 11371
imp 812 11372
all 11373
all 11374
+ 11335 101
= 11376 8
+ 51 11335
+ 11378 847
= 11379 399
imp 11377 11380
imp 812 11381
all 11382
all 11383
all 11384
spec 863 10015 875
spec 11385 1224 11386
spec 11375 1 11387
spec 11367 9741 11388
spec 11360 8 11389
mp 761 11390 881
+ 10014 1223
= 11392 9740
+ 10022 1236
= 11394 9747
+ 10097 1356
= 11396 9849
imp 11395 11397
imp 761 11398
+ 10033 1253
= 11400 8
+ 10104 1364
= 11402 807
imp 11401 11403
imp 761 11404
all 11405
+ 10045 1271
= 11407 8
+ 10112 1373
= 11409 399
imp 11408 11410
imp 812 11411
all 11412
all 11413
+ 11334 101
= 11415 8
+ 51 11334
+ 11417 847
= 11418 399
imp 11416 11419
imp 812 11420
all 11421
all 11422
all 11423
spec 863 10014 875
spec 11424 1223 11425
spec 11414 1 11426
spec 11406 9740 11427
spec 11399 20 11428
mp 761 11429 881
+ 10013 1222
= 11431 6361
+ 10021 1235
= 11433 6373
+ 10128 1401
= 11435 9892
imp 11434 11436
imp 761 11437
+ 10032 1252
= 11439 8
+ 10135 1409
= 11441 807
imp 11440 11442
imp 761 11443
all 11444
+ 10044 1270
= 11446 8
+ 10143 1418
= 11448 399
imp 11447 11449
imp 812 11450
all 11451
all 11452
+ 11333 101
= 11454 8
+ 51 11333
+ 11456 847
= 11457 399
imp 11455 11458
imp 812 11459
all 11460
all 11461
all 11462
spec 863 10013 875
spec 11463 1222 11464
spec 11453 1 11465
spec 11445 6361 11466
spec 11438 101 11467
mp 761 11468 881
+ 10155 1446
= 11470 6503
imp 7462 11471
imp 993 11472
+ 10160 1454
= 11474 947
imp 7468 11475
imp 993 11476
all 11477
+ 10166 1463
= 11479 399
imp 7475 11480
imp 1012 11481
all 11482
all 11483
+ 55 2450
+ 11485 847
= 11486 399
imp 2630 11487
imp 1012 11488
all 11489
all 11490
all 11491
spec 1041 751 1054
spec 11492 1216 11493
spec 11484 54 11494
spec 11478 6360 11495
spec 11473 116 11496
mp 993 11497 1060
mp 7460 11498 7513
mp 11432 11469 11499
mp 11393 11430 11500
mp 11354 11391 11501
mp 11311 11352 11502
+ 728 10024
= 315 11504
+ 11504 0
= 11254 11506
imp 1547 11507
imp 11505 11508
= 1201 8
= 11267 11
imp 1553 11511
imp 11510 11512
all 11513
= 4861 8
+ 4861 20
= 11516 11
imp 357 11517
imp 11515 11518
all 11519
all 11520
spec 466 312 531
spec 11521 583 11522
spec 11514 10017 11523
spec 11509 1226 11524
mp 10183 11525 10350
mp 1543 11526 3011
subst 11308 11309 9743 11503 11527
refl 11297
law 11529
subst 11307 11297 9743 11528 11530
+ 9743 4504
+ 9742 4503
= 11533 9742
+ 9749 4509
= 11535 9749
+ 9754 4512
= 11537 9754
imp 11536 11538
imp 761 11539
+ 9762 4518
= 11541 8
+ 9765 4521
= 11543 807
imp 11542 11544
imp 761 11545
all 11546
+ 9773 4528
= 11548 8
+ 9776 4531
= 11550 399
imp 11549 11551
imp 812 11552
all 11553
all 11554
spec 9795 4503 9796
spec 11555 1 11556
spec 11547 9742 11557
spec 11540 0 11558
mp 761 11559 881
+ 9741 4502
= 11561 9741
+ 9748 4508
= 11563 9748
+ 9806 4563
= 11565 9806
imp 11564 11566
imp 761 11567
+ 9761 4517
= 11569 8
+ 9814 4570
= 11571 807
imp 11570 11572
imp 761 11573
all 11574
+ 9772 4527
= 11576 8
+ 9822 4578
= 11578 399
imp 11577 11579
imp 812 11580
all 11581
all 11582
spec 9838 4502 9839
spec 11583 1 11584
spec 11575 9741 11585
spec 11568 8 11586
mp 761 11587 881
+ 9740 3016
= 11589 9740
+ 9747 3023
= 11591 9747
+ 9849 4605
= 11593 9849
imp 11592 11594
imp 761 11595
+ 9760 3033
= 11597 8
+ 9857 4612
= 11599 807
imp 11598 11600
imp 761 11601
all 11602
+ 9771 3044
= 11604 8
+ 9865 4620
= 11606 399
imp 11605 11607
imp 812 11608
all 11609
all 11610
spec 9881 3016 9882
spec 11611 1 11612
spec 11603 9740 11613
spec 11596 20 11614
mp 761 11615 881
+ 9892 3131
= 11617 9892
imp 7189 11618
imp 761 11619
+ 9899 3136
= 11621 807
imp 7195 11622
imp 761 11623
all 11624
+ 9907 3142
= 11626 399
imp 7203 11627
imp 812 11628
all 11629
all 11630
spec 9921 2396 9922
spec 11631 1 11632
spec 11625 6361 11633
spec 11620 101 11634
mp 761 11635 881
mp 7187 11636 7295
mp 11590 11616 11637
mp 11562 11588 11638
mp 11534 11560 11639
= 11298 9743
= 11246 9989
= 11305 9991
imp 4775 11643
imp 11642 11644
= 11265 8
+ 11265 1
= 11647 11
imp 4775 11648
imp 11646 11649
all 11650
= 11284 8
+ 11284 20
= 11653 11
imp 357 11654
imp 11652 11655
all 11656
all 11657
spec 466 11298 531
spec 11658 1 11659
spec 11651 9743 11660
spec 11645 4504 11661
= 11246 0
+ 54 11252
+ 54 11245
= 11665 0
+ 2395 7731
+ 2394 7730
= 11668 9742
+ 2405 7736
= 11670 9749
+ 2412 7739
= 11672 9754
imp 11671 11673
imp 761 11674
+ 2419 7745
= 11676 8
+ 2426 7748
= 11678 807
imp 11677 11679
imp 761 11680
all 11681
+ 2434 7755
= 11683 8
+ 2441 7758
= 11685 399
imp 11684 11686
imp 812 11687
all 11688
all 11689
spec 2464 7730 2465
spec 11690 1 11691
spec 11682 9742 11692
spec 11675 0 11693
mp 761 11694 881
+ 2393 7729
= 11696 9741
+ 2404 7735
= 11698 9748
+ 2475 7787
= 11700 9806
imp 11699 11701
imp 761 11702
+ 2418 7744
= 11704 8
+ 2483 7794
= 11706 807
imp 11705 11707
imp 761 11708
all 11709
+ 2433 7754
= 11711 8
+ 2492 7802
= 11713 399
imp 11712 11714
imp 812 11715
all 11716
all 11717
spec 2509 7729 2510
spec 11718 1 11719
spec 11710 9741 11720
spec 11703 8 11721
mp 761 11722 881
+ 753 5294
= 11724 9740
+ 772 5301
= 11726 9747
+ 2520 7829
= 11728 9849
imp 11727 11729
imp 761 11730
+ 799 5311
= 11732 8
+ 2528 7836
= 11734 807
imp 11733 11735
imp 761 11736
all 11737
+ 823 5322
= 11739 8
+ 2537 7844
= 11741 399
imp 11740 11742
imp 812 11743
all 11744
all 11745
spec 2554 5294 2555
spec 11746 1 11747
spec 11738 9740 11748
spec 11731 20 11749
mp 761 11750 881
+ 997 5437
= 11752 9892
imp 7434 11753
imp 761 11754
+ 1006 5442
= 11756 807
imp 7440 11757
imp 761 11758
all 11759
+ 1016 5448
= 11761 399
imp 7447 11762
imp 812 11763
all 11764
all 11765
spec 3155 1217 3156
spec 11766 1 11767
spec 11760 6361 11768
spec 11755 101 11769
mp 761 11770 881
mp 7432 11771 7514
mp 11725 11751 11772
mp 11697 11723 11773
mp 11669 11695 11774
= 11252 7731
= 11245 0
= 11665 2683
imp 11777 11778
imp 2681 11779
= 11264 0
+ 54 11264
= 11782 11
imp 11781 11783
imp 2687 11784
all 11785
spec 2697 11252 2698
spec 11786 2395 11787
spec 11780 7731 11788
mp 2679 11789 2767
+ 1226 1903
+ 1225 1902
= 11792 7730
+ 1238 1915
= 11794 7736
+ 1242 1919
= 11796 7739
imp 11795 11797
imp 761 11798
+ 1255 1932
= 11800 8
+ 1259 1936
= 11802 807
imp 11801 11803
imp 761 11804
all 11805
+ 1273 1950
= 11807 8
+ 1277 1954
= 11809 399
imp 11808 11810
imp 812 11811
all 11812
all 11813
spec 4315 1902 4316
spec 11814 1 11815
spec 11806 7730 11816
spec 11799 0 11817
mp 761 11818 881
+ 1224 1901
= 11820 7729
+ 1237 1914
= 11822 7735
+ 1311 1986
= 11824 7787
imp 11823 11825
imp 761 11826
+ 1254 1931
= 11828 8
+ 1319 1994
= 11830 807
imp 11829 11831
imp 761 11832
all 11833
+ 1272 1949
= 11835 8
+ 1328 2003
= 11837 399
imp 11836 11838
imp 812 11839
all 11840
all 11841
spec 4354 1901 4355
spec 11842 1 11843
spec 11834 7729 11844
spec 11827 8 11845
mp 761 11846 881
+ 1356 2031
= 11848 7829
imp 8652 11849
imp 761 11850
+ 1364 2039
= 11852 807
imp 8659 11853
imp 761 11854
all 11855
+ 1373 2048
= 11857 399
imp 8667 11858
imp 812 11859
all 11860
all 11861
spec 4393 1900 4394
spec 11862 1 11863
spec 11856 5294 11864
spec 11851 20 11865
mp 761 11866 881
mp 8650 11867 8746
mp 11821 11847 11868
mp 11793 11819 11869
= 11245 4475
imp 2189 11871
imp 4474 11872
= 11264 11
imp 2195 11874
imp 4479 11875
all 11876
spec 4490 116 4491
spec 11877 1226 11878
spec 11873 1903 11879
mp 1543 11880 3011
mp 2185 11881 2387
subst 11777 11791 7731 11870 11882
mp 11776 11790 11883
subst 11666 11667 9743 11775 11884
spec 468 11252 531
subst 11663 11664 9743 11885 11886
mp 11641 11662 11887
mp 4753 11888 4812
subst 11306 11532 9743 11640 11889
subst 11306 9743 11297 11531 11890
mp 11303 11304 11891
intro 11892
mp 11263 11301 11893
= 6265 671
imp 11895 83
all 11896
imp 11897 83
= 11272 4957
imp 11899 83
all 11900
imp 11901 83
imp 4898 11902
imp 11898 11903
+ 4861 0
= 11905 697
imp 11906 83
all 11907
imp 11908 83
+ 11516 0
= 11910 4970
imp 11911 83
all 11912
imp 11913 83
imp 97 11914
imp 11909 11915
all 11916
+ 11167 0
= 11918 101
imp 11919 83
all 11920
imp 11921 83
+ 11167 20
+ 11923 0
= 11924 124
imp 11925 83
all 11926
imp 11927 83
imp 97 11928
imp 11922 11929
all 11930
all 11931
spec 133 312 531
spec 11932 583 11933
spec 11917 583 11934
spec 11904 116 11935
mp 596 11936 531
mp 602 11937 531
mp 11259 11894 11938
mp 11251 11253 11939
intro 11940
mp 11243 11244 11941
mp 596 531 11942
mp 6282 11242 11943
mp 590 531 11944
intro 11945
mp 597 6281 11946
intro 11947
dne 11948
mp 590 531 11949
intro 11950
gen 11951
mp 588 531 11952
intro 11953
dne 11954
mp 582 531 11955
intro 11956
gen 11957
mp 561 531 11958
intro 11959
dne 11960
intro 11961
mp 576 531 531
intro 11963
intro 11964
mp 578 531 11965
intro 11966
dne 11967
mp 576 11962 11968
intro 11969
mp 571 531 531
intro 11971
intro 11972
mp 578 531 11973
intro 11974
dne 11975
mp 571 11970 11976
intro 11977
mp 562 531 531
intro 11979
intro 11980
mp 564 531 11981
intro 11982
dne 11983
mp 562 11978 11984
intro 11985
mp 556 531 531
intro 11987
intro 11988
mp 564 531 11989
intro 11990
dne 11991
mp 556 11986 11992
intro 11993
= 541 1
imp 11995 83
all 11996
imp 11997 83
imp 11998 83
+ 583 0
= 12000 8
imp 12001 83
all 12002
imp 12003 83
imp 12004 83
= 10 583
imp 12006 83
all 12007
imp 12008 83
imp 12005 12009
spec 310 538 531
spec 12010 1 12011
= 213 1
imp 12013 83
all 12014
imp 12015 83
spec 161 1 531
= 213 583
imp 12018 83
all 12019
imp 12020 83
imp 12004 217
imp 12021 12022
imp 97 217
imp 295 12024
all 12025
spec 114 54 531
spec 12026 538 12027
spec 12023 1 12028
= 1504 538
spec 550 101 531
+ 730 54
+ 470 12032
+ 728 12033
+ 51 12034
= 0 497
= 497 0
+ 730 1
+ 470 12038
+ 728 12039
+ 51 12040
+ 748 54
+ 470 12042
+ 728 12043
+ 51 12044
+ 12041 12045
+ 12040 12044
= 12047 12034
+ 731 1
+ 748 12049
+ 470 12050
+ 749 54
+ 748 12052
+ 470 12053
+ 12051 12054
+ 731 54
+ 748 12056
+ 470 12057
= 12055 12058
+ 51 12051
+ 51 12054
+ 12060 12061
+ 51 12058
= 12062 12063
imp 12059 12064
imp 761 12065
= 2910 8
+ 51 1894
+ 51 753
+ 12068 12069
= 12070 807
imp 12067 12071
imp 761 12072
all 12073
= 2912 8
= 2914 399
imp 12075 12076
imp 812 12077
all 12078
all 12079
+ 1925 101
= 12081 8
+ 2038 847
= 12083 399
imp 12082 12084
imp 812 12085
all 12086
all 12087
all 12088
spec 863 12040 875
spec 12089 12044 12090
spec 12080 1 12091
spec 12074 12034 12092
spec 12066 0 12093
mp 761 12094 881
+ 12039 12043
= 12096 12033
+ 12050 12053
= 12098 12057
+ 51 12050
+ 51 12053
+ 12100 12101
+ 51 12057
= 12102 12103
imp 12099 12104
imp 761 12105
= 2938 8
+ 51 1893
+ 51 752
+ 12108 12109
= 12110 807
imp 12107 12111
imp 761 12112
all 12113
= 2940 8
= 2942 399
imp 12115 12116
imp 812 12117
all 12118
all 12119
+ 1924 101
= 12121 8
+ 2083 847
= 12123 399
imp 12122 12124
imp 812 12125
all 12126
all 12127
all 12128
spec 863 12039 875
spec 12129 12043 12130
spec 12120 1 12131
spec 12114 12033 12132
spec 12106 8 12133
mp 761 12134 881
+ 12038 12042
= 12136 12032
+ 12049 12052
= 12138 12056
+ 51 12049
+ 51 12052
+ 12140 12141
+ 51 12056
= 12142 12143
imp 12139 12144
imp 761 12145
= 1790 8
+ 51 1570
+ 51 751
+ 12148 12149
= 12150 807
imp 12147 12151
imp 761 12152
all 12153
= 1792 8
= 2966 399
imp 12155 12156
imp 812 12157
all 12158
all 12159
+ 1599 101
= 12161 8
+ 2128 847
= 12163 399
imp 12162 12164
imp 812 12165
all 12166
all 12167
all 12168
spec 863 12038 875
spec 12169 12042 12170
spec 12160 1 12171
spec 12154 12032 12172
spec 12146 20 12173
mp 761 12174 881
spec 1836 101 1858
mp 993 12176 1060
mp 932 12177 988
mp 12137 12175 12178
mp 12097 12135 12179
mp 12048 12095 12180
= 54 12045
= 101 12041
+ 728 12051
= 116 12184
+ 12184 0
= 497 12186
imp 2703 12187
imp 12185 12188
= 583 11
imp 2703 12190
imp 7018 12191
all 12192
spec 7030 54 7031
spec 12193 12041 12194
spec 12189 12045 12195
= 0 12184
= 12184 0
+ 1 12040
+ 1 12051
= 12200 5
= 12051 0
+ 1 12039
+ 1 12050
= 12204 5
= 12050 0
+ 1 12038
+ 1 12049
= 12208 5
= 12049 0
= 12049 2
refl 12038
law 12212
subst 12211 730 101 2809 12213
subst 12210 2785 101 2787 12214
refl 12207
law 12216
subst 12209 12038 101 12215 12217
+ 0 12049
= 12050 12219
refl 12039
law 12221
subst 12220 470 1 2270 12222
subst 12206 12207 589 12218 12223
subst 12206 589 101 2772 12224
refl 12203
law 12226
subst 12205 12039 101 12225 12227
+ 0 12050
= 12051 12229
refl 12040
law 12231
subst 12230 728 1 2281 12232
subst 12202 12203 589 12228 12233
subst 12202 589 101 2772 12234
refl 12199
law 12236
subst 12201 12040 101 12235 12237
+ 0 12051
= 12184 12239
refl 12041
law 12241
subst 12240 51 1 2292 12242
subst 12198 12199 589 12238 12243
subst 12198 589 101 2772 12244
subst 12197 12041 101 12245 12242
mp 12183 12196 12246
= 54 12044
spec 2706 12044 2708
= 54 12043
spec 2712 12043 2718
= 54 12042
spec 2722 12042 2728
spec 2732 54 2738
mp 2750 12254 2761
mp 12252 12253 12255
mp 12250 12251 12256
mp 12248 12249 12257
mp 12182 12247 12258
subst 12037 12046 12035 12181 12259
refl 538
law 12261
subst 12036 538 12035 12260 12262
+ 12045 12041
+ 12044 12040
= 12265 12034
+ 12054 12051
= 12267 12058
+ 12061 12060
= 12269 12063
imp 12268 12270
imp 761 12271
+ 753 1894
= 12273 8
+ 12069 12068
= 12275 807
imp 12274 12276
imp 761 12277
all 12278
+ 772 1908
= 12280 8
+ 2520 2030
= 12282 399
imp 12281 12283
imp 812 12284
all 12285
all 12286
+ 799 101
= 12288 8
+ 2528 847
= 12290 399
imp 12289 12291
imp 812 12292
all 12293
all 12294
all 12295
spec 863 12044 875
spec 12296 12040 12297
spec 12287 1 12298
spec 12279 12034 12299
spec 12272 0 12300
mp 761 12301 881
+ 12043 12039
= 12303 12033
+ 12053 12050
= 12305 12057
+ 12101 12100
= 12307 12103
imp 12306 12308
imp 761 12309
+ 752 1893
= 12311 8
+ 12109 12108
= 12313 807
imp 12312 12314
imp 761 12315
all 12316
+ 771 1907
= 12318 8
+ 997 2075
= 12320 399
imp 12319 12321
imp 812 12322
all 12323
all 12324
+ 798 101
= 12326 8
+ 1006 847
= 12328 399
imp 12327 12329
imp 812 12330
all 12331
all 12332
all 12333
spec 863 12043 875
spec 12334 12039 12335
spec 12325 1 12336
spec 12317 12033 12337
spec 12310 8 12338
mp 761 12339 881
+ 12042 12038
= 12341 12032
+ 12052 12049
= 12343 12056
+ 12141 12140
= 12345 12143
imp 12344 12346
imp 761 12347
= 9380 8
+ 12149 12148
= 12350 807
imp 12349 12351
imp 761 12352
all 12353
= 9382 8
+ 1067 2120
= 12356 399
imp 12355 12357
imp 812 12358
all 12359
all 12360
+ 797 101
= 12362 8
+ 1076 847
= 12364 399
imp 12363 12365
imp 812 12366
all 12367
all 12368
all 12369
spec 863 12042 875
spec 12370 12038 12371
spec 12361 1 12372
spec 12354 12032 12373
spec 12348 20 12374
mp 761 12375 881
spec 9411 101 9423
mp 932 12377 988
mp 993 12378 1060
mp 12342 12376 12379
mp 12304 12340 12380
mp 12266 12302 12381
+ 728 12054
= 54 12383
+ 12383 0
= 2391 12385
imp 2682 12386
imp 12384 12387
spec 2691 12045 2699
spec 12388 12041 12389
= 992 0
+ 748 1
+ 470 12392
+ 728 12393
+ 51 12394
+ 12045 12395
+ 12044 12394
= 12397 12044
+ 749 1
+ 748 12399
+ 470 12400
+ 12054 12401
= 12402 12054
+ 51 12401
+ 12061 12404
= 12405 12061
imp 12403 12406
imp 761 12407
= 3092 8
+ 51 3016
+ 12069 12410
= 12411 807
imp 12409 12412
imp 761 12413
all 12414
= 3094 8
+ 2520 4605
= 12417 399
imp 12416 12418
imp 812 12419
all 12420
all 12421
spec 12296 12394 12297
spec 12422 1 12423
spec 12415 12044 12424
spec 12408 0 12425
mp 761 12426 881
+ 12043 12393
= 12428 12043
+ 12053 12400
= 12430 12053
+ 51 12400
+ 12101 12432
= 12433 12101
imp 12431 12434
imp 761 12435
= 2561 8
+ 51 2396
+ 12109 12438
= 12439 807
imp 12437 12440
imp 761 12441
all 12442
= 2563 8
= 3132 399
imp 12444 12445
imp 812 12446
all 12447
all 12448
spec 12334 12393 12335
spec 12449 1 12450
spec 12443 12043 12451
spec 12436 8 12452
mp 761 12453 881
+ 12042 12392
= 12455 12042
+ 12052 12399
= 12457 12052
+ 51 12399
+ 12141 12459
= 12460 12141
imp 12458 12461
imp 761 12462
= 2603 8
+ 51 1898
+ 12149 12465
= 12466 807
imp 12464 12467
imp 761 12468
all 12469
= 2605 8
= 2608 399
imp 12471 12472
imp 812 12473
all 12474
all 12475
spec 12370 12392 12371
spec 12476 1 12477
spec 12470 12042 12478
spec 12463 20 12479
mp 761 12480 881
spec 2648 101 2669
mp 761 12482 881
mp 993 12483 1060
mp 12456 12481 12484
mp 12429 12454 12485
mp 12398 12427 12486
= 1 12395
= 992 12385
imp 4775 12489
imp 12384 12490
= 992 11
imp 4775 12492
imp 2687 12493
all 12494
spec 2697 1 2698
spec 12495 12045 12496
spec 12491 12395 12497
mp 12182 12498 12258
= 1 12394
spec 4777 12394 4778
= 1 12393
spec 4782 12393 4783
= 1 12392
spec 4787 12392 4788
spec 4792 1 4793
mp 4800 12506 4806
mp 12504 12505 12507
mp 12502 12503 12508
mp 12500 12501 12509
mp 12488 12499 12510
subst 12391 12396 12045 12487 12511
spec 468 1 531
subst 2703 992 12045 12512 12513
mp 12182 12390 12514
mp 12183 12515 12246
subst 2392 12264 12035 12382 12516
subst 2392 12035 538 12263 12517
mp 12030 12031 12518
intro 12519
mp 552 12029 12520
mp 11998 12521 531
mp 12016 12017 12522
intro 12523
mp 11999 12012 12524
mp 552 531 12525
mp 579 11994 12526
intro 12527
mp 565 12528 12526
intro 12529
s 497
+ 12531 0
= 12532 116
imp 12533 83
all 12534
imp 12535 83
imp 12536 83
s 583
+ 12538 0
= 12539 8
imp 12540 83
all 12541
imp 12542 83
imp 12543 83
= 11 583
imp 12545 83
all 12546
imp 12547 83
imp 12544 12548
spec 458 538 531
spec 12549 101 12550
= 313 116
imp 12552 83
all 12553
imp 12554 83
spec 161 101 531
= 313 12531
imp 12557 83
all 12558
imp 12559 83
= 591 12538
imp 12561 83
all 12562
imp 12563 83
imp 12543 4956
imp 12564 12565
= 6265 20
imp 12567 83
all 12568
imp 12569 83
imp 97 6269
imp 12570 12571
all 12572
s 538
spec 114 225 531
spec 12573 12574 12575
spec 12566 101 12576
+ 225 54
= 12578 12574
spec 12558 54 531
+ 312 54
= 12581 0
+ 730 512
+ 470 12583
+ 728 12584
+ 51 12585
= 0 12531
= 12531 0
+ 54 538
+ 54 497
= 12590 0
+ 12045 12035
+ 12044 12034
= 12593 12585
+ 12054 12058
+ 731 512
+ 748 12596
+ 470 12597
= 12595 12598
+ 12061 12063
+ 51 12598
= 12600 12601
imp 12599 12602
imp 761 12603
+ 753 1223
= 12605 8
+ 51 1223
+ 12069 12607
= 12608 807
imp 12606 12609
imp 761 12610
all 12611
+ 772 1236
= 12613 8
+ 2520 1356
= 12615 399
imp 12614 12616
imp 812 12617
all 12618
all 12619
spec 12296 12034 12297
spec 12620 1 12621
spec 12612 12585 12622
spec 12604 0 12623
mp 761 12624 881
+ 12043 12033
= 12626 12584
+ 12053 12057
= 12628 12597
+ 12101 12103
+ 51 12597
= 12630 12631
imp 12629 12632
imp 761 12633
+ 752 1222
= 12635 8
+ 51 1222
+ 12109 12637
= 12638 807
imp 12636 12639
imp 761 12640
all 12641
+ 771 1235
= 12643 8
+ 997 1401
= 12645 399
imp 12644 12646
imp 812 12647
all 12648
all 12649
spec 12334 12033 12335
spec 12650 1 12651
spec 12642 12584 12652
spec 12634 8 12653
mp 761 12654 881
+ 12042 12032
= 12656 12583
+ 12052 12056
= 12658 12596
+ 12141 12143
+ 51 12596
= 12660 12661
imp 12659 12662
imp 761 12663
= 7459 8
+ 51 1216
+ 12149 12666
= 12667 807
imp 12665 12668
imp 761 12669
all 12670
= 7461 8
+ 1067 1446
= 12673 399
imp 12672 12674
imp 812 12675
all 12676
all 12677
spec 12370 12032 12371
spec 12678 1 12679
spec 12671 12583 12680
spec 12664 20 12681
mp 761 12682 881
spec 7490 101 7510
mp 932 12684 988
mp 1487 12685 1535
mp 12657 12683 12686
mp 12627 12655 12687
mp 12594 12625 12688
= 538 12035
= 12590 12385
imp 12037 12691
imp 12384 12692
= 583 0
+ 54 583
= 12695 11
imp 12694 12696
imp 2687 12697
all 12698
spec 2697 538 2698
spec 12699 12045 12700
spec 12693 12035 12701
mp 12182 12702 12258
mp 12690 12703 12260
subst 12591 12592 12586 12689 12704
spec 468 538 531
subst 12588 12589 12586 12705 12706
refl 12574
law 12708
subst 12587 12574 12586 12707 12709
+ 12035 12045
+ 12034 12044
= 12712 12585
+ 12058 12054
= 12714 12598
+ 12063 12061
= 12716 12601
imp 12715 12717
imp 761 12718
+ 1223 753
= 12720 8
+ 12607 12069
= 12722 807
imp 12721 12723
imp 761 12724
all 12725
+ 1236 772
= 12727 8
+ 1356 2520
= 12729 399
imp 12728 12730
imp 812 12731
all 12732
all 12733
+ 1253 101
= 12735 8
+ 1364 847
= 12737 399
imp 12736 12738
imp 812 12739
all 12740
all 12741
all 12742
spec 863 12034 875
spec 12743 12044 12744
spec 12734 1 12745
spec 12726 12585 12746
spec 12719 0 12747
mp 761 12748 881
+ 12033 12043
= 12750 12584
+ 12057 12053
= 12752 12597
+ 12103 12101
= 12754 12631
imp 12753 12755
imp 761 12756
+ 1222 752
= 12758 8
+ 12637 12109
= 12760 807
imp 12759 12761
imp 761 12762
all 12763
+ 1235 771
= 12765 8
+ 1401 997
= 12767 399
imp 12766 12768
imp 812 12769
all 12770
all 12771
+ 1252 101
= 12773 8
+ 1409 847
= 12775 399
imp 12774 12776
imp 812 12777
all 12778
all 12779
all 12780
spec 863 12033 875
spec 12781 12043 12782
spec 12772 1 12783
spec 12764 12584 12784
spec 12757 8 12785
mp 761 12786 881
+ 12032 12042
= 12788 12583
+ 12056 12052
= 12790 12596
+ 12143 12141
= 12792 12661
imp 12791 12793
imp 761 12794
= 6498 8
+ 12666 12149
= 12797 807
imp 12796 12798
imp 761 12799
all 12800
= 6500 8
+ 1446 1067
= 12803 399
imp 12802 12804
imp 812 12805
all 12806
all 12807
+ 1247 101
= 12809 8
+ 1454 847
= 12811 399
imp 12810 12812
imp 812 12813
all 12814
all 12815
all 12816
spec 863 12032 875
spec 12817 12042 12818
spec 12808 1 12819
spec 12801 12583 12820
spec 12795 20 12821
mp 761 12822 881
spec 6531 101 6551
mp 993 12824 1060
mp 1487 12825 1535
mp 12789 12823 12826
mp 12751 12787 12827
mp 12713 12749 12828
= 225 12035
+ 728 12058
= 312 12831
+ 12831 0
= 12581 12833
imp 2703 12834
imp 12832 12835
= 315 8
+ 315 54
= 12838 11
imp 2703 12839
imp 12837 12840
all 12841
+ 1201 20
= 12843 11
imp 357 12844
imp 11510 12845
all 12846
all 12847
spec 466 225 531
spec 12848 54 12849
spec 12842 12035 12850
spec 12836 12045 12851
mp 12182 12390 12258
mp 12183 12853 12246
subst 2392 12264 12035 12382 12854
subst 1195 1504 12035 12855 2848
mp 12830 12852 12856
mp 12182 12857 12258
subst 12582 12711 12586 12829 12858
subst 12582 12586 12574 12710 12859
mp 12579 12580 12860
intro 12861
mp 12560 12577 12862
mp 12536 12863 531
mp 12555 12556 12864
intro 12865
mp 12537 12551 12866
mp 537 531 12867
mp 539 12530 12868
intro 12869
imp 580 83
imp 567 12871
mp 580 531 531
intro 12873
intro 12874
mp 12872 531 12875
intro 12876
dne 12877
mp 580 12870 12878
intro 12879
mp 567 531 531
intro 12881
intro 12882
mp 12872 531 12883
intro 12884
dne 12885
mp 567 12880 12886
intro 12887
imp 566 83
imp 548 12889
mp 566 531 531
intro 12891
intro 12892
mp 12890 531 12893
intro 12894
dne 12895
mp 566 12888 12896
intro 12897
mp 548 531 531
intro 12899
intro 12900
mp 12890 531 12901
intro 12902
dne 12903
mp 548 12898 12904
intro 12905
imp 546 83
imp 540 12907
mp 546 531 531
intro 12909
intro 12910
mp 12908 531 12911
intro 12912
dne 12913
mp 546 12906 12914
intro 12915
mp 540 531 531
intro 12917
intro 12918
mp 12908 531 12919
intro 12920
dne 12921
mp 540 12916 12922
intro 12923
mp 522 531 12924
= 101 1
= 5 116
imp 12927 83
all 12928
imp 12929 83
= 117 1
imp 12931 83
all 12932
imp 12933 83
= 2325 8
imp 12935 83
all 12936
imp 12937 83
= 11 314
imp 12939 83
all 12940
imp 12941 83
imp 12942 2682
imp 12938 12943
spec 194 101 531
spec 12944 1 12945
= 213 116
imp 12947 83
all 12948
imp 12949 83
imp 12950 83
imp 217 83
imp 12952 526
spec 458 1 531
spec 12953 101 12954
+ 646 116
s 12956
+ 12957 0
= 12958 12956
imp 12959 83
all 12960
imp 12961 83
+ 655 101
spec 161 12963 531
+ 659 54
+ 12965 0
= 12966 12956
imp 12967 83
all 12968
imp 12969 83
= 12958 12965
imp 12971 83
all 12972
imp 12973 83
+ 673 314
s 12975
+ 12976 0
+ 679 54
= 12977 12978
imp 12979 83
all 12980
imp 12981 83
+ 12978 0
= 12983 8
imp 12984 83
all 12985
imp 12986 83
= 12977 8
imp 12988 83
all 12989
imp 12990 83
imp 12987 12991
imp 12982 12992
+ 699 477
s 12994
+ 12995 0
= 12996 20
imp 12997 83
all 12998
imp 12999 83
= 12996 8
imp 13001 83
all 13002
imp 13003 83
imp 97 13004
imp 13000 13005
all 13006
+ 717 54
s 12963
spec 114 13009 531
spec 13007 13008 13010
spec 12993 12963 13011
+ 13009 1
= 13013 13008
spec 12972 1 531
+ 12957 1
= 13016 0
= 0 12965
= 12965 0
+ 747 2395
+ 746 2394
= 13021 3252
+ 768 2405
= 13023 3258
+ 782 2412
= 13025 3261
imp 13024 13026
imp 761 13027
+ 795 2419
= 13029 8
+ 804 2426
= 13031 807
imp 13030 13032
imp 761 13033
all 13034
+ 819 2434
= 13036 8
+ 828 2441
= 13038 399
imp 13037 13039
imp 812 13040
all 13041
all 13042
spec 854 2394 876
spec 13043 1 13044
spec 13035 3252 13045
spec 13028 0 13046
mp 761 13047 881
+ 745 2393
= 13049 3251
+ 767 2404
= 13051 3257
+ 887 2475
= 13053 3318
imp 13052 13054
imp 761 13055
+ 794 2418
= 13057 8
+ 896 2483
= 13059 807
imp 13058 13060
imp 761 13061
all 13062
+ 818 2433
= 13064 8
+ 905 2492
= 13066 399
imp 13065 13067
imp 812 13068
all 13069
all 13070
spec 922 2393 923
spec 13071 1 13072
spec 13063 3251 13073
spec 13056 8 13074
mp 761 13075 881
+ 935 2520
= 13077 3360
imp 934 13078
imp 761 13079
+ 944 2528
= 13081 807
imp 943 13082
imp 761 13083
all 13084
+ 955 2537
= 13086 399
imp 954 13087
imp 812 13088
all 13089
all 13090
+ 965 847
= 13092 399
imp 964 13093
imp 812 13094
all 13095
all 13096
all 13097
spec 863 744 875
spec 13098 753 13099
spec 13091 1 13100
spec 13085 736 13101
spec 13080 20 13102
mp 761 13103 881
mp 930 13104 1181
mp 13050 13076 13105
mp 13022 13048 13106
= 12965 1190
imp 2703 13108
imp 1188 13109
= 12978 11
imp 2703 13111
imp 1194 13112
all 13113
spec 1210 54 1211
spec 13114 747 13115
spec 13110 2395 13116
mp 1186 13117 3013
+ 2395 4504
+ 2394 4503
= 13120 2394
+ 2405 4509
= 13122 2405
+ 2412 4512
= 13124 2412
imp 13123 13125
imp 761 13126
+ 2419 4518
= 13128 8
+ 2426 4521
= 13130 807
imp 13129 13131
imp 761 13132
all 13133
+ 2434 4528
= 13135 8
+ 2441 4531
= 13137 399
imp 13136 13138
imp 812 13139
all 13140
all 13141
spec 2464 4503 2465
spec 13142 1 13143
spec 13134 2394 13144
spec 13127 0 13145
mp 761 13146 881
+ 2393 4502
= 13148 2393
+ 2404 4508
= 13150 2404
+ 2475 4563
= 13152 2475
imp 13151 13153
imp 761 13154
+ 2418 4517
= 13156 8
+ 2483 4570
= 13158 807
imp 13157 13159
imp 761 13160
all 13161
+ 2433 4527
= 13163 8
+ 2492 4578
= 13165 399
imp 13164 13166
imp 812 13167
all 13168
all 13169
spec 2509 4502 2510
spec 13170 1 13171
spec 13162 2393 13172
spec 13155 8 13173
mp 761 13174 881
= 12417 2520
imp 3095 13176
imp 761 13177
+ 2528 4612
= 13179 807
imp 3102 13180
imp 761 13181
all 13182
+ 2537 4620
= 13184 399
imp 3110 13185
imp 812 13186
all 13187
all 13188
spec 2554 3016 2555
spec 13189 1 13190
spec 13183 753 13191
spec 13178 20 13192
mp 761 13193 881
mp 3093 13194 3162
mp 13149 13175 13195
mp 13121 13147 13196
= 992 2683
imp 4775 13198
imp 2681 13199
spec 12495 2395 12496
spec 13200 4504 13201
mp 2679 13202 2767
mp 4753 13203 4812
subst 12391 13119 2395 13197 13204
subst 2703 992 2395 13205 12513
mp 2679 13118 13206
subst 13019 13020 3253 13107 13207
refl 13008
law 13209
subst 13018 13008 3253 13208 13210
+ 3253 4504
+ 3252 4503
= 13213 3252
+ 3258 4509
= 13215 3258
+ 3261 4512
= 13217 3261
imp 13216 13218
imp 761 13219
+ 3270 4518
= 13221 8
+ 3273 4521
= 13223 807
imp 13222 13224
imp 761 13225
all 13226
+ 3283 4528
= 13228 8
+ 3286 4531
= 13230 399
imp 13229 13231
imp 812 13232
all 13233
all 13234
spec 3307 4503 3308
spec 13235 1 13236
spec 13227 3252 13237
spec 13220 0 13238
mp 761 13239 881
+ 3251 4502
= 13241 3251
+ 3257 4508
= 13243 3257
+ 3318 4563
= 13245 3318
imp 13244 13246
imp 761 13247
+ 3269 4517
= 13249 8
+ 3325 4570
= 13251 807
imp 13250 13252
imp 761 13253
all 13254
+ 3282 4527
= 13256 8
+ 3333 4578
= 13258 399
imp 13257 13259
imp 812 13260
all 13261
all 13262
spec 3349 4502 3350
spec 13263 1 13264
spec 13255 3251 13265
spec 13248 8 13266
mp 761 13267 881
+ 3360 4605
= 13269 3360
imp 3359 13270
imp 761 13271
+ 3367 4612
= 13273 807
imp 3366 13274
imp 761 13275
all 13276
+ 3375 4620
= 13278 399
imp 3374 13279
imp 812 13280
all 13281
all 13282
+ 3384 847
= 13284 399
imp 3383 13285
imp 812 13286
all 13287
all 13288
all 13289
spec 863 736 875
spec 13290 3016 13291
spec 13283 1 13292
spec 13277 736 13293
spec 13272 20 13294
mp 761 13295 881
mp 3357 13296 3514
mp 13242 13268 13297
mp 13214 13240 13298
= 13009 3253
= 12957 3519
= 13016 3521
imp 4775 13302
imp 13301 13303
= 12976 8
+ 12976 1
= 13306 11
imp 4775 13307
imp 13305 13308
all 13309
= 12995 8
+ 12995 20
= 13312 11
imp 357 13313
imp 13311 13314
all 13315
all 13316
spec 466 13009 531
spec 13317 1 13318
spec 13310 3253 13319
spec 13304 4504 13320
= 12957 0
+ 54 12963
+ 54 12956
= 13324 0
= 12963 747
= 12956 0
= 13324 2683
imp 13327 13328
imp 2681 13329
= 12975 0
+ 54 12975
= 13332 11
imp 13331 13333
imp 2687 13334
all 13335
spec 2697 12963 2698
spec 13336 2395 13337
spec 13330 747 13338
mp 2679 13339 2767
= 12956 4005
imp 2682 13341
imp 4004 13342
= 12975 11
imp 2189 13344
imp 4009 13345
all 13346
spec 4021 101 4022
spec 13347 3768 13348
spec 13343 2400 13349
mp 4002 13350 4500
mp 2678 13351 2845
subst 13327 3769 747 4000 13352
mp 13326 13340 13353
subst 13325 3546 3253 3749 13354
spec 468 12963 531
subst 13322 13323 3253 13355 13356
mp 13300 13321 13357
mp 4753 13358 4812
subst 13017 13212 3253 13299 13359
subst 13017 3253 13008 13211 13360
mp 13014 13015 13361
intro 13362
mp 12974 13012 13363
= 12983 4839
imp 13365 83
all 13366
imp 13367 83
imp 217 13368
imp 4838 13369
spec 4859 54 4881
spec 13370 101 13371
mp 4833 13372 5009
mp 12950 13373 531
mp 12970 13364 13374
mp 12962 12964 13375
intro 13376
mp 12951 12955 13377
mp 12934 12946 13378
= 313 1
imp 13380 83
all 13381
imp 13382 83
imp 13383 83
imp 4956 83
imp 13385 12942
spec 458 101 531
spec 13386 1 13387
= 213 312
imp 13389 83
all 13390
imp 13391 83
= 213 315
imp 13393 83
all 13394
imp 13395 83
imp 4956 217
imp 13396 13397
spec 12026 225 12027
spec 13398 1 13399
= 1504 225
spec 13390 101 531
= 0 312
refl 225
law 13404
subst 13403 225 1579 2849 13405
mp 2679 2701 13206
mp 2678 13407 2845
subst 2392 2401 1579 2677 13408
subst 2392 1579 225 13406 13409
mp 13401 13402 13410
intro 13411
mp 13392 13400 13412
mp 13383 13413 531
mp 12016 12017 13414
intro 13415
mp 13384 13388 13416
mp 12930 13379 13417
intro 13418
mp 602 13419 6278
mp 12926 531 13420
intro 13421
+ 5092 0
= 13423 589
imp 13424 83
all 13425
imp 13426 83
spec 161 581 531
+ 538 0
= 13429 589
imp 13430 83
all 13431
imp 13432 83
= 13423 538
imp 13434 83
all 13435
imp 13436 83
= 5018 497
imp 13438 83
all 13439
imp 13440 83
= 541 8
imp 13442 83
all 13443
imp 13444 83
= 5018 8
imp 13446 83
all 13447
imp 13448 83
imp 13445 13449
imp 13441 13450
= 5025 20
imp 13452 83
all 13453
imp 13454 83
imp 97 5029
imp 13455 13456
all 13457
+ 20 54
s 581
spec 114 13460 531
spec 13458 13459 13461
spec 13451 581 13462
+ 13460 1
= 13464 13459
spec 13435 1 531
+ 5092 1
= 13467 0
= 0 538
= 538 0
+ 3019 2395
+ 3018 2394
= 13472 755
+ 3025 2405
= 13474 774
+ 3028 2412
= 13476 783
imp 13475 13477
imp 761 13478
+ 3035 2419
= 13480 8
+ 3038 2426
= 13482 807
imp 13481 13483
imp 761 13484
all 13485
+ 3046 2434
= 13487 8
+ 3049 2441
= 13489 399
imp 13488 13490
imp 812 13491
all 13492
all 13493
spec 8809 2394 8810
spec 13494 1 13495
spec 13486 755 13496
spec 13479 0 13497
mp 761 13498 881
+ 3017 2393
= 13500 754
+ 3024 2404
= 13502 773
+ 3065 2475
= 13504 888
imp 13503 13505
imp 761 13506
+ 3034 2418
= 13508 8
+ 3072 2483
= 13510 807
imp 13509 13511
imp 761 13512
all 13513
+ 3045 2433
= 13515 8
+ 3080 2492
= 13517 399
imp 13516 13518
imp 812 13519
all 13520
all 13521
spec 8848 2393 8849
spec 13522 1 13523
spec 13514 754 13524
spec 13507 8 13525
mp 761 13526 881
+ 3016 753
= 13528 753
+ 3023 772
= 13530 772
+ 3096 2520
= 13532 936
imp 13531 13533
imp 993 13534
+ 3033 799
= 13536 8
+ 3103 2528
= 13538 947
imp 13537 13539
imp 993 13540
all 13541
+ 3044 823
= 13543 8
+ 3111 2537
= 13545 399
imp 13544 13546
imp 1012 13547
all 13548
all 13549
spec 8885 753 8886
spec 13550 54 13551
spec 13542 753 13552
spec 13535 20 13553
mp 993 13554 1060
+ 2396 752
= 13556 752
+ 2406 771
= 13558 771
+ 3131 997
= 13560 997
imp 13559 13561
imp 761 13562
+ 2420 798
= 13564 8
+ 3136 1006
= 13566 807
imp 13565 13567
imp 761 13568
all 13569
+ 2435 822
= 13571 8
+ 3142 1016
= 13573 399
imp 13572 13574
imp 812 13575
all 13576
all 13577
spec 8921 752 8922
spec 13578 1 13579
spec 13570 752 13580
spec 13563 101 13581
mp 761 13582 881
+ 1898 751
= 13584 751
+ 1911 770
= 13586 770
+ 2607 1067
= 13588 1067
imp 13587 13589
imp 761 13590
+ 1928 797
= 13592 8
+ 2614 1076
= 13594 807
imp 13593 13595
imp 761 13596
all 13597
+ 1946 821
= 13599 8
+ 2622 1085
= 13601 399
imp 13600 13602
imp 812 13603
all 13604
all 13605
spec 4714 751 4715
spec 13606 1 13607
spec 13598 751 13608
spec 13591 116 13609
mp 761 13610 881
+ 2159 1114
= 13612 1114
imp 932 13613
imp 761 13614
= 13612 807
imp 1837 13616
imp 761 13617
all 13618
= 13612 399
imp 1837 13620
imp 812 13621
all 13622
all 13623
spec 4740 54 4741
spec 13624 1 13625
spec 13619 54 13626
spec 13615 314 13627
mp 761 13628 881
mp 932 13629 988
mp 13585 13611 13630
mp 13557 13583 13631
mp 13529 13555 13632
mp 13501 13527 13633
mp 13473 13499 13634
= 538 8954
imp 2703 13636
imp 8953 13637
= 497 11
imp 2703 13639
imp 8958 13640
all 13641
spec 8968 54 8969
spec 13642 3019 13643
spec 13638 2395 13644
mp 3166 13645 3241
mp 2679 13646 2767
subst 13470 13471 756 13635 13647
refl 13459
law 13649
subst 13469 13459 756 13648 13650
+ 756 4504
+ 755 4503
= 13653 755
+ 774 4509
= 13655 774
+ 783 4512
= 13657 783
imp 13656 13658
imp 761 13659
+ 801 4518
= 13661 8
+ 805 4521
= 13663 807
imp 13662 13664
imp 761 13665
all 13666
+ 825 4528
= 13668 8
+ 829 4531
= 13670 399
imp 13669 13671
imp 812 13672
all 13673
all 13674
+ 789 2452
+ 750 13676
+ 13677 101
= 13678 8
+ 51 13677
+ 13680 847
= 13681 399
imp 13679 13682
imp 812 13683
all 13684
all 13685
all 13686
spec 863 755 875
spec 13687 4503 13688
spec 13675 1 13689
spec 13667 755 13690
spec 13660 0 13691
mp 761 13692 881
+ 754 4502
= 13694 754
+ 773 4508
= 13696 773
+ 888 4563
= 13698 888
imp 13697 13699
imp 761 13700
+ 800 4517
= 13702 8
+ 897 4570
= 13704 807
imp 13703 13705
imp 761 13706
all 13707
+ 824 4527
= 13709 8
+ 906 4578
= 13711 399
imp 13710 13712
imp 812 13713
all 13714
all 13715
+ 13676 101
= 13717 8
+ 51 13676
+ 13719 847
= 13720 399
imp 13718 13721
imp 812 13722
all 13723
all 13724
all 13725
spec 863 754 875
spec 13726 4502 13727
spec 13716 1 13728
spec 13708 754 13729
spec 13701 8 13730
mp 761 13731 881
+ 936 4605
= 13733 936
imp 3095 13734
imp 993 13735
+ 945 4612
= 13737 947
imp 3102 13738
imp 993 13739
all 13740
+ 956 4620
= 13742 399
imp 3110 13743
imp 1012 13744
all 13745
all 13746
+ 55 2452
+ 13748 847
= 13749 399
imp 2546 13750
imp 1012 13751
all 13752
all 13753
all 13754
spec 1041 753 1054
spec 13755 3016 13756
spec 13747 54 13757
spec 13741 753 13758
spec 13736 20 13759
mp 993 13760 1060
mp 3093 13761 3162
mp 13695 13732 13762
mp 13654 13693 13763
= 13460 756
+ 728 774
= 5092 13766
+ 13766 0
= 13467 13768
imp 4775 13769
imp 13767 13770
= 5017 8
+ 5017 1
= 13773 11
imp 4775 13774
imp 13772 13775
all 13776
= 5024 8
+ 5024 20
= 13779 11
imp 357 13780
imp 13778 13781
all 13782
all 13783
spec 466 13460 531
spec 13784 1 13785
spec 13777 756 13786
spec 13771 4504 13787
= 5092 0
+ 54 581
= 5639 0
= 581 3019
= 589 0
= 5639 2683
imp 13793 13794
imp 2681 13795
= 5640 11
imp 623 13797
imp 2687 13798
all 13799
spec 2697 581 2698
spec 13800 2395 13801
spec 13796 3019 13802
mp 2679 13803 2767
+ 4504 3019
+ 4503 3018
= 13806 3018
+ 4509 3025
= 13808 3025
+ 4512 3028
= 13810 3028
imp 13809 13811
imp 761 13812
+ 4518 3035
= 13814 8
+ 4521 3038
= 13816 807
imp 13815 13817
imp 761 13818
all 13819
+ 4528 3046
= 13821 8
+ 4531 3049
= 13823 399
imp 13822 13824
imp 812 13825
all 13826
all 13827
spec 4552 3018 4553
spec 13828 1 13829
spec 13820 3018 13830
spec 13813 0 13831
mp 761 13832 881
+ 4502 3017
= 13834 3017
+ 4508 3024
= 13836 3024
+ 4563 3065
= 13838 3065
imp 13837 13839
imp 761 13840
+ 4517 3034
= 13842 8
+ 4570 3072
= 13844 807
imp 13843 13845
imp 761 13846
all 13847
+ 4527 3045
= 13849 8
+ 4578 3080
= 13851 399
imp 13850 13852
imp 812 13853
all 13854
all 13855
spec 4594 3017 4595
spec 13856 1 13857
spec 13848 3017 13858
spec 13841 8 13859
mp 761 13860 881
+ 3016 3016
= 13862 3016
+ 3023 3023
= 13864 3023
+ 4605 3096
= 13866 3096
imp 13865 13867
imp 932 13868
+ 3033 3033
= 13870 8
+ 4612 3103
= 13872 947
imp 13871 13873
imp 932 13874
all 13875
+ 3044 3044
= 13877 8
+ 4620 3111
= 13879 399
imp 13878 13880
imp 952 13881
all 13882
all 13883
+ 4629 966
= 13885 399
imp 4628 13886
imp 952 13887
all 13888
all 13889
all 13890
spec 981 3016 982
spec 13891 3016 13892
spec 13884 54 13893
spec 13876 3016 13894
spec 13869 20 13895
mp 932 13896 988
+ 3131 3131
= 13898 3131
imp 4646 13899
imp 761 13900
+ 3136 3136
= 13902 807
imp 4652 13903
imp 761 13904
all 13905
+ 3142 3142
= 13907 399
imp 4659 13908
imp 812 13909
all 13910
all 13911
spec 8921 2396 8922
spec 13912 1 13913
spec 13906 2396 13914
spec 13901 101 13915
mp 761 13916 881
mp 4644 13917 4748
mp 13863 13897 13918
mp 13835 13861 13919
mp 13807 13833 13920
= 589 4756
imp 3167 13922
imp 4755 13923
= 603 11
imp 2682 13925
imp 4760 13926
all 13927
spec 4769 20 4770
spec 13928 4504 13929
spec 13924 3019 13930
mp 4753 13931 4812
mp 3166 13932 3241
subst 13793 13805 3019 13921 13933
mp 13792 13804 13934
subst 13791 3020 756 3165 13935
spec 468 581 531
subst 13789 13790 756 13936 13937
mp 13765 13788 13938
mp 4753 13939 4812
subst 13468 13652 756 13764 13940
subst 13468 756 13459 13651 13941
mp 13465 13466 13942
intro 13943
mp 13437 13463 13944
= 102 1
imp 13946 83
all 13947
imp 13948 83
= 541 520
imp 13950 83
all 13951
imp 13952 83
imp 217 13953
imp 12934 13954
= 2325 1
imp 13956 83
all 13957
imp 13958 83
= 9595 520
imp 13960 83
all 13961
imp 13962 83
imp 97 13963
imp 13959 13964
all 13965
spec 9614 1 9615
spec 13966 54 13967
spec 13955 20 13968
mp 13949 13969 531
mp 268 13970 8333
mp 13433 13945 13971
mp 13427 13428 13972
intro 13973
mp 12951 12955 13974
mp 12934 12946 13975
mp 12930 13976 13417
intro 13977
mp 6283 13978 11240
intro 13979
mp 6282 13980 11943
mp 12926 531 13981
intro 13982
mp 597 13422 13983
intro 13984
dne 13985
mp 12926 531 13986
intro 13987
gen 13988
mp 588 531 13989
intro 13990
dne 13991
mp 262 531 13992
intro 13993
gen 13994
mp 561 531 13995
intro 13996
dne 13997
intro 13998
mp 576 13999 11968
intro 14000
mp 571 14001 11976
intro 14002
mp 562 14003 11984
intro 14004
mp 556 14005 11992
intro 14006
mp 579 14007 12526
intro 14008
mp 565 14009 12526
intro 14010
mp 539 14011 12868
intro 14012
mp 580 14013 12878
intro 14014
mp 567 14015 12886
intro 14016
mp 566 14017 12896
intro 14018
mp 548 14019 12904
intro 14020
mp 546 14021 12914
intro 14022
mp 540 14023 12922
intro 14024
mp 527 12925 14025
intro 14026
mp 530 533 14027
intro 14028
imp 547 2750
+ 557 54
= 14031 54
imp 14032 83
all 14033
imp 14034 83
imp 14035 83
imp 517 14036
imp 14037 83
imp 552 14038
imp 14039 83
imp 14030 14040
imp 14041 83
imp 12872 83
= 497 1
= 8 54
imp 14044 14045
= 149 583
imp 14047 83
all 14048
imp 14049 83
imp 588 83
imp 14051 83
imp 14050 14052
imp 14053 83
imp 12021 14054
imp 14055 83
imp 14046 14056
imp 14057 83
imp 14044 518
+ 584 8
= 14060 54
imp 14061 83
all 14062
imp 14063 83
imp 14064 83
imp 12009 14065
imp 14066 83
imp 12021 14067
imp 14068 83
imp 14059 14069
imp 14070 83
imp 14071 93
imp 14058 14072
= 583 1
imp 14074 14045
= 213 592
imp 14076 83
all 14077
imp 14078 83
= 149 592
imp 14080 83
all 14081
imp 14082 83
* 592 0
+ 14084 20
= 14085 54
imp 14086 83
all 14087
imp 14088 83
imp 14089 83
imp 14083 14090
imp 14091 83
imp 14079 14092
imp 14093 83
imp 14075 14094
imp 14095 83
imp 14074 518
= 10 592
imp 14098 83
all 14099
imp 14100 83
+ 14084 8
= 14102 54
imp 14103 83
all 14104
imp 14105 83
imp 14106 83
imp 14101 14107
imp 14108 83
imp 14079 14109
imp 14110 83
imp 14097 14111
imp 14112 83
imp 14113 93
imp 14096 14114
all 14115
imp 262 14045
= 421 54
imp 14118 83
all 14119
imp 14120 83
imp 14121 83
imp 420 14122
imp 14123 83
imp 268 14124
imp 14125 83
imp 14117 14126
imp 14127 83
imp 262 518
= 372 54
imp 14130 83
all 14131
imp 14132 83
imp 14133 83
imp 247 14134
imp 14135 83
imp 268 14136
imp 14137 83
imp 14129 14138
imp 14139 83
imp 14140 93
imp 14128 14141
all 14142
all 14143
spec 437 54 531
spec 14144 538 14145
spec 14116 0 14146
spec 14073 54 14147
mp 14043 14148 531
intro 2761
mp 14030 531 14150
mp 517 531 531
* 538 1
+ 14153 54
= 14154 54
spec 14033 1 531
* 497 1
+ 14157 54
= 14158 0
= 14158 3739
= 14157 0
* 1504 1
mul0 1504
law 14163
* 0 1
= 14157 14165
+ 0 116
= 117 14167
spec 18 101 531
spec 14168 54 14169
refl 14153
law 14171
subst 14166 538 1504 14170 14172
subst 14161 14162 1 14164 14173
refl 14154
law 14175
subst 14160 14153 1 14174 14176
subst 14159 931 54 988 14177
mp 14155 14156 14178
intro 14179
mp 14035 14152 14180
intro 14181
intro 14182
mp 14039 14151 14183
intro 14184
mp 14042 14149 14185
intro 14186
mp 519 14029 14187
intro 14188
= 20 20
imp 547 14190
+ 557 101
= 14192 101
imp 14193 83
all 14194
imp 14195 83
imp 14196 83
imp 509 14197
imp 14198 83
imp 552 14199
imp 14200 83
imp 14191 14201
imp 14202 83
imp 12890 83
= 20 101
imp 14044 14205
= 335 583
imp 14207 83
all 14208
imp 14209 83
+ 584 101
= 14211 116
imp 14212 83
all 14213
imp 14214 83
imp 14215 83
imp 14210 14216
imp 14217 83
imp 12021 14218
imp 14219 83
imp 14206 14220
imp 14221 83
imp 14044 369
= 14060 116
imp 14224 83
all 14225
imp 14226 83
imp 14227 83
imp 12009 14228
imp 14229 83
imp 12021 14230
imp 14231 83
imp 14223 14232
imp 14233 83
imp 14234 357
imp 14222 14235
= 8 116
imp 14074 14237
= 14085 314
imp 14239 83
all 14240
imp 14241 83
imp 14242 83
imp 14083 14243
imp 14244 83
imp 14079 14245
imp 14246 83
imp 14238 14247
imp 14248 83
imp 14074 9635
= 14102 314
imp 14251 83
all 14252
imp 14253 83
imp 14254 83
imp 14101 14255
imp 14256 83
imp 14079 14257
imp 14258 83
imp 14250 14259
imp 14260 83
imp 14261 93
imp 14249 14262
all 14263
= 8 314
imp 262 14265
= 421 477
imp 14267 83
all 14268
imp 14269 83
imp 14270 83
imp 420 14271
imp 14272 83
imp 268 14273
imp 14274 83
imp 14266 14275
imp 14276 83
= 0 314
imp 262 14278
= 372 477
imp 14280 83
all 14281
imp 14282 83
imp 14283 83
imp 247 14284
imp 14285 83
imp 268 14286
imp 14287 83
imp 14279 14288
imp 14289 83
imp 14290 93
imp 14277 14291
all 14292
all 14293
spec 437 20 531
spec 14294 538 14295
spec 14264 8 14296
spec 14236 20 14297
mp 14204 14298 531
intro 8331
mp 14191 531 14300
mp 509 531 531
+ 14153 20
= 14303 20
spec 14194 1 531
+ 14157 101
= 14306 0
+ 0 101
= 14306 14308
refl 14303
law 14310
subst 14309 14153 1 14174 14311
subst 14307 581 20 3182 14312
mp 14304 14305 14313
intro 14314
mp 14196 14302 14315
intro 14316
intro 14317
mp 14200 14301 14318
intro 14319
mp 14203 14299 14320
intro 14321
mp 511 14189 14322
intro 14323
imp 14071 505
imp 263 518
= 399 54
imp 14327 83
all 14328
imp 14329 83
imp 14330 83
imp 308 14331
imp 14332 83
imp 295 14333
imp 14334 83
imp 14326 14335
imp 14336 83
imp 14337 505
all 14338
spec 413 54 531
spec 14339 538 14340
spec 14325 0 14341
mp 14043 14342 531
mp 505 14324 14343
intro 14344
imp 14234 641
imp 263 9635
= 399 314
imp 14348 83
all 14349
imp 14350 83
imp 14351 83
imp 308 14352
imp 14353 83
imp 295 14354
imp 14355 83
imp 14347 14356
imp 14357 83
imp 14358 12942
all 14359
spec 413 20 531
spec 14360 538 14361
spec 14346 8 14362
mp 14204 14363 531
mp 199 14345 14364
intro 14365
imp 12908 83
= 2325 583
imp 14368 83
all 14369
imp 14370 83
imp 14371 534
= 12000 314
imp 14373 83
all 14374
imp 14375 83
imp 14376 171
imp 14377 83
imp 14372 14378
imp 14379 83
imp 14380 12548
= 28 592
imp 14382 83
all 14383
imp 14384 83
imp 14385 12545
= 598 20
imp 14387 83
all 14388
imp 14389 83
imp 14390 171
imp 14391 83
imp 14386 14392
imp 14393 83
= 11 592
imp 14395 83
all 14396
imp 14397 83
imp 14394 14398
all 14399
spec 211 538 531
spec 14400 101 14401
spec 14381 20 14402
mp 14367 14403 531
mp 501 14366 14404
intro 14405
intro 14406
intro 14407
gen 14408
gen 14409
gen 14410
gen 14411
intro 14412
* 670 8
+ 14414 314
* 477 8
+ 14416 116
+ 14415 14417
= 14418 0
* 478 0
+ 14420 480
* 677 8
+ 14422 715
= 14423 0
+ 70 480
+ 137 715
+ 137 0
= 14426 14427
refl 14425
law 14429
subst 14428 480 8 531 14430
+ 64 715
= 14423 14432
refl 14421
law 14434
subst 14433 478 20 531 14435
subst 14424 14425 399 14431 14436
* 0 314
* 0 477
+ 101 116
+ 14439 14440
+ 14438 14441
= 0 14423
+ 14438 14439
+ 14444 14440
* 8 477
* 8 670
+ 14446 14447
+ 14448 0
+ 14447 0
+ 14446 14450
= 14449 14451
* 20 670
+ 14453 8
+ 14454 0
+ 14453 11
= 14455 14456
all 14457
spec 26 14438 531
spec 14458 14439 14459
spec 14452 14440 14460
+ 14444 480
+ 14448 715
= 14463 14449
+ 0 314
= 2325 14465
spec 18 116 531
spec 14466 101 14467
refl 14462
law 14469
subst 14464 480 14440 14468 14470
+ 0 715
= 14423 14472
= 14422 0
+ 314 477
* 14475 0
+ 477 670
* 14477 8
= 14478 0
+ 484 482
+ 14416 14414
= 14481 0
+ 14438 482
+ 14446 14414
+ 14446 0
= 14484 14485
* 670 0
* 0 670
= 14487 14488
spec 66 477 531
spec 14489 0 14490
refl 14483
law 14492
subst 14486 482 14439 14491 14493
+ 0 14414
= 14481 14495
= 482 14439
spec 66 314 531
spec 14497 0 14498
refl 14480
law 14500
subst 14496 484 14438 14499 14501
subst 14482 14483 14444 14494 14502
* 14477 0
+ 482 14487
= 14504 14505
* 8297 0
+ 14487 59
= 14507 14508
all 14509
spec 80 314 531
spec 14510 477 14511
spec 14506 0 14512
subst 14479 14480 14444 14503 14513
= 14422 64
+ 0 670
= 8305 14516
spec 18 477 531
spec 14517 314 14518
refl 14420
law 14520
subst 14515 478 14475 14519 14521
subst 14474 14476 14444 14514 14522
subst 14473 14420 14444 14523 14435
subst 14424 14462 14445 14471 14524
subst 14424 14445 14442 14461 14525
subst 14443 14421 14442 14526 14435
+ 14439 116
+ 14438 101
+ 14528 14529
+ 14447 314
+ 14446 116
+ 14531 14532
= 14533 0
+ 14438 14440
+ 14439 14535
+ 14447 14485
= 14537 14451
* 20 696
+ 14539 11
+ 14539 0
+ 8 14541
= 14540 14542
all 14543
spec 37 14439 531
spec 14544 14438 14545
spec 14538 14440 14546
+ 116 14529
+ 14439 14548
+ 314 14532
+ 14447 14550
= 14551 14450
= 14550 0
+ 14438 480
+ 14446 715
= 14555 14485
refl 14554
law 14557
subst 14556 480 14440 14468 14558
+ 314 14485
+ 14446 2325
= 14560 14561
+ 477 11
+ 8 8291
= 14563 14564
all 14565
spec 37 116 531
spec 14566 14438 14567
spec 14562 101 14568
subst 14553 14554 14535 14559 14569
refl 14549
law 14571
subst 14552 14548 14535 14570 14572
+ 14531 0
+ 14447 2325
= 14574 14575
+ 14539 8
+ 14577 0
= 14578 14540
all 14579
spec 26 14439 531
spec 14580 116 14581
spec 14576 14529 14582
subst 14534 14549 14536 14573 14583
subst 14534 14536 14442 14547 14584
+ 14528 485
+ 14531 14417
= 14587 14574
= 14417 14167
refl 485
law 14590
subst 14589 484 14438 14499 14591
refl 14586
law 14593
subst 14588 485 14529 14592 14594
+ 0 14417
= 14418 14596
= 14415 14465
refl 483
law 14599
subst 14598 482 14439 14491 14600
refl 486
law 14602
subst 14597 483 14528 14601 14603
subst 14419 14586 14530 14595 14604
subst 14419 14530 14442 14585 14605
subst 14419 14442 14421 14527 14606
subst 14419 14421 399 14437 14607
intro 14608
intro 14609
gen 14610
gen 14611
gen 14612
gen 14613
gen 14614
gen 14615
gen 14616
mp 496 14413 14617
intro 14618
+ 748 8
= 0 14620
= 14620 0
spec 6 0 531
= 14620 16
refl 471
law 14625
subst 14624 470 1 2270 14626
subst 14622 5 0 14623 14627
subst 14621 471 0 14628 14626
subst 357 0 471 14629 531
intro 14630
gen 14631
gen 14632
gen 14633
mp 476 14619 14634
intro 14635
= 9 0
spec 18 0 531
spec 17 54 14638
+ 8 54
= 0 14640
= 14640 0
s 2
+ 8 1
s 14644
= 14645 173
add0 0
law 14647
refl 14643
law 14649
subst 14646 2 0 14648 14650
addS 0 1
law 14652
subst 14642 14643 173 14651 14653
refl 3739
law 14655
subst 14641 3739 173 14654 14656
subst 14637 3739 213 14639 14657
gen 14658
mp 469 14636 14659
intro 14660
= 480 0
+ 8 20
+ 20 101
= 14664 28
refl 14663
law 14666
subst 14665 20 0 531 14667
= 480 14308
refl 460
law 14670
subst 14669 101 8 531 14671
subst 14662 14663 11 14668 14672
intro 14673
intro 14674
gen 14675
gen 14676
gen 14677
gen 14678
mp 467 14661 14679
intro 14680
imp 184 83
spec 310 0 531
spec 309 8 14683
mp 14682 14684 531
mp 166 531 14685
intro 14686
dne 14687
intro 14688
gen 14689
gen 14690
mp 459 14681 14691
intro 14692
mp 443 531 531
intro 14694
intro 14695
mp 450 531 14696
intro 14697
dne 14698
spec 91 8 531
mp 442 14699 14700
= 0 520
refl 5
law 14703
subst 14702 5 0 14623 14704
subst 93 5 8 14701 14705
intro 14706
gen 14707
gen 14708
mp 455 14693 14709
intro 14710
imp 262 83
= 335 116
imp 14713 83
all 14714
imp 14715 83
imp 14716 423
imp 14717 83
= 149 116
imp 14719 83
all 14720
imp 14721 83
* 116 0
+ 14723 20
= 14724 314
imp 14725 83
all 14726
imp 14727 83
imp 14728 83
imp 14722 14729
imp 14730 83
= 101 20
imp 339 14726
imp 14733 83
imp 14732 83
imp 93 14735
= 313 314
imp 14737 83
all 14738
imp 14739 83
+ 350 101
= 14741 314
imp 14742 83
imp 14740 14743
imp 14744 83
= 591 477
imp 14746 83
all 14747
imp 14748 83
* 314 20
+ 14750 116
= 14751 477
imp 14752 83
imp 14749 14753
imp 14754 83
= 10 477
imp 14756 83
all 14757
imp 14758 83
* 314 8
+ 14760 0
= 14761 477
imp 14762 83
imp 14759 14763
imp 14764 83
imp 2682 83
imp 40 14766
imp 14767 83
imp 14765 14768
imp 14755 14769
= 6265 670
imp 14771 83
all 14772
imp 14773 83
* 477 101
+ 14775 314
= 14776 670
imp 14777 83
imp 14774 14778
imp 14779 83
= 10 670
imp 14781 83
all 14782
imp 14783 83
+ 14416 0
= 14785 670
imp 14786 83
imp 14784 14787
imp 14788 83
imp 2189 83
imp 356 14790
imp 14791 83
imp 14789 14792
imp 14780 14793
all 14794
= 335 696
imp 14796 83
all 14797
imp 14798 83
* 670 116
+ 14800 20
= 14801 696
imp 14802 83
imp 14799 14803
imp 14804 83
= 10 696
imp 14806 83
all 14807
imp 14808 83
+ 14414 0
= 14810 696
imp 14811 83
imp 14809 14812
imp 14813 83
imp 8958 358
imp 14815 83
imp 14814 14816
imp 14805 14817
all 14818
all 14819
= 335 837
imp 14821 83
all 14822
imp 14823 83
* 696 101
+ 14825 20
= 14826 837
imp 14827 83
imp 14824 14828
imp 14829 83
= 10 837
imp 14831 83
all 14832
imp 14833 83
* 696 8
+ 14835 0
= 14836 837
imp 14837 83
imp 14834 14838
imp 14839 83
imp 14840 360
imp 14830 14841
all 14842
all 14843
all 14844
v n10
= 341 14846
imp 14847 83
imp 339 14848
imp 14849 83
= 351 14846
imp 14851 83
imp 349 14852
imp 14853 83
imp 14854 360
imp 14850 14855
all 14856
all 14857
all 14858
all 14859
spec 367 314 531
spec 14860 116 14861
spec 14845 8 14862
spec 14820 101 14863
spec 14795 0 14864
spec 14770 20 14865
mp 14745 14866 531
mp 14734 14867 531
mp 14732 531 531
intro 14869
intro 14870
mp 14736 14868 14871
intro 14872
dne 14873
intro 14874
mp 339 531 531
mp 14725 14876 531
intro 14877
mp 14734 14875 14878
mp 14732 531 14879
intro 14880
gen 14881
mp 14727 531 14882
intro 14883
dne 14884
intro 14885
mp 14728 531 531
intro 14887
intro 14888
mp 14730 531 14889
intro 14890
dne 14891
mp 14728 14886 14892
intro 14893
mp 14722 531 531
intro 14895
intro 14896
mp 14730 531 14897
intro 14898
dne 14899
mp 14722 14894 14900
intro 14901
imp 12926 14237
imp 12950 14731
imp 14904 83
imp 14903 14905
mp 14904 531 531
intro 14907
intro 14908
mp 14906 531 14909
intro 14910
dne 14911
= 1 101
imp 14913 83
imp 4775 83
imp 14915 217
imp 91 14916
spec 190 1 531
spec 14917 101 14918
spec 91 101 531
mp 12930 14919 14920
subst 171 1 101 531 4806
mp 12926 531 14922
intro 14923
mp 14914 14921 14924
mp 12950 14912 14925
mp 14731 14902 14926
intro 14927
mp 14716 531 531
mp 422 14929 531
intro 14930
mp 14718 14928 14931
mp 40 531 14932
intro 14933
gen 14934
mp 424 531 14935
intro 14936
dne 14937
intro 14938
mp 425 531 531
intro 14940
intro 14941
mp 427 531 14942
intro 14943
dne 14944
mp 425 14939 14945
intro 14946
mp 420 531 531
intro 14948
intro 14949
mp 427 531 14950
intro 14951
dne 14952
mp 420 14947 14953
intro 14954
mp 429 531 531
intro 14956
intro 14957
mp 431 531 14958
intro 14959
dne 14960
= 1 20
imp 14962 83
= 5 101
imp 14964 83
all 14965
imp 14966 83
spec 14917 20 14918
spec 91 20 531
mp 14967 14968 14969
subst 171 1 20 531 4806
mp 262 531 14971
intro 14972
mp 14963 14970 14973
mp 268 14961 14974
mp 428 14955 14975
mp 93 531 14976
intro 14977
mp 370 531 531
intro 14979
intro 14980
mp 382 531 14981
intro 14982
dne 14983
mp 262 14984 531
refl 0
law 14986
subst 452 0 101 14985 14987
mp 416 531 531
intro 14989
intro 14990
mp 431 531 14991
intro 14992
dne 14993
mp 262 14994 531
subst 357 101 0 14988 14995
mp 93 531 14996
intro 14997
mp 14712 14978 14998
intro 14999
dne 15000
intro 15001
intro 15002
gen 15003
gen 15004
gen 15005
gen 15006
mp 438 14711 15007
intro 15008
imp 262 171
= 14427 116
imp 15011 83
imp 272 15012
imp 15013 83
imp 15014 83
all 15015
imp 15016 83
imp 268 15017
imp 15018 83
imp 15010 15019
imp 15020 83
imp 15021 83
all 15022
= 248 314
imp 15024 83
imp 247 15025
imp 15026 83
imp 15027 83
all 15028
imp 15029 83
imp 295 15030
imp 15031 83
imp 291 15032
imp 15033 83
imp 15034 83
all 15035
imp 15036 83
spec 303 20 531
spec 15037 8 15038
= 28 116
imp 15040 83
all 15041
imp 15042 83
+ 8 70
= 15044 101
spec 15041 70 531
+ 20 137
= 15047 0
imp 12926 263
= 136 314
imp 15050 83
imp 349 15051
imp 15052 83
imp 15053 83
all 15054
imp 15055 83
imp 12950 15056
imp 15057 83
imp 15049 15058
imp 15059 83
imp 12926 9635
+ 14723 8
= 15062 314
imp 15063 83
all 15064
imp 15065 83
imp 15066 83
imp 272 15067
imp 15068 83
imp 12950 15069
imp 15070 83
imp 15061 15071
imp 15072 83
imp 15073 15011
imp 15060 15074
= 116 1
imp 15076 263
= 213 314
imp 15078 83
all 15079
imp 15080 83
+ 14750 0
= 15082 477
imp 15083 83
imp 14759 15084
imp 15085 83
imp 15086 83
all 15087
imp 15088 83
imp 15081 15089
imp 15090 83
imp 15077 15091
imp 15092 83
imp 15076 14278
+ 484 8
= 15095 477
imp 15096 83
all 15097
imp 15098 83
imp 15099 83
imp 349 15100
imp 15101 83
imp 15081 15102
imp 15103 83
imp 15094 15104
imp 15105 83
imp 15106 352
imp 15093 15107
all 15108
= 274 670
imp 15110 83
imp 272 15111
imp 15112 83
imp 15113 83
all 15114
imp 15115 83
imp 268 15116
imp 15117 83
imp 264 15118
imp 15119 83
= 0 477
imp 262 15121
= 372 670
imp 15123 83
all 15124
imp 15125 83
imp 15126 83
imp 247 15127
imp 15128 83
imp 268 15129
imp 15130 83
imp 15122 15131
imp 15132 83
= 248 477
imp 15133 15134
imp 15120 15135
all 15136
all 15137
spec 395 101 531
spec 15138 20 15139
spec 15109 0 15140
spec 15075 8 15141
mp 15021 15142 531
mp 432 15143 531
* 0 20
+ 15145 8
+ 137 20
= 0 15147
= 15147 45
* 0 101
= 371 15150
spec 66 20 531
spec 15151 0 15152
refl 399
law 15154
subst 15149 70 15145 15153 15155
subst 15148 399 15146 15156 15155
+ 8 15145
= 28 45
spec 18 8 531
spec 15159 15145 15160
= 15047 28
refl 15044
law 15163
subst 15162 70 15145 15153 15164
subst 15048 15158 15146 15161 15165
subst 15048 15146 399 15157 15166
subst 15048 399 101 15144 15167
mp 15045 15046 15168
intro 15169
mp 15043 531 15170
intro 15171
gen 15172
mp 15023 15039 15173
intro 15174
dne 15175
intro 15176
gen 15177
gen 15178
gen 15179
mp 414 15009 15180
intro 15181
imp 12926 262
+ 340 0
= 15184 314
imp 15185 83
imp 349 15186
imp 15187 83
imp 15188 83
all 15189
imp 15190 83
imp 12950 15191
imp 15192 83
imp 15183 15193
imp 15194 83
imp 15073 278
imp 15195 15196
imp 12950 15197
imp 15106 355
imp 15093 15199
imp 15081 15200
all 15201
imp 15134 83
imp 247 15203
imp 15204 83
imp 15133 15205
imp 15120 15206
imp 268 15207
all 15208
all 15209
spec 389 101 531
spec 15210 20 15211
spec 15202 8 15212
spec 15198 0 15213
mp 268 15214 14974
mp 285 15215 531
mp 383 15216 531
mp 249 531 531
intro 15218
intro 15219
mp 251 15217 15220
intro 15221
dne 15222
mp 249 531 15223
intro 15224
+ 273 8
= 15226 0
= 15226 16
= 273 0
= 273 15145
refl 69
law 15231
subst 15230 20 1 531 15232
subst 15229 728 1 2281 15233
refl 248
law 15235
subst 15228 69 1 15234 15236
subst 15227 5 0 14623 15237
subst 15227 0 101 14985 15238
mp 249 531 15239
intro 15240
mp 14712 15225 15241
intro 15242
dne 15243
intro 15244
intro 15245
gen 15246
gen 15247
gen 15248
gen 15249
mp 396 15182 15250
intro 15251
mp 282 531 531
intro 15253
intro 15254
mp 284 531 15255
intro 15256
dne 15257
mp 268 15258 531
= 15226 116
imp 15260 83
imp 14722 15261
imp 15262 83
* 314 116
+ 15264 0
= 15265 477
imp 15266 83
imp 14759 15267
imp 15268 83
imp 510 83
imp 3167 15270
= 149 314
imp 15272 83
all 15273
imp 15274 83
+ 340 8
= 15276 314
imp 15277 83
imp 15275 15278
imp 15279 83
= 335 477
imp 15281 83
all 15282
imp 15283 83
+ 15264 20
= 15285 477
imp 15286 83
imp 15284 15287
imp 15288 83
imp 14765 14816
imp 15289 15290
= 313 670
imp 15292 83
all 15293
imp 15294 83
* 477 314
+ 15296 101
= 15297 670
imp 15298 83
imp 15295 15299
imp 15300 83
imp 3167 83
imp 7018 15302
imp 15303 83
imp 14789 15304
imp 15301 15305
all 15306
* 670 477
+ 15308 20
= 15309 696
imp 15310 83
imp 14799 15311
imp 15312 83
imp 7024 358
imp 15314 83
imp 14814 15315
imp 15313 15316
all 15317
all 15318
spec 14845 101 14862
spec 15319 8 15320
spec 15307 0 15321
spec 15291 20 15322
mp 15280 15323 531
mp 14734 15324 531
mp 510 531 531
intro 15326
intro 15327
mp 15271 15325 15328
intro 15329
dne 15330
subst 15269 8 20 15331 531
intro 15332
mp 14734 15333 14878
mp 345 531 15334
intro 15335
gen 15336
mp 14727 531 15337
intro 15338
dne 15339
intro 15340
mp 14728 15341 14892
intro 15342
mp 14722 15343 14900
intro 15344
mp 12950 14912 531
mp 14731 15345 15346
intro 15347
mp 275 531 531
intro 15349
intro 15350
mp 277 531 15351
intro 15352
dne 15353
mp 275 15348 15354
intro 15355
mp 272 531 531
intro 15357
intro 15358
mp 277 531 15359
intro 15360
dne 15361
mp 272 15356 15362
intro 15363
mp 278 15364 531
mp 15263 531 15365
intro 15366
gen 15367
mp 280 15259 15368
intro 15369
dne 15370
intro 15371
intro 15372
intro 15373
gen 15374
gen 15375
gen 15376
gen 15377
mp 390 15252 15378
intro 15379
= 314 173
imp 15381 83
all 15382
spec 218 116 531
= 213 225
imp 15385 83
all 15386
imp 15387 83
imp 636 217
imp 13392 15389
spec 12026 148 12027
spec 15390 116 15391
imp 91 223
spec 155 1 531
spec 15393 20 15394
mp 14967 15395 14969
mp 15388 15392 15396
intro 14876
intro 15398
mp 344 531 15399
intro 15400
dne 15401
mp 339 15397 15402
mp 15081 15384 15403
= 116 20
imp 356 83
imp 15405 15406
imp 15407 83
= 313 9
imp 15409 83
all 15410
imp 15411 83
* 173 116
+ 15413 101
= 15414 477
imp 15415 83
imp 15412 15416
imp 15417 83
* 173 20
+ 15419 8
= 15420 477
imp 15421 83
imp 153 15422
imp 15423 83
= 102 314
imp 15425 83
all 15426
imp 15427 83
= 2325 101
imp 15429 83
all 15430
imp 15431 83
imp 6274 2189
imp 9531 15433
spec 194 116 531
spec 15434 20 15435
= 335 148
imp 15437 83
all 15438
imp 15439 83
* 9 101
+ 15441 20
= 15442 670
+ 58 116
= 15444 670
imp 15445 641
imp 15443 15446
imp 15440 15447
= 313 225
imp 15449 83
all 15450
imp 15451 83
* 148 8
+ 15453 101
= 15454 696
* 148 0
+ 15456 314
= 15457 696
imp 15458 184
imp 15455 15459
imp 15452 15460
all 15461
= 591 312
imp 15463 83
all 15464
imp 15465 83
* 225 8
+ 15467 116
= 15468 837
+ 230 20
= 15470 837
imp 15471 184
imp 15469 15472
imp 15466 15473
all 15474
all 15475
= 321 14846
= 324 14846
imp 15478 184
imp 15477 15479
imp 319 15480
all 15481
all 15482
all 15483
v n11
= 321 15485
= 324 15485
imp 15487 184
imp 15486 15488
imp 319 15489
all 15490
all 15491
all 15492
all 15493
spec 333 477 531
spec 15494 0 15495
spec 15484 8 15496
spec 15476 101 15497
spec 15462 20 15498
spec 15448 116 15499
mp 153 15500 531
mp 15421 15501 531
mp 15415 15502 531
mp 15432 15436 15503
= 591 148
imp 15505 83
all 15506
imp 15507 83
* 9 314
+ 15509 116
= 15510 670
+ 58 20
= 15512 670
imp 15513 6274
imp 15511 15514
imp 15508 15515
= 6265 225
imp 15517 83
all 15518
imp 15519 83
+ 15453 314
= 15521 696
+ 15456 101
= 15523 696
imp 15524 184
imp 15522 15525
imp 15520 15526
all 15527
= 11905 312
imp 15529 83
all 15530
imp 15531 83
+ 15467 477
= 15533 837
imp 15534 15472
imp 15532 15535
all 15536
all 15537
spec 15484 101 15496
spec 15538 8 15539
spec 15528 116 15540
spec 15516 20 15541
mp 15412 15542 531
mp 15415 15543 531
mp 15421 15544 531
mp 15428 15504 15545
mp 15405 531 15546
+ 15413 8
= 15414 15548
= 14167 45
imp 15550 15405
= 14465 16
imp 15552 7018
all 15553
spec 49 101 531
spec 15554 8 15555
spec 15551 15413 15556
= 15510 0
= 670 0
= 15442 15512
refl 116
law 15561
subst 14278 116 20 15546 15562
refl 15420
law 15564
subst 15560 20 116 15563 15565
= 0 15442
subst 15567 15420 477 531 15565
subst 15559 15420 15548 15566 15568
subst 15558 477 15548 15569 531
mp 15549 15557 15570
mp 356 15547 15571
intro 15572
intro 15573
mp 15421 531 531
intro 15575
intro 15576
mp 15423 531 15577
intro 15578
dne 15579
mp 15421 15574 15580
intro 15581
mp 153 531 531
intro 15583
intro 15584
mp 15423 531 15585
intro 15586
dne 15587
mp 153 15582 15588
intro 15589
= 335 8
imp 15591 83
all 15592
imp 15593 83
+ 15150 20
= 15595 670
imp 15596 83
imp 15594 15597
imp 15598 83
subst 15599 314 173 531 531
mp 15424 15590 15600
intro 15601
mp 15415 531 531
intro 15603
intro 15604
mp 15417 531 15605
intro 15606
dne 15607
mp 15415 15602 15608
intro 15609
mp 15412 531 531
intro 15611
intro 15612
mp 15417 531 15613
intro 15614
dne 15615
mp 15412 15610 15616
intro 15617
+ 14438 116
= 15619 670
imp 15620 83
imp 4956 15621
imp 15622 83
subst 15623 314 173 531 531
mp 15418 15618 15624
mp 15408 531 15625
intro 15626
gen 15627
mp 15383 15404 15628
intro 15629
dne 15630
intro 15631
intro 15632
gen 15633
gen 15634
gen 15635
gen 15636
gen 15637
gen 15638
mp 368 15380 15639
intro 15640
* 315 20
+ 15642 116
s 15643
+ 15644 0
= 15645 15643
imp 15646 83
all 15647
imp 15648 83
spec 161 321 531
* 315 8
+ 15651 101
+ 15652 0
= 15653 15643
imp 15654 83
all 15655
imp 15656 83
= 15645 15652
imp 15658 83
all 15659
imp 15660 83
* 1201 101
+ 15662 314
s 15663
+ 15664 0
* 1201 20
+ 15666 116
= 15665 15667
imp 15668 83
all 15669
imp 15670 83
+ 15667 0
= 15672 8
imp 15673 83
all 15674
imp 15675 83
= 15665 8
imp 15677 83
all 15678
imp 15679 83
imp 15676 15680
imp 15671 15681
* 4861 116
+ 15683 477
s 15684
+ 15685 0
= 15686 20
imp 15687 83
all 15688
imp 15689 83
= 15686 8
imp 15691 83
all 15692
imp 15693 83
imp 97 15694
imp 15690 15695
all 15696
s 321
spec 114 15698 531
spec 15697 324 15699
spec 15682 321 15700
+ 15642 315
+ 15702 0
= 15703 15652
imp 15704 83
all 15705
imp 15706 83
= 15645 15702
imp 15708 83
all 15709
imp 15710 83
+ 15662 1201
= 15665 15712
imp 15713 83
all 15714
imp 15715 83
+ 15712 0
= 15717 8
imp 15718 83
all 15719
imp 15720 83
imp 15721 15680
imp 15716 15722
+ 320 312
spec 15697 15724 15699
spec 15723 324 15725
+ 15642 312
+ 15727 0
= 15728 15702
imp 15729 83
all 15730
imp 15731 83
= 15645 15727
imp 15733 83
all 15734
imp 15735 83
+ 15662 315
= 15665 15737
imp 15738 83
all 15739
imp 15740 83
+ 15737 0
= 15742 8
imp 15743 83
all 15744
imp 15745 83
imp 15746 15680
imp 15741 15747
+ 320 225
spec 15697 15749 15699
spec 15748 15724 15750
= 15698 15749
= 15644 0
imp 15753 15680
spec 99 15698 531
spec 15754 15749 15755
= 0 15727
addS 320 101
law 15758
refl 15749
law 15760
subst 15757 15749 15698 15759 15761
mp 15752 15756 15762
mp 15736 15751 15763
+ 15642 0
= 15765 15642
imp 15766 83
all 15767
imp 15768 83
+ 15662 0
= 15770 15662
imp 15771 83
all 15772
imp 15773 83
+ 15662 8
= 15742 15775
imp 15776 83
all 15777
imp 15778 83
imp 4956 15779
imp 15774 15780
+ 15683 0
= 15782 15683
imp 15783 83
all 15784
imp 15785 83
+ 15683 20
+ 15787 0
+ 15683 8
= 15788 15789
imp 15790 83
all 15791
imp 15792 83
imp 97 15793
imp 15786 15794
all 15795
* 11167 314
+ 15797 0
= 15798 101
imp 15799 83
all 15800
imp 15801 83
+ 15797 20
+ 15803 0
= 15804 124
imp 15805 83
all 15806
imp 15807 83
imp 97 15808
imp 15802 15809
all 15810
all 15811
spec 133 320 531
spec 15812 320 15813
spec 15796 225 15814
spec 15781 312 15815
spec 86 320 531
mp 15769 15816 15817
mp 319 15818 531
mp 15732 15764 15819
mp 15711 15726 15820
+ 15651 0
= 15822 15652
imp 15823 83
all 15824
imp 15825 83
= 15703 15651
imp 15827 83
all 15828
imp 15829 83
= 15717 15666
imp 15831 83
all 15832
imp 15833 83
+ 15666 0
= 15835 8
imp 15836 83
all 15837
imp 15838 83
imp 15839 15721
imp 15834 15840
+ 15683 4861
+ 15842 0
= 15843 20
imp 15844 83
all 15845
imp 15846 83
= 15843 8
imp 15848 83
all 15849
imp 15850 83
imp 97 15851
imp 15847 15852
all 15853
spec 114 15724 531
spec 15854 323 15855
spec 15841 324 15856
* 315 148
+ 15858 0
= 15859 15651
imp 15860 83
all 15861
imp 15862 83
= 15703 15858
imp 15864 83
all 15865
imp 15866 83
* 1201 225
= 15717 15868
imp 15869 83
all 15870
imp 15871 83
+ 15868 0
= 15873 8
imp 15874 83
all 15875
imp 15876 83
imp 15877 15721
imp 15872 15878
* 312 9
spec 15854 15880 15855
spec 15879 323 15881
= 15724 15880
= 15702 0
imp 15884 15721
spec 99 15724 531
spec 15885 15880 15886
= 0 15858
mulS 312 8
law 15889
refl 15880
law 15891
subst 15888 15880 15724 15890 15892
mp 15883 15887 15893
mp 15867 15882 15894
= 591 315
imp 15896 83
all 15897
imp 15898 83
= 6265 1201
imp 15900 83
all 15901
imp 15902 83
* 1201 8
= 15873 15904
imp 15905 83
all 15906
imp 15907 83
imp 15594 15908
imp 15903 15909
= 11905 4861
imp 15911 83
all 15912
imp 15913 83
* 4861 20
+ 15915 0
* 4861 8
= 15916 15917
imp 15918 83
all 15919
imp 15920 83
imp 97 15921
imp 15914 15922
all 15923
* 11167 20
+ 15925 0
= 15926 137
imp 15927 83
all 15928
imp 15929 83
imp 97 15930
imp 11922 15931
all 15932
all 15933
spec 146 312 531
spec 15934 312 15935
spec 15924 9 15936
spec 15910 0 15937
spec 86 312 531
mp 15899 15938 15939
mp 166 15940 531
mp 15863 15895 15941
mp 15830 15857 15942
= 324 324
spec 15824 20 531
refl 324
law 15946
mp 15944 15945 15947
intro 15948
mp 15826 15943 15949
mp 15707 15821 15950
mp 15661 15701 15951
= 324 321
= 15652 0
imp 15954 15676
spec 99 324 531
spec 15955 321 15956
= 0 15643
refl 321
law 15959
subst 15958 321 314 531 15960
subst 15954 314 321 15961 531
mp 15953 15957 15962
mp 15657 15952 15963
mp 15649 15650 15964
intro 15965
mp 166 15966 14685
intro 15967
dne 15968
intro 15969
intro 15970
intro 15971
gen 15972
gen 15973
gen 15974
gen 15975
gen 15976
gen 15977
mp 334 15641 15978
intro 15979
imp 452 83
spec 190 0 531
spec 189 8 15982
imp 110 83
imp 15984 208
spec 186 8 531
spec 15985 0 15986
mp 180 15987 531
mp 184 15983 15988
imp 357 110
spec 99 8 531
spec 15990 0 15991
subst 452 0 8 531 14987
mp 93 15992 15993
mp 97 531 15994
intro 15995
mp 15981 15989 15996
intro 15997
gen 15998
gen 15999
mp 311 15980 16000
intro 16001
= 248 116
imp 16003 83
imp 247 16004
imp 16005 83
imp 16006 83
all 16007
imp 16008 83
imp 16009 83
all 16010
imp 16011 83
imp 217 16012
spec 260 8 531
spec 16013 0 16014
spec 14917 0 14918
spec 91 0 531
mp 91 16016 16017
subst 171 1 0 531 4806
mp 171 531 16019
intro 16020
mp 14915 16018 16021
mp 217 16015 16022
imp 15023 83
imp 12926 171
imp 355 83
all 16026
imp 16027 83
imp 12950 16028
imp 16029 83
imp 16025 16030
imp 16031 83
imp 16032 83
all 16033
imp 16034 83
spec 16033 8 531
imp 278 15195
imp 355 15093
all 16038
imp 15205 15120
all 16040
all 16041
spec 289 101 531
spec 16042 20 16043
spec 16039 8 16044
spec 16037 0 16045
mp 252 16046 531
mp 285 16036 16047
intro 16048
mp 16035 531 16049
intro 16050
gen 16051
mp 254 531 16052
intro 16053
dne 16054
mp 16024 531 16055
intro 16056
gen 16057
mp 257 16023 16058
intro 16059
dne 16060
mp 302 531 16061
intro 16062
imp 171 4800
* 8 1
+ 16065 0
= 16066 20
imp 16067 83
imp 308 16068
imp 16069 83
imp 16070 83
all 16071
imp 16072 83
imp 217 16073
imp 16074 83
imp 16064 16075
imp 16076 83
spec 300 1 531
intro 4806
mp 16064 531 16079
imp 217 14915
spec 169 1 531
spec 16081 0 16082
mp 217 16083 531
subst 452 0 1 531 14987
mp 4775 16084 16085
intro 16086
dne 16087
intro 16088
mp 16074 16080 16089
intro 16090
mp 16077 16078 16091
intro 16092
mp 302 531 16093
intro 16094
mp 172 16063 16095
intro 16096
dne 16097
gen 16098
gen 16099
mp 304 16002 16100
intro 16101
spec 16081 20 16082
= 213 148
imp 16104 83
all 16105
imp 16106 83
imp 166 217
imp 16107 16108
spec 12026 173 12027
spec 16109 20 16110
spec 15393 0 15394
mp 91 16112 16017
mp 223 16111 16113
mp 247 531 531
intro 16115
intro 16116
mp 251 531 16117
intro 16118
dne 16119
mp 247 16114 16120
mp 268 16103 16121
subst 369 20 1 531 8331
mp 14962 16122 16123
intro 16124
dne 16125
intro 16126
mp 264 531 16127
spec 279 0 531
mp 252 16129 531
intro 16130
intro 16131
mp 282 16128 16132
intro 16133
intro 16134
gen 16135
gen 16136
gen 16137
gen 16138
mp 290 16102 16139
intro 16140
spec 218 0 531
mp 217 16142 531
imp 15017 83
all 16144
imp 16145 83
imp 15030 83
all 16147
imp 16148 83
refl 8
law 16150
subst 397 8 173 531 16151
= 10 148
imp 16153 83
all 16154
imp 16155 83
+ 15456 8
= 16157 116
imp 16158 83
all 16159
imp 16160 83
imp 16161 83
imp 16156 16162
imp 16163 83
imp 16164 83
all 16165
spec 242 0 531
spec 241 20 16167
= 10 312
imp 16169 83
all 16170
imp 16171 83
+ 15467 0
= 16173 314
imp 16174 83
imp 16172 16175
imp 16176 83
imp 16177 83
all 16178
imp 16179 83
imp 16180 83
all 16181
imp 16182 83
= 10 315
imp 16184 83
all 16185
imp 16186 83
+ 320 0
= 16188 477
imp 16189 83
imp 16187 16190
imp 16191 83
imp 16192 83
all 16193
imp 16194 83
imp 16195 83
all 16196
imp 16197 83
spec 16196 0 531
= 149 225
imp 16200 83
all 16201
imp 16202 83
imp 16203 16159
imp 16204 83
spec 16178 8 531
mp 16203 531 531
mp 16158 16207 531
intro 16208
mp 16205 16206 16209
intro 16210
mp 16180 16199 16211
intro 16212
mp 16198 531 16213
intro 16214
gen 16215
mp 16160 531 16216
intro 16217
dne 16218
intro 16219
mp 16161 531 531
intro 16221
intro 16222
mp 16163 531 16223
intro 16224
dne 16225
mp 16161 16220 16226
intro 16227
mp 16156 531 531
intro 16229
intro 16230
mp 16163 531 16231
intro 16232
dne 16233
mp 16156 16228 16234
intro 16235
mp 16164 16236 531
mp 16183 531 16237
intro 16238
gen 16239
mp 16166 16168 16240
intro 16241
dne 16242
subst 16149 173 8 16152 16243
mp 16146 531 16244
intro 16245
gen 16246
mp 176 16143 16247
intro 16248
dne 16249
intro 16250
gen 16251
gen 16252
mp 261 16141 16253
intro 16254
= 231 148
imp 16256 83
all 16257
imp 16258 83
imp 16259 83
imp 229 16260
imp 16261 83
imp 16262 83
all 16263
imp 16264 83
imp 241 16265
all 16266
= 16157 1
imp 16268 83
all 16269
imp 16270 83
imp 16271 83
imp 16156 16272
imp 16273 83
imp 16274 83
all 16275
imp 16276 83
ind 241
+ 58 1
= 16279 1
imp 16280 83
all 16281
imp 16282 83
imp 16283 83
imp 223 16284
imp 16285 83
spec 16275 1 531
spec 223 0 531
mp 223 531 16288
* 173 1
+ 16290 1
= 16291 1
spec 16281 1 531
* 9 1
+ 16294 1
= 16295 0
mul0 173
law 16297
add0 16290
law 16299
subst 16296 16290 1 16298 16300
mp 16292 16293 16301
intro 16302
mp 16283 16289 16303
intro 16304
mp 16286 16287 16305
intro 16306
mp 16277 16278 16307
+ 323 8
= 16309 225
imp 16310 83
all 16311
imp 16312 83
imp 16313 83
imp 16172 16314
imp 16315 83
imp 16316 83
all 16317
imp 16318 83
mp 235 531 531
intro 16320
intro 16321
mp 237 531 16322
intro 16323
dne 16324
* 315 0
+ 16326 8
= 16327 312
imp 16328 83
all 16329
imp 16330 83
imp 16331 83
imp 16187 16332
imp 16333 83
imp 16334 83
all 16335
imp 16336 83
= 9 225
imp 16338 83
s 148
+ 16340 0
= 16341 312
imp 16342 83
all 16343
imp 16344 83
+ 323 148
= 16346 225
imp 16347 83
all 16348
imp 16349 83
imp 16350 83
imp 16345 16351
imp 16352 83
spec 16335 9 531
= 149 312
imp 16355 83
all 16356
imp 16357 83
= 148 0
imp 16359 83
s 225
+ 16361 0
= 16362 8
imp 16363 83
all 16364
imp 16365 83
imp 16360 16366
imp 15594 16367
spec 190 9 531
spec 16368 225 16369
mp 16358 16370 531
mp 16339 16371 531
mp 16345 531 16372
+ 230 9
= 16374 148
spec 16348 0 531
+ 320 148
= 16377 0
s 231
+ 320 20
s 16380
= 16381 173
refl 16379
law 16383
subst 16382 231 20 531 16384
addS 230 8
law 16386
subst 16378 16379 148 16385 16387
mp 16375 16376 16388
intro 16389
mp 16350 16373 16390
intro 16391
mp 16353 16354 16392
intro 16393
mp 16337 531 16394
intro 16395
+ 323 1
= 16397 225
imp 16398 83
all 16399
imp 16400 83
imp 16401 83
imp 13392 16402
imp 16403 83
spec 16335 1 531
spec 223 101 531
mp 13392 531 16406
* 225 173
+ 16408 1
= 16409 148
spec 16399 173 531
+ 15880 1
= 16412 0
+ 230 225
= 15724 0
+ 64 0
+ 64 148
= 16416 16417
= 0 148
refl 9
law 16420
subst 16419 9 225 531 16421
subst 13403 225 9 16422 13405
+ 58 9
refl 16424
law 16425
subst 16418 9 225 16423 16426
subst 16415 16374 148 16388 16427
mulS 225 0
law 16429
add0 16408
law 16431
subst 16413 16408 16414 16430 16432
subst 16413 16414 148 16428 16433
mp 16410 16411 16434
intro 16435
mp 16401 16407 16436
intro 16437
mp 16404 16405 16438
intro 16439
mp 16337 531 16440
intro 16441
mp 16339 16396 16442
intro 16443
dne 16444
mp 16337 531 16445
intro 16446
gen 16447
mp 234 16325 16448
intro 16449
dne 16450
intro 16451
mp 229 531 531
intro 16453
intro 16454
mp 237 531 16455
intro 16456
dne 16457
mp 229 16452 16458
mp 16319 531 16459
intro 16460
gen 16461
mp 240 531 16462
intro 16463
dne 16464
intro 16465
gen 16466
mp 16267 16308 16467
gen 16468
mp 243 16255 16469
intro 16470
gen 16113
mp 224 16471 16472
intro 16473
spec 178 0 531
mp 172 16475 16087
intro 16476
gen 16477
mp 219 16474 16478
intro 16479
imp 106 83
= 16 20
spec 206 8 531
= 14663 0
mp 200 531 531
intro 16485
intro 16486
mp 203 531 16487
intro 16488
dne 16489
= 117 8
imp 16491 83
all 16492
imp 16493 83
imp 16494 83
imp 16495 641
spec 186 20 531
spec 16496 8 16497
mp 16481 16498 531
mp 199 16490 16499
spec 17 8 14638
subst 16484 11 20 16500 16501
mp 16482 16483 16502
intro 16503
mp 208 531 16504
intro 16505
mp 201 531 531
intro 16507
intro 16508
mp 203 531 16509
intro 16510
dne 16511
mp 106 16512 531
subst 452 0 1 16513 14987
subst 641 1 0 16514 14969
mp 208 531 16515
intro 16516
mp 16481 16506 16517
intro 16518
dne 16519
intro 16520
gen 16521
gen 16522
gen 16523
mp 212 16480 16524
intro 16525
= 149 20
imp 16527 83
all 16528
imp 16529 83
spec 161 8 531
= 335 20
imp 16532 83
all 16533
imp 16534 83
imp 97 15594
imp 16535 16536
= 313 20
imp 16538 83
all 16539
imp 16540 83
imp 97 636
imp 16541 16542
all 16543
spec 114 9 531
spec 16544 0 16545
spec 16537 8 16546
imp 358 15594
imp 110 16548
spec 190 8 531
spec 16549 0 16550
mp 97 16551 531
mp 167 16552 531
mp 166 16547 16553
mp 184 16554 531
mp 16530 16531 16555
intro 16556
dne 16557
intro 16558
intro 16559
gen 16560
gen 16561
mp 195 16526 16562
intro 16563
mp 172 16475 531
= 313 101
imp 16566 83
all 16567
imp 16568 83
spec 16567 0 531
+ 312 8
= 16571 0
= 0 122
refl 124
law 16574
subst 16573 124 20 531 16575
subst 369 20 124 16576 8331
= 16571 117
+ 54 14308
+ 101 173
+ 116 9
= 0 16581
= 16581 0
+ 101 213
+ 116 9584
= 16585 0
+ 54 102
+ 116 8
+ 54 16588
= 16589 213
spec 14168 0 14169
refl 16587
law 16592
subst 16590 102 14308 16591 16593
+ 116 213
+ 54 117
= 16595 16596
+ 314 11
+ 8 2325
= 16598 16599
all 16600
spec 37 101 531
spec 16601 54 16602
spec 16597 0 16603
subst 16586 16587 16579 16594 16604
= 16581 117
refl 16580
law 16607
subst 16606 173 213 14658 16608
subst 16583 16584 16579 16605 16609
subst 16582 16580 16579 16610 16608
+ 1504 0
+ 2391 8
= 16613 0
+ 2391 0
= 16615 16596
+ 9584 0
+ 54 11
= 16617 16618
all 16619
spec 26 54 531
spec 16620 101 16621
spec 16616 0 16622
subst 16614 16587 16579 16594 16623
= 16571 16
s 2785
s 2320
= 16627 173
refl 16626
law 16629
subst 16628 2785 101 2787 16630
addS 101 1
law 16632
subst 12037 16626 225 16631 16633
subst 12036 538 225 16634 12262
subst 1195 538 1504 14170 16635
refl 335
law 16637
subst 16625 225 1504 16636 16638
subst 16572 16612 16579 16624 16639
subst 16572 16579 16580 16611 16640
subst 16578 173 8 16152 16641
subst 16572 124 20 16577 16642
mp 16532 16570 16643
intro 16644
mp 16569 531 16645
intro 16646
gen 16647
mp 176 16565 16648
intro 16649
dne 16650
mp 16535 531 16651
intro 16652
= 101 102
= 0 2785
refl 3191
law 16656
subst 16655 3191 20 3193 16657
subst 16654 1 0 16085 16658
subst 3167 28 8 531 16659
mp 40 531 16660
intro 16661
dne 16662
mp 16535 531 16663
intro 16664
mp 172 16653 16665
intro 16666
dne 16667
mp 16535 531 16668
intro 16669
gen 16670
mp 96 531 16671
intro 16672
dne 16673
intro 16674
intro 16675
gen 16676
gen 16677
mp 191 16564 16678
intro 16679
= 11 148
imp 16681 83
all 16682
imp 16683 83
imp 456 16684
all 16685
imp 186 16686
all 16687
imp 91 83
imp 16689 526
all 16690
ind 186
mp 91 531 16017
intro 16693
dne 16694
intro 16695
gen 16696
mp 16691 16692 16697
= 28 225
imp 16699 83
all 16700
imp 16701 83
= 11 312
imp 16703 83
all 16704
imp 16705 83
spec 155 0 531
spec 154 20 16707
spec 16496 0 531
imp 16494 15412
spec 155 20 531
spec 16710 0 16711
mp 110 16712 531
subst 636 173 8 16152 16713
mp 16535 531 16714
intro 16715
mp 15984 16709 16716
mp 208 16708 16717
subst 16706 173 8 16152 16718
mp 16702 531 16719
intro 16720
gen 16721
mp 176 16565 16722
intro 16723
dne 16724
mp 16684 531 16725
intro 16726
= 11 225
imp 16728 83
all 16729
imp 16730 83
spec 91 9 531
subst 16731 1 0 16085 16732
mp 16684 531 16733
intro 16734
mp 172 16727 16735
intro 16736
dne 16737
intro 16738
gen 16739
intro 16740
gen 16741
mp 16688 16698 16742
mp 187 16680 16743
intro 16744
= 173 1
imp 16746 83
= 9 173
imp 16748 83
all 16749
imp 16750 83
imp 16747 16751
imp 178 16752
all 16753
imp 4800 83
= 1 173
imp 16756 83
all 16757
imp 16758 83
imp 16755 16759
ind 178
mp 4800 531 4806
intro 16762
dne 16763
intro 16764
mp 16760 16761 16765
= 173 173
spec 16749 0 531
refl 173
law 16769
mp 16767 16768 16770
intro 16771
intro 16772
intro 16773
gen 16774
mp 16754 16766 16775
mp 179 16745 16776
intro 16777
mp 166 16547 531
spec 99 0 531
spec 98 8 16780
subst 397 8 0 531 16151
mp 452 16781 16782
mp 184 16779 16783
mp 16530 16531 16784
intro 16785
intro 16786
gen 16787
gen 16788
mp 170 16778 16789
intro 16790
nz 0
law 16792
+ 8 173
= 16794 14644
+ 0 9
= 16796 2
= 9 1
imp 16797 16798
+ 0 148
= 16800 16
= 148 8
imp 16801 16802
all 16803
spec 49 173 531
spec 16804 1 16805
spec 16799 8 16806
+ 20 9
= 16808 0
+ 148 8
= 16810 0
= 0 3191
add0 8
law 16813
refl 14644
law 16815
subst 16812 14644 8 16814 16816
subst 16811 8 14644 16817 531
+ 54 16
= 0 16810
+ 2692 8
= 16821 0
+ 54 21
= 16823 213
spec 15159 0 15160
refl 16618
law 16826
subst 16824 11 16 16825 16827
+ 2692 0
+ 54 28
= 16829 16830
spec 16620 8 16621
spec 16831 0 16832
subst 16822 16618 16819 16828 16833
= 16810 16
spec 15159 54 15160
= 0 13459
= 13459 0
s 3191
= 16839 173
refl 14645
law 16841
subst 16840 14644 8 16814 16842
addS 8 1
law 16844
subst 16838 14645 9 16843 16845
refl 14640
law 16847
subst 16837 14640 9 16846 16848
subst 16359 14640 9584 16836 16849
refl 10
law 16851
subst 16835 9 9584 16850 16852
subst 16811 16617 16819 16834 16853
subst 16820 10 16819 16854 16852
+ 8 213
+ 20 9584
= 16857 0
+ 20 213
= 16859 16830
+ 101 11
+ 8 102
= 16861 16862
all 16863
spec 37 8 531
spec 16864 54 16865
spec 16860 0 16866
subst 16858 16618 16819 16828 16867
= 16808 28
refl 16794
law 16870
subst 16869 173 213 14658 16871
subst 16809 16856 16819 16868 16872
subst 16809 16819 10 16855 16873
subst 16809 10 14644 16818 16874
mp 16795 16807 16875
mp 16746 16793 16876
mp 83 531 16877
intro 16878
gen 16879
mp 159 531 16880
intro 16881
dne 16882
intro 16883
gen 16884
mp 162 16791 16885
intro 16886
spec 15438 0 531
+ 225 8
= 16889 173
= 0 124
refl 28
law 16892
subst 16891 28 8 531 16893
subst 397 8 28 16894 16151
= 16889 0
+ 54 45
s 28
s 124
= 0 16899
= 16899 0
+ 45 54
+ 8 101
+ 16903 54
= 16904 0
+ 0 2692
= 16856 16618
spec 37 0 531
spec 36 54 16908
spec 16907 20 16909
+ 0 13459
+ 8 538
= 16912 11
= 102 14308
spec 18 20 531
spec 16914 54 16915
refl 16911
law 16917
subst 16913 13459 2692 16916 16918
+ 16903 0
= 16920 16862
spec 26 0 531
spec 25 20 16922
spec 16921 54 16923
subst 16905 16911 16906 16919 16924
subst 16905 16906 16897 16910 16925
s 45
= 0 16904
+ 45 1
s 16929
+ 16903 1
s 16931
= 16932 173
add0 45
law 16934
refl 16930
law 16936
subst 16933 16929 45 16935 16937
addS 45 1
law 16939
subst 16905 16930 16927 16938 16940
refl 16902
law 16942
subst 16928 16902 16927 16941 16943
= 16899 173
spec 16914 0 16915
refl 16898
law 16947
subst 16945 28 45 16946 16948
subst 16901 16927 16902 16944 16949
subst 16901 16902 16897 16926 16950
subst 16900 16898 16897 16951 16948
+ 1504 8
= 16953 0
+ 54 124
= 16955 213
refl 16830
law 16957
subst 16956 28 45 16946 16958
= 16612 16587
spec 16620 20 16621
spec 16960 0 16961
subst 16954 16830 16897 16959 16962
= 16889 16
= 16626 173
refl 16839
law 16966
subst 16965 3191 20 3193 16967
addS 20 1
law 16969
subst 13470 16839 148 16968 16970
subst 13469 13459 148 16971 13650
subst 1189 13459 2692 16916 16972
refl 149
law 16974
subst 16964 148 2692 16973 16975
subst 16896 16829 16897 16963 16976
subst 16896 16897 16898 16952 16977
subst 16890 28 8 16895 16978
mp 150 16888 16979
intro 16980
mp 15440 531 16981
intro 16982
gen 16983
mp 96 531 16984
intro 16985
dne 16986
intro 16987
gen 16988
gen 16989
mp 156 16887 16990
intro 16991
* 314 101
+ 16993 0
= 16994 135
imp 16995 83
all 16996
imp 16997 83
* 477 116
+ 16999 0
= 17000 16993
imp 17001 83
all 17002
imp 17003 83
* 8 101
+ 17005 14723
+ 16993 17006
= 17007 135
spec 17002 17006 531
* 20 116
+ 17010 64
+ 16999 17011
= 17012 15150
+ 314 8
= 0 7025
refl 17014
law 17016
subst 17015 17014 116 531 17017
subst 14278 116 17014 17018 15562
* 7025 8
+ 17010 17020
+ 16999 17021
* 7025 0
= 17022 17023
= 0 16588
refl 102
law 17026
subst 17025 102 20 531 17027
subst 369 20 102 17028 8331
= 17022 0
* 101 314
+ 17005 17031
+ 14438 17032
+ 64 17033
* 17014 102
* 7025 16588
= 0 17036
= 17036 0
+ 8 314
* 17039 14308
+ 20 477
+ 8 116
* 17041 17042
= 17043 0
+ 64 17005
+ 14438 17031
+ 17045 17046
* 8 20
+ 17048 17010
* 116 477
+ 14446 17050
+ 17049 17051
= 17052 0
+ 17005 17046
+ 64 17054
+ 17010 17051
+ 17048 17056
+ 17048 0
= 17057 17058
+ 17010 14485
+ 17010 0
+ 14446 17061
= 17060 17062
+ 17031 11
+ 17031 0
+ 8 17065
= 17064 17066
all 17067
spec 37 17005 531
spec 17068 14438 17069
spec 17063 17031 17070
refl 17055
law 17072
subst 17059 17054 17033 17071 17073
+ 17049 0
+ 17048 17061
= 17075 17076
* 20 101
+ 17078 8
+ 17079 0
+ 17078 11
= 17080 17081
all 17082
spec 26 64 531
spec 17083 17005 17084
spec 17077 17046 17085
subst 17053 17055 17034 17074 17086
* 8 14308
* 314 14308
+ 17088 17089
* 20 17042
* 477 17042
+ 17091 17092
= 17093 0
+ 17045 17089
+ 17049 17092
= 17096 17075
= 17092 0
+ 484 16993
+ 14416 16999
= 17100 0
+ 14438 16993
+ 14446 16999
= 17103 14485
spec 14497 101 14498
refl 17102
law 17106
subst 17104 16993 17031 17105 17107
+ 0 16999
= 17100 17109
refl 17099
law 17111
subst 17110 484 14438 14499 17112
subst 17101 17102 17046 17108 17113
* 477 11
+ 14416 482
= 17115 17116
* 670 11
+ 14414 14487
= 17118 17119
all 17120
spec 74 314 531
spec 17121 0 17122
spec 17117 101 17123
subst 17098 17099 17046 17114 17124
refl 17095
law 17126
subst 17097 17089 17046 17125 17127
+ 0 17092
= 17093 17129
= 17091 0
+ 59 17005
+ 69 17010
+ 0 17010
= 17133 17134
= 70 15145
spec 66 8 531
spec 17136 0 17137
refl 17132
law 17139
subst 17135 59 64 17138 17140
* 101 11
+ 137 371
= 17142 17143
all 17144
spec 74 8 531
spec 17145 0 17146
spec 72 101 17147
subst 17131 17132 17045 17141 17148
refl 17090
law 17150
subst 17130 17088 17045 17149 17151
subst 17094 17095 17047 17128 17152
* 17041 0
+ 70 482
= 17154 17155
* 124 0
+ 371 59
= 17157 17158
all 17159
spec 80 8 531
spec 17160 314 17161
spec 17156 14308 17162
subst 17044 17090 17047 17153 17163
subst 17044 17047 17034 17087 17164
* 17039 102
* 17041 16588
= 17167 17154
refl 17166
law 17169
subst 17168 102 14308 16591 17170
* 0 16588
= 17036 17172
+ 0 477
= 8291 17174
spec 18 314 531
spec 17175 8 17176
refl 17035
law 17178
subst 17173 17014 17039 17177 17179
subst 17038 17166 17040 17171 17180
subst 17038 17040 17034 17165 17181
subst 17037 17035 17034 17182 17179
+ 14438 17005
+ 64 17184
+ 17031 17185
+ 14446 17010
+ 17048 17187
+ 17050 17188
= 17189 0
+ 17031 17184
+ 64 17191
+ 17050 17187
+ 17048 17193
= 17194 17058
= 17193 0
+ 17031 17005
+ 14438 17197
+ 17050 17010
+ 14446 17199
= 17200 14485
+ 17050 0
+ 0 17050
= 17202 17203
spec 18 17031 531
spec 17204 17005 17205
refl 17198
law 17207
subst 17201 17197 17032 17206 17208
+ 17050 14485
+ 14446 17202
= 17210 17211
* 314 670
+ 17213 11
+ 17213 0
+ 8 17215
= 17214 17216
all 17217
spec 37 17031 531
spec 17218 14438 17219
spec 17212 17005 17220
subst 17196 17198 17033 17209 17221
refl 17192
law 17223
subst 17195 17191 17033 17222 17224
+ 17050 17058
+ 17048 17202
= 17226 17227
spec 17218 64 17219
spec 17228 17184 17229
subst 17190 17192 17034 17225 17230
* 17014 0
+ 17005 17232
+ 17031 17233
+ 17050 17021
= 17235 17202
= 17021 0
+ 64 14438
+ 17005 17238
+ 17048 14446
+ 17010 17240
= 17241 0
+ 17005 14438
+ 64 17243
+ 17010 14446
+ 17048 17245
= 17246 17058
= 17061 17134
spec 18 17005 531
spec 17248 14438 17249
refl 17244
law 17251
subst 17247 17243 17184 17250 17252
+ 17010 17058
= 17254 17076
spec 17068 64 17069
spec 17255 14438 17256
subst 17242 17244 17185 17253 17257
= 17021 17061
= 17020 0
* 17039 0
* 17041 8
= 17262 0
+ 59 484
+ 69 14416
= 17265 0
+ 64 484
+ 17048 14416
= 17268 17058
refl 17267
law 17270
subst 17269 484 14438 14499 17271
+ 0 14416
= 17265 17273
refl 17264
law 17275
subst 17274 59 64 17138 17276
subst 17266 17267 17238 17272 17277
spec 17156 0 17162
subst 17263 17264 17238 17278 17279
= 17020 64
refl 17232
law 17282
subst 17281 17014 17039 17177 17283
subst 17260 17261 17238 17280 17284
refl 17233
law 17286
subst 17259 17232 17238 17285 17287
subst 17237 17239 17185 17258 17288
refl 17234
law 17290
subst 17236 17233 17185 17289 17291
+ 0 17021
= 17022 17293
+ 16993 17233
refl 17295
law 17296
subst 17294 16993 17031 17105 17297
subst 17030 17234 17186 17292 17298
subst 17030 17186 17034 17231 17299
subst 17030 17034 17035 17183 17300
subst 17024 102 20 17029 17301
subst 17013 17014 116 17019 17302
mp 17008 17009 17303
intro 17304
mp 17004 531 17305
intro 17306
gen 17307
mp 105 531 17308
intro 17309
dne 17310
mp 16998 531 17311
intro 17312
gen 17313
mp 120 531 17314
intro 17315
dne 17316
intro 17317
intro 17318
gen 17319
gen 17320
gen 17321
gen 17322
mp 147 16992 17323
intro 17324
+ 314 101
+ 17326 0
= 17327 122
imp 17328 83
all 17329
imp 17330 83
+ 477 116
+ 17332 0
= 17333 17326
imp 17334 83
all 17335
imp 17336 83
+ 17326 11
= 17338 122
spec 17335 11 531
+ 17332 21
= 17341 14308
= 17341 8296
= 17341 0
+ 101 314
+ 8 17345
+ 0 17346
+ 17014 102
+ 7025 16588
= 0 17349
= 17349 0
+ 17039 14308
+ 17041 17042
= 17353 0
+ 0 17345
+ 8 17355
spec 16864 0 16865
spec 35 17345 17357
+ 314 14308
+ 8 17359
+ 477 17042
+ 20 17361
= 17362 28
= 17361 0
+ 0 17326
+ 8 17332
= 17366 11
spec 17175 101 17176
refl 17365
law 17369
subst 17367 17326 17345 17368 17370
+ 670 11
+ 8 8305
= 17372 17373
all 17374
spec 37 314 531
spec 17375 0 17376
spec 14565 101 17377
subst 17364 17365 17355 17371 17378
refl 17360
law 17380
subst 17363 17359 17355 17379 17381
+ 17041 0
+ 20 8291
= 17383 17384
+ 124 0
= 17386 16861
all 17387
spec 26 8 531
spec 17388 314 17389
spec 17385 14308 17390
subst 17354 17360 17356 17382 17391
subst 17354 17356 17347 17358 17392
+ 17039 102
+ 17041 16588
= 17395 17383
refl 17394
law 17397
subst 17396 102 14308 16591 17398
+ 0 16588
= 17349 17400
refl 17348
law 17402
subst 17401 17014 17039 17177 17403
subst 17351 17394 17352 17399 17404
subst 17351 17352 17347 17393 17405
subst 17350 17348 17347 17406 17403
+ 17345 16
+ 116 477
+ 17409 14663
= 17410 0
+ 0 17039
+ 101 17412
+ 8 17041
+ 116 17414
= 17415 0
+ 101 17039
+ 0 17417
+ 116 17041
+ 8 17419
= 17420 11
+ 116 28
+ 20 117
= 17422 17423
spec 16601 8 16602
spec 17424 314 17425
refl 17418
law 17427
subst 17421 17417 17346 17426 17428
+ 116 11
+ 8 117
= 17430 17431
spec 16601 0 16602
spec 17432 17039 17433
subst 17416 17418 17347 17429 17434
+ 314 16
+ 101 17436
+ 477 14663
+ 116 17438
= 17439 117
= 17438 0
+ 0 17014
+ 8 7025
= 17443 11
refl 17442
law 17445
subst 17444 17014 17039 17177 17446
spec 14565 8 17377
subst 17441 17442 17412 17447 17448
refl 17437
law 17450
subst 17440 17436 17412 17449 17451
+ 17409 0
+ 116 8291
= 17453 17454
+ 17014 0
= 17456 16598
all 17457
spec 26 101 531
spec 17458 314 17459
spec 17455 16 17460
subst 17411 17437 17413 17452 17461
subst 17411 17413 17347 17435 17462
+ 17345 11
+ 17409 21
= 17465 17453
refl 17464
law 17467
subst 17466 11 16 16825 17468
+ 0 21
= 17341 17470
refl 17338
law 17472
subst 17471 17326 17345 17368 17473
subst 17344 17464 17408 17469 17474
subst 17344 17408 17347 17463 17475
subst 17344 17347 17348 17407 17476
subst 17343 102 20 17029 17477
subst 17342 17014 116 17019 17478
mp 17339 17340 17479
intro 17480
mp 17337 531 17481
intro 17482
gen 17483
mp 105 531 17484
intro 17485
dne 17486
mp 17331 531 17487
intro 17488
gen 17489
mp 120 531 17490
intro 17491
dne 17492
intro 17493
intro 17494
gen 17495
gen 17496
gen 17497
gen 17498
mp 134 17325 17499
intro 17500
= 117 20
imp 17502 83
all 17503
imp 17504 83
= 17430 20
spec 15430 11 531
+ 314 21
= 17508 0
= 17508 16
= 0 8963
refl 16588
law 17512
subst 17511 16588 101 531 17513
subst 9635 101 16588 17514 9637
+ 0 17042
+ 16588 0
+ 8963 8
= 0 17518
= 17518 0
+ 17042 0
+ 20 314
+ 17522 8
= 17523 0
+ 8 14167
spec 35 116 17357
+ 20 17014
= 17527 28
spec 14466 0 14467
refl 17431
law 17530
subst 17528 117 14167 17529 17531
+ 17522 0
+ 20 2325
= 17533 17534
spec 17388 116 17389
spec 17535 0 17536
subst 17524 17431 17525 17532 17537
subst 17524 17525 17516 17526 17538
= 17518 16
spec 14466 8 14467
refl 17517
law 17542
subst 17540 16588 17042 17541 17543
subst 17520 17521 17516 17539 17544
subst 17519 17517 17516 17545 17543
+ 116 16
+ 314 14663
= 17548 0
+ 8 8963
= 17550 11
refl 17400
law 17552
subst 17551 16588 17042 17541 17553
spec 14566 0 14567
spec 16600 8 17555
subst 17549 17400 17516 17554 17556
= 17508 2325
refl 17430
law 17559
subst 17558 11 16 16825 17560
subst 17509 17547 17516 17557 17561
subst 17509 17516 17517 17546 17562
subst 17510 16588 101 17515 17563
subst 17509 102 20 17029 17564
mp 17506 17507 17565
intro 17566
mp 15432 531 17567
intro 17568
gen 17569
mp 105 531 17570
intro 17571
dne 17572
mp 17505 531 17573
intro 17574
gen 17575
mp 105 531 17576
intro 17577
dne 17578
intro 17579
intro 17580
gen 17581
gen 17582
gen 17583
mp 115 17501 17584
intro 17585
= 14644 0
spec 95 1 531
= 3191 0
subst 17589 8 0 531 16814
mp 17587 17588 17590
intro 17591
intro 17592
gen 17593
gen 17594
mp 100 17586 17595
intro 17596
spec 89 0 531
mp 6 17598 14623
intro 17599
gen 17600
mp 92 17597 17601
intro 17602
spec 84 1 531
mp 3 17604 14648
intro 17605
gen 17606
mp 87 17603 17607
intro 17608
* 460 8
= 17610 0
* 0 21
* 8 460
= 17613 0
+ 15145 64
+ 17005 17048
= 17616 0
+ 70 64
+ 137 17048
= 17619 14427
spec 66 0 531
spec 65 8 17621
refl 17618
law 17623
subst 17620 64 59 17622 17624
+ 0 17048
= 17616 17626
spec 65 20 17621
refl 17615
law 17629
subst 17627 15145 70 17628 17630
subst 17617 17618 77 17625 17631
* 8 102
+ 17005 59
= 17633 17634
spec 74 0 531
spec 73 20 17636
spec 17635 8 17637
subst 17614 17615 77 17632 17638
* 460 0
* 0 460
= 17640 17641
spec 66 21 531
spec 17642 0 17643
subst 17611 17612 77 17639 17644
gen 17645
gen 17646
gen 17647
mp 81 17609 17648
intro 17649
* 20 16794
* 20 173
+ 69 17652
= 17651 17653
imp 72 17654
all 17655
* 8 2
+ 59 16065
= 17657 17658
ind 72
* 20 14644
= 17661 0
= 69 0
+ 59 1
+ 69 1
= 17665 248
* 20 1
= 0 17667
mul0 8
law 17669
refl 16065
law 17671
subst 17668 16065 1 17670 17672
refl 17664
law 17674
subst 17666 1 16065 17673 17675
= 0 17665
add0 59
law 17678
subst 17677 17664 59 17679 17675
subst 17663 17664 17658 17676 17680
= 17661 70
refl 17657
law 17683
subst 17682 2 0 14648 17684
subst 17662 59 17658 17681 17685
mp 17659 17660 17686
* 101 16808
= 17688 0
* 20 12
s 21
* 101 17691
= 17692 0
+ 68 20
* 101 21
+ 17695 101
= 17696 0
+ 71 20
+ 273 137
+ 17699 101
= 17700 0
+ 70 20
+ 69 17702
+ 137 101
+ 273 17704
= 17705 274
* 101 9
= 0 17707
mulS 20 0
law 17709
refl 17652
law 17711
subst 17708 17652 17702 17710 17712
refl 17703
law 17714
subst 17706 17702 17652 17713 17715
+ 17699 0
+ 273 14427
= 17717 17718
+ 15276 0
+ 340 11
= 17720 17721
all 17722
spec 26 69 531
spec 17723 70 17724
spec 17719 20 17725
subst 17701 17703 17653 17716 17726
= 17696 14308
refl 17694
law 17729
subst 17728 68 71 531 17730
subst 17697 17698 17653 17727 17731
mulS 20 11
law 17733
subst 17693 17694 17653 17732 17734
= 17688 371
addS 8 0
law 17737
refl 17651
law 17739
subst 17736 16794 12 17738 17740
subst 17689 17690 17653 17735 17741
intro 17742
gen 17743
mp 17656 17687 17744
gen 17745
gen 17746
mp 75 17650 17747
intro 17748
* 8 173
* 173 8
= 17750 17751
imp 65 17752
all 17753
= 14165 51
ind 65
= 16065 0
= 0 728
refl 51
law 17759
subst 17758 51 1 2292 17760
mul0 0
law 17762
subst 17757 1 51 17761 17763
mp 17755 17756 17764
* 20 9
= 17766 0
+ 59 8
+ 69 20
= 17769 0
+ 64 8
* 9 20
= 0 17772
spec 62 0 531
spec 61 8 17774
refl 17751
law 17776
subst 17773 17751 17771 17775 17777
= 17769 45
refl 17768
law 17780
subst 17779 59 64 531 17781
subst 17770 17771 17751 17778 17782
mulS 8 0
law 17784
subst 17767 17768 17751 17783 17785
intro 17786
gen 17787
mp 17754 17765 17788
gen 17789
mp 67 17749 17790
intro 17791
* 9 173
+ 17750 173
= 17793 17794
imp 61 17795
all 17796
+ 14165 1
= 16290 17798
ind 61
= 16294 0
+ 16065 1
= 0 17802
add0 14165
law 17804
refl 17798
law 17806
subst 17803 17798 14165 17805 17807
= 0 16065
refl 14165
law 17810
subst 17809 14165 1 17763 17811
subst 4775 14165 17798 17808 17812
subst 17801 1 17798 17813 16298
mp 17799 17800 17814
* 148 9
= 17816 0
+ 15453 148
= 17818 0
+ 60 9
+ 69 8
+ 17821 148
= 17822 0
+ 60 8
s 17824
+ 17821 20
s 17826
= 17827 0
+ 17768 0
s 17829
+ 17769 8
s 17831
= 17832 0
+ 17768 173
+ 17769 9
= 17835 16796
= 0 17766
refl 17750
law 17838
subst 17837 17750 17768 17785 17839
refl 17834
law 17841
subst 17836 17768 17750 17840 17842
= 0 17835
addS 17768 0
law 17845
subst 17844 17834 17830 17846 17842
subst 17833 17834 17794 17843 17847
= 17827 173
+ 17821 0
+ 248 8
= 17850 17851
+ 15226 0
+ 274 8
= 17853 17854
all 17855
spec 32 59 531
spec 17856 0 17857
spec 17852 8 17858
refl 17825
law 17860
subst 17849 17824 17829 17859 17861
subst 17828 17830 17794 17848 17862
addS 60 8
law 17864
subst 17823 17825 17794 17863 17865
= 17818 16800
subst 17867 58 60 531 16426
subst 17819 17820 17794 17866 17868
mulS 9 0
law 17870
subst 17817 16424 17794 17869 17871
intro 17872
gen 17873
mp 17797 17815 17874
gen 17875
mp 63 17792 17876
intro 17877
* 54 173
= 17879 173
imp 56 17880
all 17881
* 54 1
= 17883 1
ind 56
mul0 54
law 17886
mp 17884 17885 17887
* 54 9
= 17889 0
* 54 8
+ 17891 54
= 17892 0
s 1832
+ 17891 1
s 17895
= 17896 0
s 55
s 17891
= 17899 173
refl 17898
law 17901
subst 17900 55 0 531 17902
= 17896 173
add0 55
law 17905
refl 17894
law 17907
subst 17904 1832 55 17906 17908
subst 17897 17898 173 17903 17909
addS 55 1
law 17911
subst 17893 17894 173 17910 17912
mulS 54 0
law 17914
subst 17890 1488 173 17913 17915
intro 17916
gen 17917
mp 17882 17888 17918
mp 57 17878 17919
intro 17920
* 1 173
= 17922 1
imp 52 17923
all 17924
* 1 1
= 17926 1
ind 52
mul0 1
law 17929
mp 17927 17928 17930
* 1 9
= 17932 0
+ 728 1
= 17934 0
add0 51
law 17936
subst 17935 51 1 531 17937
mulS 1 0
law 17939
subst 17933 2159 1 17938 17940
intro 17941
gen 17942
mp 17925 17931 17943
mp 53 17921 17944
intro 17945
= 102 28
imp 17947 14732
= 117 11
imp 17949 8958
all 17950
spec 43 20 531
spec 17951 8 17952
spec 17948 0 17953
= 124 0
= 16903 0
subst 17956 16 11 16501 531
subst 17955 45 11 17957 16946
mp 39 17954 17958
intro 17959
gen 17960
gen 17961
gen 17962
mp 50 17946 17963
intro 17964
+ 20 173
= 17966 16794
imp 17967 40
imp 41 17968
all 17969
= 14644 2
imp 17971 93
ind 41
subst 17589 2 0 14648 531
subst 357 14644 0 17974 16817
intro 17975
mp 17972 17973 17976
= 16898 12
inj 28 11
law 17979
+ 101 9
= 17981 0
subst 17982 16794 12 17738 531
= 0 17981
addS 20 0
law 17985
refl 17966
law 17987
subst 17984 17966 16898 17986 17988
subst 16901 17966 12 17983 17989
mp 17978 17980 17990
mp 39 531 17991
intro 17992
intro 17993
gen 17994
mp 17970 17977 17995
gen 17996
gen 17997
mp 44 17965 17998
intro 17999
+ 101 21
= 18001 0
+ 460 8
= 18003 0
+ 14663 0
+ 14664 0
+ 20 102
= 18006 18007
spec 17388 20 17389
spec 18008 0 18009
= 18003 16
spec 16914 8 16915
refl 22
law 18013
subst 18011 21 14663 18012 18014
subst 18004 18005 34 18010 18015
= 0 18003
+ 460 0
+ 101 28
= 18018 18019
= 17517 17430
all 18021
spec 26 20 531
spec 18022 8 18023
spec 18020 0 18024
subst 18017 22 23 18025 18014
subst 18002 22 34 18016 18026
gen 18027
gen 18028
gen 18029
mp 38 18000 18030
intro 18031
+ 20 16
+ 124 20
= 0 18034
spec 18022 0 18023
spec 17387 8 18036
refl 29
law 18038
subst 18035 29 18033 18037 18039
= 18001 102
refl 23
law 18042
subst 18041 11 16 16825 18043
subst 18002 18033 29 18040 18044
subst 18004 23 29 18045 18025
gen 18046
gen 18047
gen 18048
mp 33 18032 18049
intro 18050
+ 21 173
+ 20 16794
= 18052 18053
imp 24 18054
all 18055
+ 11 1
+ 8 2
= 18057 18058
ind 24
+ 21 1
= 18061 0
= 21 28
= 0 14644
refl 2
law 18065
subst 18064 2 0 14648 18066
refl 11
law 18068
subst 18063 0 2 18067 18069
add0 11
law 18071
subst 18062 11 18058 18070 18072
mp 18059 18060 18073
+ 460 9
= 18075 0
s 22
s 18003
= 18078 0
s 23
s 18001
= 18081 0
+ 20 12
+ 101 17691
= 18084 102
= 0 16808
subst 18086 16794 12 17738 16871
refl 18083
law 18088
subst 18085 12 16794 18087 18089
= 0 18084
addS 20 11
law 18092
subst 18091 18083 18080 18093 18089
subst 18082 18083 18053 18090 18094
= 18078 173
refl 18077
law 18097
subst 18096 22 23 531 18098
subst 18079 18080 18053 18095 18099
addS 21 0
law 18101
subst 18076 18077 18053 18100 18102
intro 18103
gen 18104
mp 18056 18074 18105
gen 18106
gen 18107
mp 27 18051 18108
intro 18109
+ 173 8
= 16794 18111
imp 17 18112
all 18113
= 2 5
ind 17
subst 17587 0 5 14705 14648
mp 18115 18116 18117
= 17691 0
s 16
+ 9 20
= 0 18121
spec 14 0 531
spec 13 8 18123
refl 18111
law 18125
subst 18122 18111 18120 18124 18126
= 17691 173
refl 12
law 18129
subst 18128 11 16 531 18130
subst 18119 18120 18111 18127 18131
subst 16809 12 18111 18132 17738
intro 18133
gen 18134
mp 18114 18118 18135
gen 18136
mp 19 18110 18137
intro 18138
+ 9 173
s 16794
= 18140 18141
imp 13 18142
all 18143
+ 173 1
= 18145 14643
ind 13
+ 9 1
= 18148 0
subst 16748 0 2 18067 16770
add0 173
law 18151
subst 18149 173 14643 18150 18152
mp 18146 18147 18153
+ 148 9
= 18155 0
s 10
s 16810
= 18158 0
s 12
s 17691
= 18161 173
refl 18160
law 18163
subst 18162 12 16794 18087 18164
= 18158 173
refl 18157
law 18167
subst 18166 10 12 531 18168
subst 18159 18160 18141 18165 18169
addS 9 0
law 18171
subst 18156 18157 18141 18170 18172
intro 18173
gen 18174
mp 18144 18154 18175
gen 18176
mp 15 18139 18177
intro 18178
+ 1 173
= 18180 173
imp 6 18181
all 18182
ind 6
mp 761 18184 2329
+ 1 9
= 18186 0
s 5
s 520
= 18189 173
refl 18188
law 18191
subst 18190 5 0 531 18192
addS 1 0
law 18194
subst 18187 18188 173 18193 18195
intro 18196
gen 18197
mp 18183 18185 18198
mp 7 18179 18199
intro 18200
gen 14648
mp 4 18201 18202"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 1
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 1 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (n0 + (Nat.succ 0))) → False)) → False) → ((n0 + n1) = (n0 + (Nat.succ 0)))) → ((((∀ n4 : Nat, ((((n0 + (Nat.succ 0)) + n4) = n0) → False)) → False) → (n1 = 0)) → False)) → False) → ((((((n0 + (Nat.succ 0)) = 0) → (n2 = n1)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((n0 + (Nat.succ 0)) * n4) + n2) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((n0 + (Nat.succ 0)) = 0) → (n3 = (Nat.succ 0))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((n0 + (Nat.succ 0)) * n4) + n3) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n3)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (n0 + (Nat.succ 0)))) → ((n0 + n1) = (n0 + (Nat.succ 0)))) ∧ ((∃ n4 : Nat, (((n0 + (Nat.succ 0)) + n4) = n0)) → (n1 = 0))) → (((((n0 + (Nat.succ 0)) = 0) → (n2 = n1)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (n0 + (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (n0 + (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((n0 + (Nat.succ 0)) * n4) + n2) = n1))))) → (((((n0 + (Nat.succ 0)) = 0) → (n3 = (Nat.succ 0))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (n0 + (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (n0 + (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((n0 + (Nat.succ 0)) * n4) + n3) = (Nat.succ 0)))))) → (n2 = n3)))))))) :=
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
