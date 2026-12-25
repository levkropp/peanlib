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
= 2 0
v n0
= 4 0
imp 3 5
+ 1 4
= 7 2
bot
imp 8 9
all 10
imp 11 9
v n1
s 13
+ 14 4
= 15 2
imp 16 9
all 17
imp 18 9
* 2 13
+ 20 4
v n2
= 21 22
imp 23 9
imp 19 24
imp 25 9
imp 26 9
all 27
imp 28 9
imp 12 29
imp 30 9
imp 6 31
imp 32 9
= 13 0
imp 34 9
= 15 22
imp 36 9
all 37
imp 38 9
imp 35 39
imp 33 40
all 41
all 42"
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
* 0 1
= 51 1
all 52
* 1 0
= 54 1
all 55
s 1
* 0 57
= 58 0
all 59
* 57 0
= 61 0
all 62
* 9 0
* 8 0
+ 65 0
= 64 66
all 67
all 68
* 0 8
= 65 70
all 71
all 72
* 20 11
* 20 8
* 20 0
+ 75 76
= 74 77
all 78
all 79
all 80
* 21 0
+ 76 65
= 82 83
all 84
all 85
all 86
* 75 0
* 20 65
= 88 89
all 90
all 91
all 92
= 11 8
bot
imp 94 95
all 96
imp 97 95
all 98
= 5 8
imp 100 95
all 101
imp 102 95
all 103
= 8 0
= 28 8
imp 106 95
all 107
imp 108 95
imp 105 109
all 110
all 111
v n3
+ 113 0
= 114 20
imp 115 95
all 116
imp 117 95
= 114 8
imp 119 95
all 120
imp 121 95
imp 109 122
imp 118 123
all 124
all 125
all 126
v n4
+ 128 0
= 129 113
imp 130 95
all 131
imp 132 95
+ 128 20
+ 134 0
+ 113 8
= 135 136
imp 137 95
all 138
imp 139 95
imp 109 140
imp 133 141
all 142
all 143
all 144
all 145
* 128 20
+ 147 0
* 113 8
= 148 149
imp 150 95
all 151
imp 152 95
imp 109 153
imp 133 154
all 155
all 156
all 157
all 158
s 20
+ 160 0
= 161 9
imp 162 95
all 163
imp 164 95
imp 109 165
all 166
all 167
= 10 8
imp 169 95
all 170
imp 171 95
imp 172 95
all 173
= 161 8
imp 175 95
all 176
imp 177 95
imp 105 95
imp 178 179
all 180
all 181
= 0 1
imp 183 95
s 0
= 8 185
imp 186 95
all 187
imp 188 95
imp 184 189
all 190
imp 109 95
= 11 20
imp 193 95
all 194
imp 195 95
imp 192 196
all 197
all 198
imp 179 178
imp 109 200
all 201
all 202
imp 196 105
imp 109 204
all 205
all 206
+ 57 0
= 208 8
imp 209 95
all 210
imp 211 95
imp 212 189
all 213
= 208 9
imp 215 95
all 216
imp 217 95
all 218
s 113
= 10 220
imp 221 95
all 222
imp 223 95
* 220 0
+ 225 8
= 226 20
imp 227 95
all 228
imp 229 95
imp 230 95
imp 224 231
imp 232 95
imp 233 95
all 234
imp 235 95
all 236
all 237
= 10 113
imp 239 95
all 240
imp 241 95
+ 75 0
= 243 113
imp 244 95
imp 242 245
imp 246 95
imp 247 95
all 248
imp 249 95
imp 250 95
all 251
imp 252 95
imp 212 253
all 254
all 255
= 20 1
= 0 113
imp 257 258
= 208 113
imp 260 95
all 261
imp 262 95
* 113 0
+ 264 8
= 265 128
imp 266 95
all 267
imp 268 95
imp 269 95
imp 242 270
imp 271 95
imp 263 272
imp 273 95
imp 259 274
imp 275 95
imp 247 276
all 277
all 278
all 279
all 280
= 8 1
= 0 20
imp 282 283
= 208 20
imp 285 95
all 286
imp 287 95
= 10 20
imp 289 95
all 290
imp 291 95
+ 76 8
= 293 113
imp 294 95
all 295
imp 296 95
imp 297 95
imp 292 298
imp 299 95
imp 288 300
imp 301 95
imp 284 302
imp 303 95
imp 304 95
all 305
imp 306 95
all 307
all 308
imp 192 292
all 310
all 311
s 128
+ 313 0
v n5
s 315
= 314 316
imp 317 95
all 318
imp 319 95
* 313 8
+ 321 113
= 322 315
* 313 0
+ 324 20
= 325 315
imp 326 196
imp 323 327
imp 320 328
all 329
all 330
all 331
all 332
all 333
all 334
+ 220 0
= 336 315
imp 337 95
all 338
imp 339 95
* 128 113
+ 341 20
= 342 315
imp 343 95
imp 340 344
imp 345 95
= 10 315
imp 347 95
all 348
imp 349 95
* 128 8
+ 351 0
= 352 315
imp 353 95
imp 350 354
imp 355 95
= 113 8
= 20 0
imp 358 95
imp 357 359
imp 360 95
imp 356 361
imp 346 362
all 363
all 364
all 365
all 366
all 367
all 368
imp 257 282
= 10 128
imp 371 95
all 372
imp 373 95
* 113 20
+ 375 0
= 376 128
imp 377 95
imp 374 378
imp 379 95
imp 380 95
all 381
imp 382 95
imp 263 383
imp 384 95
imp 370 385
imp 386 95
imp 276 247
imp 387 388
imp 263 389
all 390
all 391
all 392
all 393
imp 276 244
imp 387 395
all 396
all 397
all 398
all 399
imp 282 183
imp 288 250
imp 402 95
imp 401 403
imp 404 95
all 245
imp 406 95
imp 405 407
all 408
all 409
all 410
imp 257 183
+ 149 0
= 413 128
imp 414 95
imp 374 415
imp 416 95
imp 417 95
all 418
imp 419 95
imp 263 420
imp 421 95
imp 412 422
imp 423 95
imp 424 105
imp 387 425
all 426
all 427
all 428
all 429
+ 113 20
= 431 11
imp 358 432
imp 357 433
all 434
all 435
all 436
all 437
= 185 208
all 439
* 1 20
+ 441 0
= 8 442
imp 105 443
all 444
all 445
all 446
v n6
+ 448 315
= 449 20
+ 128 113
= 451 8
* 448 0
+ 453 128
* 315 0
+ 455 113
+ 454 456
= 457 293
imp 452 458
imp 450 459
all 460
all 461
all 462
all 463
all 464
all 465
all 466
= 28 113
imp 468 95
all 469
imp 470 95
imp 471 193
imp 118 183
imp 473 95
imp 472 474
imp 475 95
imp 476 473
all 477
all 478
all 479
imp 178 95
imp 481 196
all 482
all 483
= 375 65
imp 358 485
imp 357 486
all 487
all 488
all 489
all 490
* 315 128
= 492 20
* 315 113
= 494 8
* 128 0
+ 496 113
* 315 497
= 498 293
imp 495 499
imp 493 500
all 501
all 502
all 503
all 504
all 505
all 506
s 57
* 508 8
+ 509 0
= 510 20
imp 511 95
all 512
imp 513 95
= 161 508
imp 515 95
all 516
imp 517 95
imp 518 183
= 508 1
imp 520 183
= 208 508
imp 522 95
all 523
imp 524 95
= 10 508
imp 526 95
all 527
imp 528 95
imp 529 512
imp 530 95
imp 531 95
all 532
imp 533 95
imp 525 534
hyp
= 161 113
imp 537 95
all 538
imp 539 95
* 508 20
+ 541 0
= 542 113
imp 543 95
all 544
imp 545 95
= 114 541
imp 547 95
all 548
imp 549 95
+ 20 20
= 551 509
imp 550 552
imp 546 257
imp 554 95
imp 553 555
imp 556 95
* 508 113
= 129 558
imp 559 95
all 560
imp 561 95
imp 562 547
+ 558 0
= 564 128
imp 565 95
all 566
imp 567 95
imp 568 183
imp 569 95
imp 563 570
imp 571 95
imp 572 569
* 508 128
= 28 574
imp 575 95
all 576
imp 577 95
= 11 558
imp 578 579
+ 574 0
= 581 20
imp 582 95
all 583
imp 584 95
imp 585 183
imp 586 95
imp 580 587
imp 588 95
imp 589 586
all 590
spec 479 509 536
spec 591 20 592
spec 573 20 593
+ 113 113
= 542 595
imp 596 95
all 597
imp 598 95
+ 595 0
= 600 541
imp 601 95
all 602
imp 603 95
+ 128 128
+ 605 0
= 606 8
imp 607 95
all 608
imp 609 95
= 11 605
imp 611 95
all 612
imp 613 95
= 595 0
imp 614 615
imp 610 616
spec 206 551 536
spec 617 509 618
s 541
+ 620 0
= 621 595
imp 622 95
all 623
imp 624 95
imp 625 95
s 558
+ 627 0
= 628 8
imp 629 95
all 630
imp 631 95
imp 632 95
imp 579 95
all 634
imp 635 95
imp 633 636
spec 483 509 536
spec 637 551 638
* 20 508
+ 640 595
s 641
+ 642 0
= 643 641
imp 644 95
all 645
imp 646 95
* 8 508
+ 648 551
spec 173 649 536
* 113 508
+ 651 620
+ 652 0
= 653 641
imp 654 95
all 655
imp 656 95
= 643 652
imp 658 95
all 659
imp 660 95
+ 651 605
s 662
+ 663 0
* 128 508
+ 665 627
= 664 666
imp 667 95
all 668
imp 669 95
+ 666 0
= 671 8
imp 672 95
all 673
imp 674 95
= 664 8
imp 676 95
all 677
imp 678 95
imp 675 679
imp 670 680
+ 315 315
+ 665 682
s 683
+ 684 0
= 685 20
imp 686 95
all 687
imp 688 95
= 685 8
imp 690 95
all 691
imp 692 95
imp 109 693
imp 689 694
all 695
s 509
+ 640 697
s 649
spec 126 699 536
spec 696 698 700
spec 681 649 701
+ 699 1
= 703 698
spec 659 1 536
+ 642 1
= 706 0
+ 541 57
+ 509 708
+ 54 709
= 0 652
= 652 0
* 1 8
+ 541 1
+ 713 714
+ 54 715
+ 441 57
+ 509 717
+ 54 718
+ 716 719
+ 715 718
= 721 709
+ 1 1
= 723 1
+ 558 1
+ 441 725
* 1 113
+ 727 57
+ 541 728
+ 726 729
+ 558 57
+ 541 731
= 730 732
+ 54 726
+ 54 729
+ 734 735
+ 54 732
= 736 737
imp 733 738
imp 724 739
+ 574 1
+ 727 741
* 1 128
+ 743 57
+ 558 744
+ 742 745
= 746 8
+ 54 742
+ 54 745
+ 748 749
+ 54 8
= 750 751
imp 747 752
imp 724 753
all 754
= 723 20
* 508 315
+ 757 1
+ 743 758
* 1 315
+ 760 57
+ 574 761
+ 759 762
= 763 8
+ 54 759
+ 54 762
+ 765 766
= 767 293
imp 764 768
imp 756 769
all 770
all 771
* 508 448
+ 773 1
+ 760 774
+ 775 113
= 776 8
+ 54 775
+ 54 113
+ 778 779
= 780 293
imp 777 781
imp 756 782
all 783
all 784
all 785
+ 54 128
+ 787 779
= 788 293
imp 452 789
imp 756 790
all 791
all 792
all 793
all 794
+ 1 315
= 796 20
+ 787 456
= 798 293
imp 452 799
imp 797 800
all 801
all 802
all 803
all 804
all 805
spec 466 1 536
spec 806 1 807
spec 795 715 808
spec 786 718 809
spec 772 1 810
spec 755 709 811
spec 740 0 812
spec 3 1 536
mp 724 813 814
+ 714 717
= 816 708
+ 1 508
= 818 508
+ 725 728
= 820 731
+ 54 725
* 508 0
+ 823 728
+ 822 824
+ 823 731
= 825 826
imp 821 827
imp 819 828
+ 741 744
= 830 8
+ 54 741
+ 823 744
+ 832 833
+ 823 8
= 834 835
imp 831 836
imp 819 837
all 838
= 818 20
+ 758 761
= 841 8
+ 54 758
+ 823 761
+ 843 844
= 845 293
imp 842 846
imp 840 847
all 848
all 849
+ 774 113
= 851 8
+ 54 774
+ 823 113
+ 853 854
= 855 293
imp 852 856
imp 840 857
all 858
all 859
all 860
+ 787 854
= 862 293
imp 452 863
imp 840 864
all 865
all 866
all 867
all 868
spec 806 508 807
spec 869 714 870
spec 861 717 871
spec 850 508 872
spec 839 708 873
spec 829 8 874
spec 6 508 536
mp 819 875 876
+ 1 57
= 878 57
+ 508 1
= 880 508
+ 823 1
+ 54 57
+ 882 883
+ 823 57
= 884 885
imp 879 886
imp 881 887
= 878 8
= 884 835
imp 889 890
imp 881 891
all 892
= 880 20
= 884 293
imp 889 895
imp 894 896
all 897
all 898
+ 1 113
= 900 8
+ 882 779
= 902 293
imp 901 903
imp 894 904
all 905
all 906
all 907
+ 823 128
+ 909 779
= 910 293
imp 452 911
imp 894 912
all 913
all 914
all 915
all 916
+ 508 315
= 918 20
+ 909 456
= 920 293
imp 452 921
imp 919 922
all 923
all 924
all 925
all 926
all 927
spec 466 508 536
spec 928 1 929
spec 917 1 930
spec 908 57 931
spec 899 508 932
spec 893 57 933
spec 888 20 934
spec 3 508 536
mp 881 935 936
spec 6 57 536
mp 879 937 938
mp 817 877 939
mp 722 815 940
= 697 719
= 640 716
+ 713 726
= 651 944
= 620 0
+ 944 0
= 652 947
imp 946 948
imp 945 949
= 665 8
= 627 0
= 666 11
imp 952 953
imp 951 954
all 955
* 315 508
= 957 8
+ 957 20
= 959 11
imp 358 960
imp 958 961
all 962
all 963
spec 437 640 536
spec 964 697 965
spec 956 716 966
spec 950 719 967
= 651 0
= 558 0
* 57 20
+ 971 1
+ 713 972
+ 54 973
* 508 974
* 508 973
= 976 715
* 508 1
= 978 1
* 57 113
+ 980 1
+ 441 981
* 508 982
= 983 726
+ 54 982
* 508 985
= 986 734
imp 984 987
imp 979 988
* 57 128
+ 990 1
+ 727 991
* 508 992
= 993 8
+ 54 992
* 508 995
= 996 751
imp 994 997
imp 979 998
all 999
= 978 20
* 57 315
+ 1002 1
+ 743 1003
* 508 1004
= 1005 8
+ 54 1004
* 508 1007
= 1008 293
imp 1006 1009
imp 1001 1010
all 1011
all 1012
= 558 8
* 508 779
= 1015 293
imp 1014 1016
imp 1001 1017
all 1018
all 1019
all 1020
= 574 20
* 508 497
= 1023 293
imp 1014 1024
imp 1022 1025
all 1026
all 1027
all 1028
all 1029
spec 506 508 536
spec 1030 1 1031
spec 1021 973 1032
spec 1013 1 1033
spec 1000 715 1034
spec 989 0 1035
spec 52 508 536
mp 979 1036 1037
* 508 972
= 1039 714
* 508 981
= 1041 725
+ 54 981
* 508 1043
= 1044 822
imp 1042 1045
imp 979 1046
* 508 991
= 1048 8
+ 54 991
* 508 1050
= 1051 751
imp 1049 1052
imp 979 1053
all 1054
* 508 1003
= 1056 8
+ 54 1003
* 508 1058
= 1059 293
imp 1057 1060
imp 1001 1061
all 1062
all 1063
spec 1021 972 1032
spec 1064 1 1065
spec 1055 714 1066
spec 1047 8 1067
mp 979 1068 1037
* 508 57
= 1070 508
+ 61 1
* 508 1072
= 1073 882
imp 979 1074
imp 1071 1075
= 978 8
= 1073 835
imp 1077 1078
imp 1071 1079
all 1080
= 1070 20
= 1073 293
imp 1077 1083
imp 1082 1084
all 1085
all 1086
+ 61 113
* 508 1088
= 1089 293
imp 1014 1090
imp 1082 1091
all 1092
all 1093
all 1094
spec 1030 57 1031
spec 1095 1 1096
spec 1087 508 1097
spec 1081 1 1098
spec 1076 20 1099
spec 59 508 536
mp 1071 1100 1101
mp 979 1102 1037
mp 1040 1069 1103
mp 977 1038 1104
= 20 974
= 508 508
= 113 0
= 558 823
imp 1108 1109
imp 1107 1110
= 508 8
= 128 0
= 574 65
imp 1113 1114
imp 1112 1115
all 1116
= 541 65
imp 358 1118
imp 1112 1119
all 1120
all 1121
spec 490 508 536
spec 1122 20 1123
spec 1117 508 1124
spec 1111 974 1125
refl 508
law 1127
mp 1107 1126 1128
+ 713 982
= 0 1130
= 1130 0
+ 1 20
spec 6 20 536
+ 1 973
+ 1 982
= 1136 5
= 982 0
+ 1 972
+ 1 981
= 1140 5
= 981 0
+ 20 1
add0 20
law 1144
= 981 2
spec 62 20 536
refl 972
law 1148
subst 1146 971 20 1147 1149
subst 1142 1143 20 1145 1150
refl 1139
law 1152
subst 1141 972 20 1151 1153
+ 0 981
= 982 1155
spec 55 8 536
refl 973
law 1158
subst 1156 713 1 1157 1159
subst 1138 1139 1133 1154 1160
subst 1138 1133 20 1134 1161
refl 1135
law 1163
subst 1137 973 20 1162 1164
+ 0 982
= 1130 1166
spec 55 0 536
refl 974
law 1169
subst 1167 54 1 1168 1170
subst 1132 1135 1133 1165 1171
subst 1132 1133 20 1134 1172
subst 1131 974 20 1173 1170
mp 1106 1129 1174
subst 970 975 716 1105 1175
* 0 113
= 264 1177
spec 72 20 536
spec 1178 508 1179
subst 969 541 716 1176 1180
mp 943 968 1181
+ 57 509
+ 57 541
= 1184 0
+ 713 717
+ 54 1186
+ 441 1
+ 509 1188
+ 54 1189
+ 1187 1190
+ 1186 1189
= 1192 718
+ 441 728
+ 727 1
+ 541 1195
+ 1194 1196
= 1197 729
+ 54 1194
+ 54 1196
+ 1199 1200
= 1201 735
imp 1198 1202
imp 724 1203
+ 727 744
+ 743 1
+ 558 1206
+ 1205 1207
= 1208 8
+ 54 1205
+ 54 1207
+ 1210 1211
= 1212 751
imp 1209 1213
imp 724 1214
all 1215
+ 743 761
+ 760 1
+ 574 1218
+ 1217 1219
= 1220 8
+ 54 1217
+ 54 1219
+ 1222 1223
= 1224 293
imp 1221 1225
imp 756 1226
all 1227
all 1228
* 1 448
+ 1230 57
+ 760 1231
+ 1232 113
= 1233 8
+ 54 1232
+ 1235 779
= 1236 293
imp 1234 1237
imp 756 1238
all 1239
all 1240
all 1241
spec 795 1186 808
spec 1242 1189 1243
spec 1229 1 1244
spec 1216 718 1245
spec 1204 0 1246
mp 724 1247 814
+ 717 1188
= 1249 717
+ 728 1195
= 1251 728
+ 54 728
+ 823 1195
+ 1253 1254
= 1255 824
imp 1252 1256
imp 819 1257
+ 744 1206
= 1259 8
+ 54 744
+ 823 1206
+ 1261 1262
= 1263 835
imp 1260 1264
imp 819 1265
all 1266
+ 761 1218
= 1268 8
+ 54 761
+ 823 1218
+ 1270 1271
= 1272 293
imp 1269 1273
imp 840 1274
all 1275
all 1276
+ 1231 113
= 1278 8
+ 54 1231
+ 1280 854
= 1281 293
imp 1279 1282
imp 840 1283
all 1284
all 1285
all 1286
spec 869 717 870
spec 1287 1188 1288
spec 1277 508 1289
spec 1267 717 1290
spec 1258 8 1291
mp 819 1292 876
+ 57 1
= 1294 57
+ 54 1
+ 883 1296
= 1297 883
imp 1295 1298
imp 724 1299
= 1294 8
= 1297 751
imp 1301 1302
imp 724 1303
all 1304
= 1297 293
imp 1301 1306
imp 756 1307
all 1308
all 1309
+ 57 113
= 1311 8
+ 883 779
= 1313 293
imp 1312 1314
imp 756 1315
all 1316
all 1317
all 1318
spec 795 57 808
spec 1319 1 1320
spec 1310 1 1321
spec 1305 57 1322
spec 1300 20 1323
mp 724 1324 814
spec 3 57 536
mp 1295 1325 1326
mp 1250 1293 1327
mp 1193 1248 1328
= 509 1190
= 57 1187
+ 713 1194
= 57 1332
= 541 0
+ 1332 0
= 1184 1335
imp 1334 1336
imp 1333 1337
= 57 8
+ 57 558
= 1340 11
imp 970 1341
imp 1339 1342
all 1343
+ 57 20
= 1345 11
imp 358 1346
imp 1339 1347
all 1348
all 1349
spec 437 57 536
spec 1350 509 1351
spec 1344 1187 1352
spec 1338 1190 1353
= 57 1186
= 57 0
+ 713 0
= 57 1357
imp 1356 1358
spec 446 0 536
spec 445 57 1360
spec 1359 1186 1361
= 57 717
= 57 442
imp 1356 1364
+ 727 0
= 8 1366
imp 105 1367
all 1368
spec 446 8 536
spec 1369 57 1370
spec 1365 717 1371
= 57 57
= 57 1366
imp 1356 1374
+ 743 0
= 8 1376
imp 105 1377
all 1378
spec 446 20 536
spec 1379 57 1380
spec 1375 57 1381
refl 57
law 1383
mp 1373 1382 1384
mp 1363 1372 1385
mp 1355 1362 1386
mp 1331 1354 1387
* 57 8
+ 1389 1188
+ 54 1390
* 508 1391
* 508 1390
= 1393 1189
+ 971 1195
* 508 1395
= 1396 1196
+ 54 1395
* 508 1398
= 1399 1200
imp 1397 1400
imp 979 1401
+ 980 1206
* 508 1403
= 1404 8
+ 54 1403
* 508 1406
= 1407 751
imp 1405 1408
imp 979 1409
all 1410
+ 990 1218
* 508 1412
= 1413 8
+ 54 1412
* 508 1415
= 1416 293
imp 1414 1417
imp 1001 1418
all 1419
all 1420
spec 1021 1390 1032
spec 1421 1 1422
spec 1411 1189 1423
spec 1402 0 1424
mp 979 1425 1037
* 508 1188
= 1427 1188
* 508 1195
= 1429 1195
+ 61 1195
* 508 1431
= 1432 1254
imp 1430 1433
imp 1071 1434
* 508 1206
= 1436 8
+ 61 1206
* 508 1438
= 1439 835
imp 1437 1440
imp 1071 1441
all 1442
* 508 1218
= 1444 8
+ 61 1218
* 508 1446
= 1447 293
imp 1445 1448
imp 1082 1449
all 1450
all 1451
spec 1095 1188 1096
spec 1452 508 1453
spec 1443 1188 1454
spec 1435 8 1455
mp 1071 1456 1101
* 508 1296
= 1458 1296
imp 979 1459
imp 979 1460
= 1458 751
imp 1077 1462
imp 979 1463
all 1464
= 1458 293
imp 1077 1466
imp 1001 1467
all 1468
all 1469
spec 1021 1 1032
spec 1470 1 1471
spec 1465 1 1472
spec 1461 20 1473
mp 979 1474 1037
mp 979 1475 1037
mp 1428 1457 1476
mp 1394 1426 1477
= 8 1391
= 541 823
imp 358 1480
imp 1107 1481
= 558 65
imp 1108 1483
imp 1112 1484
all 1485
spec 1122 8 1123
spec 1486 508 1487
spec 1482 1391 1488
mp 1107 1489 1128
+ 713 1395
= 0 1491
= 1491 0
+ 1 8
spec 6 8 536
+ 1 1390
+ 1 1395
= 1497 5
= 1395 0
+ 8 1
add0 8
law 1501
+ 8 1188
+ 20 1195
= 1504 28
= 1195 0
add0 1
law 1507
= 1195 2
spec 55 20 536
refl 1188
law 1511
subst 1509 441 1 1510 1512
subst 1506 723 1 1508 1513
refl 1503
law 1515
subst 1505 1188 1 1514 1516
+ 0 1195
= 1395 1518
spec 62 8 536
refl 1390
law 1521
subst 1519 1389 8 1520 1522
subst 1499 1503 1500 1517 1523
subst 1499 1500 8 1502 1524
refl 1496
law 1526
subst 1498 1390 8 1525 1527
+ 0 1395
= 1491 1529
refl 1391
law 1531
subst 1530 54 1 1168 1532
subst 1493 1496 1494 1528 1533
subst 1493 1494 8 1495 1534
subst 1492 1391 8 1535 1532
mp 1479 1490 1536
subst 1334 1392 1190 1478 1537
mp 1330 1388 1538
subst 1185 1191 719 1329 1539
spec 439 509 536
subst 946 1183 719 1540 1541
mp 942 1182 1542
subst 712 720 710 941 1543
refl 698
law 1545
subst 711 698 710 1544 1546
+ 713 1188
+ 54 1548
+ 710 1549
+ 709 1548
= 1551 709
+ 441 1195
+ 732 1553
= 1554 732
+ 54 1553
+ 737 1556
= 1557 737
imp 1555 1558
imp 724 1559
+ 574 57
+ 558 1561
+ 727 1206
+ 1562 1563
= 1564 8
+ 54 1562
+ 54 1563
+ 1566 1567
= 1568 751
imp 1565 1569
imp 724 1570
all 1571
+ 757 57
+ 574 1573
+ 743 1218
+ 1574 1575
= 1576 8
+ 54 1574
+ 54 1575
+ 1578 1579
= 1580 293
imp 1577 1581
imp 756 1582
all 1583
all 1584
+ 773 57
+ 757 1586
+ 1587 113
= 1588 8
+ 54 1587
+ 1590 779
= 1591 293
imp 1589 1592
imp 756 1593
all 1594
all 1595
all 1596
spec 795 709 808
spec 1597 1548 1598
spec 1585 1 1599
spec 1572 709 1600
spec 1560 0 1601
mp 724 1602 814
+ 708 1188
= 1604 708
+ 731 1195
= 1606 731
+ 54 1195
+ 826 1608
= 1609 826
imp 1607 1610
imp 881 1611
+ 1561 1206
= 1613 8
+ 823 1561
+ 54 1206
+ 1615 1616
= 1617 835
imp 1614 1618
imp 881 1619
all 1620
+ 1573 1218
= 1622 8
+ 823 1573
+ 54 1218
+ 1624 1625
= 1626 293
imp 1623 1627
imp 894 1628
all 1629
all 1630
+ 1586 113
= 1632 8
+ 823 1586
+ 1634 779
= 1635 293
imp 1633 1636
imp 894 1637
all 1638
all 1639
all 1640
spec 917 708 930
spec 1641 1188 1642
spec 1631 508 1643
spec 1621 708 1644
spec 1612 8 1645
mp 881 1646 936
+ 885 1296
= 1648 885
imp 1295 1649
imp 881 1650
= 1648 835
imp 1301 1652
imp 881 1653
all 1654
= 1648 293
imp 1301 1656
imp 894 1657
all 1658
all 1659
+ 885 779
= 1661 293
imp 1312 1662
imp 894 1663
all 1664
all 1665
all 1666
spec 917 57 930
spec 1667 1 1668
spec 1660 508 1669
spec 1655 57 1670
spec 1651 20 1671
mp 881 1672 936
mp 1295 1673 1326
mp 1605 1647 1674
mp 1552 1603 1675
= 1 1549
= 699 710
+ 713 732
= 642 1679
= 1 0
+ 1679 0
= 706 1682
imp 1681 1683
imp 1680 1684
= 663 8
+ 663 1
= 1687 11
imp 1681 1688
imp 1686 1689
all 1690
= 684 8
+ 684 20
= 1693 11
imp 358 1694
imp 1692 1695
all 1696
all 1697
spec 437 699 536
spec 1698 1 1699
spec 1691 710 1700
spec 1685 1549 1701
= 642 0
+ 57 649
+ 57 641
= 1705 0
+ 509 714
+ 54 1707
+ 1187 1708
+ 1186 1707
= 1710 709
+ 541 725
+ 1194 1712
= 1713 732
+ 54 1712
+ 1199 1715
= 1716 737
imp 1714 1717
imp 724 1718
+ 558 741
+ 1205 1720
= 1721 8
+ 54 1720
+ 1210 1723
= 1724 751
imp 1722 1725
imp 724 1726
all 1727
+ 574 758
+ 1217 1729
= 1730 8
+ 54 1729
+ 1222 1732
= 1733 293
imp 1731 1734
imp 756 1735
all 1736
all 1737
spec 1242 1707 1243
spec 1738 1 1739
spec 1728 709 1740
spec 1719 0 1741
mp 724 1742 814
+ 717 714
= 1744 708
+ 728 725
= 1746 731
+ 823 725
+ 1253 1748
= 1749 826
imp 1747 1750
imp 819 1751
+ 744 741
= 1753 8
+ 823 741
+ 1261 1755
= 1756 835
imp 1754 1757
imp 819 1758
all 1759
+ 761 758
= 1761 8
+ 823 758
+ 1270 1763
= 1764 293
imp 1762 1765
imp 840 1766
all 1767
all 1768
spec 1287 714 1288
spec 1769 508 1770
spec 1760 708 1771
spec 1752 8 1772
mp 819 1773 876
+ 883 882
= 1775 885
imp 1295 1776
imp 819 1777
= 1775 835
imp 1301 1779
imp 819 1780
all 1781
= 1775 293
imp 1301 1783
imp 840 1784
all 1785
all 1786
+ 883 854
= 1788 293
imp 1312 1789
imp 840 1790
all 1791
all 1792
all 1793
spec 869 57 870
spec 1794 1 1795
spec 1787 508 1796
spec 1782 57 1797
spec 1778 20 1798
mp 819 1799 876
mp 1295 1800 1326
mp 1745 1774 1801
mp 1711 1743 1802
= 649 1708
= 641 0
= 1705 1335
imp 1805 1806
imp 1333 1807
= 662 0
+ 57 662
= 1810 11
imp 1809 1811
imp 1339 1812
all 1813
spec 1350 649 1351
spec 1814 1187 1815
spec 1808 1708 1816
mp 1331 1817 1387
+ 1190 716
+ 1189 715
= 1820 1707
+ 1196 726
= 1822 1712
+ 1200 734
= 1824 1715
imp 1823 1825
imp 724 1826
+ 1207 742
= 1828 8
+ 1211 748
= 1830 751
imp 1829 1831
imp 724 1832
all 1833
+ 1219 759
= 1835 8
+ 1223 765
= 1837 293
imp 1836 1838
imp 756 1839
all 1840
all 1841
+ 1230 1
+ 757 1843
+ 1844 113
= 1845 8
+ 54 1844
+ 1847 779
= 1848 293
imp 1846 1849
imp 756 1850
all 1851
all 1852
all 1853
spec 795 1189 808
spec 1854 715 1855
spec 1842 1 1856
spec 1834 1707 1857
spec 1827 0 1858
mp 724 1859 814
+ 1188 714
= 1861 714
+ 1195 725
= 1863 725
+ 1254 822
= 1865 1748
imp 1864 1866
imp 881 1867
+ 1206 741
= 1869 8
+ 1262 832
= 1871 835
imp 1870 1872
imp 881 1873
all 1874
+ 1218 758
= 1876 8
+ 1271 843
= 1878 293
imp 1877 1879
imp 894 1880
all 1881
all 1882
+ 1843 113
= 1884 8
+ 823 1843
+ 1886 779
= 1887 293
imp 1885 1888
imp 894 1889
all 1890
all 1891
all 1892
spec 917 1188 930
spec 1893 714 1894
spec 1883 508 1895
spec 1875 714 1896
spec 1868 8 1897
mp 881 1898 936
+ 1296 882
= 1900 882
imp 724 1901
imp 819 1902
= 723 8
= 1900 835
imp 1904 1905
imp 819 1906
all 1907
= 1900 293
imp 1904 1909
imp 840 1910
all 1911
all 1912
+ 1296 854
= 1914 293
imp 901 1915
imp 840 1916
all 1917
all 1918
all 1919
spec 869 1 870
spec 1920 1 1921
spec 1913 508 1922
spec 1908 1 1923
spec 1903 20 1924
mp 819 1925 876
mp 724 1926 814
mp 1862 1899 1927
mp 1821 1860 1928
= 551 716
= 648 1190
+ 713 1196
= 640 1932
+ 1932 0
= 641 1934
imp 615 1935
imp 1933 1936
= 651 8
= 605 0
= 662 11
imp 1939 1940
imp 1938 1941
all 1942
+ 665 20
= 1944 11
imp 358 1945
imp 951 1946
all 1947
all 1948
spec 437 648 536
spec 1949 551 1950
spec 1943 1190 1951
spec 1937 716 1952
= 640 0
* 0 20
= 76 1955
spec 72 8 536
spec 1956 508 1957
subst 1954 509 1190 1538 1958
mp 1931 1953 1959
+ 974 974
+ 973 973
= 1962 715
+ 982 982
= 1964 726
+ 985 985
= 1966 734
imp 1965 1967
imp 724 1968
+ 992 992
= 1970 8
+ 995 995
= 1972 751
imp 1971 1973
imp 724 1974
all 1975
+ 1004 1004
= 1977 8
+ 1007 1007
= 1979 293
imp 1978 1980
imp 756 1981
all 1982
all 1983
* 57 448
+ 1985 1
+ 760 1986
+ 1987 113
= 1988 8
+ 54 1987
+ 1990 779
= 1991 293
imp 1989 1992
imp 756 1993
all 1994
all 1995
all 1996
spec 795 973 808
spec 1997 973 1998
spec 1984 1 1999
spec 1976 715 2000
spec 1969 0 2001
mp 724 2002 814
+ 972 972
= 2004 714
+ 981 981
= 2006 725
+ 1043 1043
= 2008 822
imp 2007 2009
imp 724 2010
+ 991 991
= 2012 8
+ 1050 1050
= 2014 751
imp 2013 2015
imp 724 2016
all 2017
+ 1003 1003
= 2019 8
+ 1058 1058
= 2021 293
imp 2020 2022
imp 756 2023
all 2024
all 2025
+ 1986 113
= 2027 8
+ 54 1986
+ 2029 779
= 2030 293
imp 2028 2031
imp 756 2032
all 2033
all 2034
all 2035
spec 795 972 808
spec 2036 972 2037
spec 2026 1 2038
spec 2018 714 2039
spec 2011 8 2040
mp 724 2041 814
+ 57 57
= 2043 508
+ 1072 1072
= 2045 882
imp 724 2046
imp 2044 2047
= 2045 835
imp 1904 2049
imp 2044 2050
all 2051
= 2043 20
= 2045 293
imp 1904 2054
imp 2053 2055
all 2056
all 2057
+ 1072 1088
= 2059 293
imp 901 2060
imp 2053 2061
all 2062
all 2063
all 2064
+ 61 128
+ 2066 1088
= 2067 293
imp 452 2068
imp 2053 2069
all 2070
all 2071
all 2072
all 2073
+ 57 315
= 2075 20
+ 2066 456
= 2077 293
imp 452 2078
imp 2076 2079
all 2080
all 2081
all 2082
all 2083
all 2084
spec 466 57 536
spec 2085 57 2086
spec 2074 1 2087
spec 2065 1 2088
spec 2058 508 2089
spec 2052 1 2090
spec 2048 20 2091
= 2043 0
s 1294
= 2094 185
refl 2094
law 2096
subst 2095 1294 57 1326 2097
addS 57 1
law 2099
subst 2093 2094 508 2098 2100
mp 2044 2092 2101
mp 724 2102 814
mp 2005 2042 2103
mp 1963 2003 2104
= 113 1130
+ 1130 0
= 595 2107
imp 1108 2108
imp 2106 2109
= 128 8
= 605 11
imp 1113 2112
imp 2111 2113
all 2114
= 315 8
+ 315 20
= 2117 11
imp 358 2118
imp 2116 2119
all 2120
all 2121
spec 437 20 536
spec 2122 20 2123
spec 2115 974 2124
spec 2110 974 2125
mp 1106 2126 1174
mp 1106 2127 1174
subst 615 1961 716 2105 2128
mp 1930 1960 2129
subst 1805 1819 1708 1929 2130
mp 1804 1818 2131
subst 1706 1709 710 1803 2132
spec 439 649 536
subst 1703 1704 710 2133 2134
mp 1678 1702 2135
= 1 1548
= 1 1357
imp 1681 2138
spec 445 1 1360
spec 2139 1548 2140
= 1 1188
= 1 442
imp 1681 2143
spec 1369 1 1370
spec 2144 1188 2145
= 1 1
= 1 1366
imp 1681 2148
spec 1379 1 1380
spec 2149 1 2150
refl 1
law 2152
mp 2147 2151 2153
mp 2142 2146 2154
mp 2137 2141 2155
mp 1677 2136 2156
subst 707 1550 710 1676 2157
subst 707 710 698 1547 2158
mp 704 705 2159
intro 2160
mp 661 702 2161
+ 651 0
= 2163 640
imp 2164 95
all 2165
imp 2166 95
+ 665 0
= 2168 651
imp 2169 95
all 2170
imp 2171 95
+ 651 8
= 671 2173
imp 2174 95
all 2175
imp 2176 95
imp 632 2177
imp 2172 2178
+ 957 0
= 2180 665
imp 2181 95
all 2182
imp 2183 95
+ 959 0
+ 665 8
= 2185 2186
imp 2187 95
all 2188
imp 2189 95
imp 109 2190
imp 2184 2191
all 2192
* 448 508
+ 2194 0
= 2195 113
imp 2196 95
all 2197
imp 2198 95
+ 2194 20
+ 2200 0
= 2201 136
imp 2202 95
all 2203
imp 2204 95
imp 109 2205
imp 2199 2206
all 2207
all 2208
spec 145 640 536
spec 2209 648 2210
spec 2193 697 2211
spec 2179 551 2212
+ 508 0
= 2214 508
imp 2215 95
all 2216
imp 2217 95
= 2214 8
imp 2219 95
all 2220
imp 2221 95
= 2168 149
imp 2223 95
all 2224
imp 2225 95
imp 2222 2226
imp 133 2227
+ 315 0
= 2229 128
imp 2230 95
all 2231
imp 2232 95
* 315 20
+ 2234 0
= 2235 351
imp 2236 95
all 2237
imp 2238 95
imp 109 2239
imp 2233 2240
all 2241
+ 448 0
= 2243 113
imp 2244 95
all 2245
imp 2246 95
* 448 20
+ 2248 0
= 2249 149
imp 2250 95
all 2251
imp 2252 95
imp 109 2253
imp 2247 2254
all 2255
all 2256
spec 158 20 536
spec 2257 8 2258
spec 2242 508 2259
spec 2228 508 2260
mp 118 2261 536
spec 98 508 536
mp 2218 2262 2263
mp 2167 2213 2264
mp 625 2265 536
mp 657 2162 2266
mp 647 650 2267
intro 2268
mp 626 639 2269
mp 604 619 2270
s 595
+ 2272 0
= 2273 541
imp 2274 95
all 2275
imp 2276 95
imp 2277 95
s 605
+ 2279 0
= 2280 8
imp 2281 95
all 2282
imp 2283 95
imp 2284 95
imp 2285 614
spec 483 551 536
spec 2286 509 2287
+ 113 541
s 2289
+ 2290 0
= 2291 2289
imp 2292 95
all 2293
imp 2294 95
+ 20 509
spec 173 2296 536
+ 541 2272
+ 2298 0
= 2299 2289
imp 2300 95
all 2301
imp 2302 95
= 2291 2298
imp 2304 95
all 2305
imp 2306 95
+ 128 558
s 2308
+ 2309 0
+ 558 2279
= 2310 2311
imp 2312 95
all 2313
imp 2314 95
+ 2311 0
= 2316 8
imp 2317 95
all 2318
imp 2319 95
= 2310 8
imp 2321 95
all 2322
imp 2323 95
imp 2320 2324
imp 2315 2325
+ 315 574
s 2327
+ 2328 0
= 2329 20
imp 2330 95
all 2331
imp 2332 95
= 2329 8
imp 2334 95
all 2335
imp 2336 95
imp 109 2337
imp 2333 2338
all 2339
s 551
+ 509 2341
s 2296
spec 126 2343 536
spec 2340 2342 2344
spec 2326 2296 2345
+ 2343 20
= 2347 2342
spec 2305 20 536
+ 2290 113
= 2350 0
= 0 2298
= 2298 0
+ 713 708
+ 54 2354
+ 1190 2355
+ 1189 2354
= 2357 709
+ 441 731
+ 1196 2359
= 2360 732
+ 54 2359
+ 1200 2362
= 2363 737
imp 2361 2364
imp 724 2365
+ 727 1561
+ 1207 2367
= 2368 8
+ 54 2367
+ 1211 2370
= 2371 751
imp 2369 2372
imp 724 2373
all 2374
+ 743 1573
+ 1219 2376
= 2377 8
+ 54 2376
+ 1223 2379
= 2380 293
imp 2378 2381
imp 756 2382
all 2383
all 2384
spec 1854 2354 1855
spec 2385 1 2386
spec 2375 709 2387
spec 2366 0 2388
mp 724 2389 814
+ 1188 708
= 2391 708
+ 1195 731
= 2393 731
+ 54 731
+ 1254 2395
= 2396 826
imp 2394 2397
imp 881 2398
+ 1206 1561
= 2400 8
+ 54 1561
+ 1262 2402
= 2403 835
imp 2401 2404
imp 881 2405
all 2406
+ 1218 1573
= 2408 8
+ 54 1573
+ 1271 2410
= 2411 293
imp 2409 2412
imp 894 2413
all 2414
all 2415
spec 1893 708 1894
spec 2416 508 2417
spec 2407 708 2418
spec 2399 8 2419
mp 881 2420 936
+ 1296 885
= 2422 885
imp 879 2423
imp 819 2424
= 2422 835
imp 889 2426
imp 819 2427
all 2428
= 2422 293
imp 889 2430
imp 840 2431
all 2432
all 2433
spec 1920 57 1921
spec 2434 508 2435
spec 2429 57 2436
spec 2425 20 2437
mp 819 2438 876
mp 879 2439 938
mp 2392 2421 2440
mp 2358 2390 2441
= 2341 2355
= 541 1932
= 2272 0
= 2298 1934
imp 2445 2446
imp 2444 2447
= 2279 0
= 2311 11
imp 2449 2450
imp 1014 2451
all 2452
= 574 8
+ 574 20
= 2455 11
imp 358 2456
imp 2454 2457
all 2458
all 2459
spec 437 509 536
spec 2460 2341 2461
spec 2453 1190 2462
spec 2448 2355 2463
mp 1330 2464 1538
+ 57 551
+ 57 595
= 2467 0
+ 1187 716
+ 1186 715
= 2470 2354
+ 1194 726
= 2472 2359
+ 1199 734
= 2474 2362
imp 2473 2475
imp 724 2476
+ 1205 742
= 2478 8
+ 1210 748
= 2480 751
imp 2479 2481
imp 724 2482
all 2483
+ 1217 759
= 2485 8
+ 1222 765
= 2487 293
imp 2486 2488
imp 756 2489
all 2490
all 2491
spec 1242 715 1243
spec 2492 1 2493
spec 2484 2354 2494
spec 2477 0 2495
mp 724 2496 814
+ 1253 822
= 2498 2395
imp 1747 2499
imp 724 2500
+ 1261 832
= 2502 751
imp 1754 2503
imp 724 2504
all 2505
+ 1270 843
= 2507 293
imp 1762 2508
imp 756 2509
all 2510
all 2511
+ 1280 779
= 2513 293
imp 1279 2514
imp 756 2515
all 2516
all 2517
all 2518
spec 795 717 808
spec 2519 714 2520
spec 2512 1 2521
spec 2506 708 2522
spec 2501 8 2523
mp 724 2524 814
mp 1745 2525 1801
mp 2471 2497 2526
= 2467 1335
imp 615 2528
imp 1333 2529
+ 57 605
= 2531 11
imp 1939 2532
imp 1339 2533
all 2534
spec 1350 551 1351
spec 2535 1187 2536
spec 2530 716 2537
mp 1331 2538 1387
mp 1930 2539 2129
subst 2468 2469 2355 2527 2540
spec 439 551 536
subst 2445 2466 2355 2541 2542
mp 2443 2465 2543
subst 2353 2356 710 2442 2544
refl 2342
law 2546
subst 2352 2342 710 2545 2547
+ 971 57
+ 509 2549
+ 54 2550
+ 2551 974
+ 2550 973
= 2553 709
+ 980 57
+ 541 2555
+ 2556 982
= 2557 732
+ 54 2556
+ 2559 985
= 2560 737
imp 2558 2561
imp 724 2562
+ 990 57
+ 558 2564
+ 2565 992
= 2566 8
+ 54 2565
+ 2568 995
= 2569 751
imp 2567 2570
imp 724 2571
all 2572
+ 1002 57
+ 574 2574
+ 2575 1004
= 2576 8
+ 54 2575
+ 2578 1007
= 2579 293
imp 2577 2580
imp 756 2581
all 2582
all 2583
+ 1985 57
+ 757 2585
+ 2586 113
= 2587 8
+ 54 2586
+ 2589 779
= 2590 293
imp 2588 2591
imp 756 2592
all 2593
all 2594
all 2595
spec 795 2550 808
spec 2596 973 2597
spec 2584 1 2598
spec 2573 709 2599
spec 2563 0 2600
mp 724 2601 814
+ 2549 972
= 2603 708
+ 2555 981
= 2605 731
+ 823 2555
+ 2607 1043
= 2608 826
imp 2606 2609
imp 881 2610
+ 2564 991
= 2612 8
+ 823 2564
+ 2614 1050
= 2615 835
imp 2613 2616
imp 881 2617
all 2618
+ 2574 1003
= 2620 8
+ 823 2574
+ 2622 1058
= 2623 293
imp 2621 2624
imp 894 2625
all 2626
all 2627
+ 2585 113
= 2629 8
+ 823 2585
+ 2631 779
= 2632 293
imp 2630 2633
imp 894 2634
all 2635
all 2636
all 2637
spec 917 2549 930
spec 2638 972 2639
spec 2628 508 2640
spec 2619 708 2641
spec 2611 8 2642
mp 881 2643 936
+ 61 57
+ 2645 1072
= 2646 885
imp 1295 2647
imp 2044 2648
= 2646 835
imp 1301 2650
imp 2044 2651
all 2652
= 2646 293
imp 1301 2654
imp 2053 2655
all 2656
all 2657
+ 2645 1088
= 2659 293
imp 1312 2660
imp 2053 2661
all 2662
all 2663
all 2664
spec 2074 57 2087
spec 2665 1 2666
spec 2658 508 2667
spec 2653 57 2668
spec 2649 20 2669
mp 2044 2670 2101
mp 1295 2671 1326
mp 2604 2644 2672
mp 2554 2602 2673
= 2343 2551
+ 713 2556
= 2290 2676
+ 2676 0
= 2350 2678
imp 1108 2679
imp 2677 2680
= 2309 8
+ 2309 128
= 2683 11
imp 1113 2684
imp 2682 2685
all 2686
= 2328 8
+ 2328 20
= 2689 11
imp 358 2690
imp 2688 2691
all 2692
all 2693
spec 437 2343 536
spec 2694 20 2695
spec 2687 2551 2696
spec 2681 974 2697
= 2290 0
+ 57 2296
+ 57 2289
= 2701 0
+ 509 972
+ 54 2703
+ 1187 2704
+ 1186 2703
= 2706 2550
+ 541 981
+ 1194 2708
= 2709 2556
+ 54 2708
+ 1199 2711
= 2712 2559
imp 2710 2713
imp 724 2714
+ 558 991
+ 1205 2716
= 2717 8
+ 54 2716
+ 1210 2719
= 2720 751
imp 2718 2721
imp 724 2722
all 2723
+ 574 1003
+ 1217 2725
= 2726 8
+ 54 2725
+ 1222 2728
= 2729 293
imp 2727 2730
imp 756 2731
all 2732
all 2733
spec 1242 2703 1243
spec 2734 1 2735
spec 2724 2550 2736
spec 2715 0 2737
mp 724 2738 814
+ 717 972
= 2740 2549
+ 728 981
= 2742 2555
+ 823 981
+ 1253 2744
= 2745 2607
imp 2743 2746
imp 819 2747
+ 744 991
= 2749 8
+ 823 991
+ 1261 2751
= 2752 835
imp 2750 2753
imp 819 2754
all 2755
+ 761 1003
= 2757 8
+ 823 1003
+ 1270 2759
= 2760 293
imp 2758 2761
imp 840 2762
all 2763
all 2764
spec 1287 972 1288
spec 2765 508 2766
spec 2756 2549 2767
spec 2748 8 2768
mp 819 2769 876
+ 883 1072
= 2771 2645
imp 1295 2772
imp 879 2773
+ 61 8
= 2771 2775
imp 1301 2776
imp 879 2777
all 2778
= 878 20
= 2771 293
imp 1301 2781
imp 2780 2782
all 2783
all 2784
+ 883 1088
= 2786 293
imp 1312 2787
imp 2780 2788
all 2789
all 2790
all 2791
+ 787 1088
= 2793 293
imp 452 2794
imp 2780 2795
all 2796
all 2797
all 2798
all 2799
spec 806 57 807
spec 2800 57 2801
spec 2792 1 2802
spec 2785 57 2803
spec 2779 57 2804
spec 2774 20 2805
mp 879 2806 938
mp 1295 2807 1326
mp 2741 2770 2808
mp 2707 2739 2809
= 2296 2704
= 2289 0
= 2701 1335
imp 2812 2813
imp 1333 2814
= 2308 0
+ 57 2308
= 2817 11
imp 2816 2818
imp 1339 2819
all 2820
spec 1350 2296 1351
spec 2821 1187 2822
spec 2815 2704 2823
mp 1331 2824 1387
+ 974 1190
+ 973 1189
= 2827 2703
+ 982 1196
= 2829 2708
+ 985 1200
= 2831 2711
imp 2830 2832
imp 724 2833
+ 992 1207
= 2835 8
+ 995 1211
= 2837 751
imp 2836 2838
imp 724 2839
all 2840
+ 1004 1219
= 2842 8
+ 1007 1223
= 2844 293
imp 2843 2845
imp 756 2846
all 2847
all 2848
spec 1997 1189 1998
spec 2849 1 2850
spec 2841 2703 2851
spec 2834 0 2852
mp 724 2853 814
+ 972 1188
= 2855 972
+ 981 1195
= 2857 981
+ 1043 1254
= 2859 2744
imp 2858 2860
imp 819 2861
+ 991 1206
= 2863 8
+ 1050 1262
= 2865 835
imp 2864 2866
imp 819 2867
all 2868
+ 1003 1218
= 2870 8
+ 1058 1271
= 2872 293
imp 2871 2873
imp 840 2874
all 2875
all 2876
+ 2029 854
= 2878 293
imp 2028 2879
imp 840 2880
all 2881
all 2882
all 2883
spec 869 972 870
spec 2884 1188 2885
spec 2877 508 2886
spec 2869 972 2887
spec 2862 8 2888
mp 819 2889 876
+ 1072 1296
= 2891 1072
imp 724 2892
imp 1295 2893
= 2891 2775
imp 1904 2895
imp 1295 2896
all 2897
= 1294 20
= 2891 293
imp 1904 2900
imp 2899 2901
all 2902
all 2903
+ 1072 779
= 2905 293
imp 901 2906
imp 2899 2907
all 2908
all 2909
all 2910
+ 2066 779
= 2912 293
imp 452 2913
imp 2899 2914
all 2915
all 2916
all 2917
all 2918
spec 2085 1 2086
spec 2919 1 2920
spec 2911 1 2921
spec 2904 57 2922
spec 2898 1 2923
spec 2894 20 2924
mp 1295 2925 1326
mp 724 2926 814
mp 2856 2890 2927
mp 2828 2854 2928
= 2289 2107
imp 1334 2930
imp 2106 2931
= 2308 11
imp 970 2933
imp 2111 2934
all 2935
spec 2122 509 2123
spec 2936 974 2937
spec 2932 1190 2938
mp 1106 2939 1174
mp 1330 2940 1538
subst 2812 2826 2704 2929 2941
mp 2811 2825 2942
subst 2702 2705 2551 2810 2943
spec 439 2296 536
subst 2699 2700 2551 2944 2945
mp 2675 2698 2946
mp 1106 2947 1174
subst 2351 2552 710 2674 2948
subst 2351 710 2342 2548 2949
mp 2348 2349 2950
intro 2951
mp 2307 2346 2952
+ 128 8
= 2316 2954
imp 2955 95
all 2956
imp 2957 95
imp 2284 2958
imp 568 2959
= 581 315
imp 2961 95
all 2962
imp 2963 95
+ 2455 0
+ 315 8
= 2965 2966
imp 2967 95
all 2968
imp 2969 95
imp 109 2970
imp 2964 2971
all 2972
+ 757 0
= 2974 113
imp 2975 95
all 2976
imp 2977 95
+ 757 20
+ 2979 0
= 2980 136
imp 2981 95
all 2982
imp 2983 95
imp 109 2984
imp 2978 2985
all 2986
all 2987
spec 145 509 536
spec 2988 20 2989
spec 2973 2341 2990
spec 2960 509 2991
mp 546 2992 536
mp 2277 2993 536
mp 2303 2953 2994
mp 2295 2297 2995
intro 2996
mp 2278 2288 2997
mp 599 2271 2998
intro 2999
imp 540 95
= 336 8
imp 3002 95
all 3003
imp 3004 95
imp 3005 95
= 11 113
imp 3007 95
all 3008
imp 3009 95
imp 3006 3010
spec 483 8 536
spec 3011 20 3012
mp 3001 3013 536
mp 118 3000 3014
intro 3015
mp 553 536 3016
= 5 113
imp 3018 95
all 3019
imp 3020 95
= 114 1
imp 3022 95
all 3023
imp 3024 95
= 129 8
imp 3026 95
all 3027
imp 3028 95
= 11 128
imp 3030 95
all 3031
imp 3032 95
imp 3033 1108
imp 3029 3034
spec 206 20 536
spec 3035 1 3036
imp 263 95
imp 212 95
= 11 1
imp 3040 95
all 3041
imp 3042 95
imp 3039 3043
spec 483 1 536
spec 3044 20 3045
+ 113 640
+ 3047 113
s 3048
+ 3049 0
= 3050 3048
imp 3051 95
all 3052
imp 3053 95
+ 20 648
+ 3055 20
spec 173 3056 536
+ 541 651
+ 3058 57
+ 3059 0
= 3060 3048
imp 3061 95
all 3062
imp 3063 95
= 3050 3059
imp 3065 95
all 3066
imp 3067 95
+ 128 651
+ 3069 128
s 3070
+ 3071 0
+ 558 665
+ 3073 57
= 3072 3074
imp 3075 95
all 3076
imp 3077 95
+ 3074 0
= 3079 8
imp 3080 95
all 3081
imp 3082 95
= 3072 8
imp 3084 95
all 3085
imp 3086 95
imp 3083 3087
imp 3078 3088
+ 315 665
+ 3090 315
s 3091
+ 3092 0
= 3093 20
imp 3094 95
all 3095
imp 3096 95
= 3093 8
imp 3098 95
all 3099
imp 3100 95
imp 109 3101
imp 3097 3102
all 3103
+ 509 640
+ 3105 57
s 3056
spec 126 3107 536
spec 3104 3106 3108
spec 3089 3056 3109
+ 3107 1
= 3111 3106
spec 3066 1 536
+ 3049 1
= 3114 0
= 0 3059
= 3059 0
+ 1708 1187
+ 1707 1186
= 3119 709
+ 1712 1194
= 3121 732
+ 1715 1199
= 3123 737
imp 3122 3124
imp 724 3125
+ 1720 1205
= 3127 8
+ 1723 1210
= 3129 751
imp 3128 3130
imp 724 3131
all 3132
+ 1729 1217
= 3134 8
+ 1732 1222
= 3136 293
imp 3135 3137
imp 756 3138
all 3139
all 3140
+ 757 774
+ 3142 113
= 3143 8
+ 54 3142
+ 3145 779
= 3146 293
imp 3144 3147
imp 756 3148
all 3149
all 3150
all 3151
spec 795 1707 808
spec 3152 1186 3153
spec 3141 1 3154
spec 3133 709 3155
spec 3126 0 3156
mp 724 3157 814
+ 1748 1253
= 3159 826
imp 821 3160
imp 881 3161
+ 1755 1261
= 3163 835
imp 831 3164
imp 881 3165
all 3166
+ 1763 1270
= 3168 293
imp 842 3169
imp 894 3170
all 3171
all 3172
+ 823 774
+ 3174 779
= 3175 293
imp 852 3176
imp 894 3177
all 3178
all 3179
all 3180
spec 917 714 930
spec 3181 717 3182
spec 3173 508 3183
spec 3167 708 3184
spec 3162 8 3185
mp 881 3186 936
mp 817 3187 939
mp 3120 3158 3188
= 3105 1708
+ 713 1712
= 3058 3191
+ 3191 0
= 3059 3193
imp 1356 3194
imp 3192 3195
= 3073 8
= 3074 11
imp 1356 3198
imp 3197 3199
all 3200
+ 574 957
= 3202 8
+ 3202 20
= 3204 11
imp 358 3205
imp 3203 3206
all 3207
all 3208
spec 437 3105 536
spec 3209 57 3210
spec 3201 1708 3211
spec 3196 1187 3212
= 3058 0
= 3058 1934
imp 969 3215
imp 2444 3216
= 665 0
= 3073 11
imp 3218 3219
imp 1014 3220
all 3221
spec 2460 640 2461
spec 3222 1190 3223
spec 3217 716 3224
mp 1330 3225 1538
mp 943 3226 1181
subst 3214 1819 1708 1929 3227
mp 3190 3213 3228
= 1294 0
+ 1187 1549
+ 1186 1548
= 3232 1186
+ 1194 1553
= 3234 1194
+ 1199 1556
= 3236 1199
imp 3235 3237
imp 724 3238
+ 1205 1563
= 3240 8
+ 1210 1567
= 3242 751
imp 3241 3243
imp 724 3244
all 3245
+ 1217 1575
= 3247 8
+ 1222 1579
= 3249 293
imp 3248 3250
imp 756 3251
all 3252
all 3253
spec 1242 1548 1243
spec 3254 1 3255
spec 3246 1186 3256
spec 3239 0 3257
mp 724 3258 814
+ 1253 1608
= 3260 1253
imp 1252 3261
imp 724 3262
+ 1261 1616
= 3264 751
imp 1260 3265
imp 724 3266
all 3267
+ 1270 1625
= 3269 293
imp 1269 3270
imp 756 3271
all 3272
all 3273
spec 2519 1188 2520
spec 3274 1 3275
spec 3268 717 3276
spec 3263 8 3277
mp 724 3278 814
mp 1250 3279 1327
mp 3233 3259 3280
= 1294 1335
imp 1681 3282
imp 1333 3283
= 1294 11
imp 1681 3285
imp 1339 3286
all 3287
spec 1350 1 1351
spec 3288 1187 3289
spec 3284 1549 3290
mp 1331 3291 1387
mp 1677 3292 2156
subst 3230 3231 1187 3281 3293
spec 439 1 536
subst 1356 1294 1187 3294 3295
mp 1331 3229 3296
subst 3117 3118 710 3189 3297
refl 3106
law 3299
subst 3116 3106 710 3298 3300
= 3107 710
= 3049 1679
= 3114 1682
imp 1681 3304
imp 3303 3305
= 3071 8
+ 3071 1
= 3308 11
imp 1681 3309
imp 3307 3310
all 3311
= 3092 8
+ 3092 20
= 3314 11
imp 358 3315
imp 3313 3316
all 3317
all 3318
spec 437 3107 536
spec 3319 1 3320
spec 3312 710 3321
spec 3306 1549 3322
= 3049 0
+ 57 3056
+ 57 3048
= 3326 0
= 3056 1708
= 3048 0
= 3326 1335
imp 3329 3330
imp 1333 3331
= 3070 0
+ 57 3070
= 3334 11
imp 3333 3335
imp 1339 3336
all 3337
spec 1350 3056 1351
spec 3338 1187 3339
spec 3332 1708 3340
mp 1331 3341 1387
+ 2704 974
+ 2703 973
= 3344 1707
+ 2708 982
= 3346 1712
+ 2711 985
= 3348 1715
imp 3347 3349
imp 724 3350
+ 2716 992
= 3352 8
+ 2719 995
= 3354 751
imp 3353 3355
imp 724 3356
all 3357
+ 2725 1004
= 3359 8
+ 2728 1007
= 3361 293
imp 3360 3362
imp 756 3363
all 3364
all 3365
+ 757 1986
+ 3367 113
= 3368 8
+ 54 3367
+ 3370 779
= 3371 293
imp 3369 3372
imp 756 3373
all 3374
all 3375
all 3376
spec 795 2703 808
spec 3377 973 3378
spec 3366 1 3379
spec 3358 1707 3380
spec 3351 0 3381
mp 724 3382 814
+ 2744 1043
= 3384 1748
imp 2007 3385
imp 881 3386
+ 2751 1050
= 3388 835
imp 2013 3389
imp 881 3390
all 3391
+ 2759 1058
= 3393 293
imp 2020 3394
imp 894 3395
all 3396
all 3397
+ 823 1986
+ 3399 779
= 3400 293
imp 2028 3401
imp 894 3402
all 3403
all 3404
all 3405
spec 917 972 930
spec 3406 972 3407
spec 3398 508 3408
spec 3392 714 3409
spec 3387 8 3410
mp 881 3411 936
mp 2005 3412 2103
mp 3345 3383 3413
= 3055 2704
+ 713 2708
= 3047 3416
+ 3416 0
= 3048 3418
imp 1108 3419
imp 3417 3420
= 3069 8
= 3070 11
imp 1113 3423
imp 3422 3424
all 3425
= 3090 8
+ 3090 20
= 3428 11
imp 358 3429
imp 3427 3430
all 3431
all 3432
spec 437 3055 536
spec 3433 20 3434
spec 3426 2704 3435
spec 3421 974 3436
= 3047 0
= 3047 2107
imp 1954 3439
imp 2106 3440
= 3069 11
imp 969 3442
imp 2111 3443
all 3444
spec 2122 648 2123
spec 3445 974 3446
spec 3441 1190 3447
mp 1106 3448 1174
mp 1931 3449 1959
subst 3438 2826 2704 2929 3450
mp 3415 3437 3451
mp 1106 3452 1174
subst 3329 3343 1708 3414 3453
mp 3328 3342 3454
subst 3327 1709 710 1803 3455
spec 439 3056 536
subst 3324 3325 710 3456 3457
mp 3302 3323 3458
mp 1677 3459 2156
subst 3115 1550 710 1676 3460
subst 3115 710 3106 3301 3461
mp 3112 3113 3462
intro 3463
mp 3068 3110 3464
+ 3058 0
= 3466 3047
imp 3467 95
all 3468
imp 3469 95
+ 3073 0
= 3471 3069
imp 3472 95
all 3473
imp 3474 95
+ 3069 8
= 3079 3476
imp 3477 95
all 3478
imp 3479 95
imp 212 3480
imp 3475 3481
+ 3202 0
= 3483 3090
imp 3484 95
all 3485
imp 3486 95
+ 3204 0
+ 3090 8
= 3488 3489
imp 3490 95
all 3491
imp 3492 95
imp 109 3493
imp 3487 3494
all 3495
+ 757 2194
+ 3497 0
= 3498 113
imp 3499 95
all 3500
imp 3501 95
+ 3497 20
+ 3503 0
= 3504 136
imp 3505 95
all 3506
imp 3507 95
imp 109 3508
imp 3502 3509
all 3510
all 3511
spec 145 3105 536
spec 3512 3055 3513
spec 3496 57 3514
spec 3482 20 3515
= 2168 8
imp 3517 95
all 3518
imp 3519 95
= 3471 2954
imp 3521 95
all 3522
imp 3523 95
imp 3520 3524
imp 568 3525
spec 2973 640 2990
spec 3526 648 3527
mp 546 3528 536
mp 2167 3529 2264
mp 3470 3516 3530
mp 263 3531 536
mp 3064 3465 3532
mp 3054 3057 3533
intro 3534
mp 3038 3046 3535
mp 3025 3037 3536
= 336 1
imp 3538 95
all 3539
imp 3540 95
imp 3541 95
= 314 8
imp 3543 95
all 3544
imp 3545 95
imp 3546 95
imp 3547 3033
spec 483 20 536
spec 3548 1 3549
= 208 1
imp 3551 95
all 3552
imp 3553 95
spec 173 1 536
= 208 220
imp 3556 95
all 3557
imp 3558 95
= 208 313
imp 3560 95
all 3561
imp 3562 95
imp 3546 212
imp 3563 3564
imp 109 212
imp 288 3566
all 3567
spec 126 57 536
spec 3568 160 3569
spec 3565 1 3570
= 1345 160
spec 3557 20 536
= 1311 0
+ 713 2549
+ 54 3575
= 0 220
= 220 0
+ 1187 974
+ 1186 973
= 3580 3575
+ 1194 982
+ 441 2555
= 3582 3583
+ 1199 985
+ 54 3583
= 3585 3586
imp 3584 3587
imp 724 3588
+ 1205 992
= 3590 8
+ 1210 995
= 3592 751
imp 3591 3593
imp 724 3594
all 3595
+ 1217 1004
= 3597 8
+ 1222 1007
= 3599 293
imp 3598 3600
imp 756 3601
all 3602
all 3603
spec 1242 973 1243
spec 3604 1 3605
spec 3596 3575 3606
spec 3589 0 3607
mp 724 3608 814
+ 1253 1043
+ 54 2555
= 3610 3611
imp 2743 3612
imp 724 3613
+ 1261 1050
= 3615 751
imp 2750 3616
imp 724 3617
all 3618
+ 1270 1058
= 3620 293
imp 2758 3621
imp 756 3622
all 3623
all 3624
spec 2519 972 2520
spec 3625 1 3626
spec 3619 2549 3627
spec 3614 8 3628
mp 724 3629 814
mp 2741 3630 2808
mp 3581 3609 3631
= 1311 1335
imp 1108 3633
imp 1333 3634
+ 57 128
= 3636 11
imp 1113 3637
imp 1339 3638
all 3639
spec 1350 20 1351
spec 3640 1187 3641
spec 3635 974 3642
mp 1331 3643 1387
mp 1106 3644 1174
subst 3574 3579 3576 3632 3645
spec 439 20 536
subst 3578 1345 3576 3646 3647
refl 160
law 3649
subst 3577 160 3576 3648 3650
mp 1331 3643 3296
mp 1106 3652 1174
subst 3574 3579 3576 3632 3653
subst 3574 3576 160 3651 3654
mp 3572 3573 3655
intro 3656
mp 3559 3571 3657
mp 3541 3658 536
mp 3554 3555 3659
intro 3660
mp 3542 3550 3661
mp 3021 3537 3662
intro 3663
mp 118 3664 3014
intro 3665
mp 554 3017 3666
intro 3667
mp 557 594 3668
mp 546 3669 536
mp 257 536 3670
intro 3671
dne 3672
intro 3673
mp 511 536 536
intro 3675
intro 3676
mp 530 536 3677
intro 3678
dne 3679
mp 511 3674 3680
intro 3681
mp 529 536 536
intro 3683
intro 3684
mp 530 536 3685
intro 3686
dne 3687
mp 529 3682 3688
mp 540 536 3689
intro 3690
gen 3691
mp 533 536 3692
intro 3693
dne 3694
intro 3695
= 2214 1
imp 3697 95
all 3698
imp 3699 95
imp 3700 95
imp 2222 95
imp 3702 529
spec 311 508 536
spec 3703 1 3704
imp 2222 212
imp 525 3706
spec 3568 508 3569
spec 3707 1 3708
spec 523 57 536
+ 713 508
+ 54 3711
= 0 508
= 508 3711
= 508 0
= 508 1357
imp 3715 3716
spec 445 508 1360
spec 3717 3711 3718
= 508 442
imp 3715 3720
spec 1369 508 1370
spec 3721 508 3722
mp 1107 3723 1128
mp 3714 3719 3724
subst 3713 508 3712 3725 1128
+ 713 57
+ 54 3727
+ 3728 3728
+ 3727 3727
= 3730 3711
+ 717 717
+ 441 508
= 3732 3733
+ 54 717
+ 3735 3735
+ 54 3733
= 3736 3737
imp 3734 3738
imp 724 3739
+ 728 728
= 3741 8
+ 1253 1253
= 3743 751
imp 3742 3744
imp 724 3745
all 3746
+ 744 744
= 3748 8
+ 1261 1261
= 3750 293
imp 3749 3751
imp 756 3752
all 3753
all 3754
+ 761 113
= 3756 8
+ 1270 779
= 3758 293
imp 3757 3759
imp 756 3760
all 3761
all 3762
all 3763
spec 795 3727 808
spec 3764 3727 3765
spec 3755 1 3766
spec 3747 3711 3767
spec 3740 0 3768
mp 724 3769 814
+ 883 883
+ 54 508
= 3771 3772
imp 2044 3773
imp 724 3774
= 2043 8
= 3771 751
imp 3776 3777
imp 724 3778
all 3779
= 3771 293
imp 3776 3781
imp 756 3782
all 3783
all 3784
spec 1319 57 1320
spec 3785 1 3786
spec 3780 508 3787
spec 3775 8 3788
mp 724 3789 814
mp 2044 3790 2101
mp 3731 3770 3791
= 57 3728
+ 1186 0
= 2043 3794
imp 1356 3795
imp 1355 3796
= 2043 11
imp 1356 3798
imp 1339 3799
all 3800
spec 1350 57 1351
spec 3801 3728 3802
spec 3797 3728 3803
+ 713 1
+ 54 3805
+ 3728 3806
+ 3727 3805
= 3808 3727
+ 54 1188
+ 3735 3810
= 3811 3735
imp 1250 3812
imp 724 3813
= 1251 8
= 3260 751
imp 3815 3816
imp 724 3817
all 3818
= 3264 293
imp 1260 3820
imp 756 3821
all 3822
all 3823
spec 3764 3805 3765
spec 3824 1 3825
spec 3819 3727 3826
spec 3814 0 3827
mp 724 3828 814
spec 1300 8 1323
mp 724 3830 814
mp 1295 3831 1326
mp 3809 3829 3832
= 1 3806
= 1294 3794
imp 1681 3835
imp 1355 3836
spec 3288 3728 3289
spec 3837 3806 3838
= 57 3727
spec 1359 3727 1361
spec 1365 57 1371
mp 1373 3842 1384
mp 3840 3841 3843
mp 3793 3839 3844
= 1 3805
spec 2139 3805 2140
spec 2144 1 2145
mp 2147 3848 2153
mp 3846 3847 3849
mp 3834 3845 3850
subst 3230 3807 3728 3833 3851
subst 1356 1294 3728 3852 3295
mp 3793 3804 3853
mp 3793 3854 3844
subst 2093 3729 3712 3792 3855
subst 2093 3712 508 3726 3856
mp 2044 3710 3857
intro 3858
mp 525 3709 3859
mp 3700 3860 536
mp 3554 3555 3861
intro 3862
mp 3701 3705 3863
mp 525 536 3864
mp 534 3696 3865
intro 3866
imp 535 95
imp 521 3868
mp 535 536 536
intro 3870
intro 3871
mp 3869 536 3872
intro 3873
dne 3874
mp 535 3867 3875
intro 3876
mp 521 536 536
intro 3878
intro 3879
mp 3869 536 3880
intro 3881
dne 3882
mp 521 3877 3883
intro 3884
imp 520 2147
+ 978 0
= 3887 20
imp 3888 95
imp 529 3889
imp 3890 95
imp 3891 95
all 3892
imp 3893 95
imp 525 3894
imp 3895 95
imp 3886 3896
imp 3897 95
imp 3869 95
imp 520 282
imp 529 544
imp 3901 95
imp 3902 95
all 3903
imp 3904 95
imp 525 3905
imp 3906 95
imp 3900 3907
imp 3908 95
= 510 113
imp 3910 95
imp 529 3911
imp 3912 95
imp 3913 95
all 3914
imp 3915 95
imp 525 3916
imp 3917 95
imp 521 3918
imp 3919 95
imp 3920 105
imp 3909 3921
= 542 128
imp 3923 95
imp 529 3924
imp 3925 95
imp 3926 95
all 3927
imp 3928 95
imp 525 3929
imp 3930 95
imp 3900 3931
imp 3932 95
= 510 128
imp 3934 95
imp 529 3935
imp 3936 95
imp 3937 95
all 3938
imp 3939 95
imp 525 3940
imp 3941 95
imp 521 3942
imp 3943 95
imp 3944 105
imp 3933 3945
all 3946
= 376 315
imp 3948 95
imp 374 3949
imp 3950 95
imp 3951 95
all 3952
imp 3953 95
imp 263 3954
imp 3955 95
imp 370 3956
imp 3957 95
= 413 315
imp 3959 95
imp 374 3960
imp 3961 95
imp 3962 95
all 3963
imp 3964 95
imp 263 3965
imp 3966 95
imp 412 3967
imp 3968 95
imp 3969 105
imp 3958 3970
all 3971
all 3972
spec 429 8 536
spec 3973 508 3974
spec 3947 0 3975
spec 3922 1 3976
mp 3899 3977 536
intro 2153
mp 3886 536 3979
+ 978 8
= 3981 8
imp 3982 95
imp 518 3983
imp 3984 95
spec 3892 8 536
mp 518 536 536
+ 978 20
= 3988 0
= 3988 45
= 978 0
* 2043 1
mul0 2043
law 3993
= 978 51
= 0 2043
add0 57
law 3997
subst 2095 1294 57 3998 2097
subst 2093 2094 508 3999 2100
refl 2043
law 4001
subst 3996 2043 508 4000 4002
refl 978
law 4004
subst 3995 508 2043 4003 4005
subst 3991 3992 1 3994 4006
refl 3981
law 4008
subst 3990 978 1 4007 4009
subst 3989 1494 8 1495 4010
mp 3982 3987 4011
intro 4012
mp 3985 3986 4013
intro 4014
intro 4015
mp 3895 3980 4016
intro 4017
mp 3898 3978 4018
intro 4019
mp 519 3885 4020
intro 4021
all 3911
imp 4023 95
imp 3920 4024
= 243 128
imp 4026 95
imp 242 4027
imp 4028 95
imp 4029 95
all 4030
imp 4031 95
imp 288 4032
imp 4033 95
imp 401 4034
imp 4035 95
all 4027
imp 4037 95
imp 4036 4038
all 4039
spec 410 8 536
spec 4040 508 4041
spec 4025 0 4042
mp 3899 4043 536
mp 514 4022 4044
intro 4045
intro 4046
gen 4047
gen 4048
intro 4049
* 315 8
+ 4051 128
* 448 4052
= 4053 0
* 492 0
+ 4055 494
* 448 315
* 4057 8
* 448 128
+ 4058 4059
= 4060 0
+ 76 494
+ 149 4059
= 4063 413
refl 4062
law 4065
subst 4064 494 8 536 4066
+ 70 4059
= 4060 4068
refl 4056
law 4070
subst 4069 492 20 536 4071
subst 4061 4062 293 4067 4072
* 128 315
* 0 4074
* 113 315
+ 4075 4076
= 0 4060
+ 4075 494
* 315 448
* 8 4080
+ 4081 4059
+ 4081 0
= 4082 4083
* 0 448
= 453 4085
spec 72 315 536
spec 4086 113 4087
refl 4079
law 4089
subst 4084 494 4076 4088 4090
+ 0 4059
= 4060 4092
= 4058 0
* 4074 0
* 4080 8
= 4096 0
* 0 315
* 128 4098
* 8 448
* 315 4100
= 4101 0
* 0 128
* 4103 315
* 8 315
* 4105 0
* 8 455
= 4106 4107
spec 92 0 536
spec 91 128 4109
spec 4108 315 4110
* 496 315
* 4051 448
= 4113 4085
= 455 4098
spec 72 128 536
spec 4115 0 4116
refl 4112
law 4118
subst 4114 496 4103 4117 4119
= 0 4113
* 4051 0
* 315 65
= 4122 4123
* 448 8
* 4125 0
* 448 65
= 4126 4127
all 4128
spec 92 128 536
spec 4129 0 4130
spec 4124 315 4131
subst 4121 4112 4099 4132 4119
subst 4102 4112 4104 4120 4133
subst 4102 4104 4075 4111 4134
* 128 455
* 315 4125
= 4137 455
spec 4086 0 4087
refl 4136
law 4140
subst 4138 455 4098 4139 4141
* 4080 0
* 315 453
= 4143 4144
spec 4129 315 4130
spec 4145 0 4146
subst 4097 4136 4099 4142 4147
subst 4097 4099 4075 4135 4148
= 4058 70
spec 4086 128 4087
refl 4055
law 4152
subst 4150 492 4074 4151 4153
subst 4094 4095 4075 4149 4154
subst 4093 4055 4075 4155 4071
subst 4061 4079 4077 4091 4156
subst 4078 4056 4077 4157 4071
+ 4103 113
* 315 4159
+ 4105 128
* 448 4161
= 4162 0
* 315 4103
+ 4164 494
* 448 4105
+ 4166 4059
= 4167 0
= 4167 4092
= 4166 0
* 0 492
* 8 4057
= 4172 65
refl 4171
law 4174
subst 4173 492 4074 4151 4175
* 4098 128
* 4100 0
* 8 453
= 4178 4179
spec 91 315 4109
spec 4180 128 4181
* 455 128
* 4125 315
= 4184 4098
refl 4183
law 4186
subst 4185 455 4098 4139 4187
= 0 4184
v n7
* 4190 8
* 4191 0
* 4190 65
= 4192 4193
all 4194
spec 92 315 536
spec 4195 0 4196
spec 4128 128 4197
subst 4189 4183 4164 4198 4187
subst 4170 4183 4177 4188 4199
subst 4170 4177 4171 4182 4200
subst 4170 4171 4075 4176 4201
refl 4165
law 4203
subst 4169 4164 4075 4202 4204
subst 4168 4079 4077 4091 4205
+ 4105 0
* 448 4207
+ 4166 453
= 4208 4209
* 4190 11
* 4190 0
+ 4191 4212
= 4211 4213
all 4214
spec 80 315 536
spec 4215 4103 4216
spec 4210 113 4217
subst 4163 4165 4077 4206 4218
= 4053 453
+ 0 128
= 4052 4221
refl 497
law 4223
subst 4222 496 4103 4117 4224
refl 498
law 4226
subst 4220 497 4159 4225 4227
subst 4054 4160 4077 4219 4228
subst 4054 4077 4056 4158 4229
subst 4054 4056 293 4073 4230
intro 4231
intro 4232
gen 4233
gen 4234
gen 4235
gen 4236
gen 4237
gen 4238
mp 507 4050 4239
intro 4240
= 341 0
* 8 20
* 20 113
= 4244 76
refl 4243
law 4246
subst 4245 20 0 536 4247
= 341 1177
refl 375
law 4250
subst 4249 113 8 536 4251
subst 4242 4243 65 4248 4252
intro 4253
intro 4254
gen 4255
gen 4256
gen 4257
gen 4258
mp 491 4241 4259
intro 4260
imp 196 95
spec 311 0 536
spec 310 8 4263
mp 4262 4264 536
mp 178 536 4265
intro 4266
dne 4267
intro 4268
gen 4269
gen 4270
mp 484 4261 4271
intro 4272
mp 473 536 536
intro 4274
intro 4275
mp 475 536 4276
intro 4277
dne 4278
mp 118 4279 536
intro 4280
intro 4281
gen 4282
gen 4283
gen 4284
mp 480 4273 4285
intro 4286
+ 4191 315
+ 4125 128
+ 4288 4289
= 4290 0
* 449 0
+ 4292 451
+ 4190 448
* 4294 8
+ 315 128
+ 4295 4296
= 4297 0
+ 76 451
+ 149 4296
= 4300 413
refl 4299
law 4302
subst 4301 451 8 536 4303
+ 70 4296
= 4297 4305
refl 4293
law 4307
subst 4306 449 20 536 4308
subst 4298 4299 293 4304 4309
+ 113 128
+ 4085 4311
+ 4098 4312
= 0 4297
+ 4098 4085
+ 4315 4311
* 8 4190
+ 4100 4317
+ 4318 0
+ 4317 0
+ 4100 4320
= 4319 4321
* 20 4190
+ 4323 8
+ 4324 0
+ 4323 11
= 4325 4326
all 4327
spec 26 4098 536
spec 4328 4085 4329
spec 4322 4311 4330
+ 4315 451
+ 4318 4296
= 4333 4319
+ 0 315
= 2229 4335
spec 18 128 536
spec 4336 113 4337
refl 4332
law 4339
subst 4334 451 4311 4338 4340
+ 0 4296
= 4297 4342
= 4295 0
+ 315 448
* 4345 0
+ 448 4190
* 4347 8
= 4348 0
+ 455 453
+ 4125 4191
= 4351 0
+ 4098 453
+ 4100 4191
+ 4100 0
= 4354 4355
* 0 4190
= 4212 4357
spec 72 448 536
spec 4358 0 4359
refl 4353
law 4361
subst 4356 453 4085 4360 4362
+ 0 4191
= 4351 4364
refl 4350
law 4366
subst 4365 455 4098 4139 4367
subst 4352 4353 4315 4363 4368
* 4347 0
+ 453 4212
= 4370 4371
+ 4190 8
* 4373 0
+ 4212 65
= 4374 4375
all 4376
spec 86 315 536
spec 4377 448 4378
spec 4372 0 4379
subst 4349 4350 4315 4369 4380
= 4295 70
+ 4190 0
+ 0 4190
= 4383 4384
spec 18 448 536
spec 4385 315 4386
refl 4292
law 4388
subst 4382 449 4345 4387 4389
subst 4344 4346 4315 4381 4390
subst 4343 4292 4315 4391 4308
subst 4298 4332 4316 4341 4392
subst 4298 4316 4313 4331 4393
subst 4314 4293 4313 4394 4308
+ 4085 128
+ 4098 113
+ 4396 4397
+ 4317 315
+ 4100 128
+ 4399 4400
= 4401 0
+ 4098 4311
+ 4085 4403
+ 4317 4355
= 4405 4321
v n8
* 20 4407
+ 4408 11
+ 4408 0
+ 8 4410
= 4409 4411
all 4412
spec 37 4085 536
spec 4413 4098 4414
spec 4406 4311 4415
+ 128 4397
+ 4085 4417
+ 315 4400
+ 4317 4419
= 4420 4320
= 4419 0
+ 4098 451
+ 4100 4296
= 4424 4355
refl 4423
law 4426
subst 4425 451 4311 4338 4427
+ 315 4355
+ 4100 2229
= 4429 4430
+ 448 11
+ 8 2243
= 4432 4433
all 4434
spec 37 128 536
spec 4435 4098 4436
spec 4431 113 4437
subst 4422 4423 4403 4428 4438
refl 4418
law 4440
subst 4421 4417 4403 4439 4441
+ 4399 0
+ 4317 2229
= 4443 4444
+ 4408 8
+ 4446 0
= 4447 4409
all 4448
spec 26 4085 536
spec 4449 128 4450
spec 4445 4397 4451
subst 4402 4418 4404 4442 4452
subst 4402 4404 4313 4416 4453
+ 4396 456
+ 4399 4289
= 4456 4443
= 4289 4221
refl 456
law 4459
subst 4458 455 4098 4139 4460
refl 4455
law 4462
subst 4457 456 4397 4461 4463
+ 0 4289
= 4290 4465
= 4288 4335
refl 454
law 4468
subst 4467 453 4085 4360 4469
refl 457
law 4471
subst 4466 454 4396 4470 4472
subst 4291 4455 4398 4464 4473
subst 4291 4398 4313 4454 4474
subst 4291 4313 4293 4395 4475
subst 4291 4293 293 4310 4476
intro 4477
intro 4478
gen 4479
gen 4480
gen 4481
gen 4482
gen 4483
gen 4484
gen 4485
mp 467 4287 4486
intro 4487
+ 727 8
= 0 4489
= 4489 0
spec 6 0 536
= 4489 16
refl 442
law 4494
subst 4493 441 1 1510 4495
subst 4491 5 0 4492 4496
subst 4490 442 0 4497 4495
subst 358 0 442 4498 536
intro 4499
gen 4500
gen 4501
gen 4502
mp 447 4488 4503
intro 4504
= 9 0
+ 0 57
spec 18 0 536
spec 17 57 4508
+ 8 57
= 0 4510
= 4510 0
s 2
s 1500
= 4514 185
add0 0
law 4516
refl 4513
law 4518
subst 4515 2 0 4517 4519
addS 0 1
law 4521
subst 4512 4513 185 4520 4522
refl 4507
law 4524
subst 4511 4507 185 4523 4525
subst 4506 4507 208 4509 4526
gen 4527
mp 440 4505 4528
intro 4529
= 451 0
+ 8 20
+ 20 113
= 4533 28
refl 4532
law 4535
subst 4534 20 0 536 4536
+ 0 113
= 451 4538
refl 431
law 4540
subst 4539 113 8 536 4541
subst 4531 4532 11 4537 4542
intro 4543
intro 4544
gen 4545
gen 4546
gen 4547
gen 4548
mp 438 4530 4549
intro 4550
imp 257 95
mp 384 536 536
intro 4553
intro 4554
mp 386 536 4555
intro 4556
dne 4557
= 1 20
imp 4559 95
imp 1681 95
imp 4561 212
imp 103 4562
spec 202 1 536
spec 4563 20 4564
spec 103 20 536
mp 3021 4565 4566
subst 183 1 20 536 2153
mp 257 536 4568
intro 4569
mp 4560 4567 4570
mp 263 4558 4571
= 148 315
imp 4573 95
imp 350 4574
imp 4575 95
imp 4576 95
all 4577
= 208 128
imp 4579 95
all 4580
imp 4581 95
= 113 1
imp 4583 282
imp 4578 95
imp 4582 4585
imp 4586 95
imp 4584 4587
mp 4586 536 536
intro 4589
intro 4590
mp 4588 536 4591
intro 4592
dne 4593
= 1 113
imp 4595 95
= 5 128
imp 4597 95
all 4598
imp 4599 95
spec 4563 113 4564
spec 103 113 536
mp 4600 4601 4602
subst 183 1 113 536 2153
mp 4583 536 4604
intro 4605
mp 4596 4603 4606
mp 4582 4594 4607
= 113 20
imp 4609 179
= 161 315
imp 4611 95
all 4612
imp 4613 95
+ 341 8
= 4615 315
imp 4616 95
imp 4614 4617
imp 4618 95
= 336 448
imp 4620 95
all 4621
imp 4622 95
+ 492 20
= 4624 448
imp 4625 95
imp 4623 4626
imp 4627 95
= 10 448
imp 4629 95
all 4630
imp 4631 95
+ 494 0
= 4633 448
imp 4634 95
imp 4632 4635
imp 4636 95
= 128 113
imp 4638 359
imp 4639 95
imp 4637 4640
imp 4628 4641
= 314 4190
imp 4643 95
all 4644
imp 4645 95
+ 4057 113
= 4647 4190
imp 4648 95
imp 4646 4649
imp 4650 95
= 10 4190
imp 4652 95
all 4653
imp 4654 95
+ 4125 0
= 4656 4190
imp 4657 95
imp 4655 4658
imp 4659 95
imp 1108 95
imp 2116 4661
imp 4662 95
imp 4660 4663
imp 4651 4664
all 4665
= 336 4407
imp 4667 95
all 4668
imp 4669 95
* 4190 448
+ 4671 20
= 4672 4407
imp 4673 95
imp 4670 4674
imp 4675 95
= 10 4407
imp 4677 95
all 4678
imp 4679 95
+ 4191 0
= 4681 4407
imp 4682 95
imp 4680 4683
imp 4684 95
= 448 8
imp 4686 359
imp 4687 95
imp 4685 4688
imp 4676 4689
all 4690
all 4691
v n9
= 336 4693
imp 4694 95
all 4695
imp 4696 95
* 4407 113
+ 4698 20
= 4699 4693
imp 4700 95
imp 4697 4701
imp 4702 95
= 10 4693
imp 4704 95
all 4705
imp 4706 95
* 4407 8
+ 4708 0
= 4709 4693
imp 4710 95
imp 4707 4711
imp 4712 95
imp 4713 361
imp 4703 4714
all 4715
all 4716
all 4717
v n10
= 342 4719
imp 4720 95
imp 340 4721
imp 4722 95
= 352 4719
imp 4724 95
imp 350 4725
imp 4726 95
imp 4727 361
imp 4723 4728
all 4729
all 4730
all 4731
all 4732
spec 368 315 536
spec 4733 128 4734
spec 4718 113 4735
spec 4692 8 4736
spec 4666 20 4737
spec 4642 0 4738
mp 4619 4739 536
mp 4576 4740 536
mp 4609 536 536
intro 4742
intro 4743
mp 4610 4741 4744
intro 4745
dne 4746
intro 4747
mp 4573 536 536
intro 4749
intro 4750
mp 4575 536 4751
intro 4752
dne 4753
mp 4573 4748 4754
intro 4755
mp 350 536 536
intro 4757
intro 4758
mp 4575 536 4759
intro 4760
dne 4761
mp 350 4756 4762
intro 4763
mp 4576 4764 536
mp 4609 536 4765
intro 4766
gen 4767
mp 4578 4608 4768
intro 4769
dne 4770
intro 4771
mp 377 536 536
intro 4773
intro 4774
mp 379 536 4775
intro 4776
dne 4777
mp 377 4772 4778
intro 4779
mp 374 536 536
intro 4781
intro 4782
mp 379 536 4783
intro 4784
dne 4785
mp 374 4780 4786
intro 4787
mp 380 4788 536
mp 40 536 4789
intro 4790
gen 4791
mp 382 4572 4792
intro 4793
dne 4794
mp 105 536 4795
intro 4796
= 0 8
mp 412 536 536
intro 4799
intro 4800
mp 423 536 4801
intro 4802
dne 4803
mp 257 4804 536
refl 0
law 4806
subst 4798 0 1 4805 4807
mp 370 536 536
intro 4809
intro 4810
mp 386 536 4811
intro 4812
dne 4813
mp 257 4814 536
subst 358 1 0 4808 4815
mp 105 536 4816
intro 4817
mp 4552 4797 4818
intro 4819
dne 4820
intro 4821
intro 4822
gen 4823
gen 4824
gen 4825
gen 4826
mp 430 4551 4827
intro 4828
imp 276 95
all 4830
= 0 128
imp 282 4832
= 293 315
imp 4834 95
all 4835
imp 4836 95
imp 4837 95
imp 292 4838
imp 4839 95
imp 288 4840
imp 4841 95
imp 4833 4842
imp 4843 95
imp 4844 95
all 4845
imp 4846 95
spec 308 20 536
spec 4847 8 4848
all 378
imp 4850 95
spec 378 0 536
imp 4583 257
+ 341 0
= 4854 315
imp 4855 95
imp 350 4856
imp 4857 95
imp 4858 95
all 4859
imp 4860 95
imp 4582 4861
imp 4862 95
imp 4853 4863
imp 4864 95
imp 4583 4832
+ 496 8
= 4867 315
imp 4868 95
all 4869
imp 4870 95
imp 4871 95
imp 374 4872
imp 4873 95
imp 4582 4874
imp 4875 95
imp 4866 4876
imp 4877 95
imp 4878 377
imp 4865 4879
= 128 1
imp 4881 282
= 208 315
imp 4883 95
all 4884
imp 4885 95
= 2235 448
imp 4887 95
imp 4632 4888
imp 4889 95
imp 4890 95
all 4891
imp 4892 95
imp 4886 4893
imp 4894 95
imp 4882 4895
imp 4896 95
= 0 315
imp 4881 4898
+ 455 8
= 4900 448
imp 4901 95
all 4902
imp 4903 95
imp 4904 95
imp 350 4905
imp 4906 95
imp 4886 4907
imp 4908 95
imp 4899 4909
imp 4910 95
imp 4911 353
imp 4897 4912
all 4913
= 376 4190
imp 4915 95
imp 374 4916
imp 4917 95
imp 4918 95
all 4919
imp 4920 95
imp 263 4921
imp 4922 95
imp 370 4923
imp 4924 95
= 0 448
imp 257 4926
= 265 4190
imp 4928 95
all 4929
imp 4930 95
imp 4931 95
imp 242 4932
imp 4933 95
imp 263 4934
imp 4935 95
imp 4927 4936
imp 4937 95
= 243 448
imp 4938 4939
imp 4925 4940
all 4941
all 4942
spec 399 113 536
spec 4943 20 4944
spec 4914 8 4945
spec 4880 0 4946
mp 387 4947 536
mp 276 4948 536
mp 244 4852 4949
intro 4950
mp 4851 536 4951
intro 4952
gen 4953
mp 4831 4849 4954
intro 4955
dne 4956
intro 4957
gen 4958
gen 4959
gen 4960
mp 411 4829 4961
intro 4962
imp 4878 380
imp 4865 4964
imp 4582 4965
imp 4911 356
imp 4897 4967
imp 4886 4968
all 4969
imp 4939 95
imp 242 4971
imp 4972 95
imp 4938 4973
imp 4925 4974
imp 263 4975
all 4976
all 4977
spec 393 113 536
spec 4978 20 4979
spec 4970 8 4980
spec 4966 0 4981
mp 263 4982 4571
mp 387 4983 536
mp 276 4984 536
mp 244 536 536
intro 4986
intro 4987
mp 246 4985 4988
intro 4989
dne 4990
mp 244 536 4991
intro 4992
+ 375 8
= 4994 0
mp 259 536 536
intro 4996
intro 4997
mp 275 536 4998
intro 4999
dne 5000
mp 257 5001 536
= 4994 16
= 375 0
= 375 1955
refl 75
law 5006
subst 5005 20 1 536 5007
subst 5004 713 1 1157 5008
refl 243
law 5010
subst 5003 75 1 5009 5011
subst 4995 5 0 4492 5012
subst 4995 0 113 5002 5013
mp 244 536 5014
intro 5015
mp 4552 4993 5016
intro 5017
dne 5018
intro 5019
intro 5020
gen 5021
gen 5022
gen 5023
gen 5024
mp 400 4963 5025
intro 5026
mp 263 4558 536
= 161 128
imp 5029 95
all 5030
imp 5031 95
= 4994 128
imp 5033 95
imp 5032 5034
imp 5035 95
+ 496 20
= 5037 315
imp 5038 95
all 5039
imp 5040 95
imp 5041 95
imp 5032 5042
imp 5043 95
imp 340 5039
imp 5045 95
+ 492 0
= 5047 448
imp 5048 95
imp 4632 5049
imp 5050 95
= 8 20
imp 5052 95
imp 1108 5053
+ 4051 0
= 5055 448
imp 5056 95
imp 4632 5057
imp 5058 95
imp 2111 359
imp 5060 95
imp 5059 5061
imp 4628 5062
spec 4666 0 4737
spec 5063 20 5064
mp 4619 5065 536
mp 5046 5066 536
mp 5052 536 536
intro 5068
intro 5069
mp 5054 5067 5070
intro 5071
dne 5072
subst 5051 8 20 5073 536
intro 5074
mp 340 536 536
mp 5038 5076 536
intro 5077
mp 5046 5075 5078
mp 346 536 5079
intro 5080
gen 5081
mp 5040 536 5082
intro 5083
dne 5084
intro 5085
mp 5041 536 536
intro 5087
intro 5088
mp 5043 536 5089
intro 5090
dne 5091
mp 5041 5086 5092
intro 5093
mp 5032 536 536
intro 5095
intro 5096
mp 5043 536 5097
intro 5098
dne 5099
mp 5032 5094 5100
intro 5101
= 8 128
imp 4583 5103
imp 4582 5044
imp 5105 95
imp 5104 5106
mp 5105 536 536
intro 5108
intro 5109
mp 5107 536 5110
intro 5111
dne 5112
mp 4582 5113 536
mp 5044 5102 5114
intro 5115
mp 377 5116 4778
intro 5117
mp 374 5118 4786
intro 5119
mp 380 5120 536
mp 5036 536 5121
intro 5122
gen 5123
mp 382 5028 5124
intro 5125
dne 5126
intro 5127
intro 5128
intro 5129
gen 5130
gen 5131
gen 5132
gen 5133
mp 394 5027 5134
intro 5135
= 315 185
imp 5137 95
all 5138
spec 213 128 536
spec 3565 128 3570
imp 103 218
spec 167 1 536
spec 5142 20 5143
mp 3021 5144 4566
mp 3559 5141 5145
intro 5076
intro 5147
mp 345 536 5148
intro 5149
dne 5150
mp 340 5146 5151
mp 4886 5140 5152
= 128 20
imp 357 95
imp 5154 5155
imp 5156 95
= 314 9
imp 5158 95
all 5159
imp 5160 95
* 185 128
+ 5162 113
= 5163 448
imp 5164 95
imp 5161 5165
imp 5166 95
* 185 20
+ 5168 8
= 5169 448
imp 5170 95
imp 165 5171
imp 5172 95
= 114 315
imp 5174 95
all 5175
imp 5176 95
= 2229 113
imp 5178 95
all 5179
imp 5180 95
= 2243 8
imp 5182 95
all 5183
imp 5184 95
= 11 448
imp 5186 95
all 5187
imp 5188 95
= 315 0
imp 5189 5190
imp 5185 5191
spec 206 128 536
spec 5192 20 5193
= 336 160
imp 5195 95
all 5196
imp 5197 95
* 9 113
+ 5199 20
= 5200 4190
+ 64 128
= 5202 4190
imp 5203 3033
imp 5201 5204
imp 5198 5205
= 314 220
imp 5207 95
all 5208
imp 5209 95
* 160 8
+ 5211 113
= 5212 4407
* 160 0
+ 5214 315
= 5215 4407
imp 5216 196
imp 5213 5217
imp 5210 5218
all 5219
+ 316 0
= 5221 313
imp 5222 95
all 5223
imp 5224 95
* 220 8
+ 5226 128
= 5227 4693
+ 225 20
= 5229 4693
imp 5230 196
imp 5228 5231
imp 5225 5232
all 5233
all 5234
= 322 4719
= 325 4719
imp 5237 196
imp 5236 5238
imp 320 5239
all 5240
all 5241
all 5242
v n11
= 322 5244
= 325 5244
imp 5246 196
imp 5245 5247
imp 320 5248
all 5249
all 5250
all 5251
all 5252
spec 334 448 536
spec 5253 0 5254
spec 5243 8 5255
spec 5235 113 5256
spec 5220 20 5257
spec 5206 128 5258
mp 165 5259 536
mp 5170 5260 536
mp 5164 5261 536
mp 5181 5194 5262
= 5221 160
imp 5264 95
all 5265
imp 5266 95
* 9 315
+ 5268 128
= 5269 4190
+ 64 20
= 5271 4190
imp 5272 5189
imp 5270 5273
imp 5267 5274
s 448
+ 5276 0
= 5277 220
imp 5278 95
all 5279
imp 5280 95
+ 5211 315
= 5282 4407
+ 5214 113
= 5284 4407
imp 5285 196
imp 5283 5286
imp 5281 5287
all 5288
s 4190
+ 5290 0
= 5291 313
imp 5292 95
all 5293
imp 5294 95
+ 5226 448
= 5296 4693
imp 5297 5231
imp 5295 5298
all 5299
all 5300
spec 5243 113 5255
spec 5301 8 5302
spec 5289 128 5303
spec 5275 20 5304
mp 5161 5305 536
mp 5164 5306 536
mp 5170 5307 536
mp 5177 5263 5308
mp 5154 536 5309
+ 5162 8
= 5163 5311
= 4221 45
imp 5313 5154
= 4335 16
imp 5315 2116
all 5316
spec 49 113 536
spec 5317 8 5318
spec 5314 5162 5319
= 5269 0
= 4190 0
= 5200 5271
refl 128
law 5324
subst 4898 128 20 5309 5325
refl 5169
law 5327
subst 5323 20 128 5326 5328
= 0 5200
subst 5330 5169 448 536 5328
subst 5322 5169 5311 5329 5331
subst 5321 448 5311 5332 536
mp 5312 5320 5333
mp 357 5310 5334
intro 5335
intro 5336
mp 5170 536 536
intro 5338
intro 5339
mp 5172 536 5340
intro 5341
dne 5342
mp 5170 5337 5343
intro 5344
mp 165 536 536
intro 5346
intro 5347
mp 5172 536 5348
intro 5349
dne 5350
mp 165 5345 5351
intro 5352
+ 1177 20
= 5354 4190
imp 5355 95
imp 3005 5356
imp 5357 95
subst 5358 315 185 536 536
mp 5173 5353 5359
intro 5360
mp 5164 536 536
intro 5362
intro 5363
mp 5166 536 5364
intro 5365
dne 5366
mp 5164 5361 5367
intro 5368
mp 5161 536 536
intro 5370
intro 5371
mp 5166 536 5372
intro 5373
dne 5374
mp 5161 5369 5375
intro 5376
= 5221 8
imp 5378 95
all 5379
imp 5380 95
+ 4098 128
= 5382 4190
imp 5383 95
imp 5381 5384
imp 5385 95
subst 5386 315 185 536 536
mp 5167 5377 5387
mp 5157 536 5388
intro 5389
gen 5390
mp 5139 5153 5391
intro 5392
dne 5393
intro 5394
intro 5395
gen 5396
gen 5397
gen 5398
gen 5399
gen 5400
gen 5401
mp 369 5136 5402
intro 5403
* 316 20
+ 5405 128
s 5406
+ 5407 0
= 5408 5406
imp 5409 95
all 5410
imp 5411 95
spec 173 322 536
* 316 8
+ 5414 113
+ 5415 0
= 5416 5406
imp 5417 95
all 5418
imp 5419 95
= 5408 5415
imp 5421 95
all 5422
imp 5423 95
* 5276 113
+ 5425 315
s 5426
+ 5427 0
* 5276 20
+ 5429 128
= 5428 5430
imp 5431 95
all 5432
imp 5433 95
+ 5430 0
= 5435 8
imp 5436 95
all 5437
imp 5438 95
= 5428 8
imp 5440 95
all 5441
imp 5442 95
imp 5439 5443
imp 5434 5444
* 5290 128
+ 5446 448
s 5447
+ 5448 0
= 5449 20
imp 5450 95
all 5451
imp 5452 95
= 5449 8
imp 5454 95
all 5455
imp 5456 95
imp 109 5457
imp 5453 5458
all 5459
s 322
spec 126 5461 536
spec 5460 325 5462
spec 5445 322 5463
+ 5405 316
+ 5465 0
= 5466 5415
imp 5467 95
all 5468
imp 5469 95
= 5408 5465
imp 5471 95
all 5472
imp 5473 95
+ 5425 5276
= 5428 5475
imp 5476 95
all 5477
imp 5478 95
+ 5475 0
= 5480 8
imp 5481 95
all 5482
imp 5483 95
imp 5484 5443
imp 5479 5485
+ 321 313
spec 5460 5487 5462
spec 5486 325 5488
+ 5405 313
+ 5490 0
= 5491 5465
imp 5492 95
all 5493
imp 5494 95
= 5408 5490
imp 5496 95
all 5497
imp 5498 95
+ 5425 316
= 5428 5500
imp 5501 95
all 5502
imp 5503 95
+ 5500 0
= 5505 8
imp 5506 95
all 5507
imp 5508 95
imp 5509 5443
imp 5504 5510
+ 321 220
spec 5460 5512 5462
spec 5511 5487 5513
= 5461 5512
= 5407 0
imp 5516 5443
spec 111 5461 536
spec 5517 5512 5518
= 0 5490
addS 321 113
law 5521
refl 5512
law 5523
subst 5520 5512 5461 5522 5524
mp 5515 5519 5525
mp 5499 5514 5526
+ 5405 0
= 5528 5405
imp 5529 95
all 5530
imp 5531 95
+ 5425 0
= 5533 5425
imp 5534 95
all 5535
imp 5536 95
+ 5425 8
= 5505 5538
imp 5539 95
all 5540
imp 5541 95
imp 5381 5542
imp 5537 5543
+ 5446 0
= 5545 5446
imp 5546 95
all 5547
imp 5548 95
+ 5446 20
+ 5550 0
+ 5446 8
= 5551 5552
imp 5553 95
all 5554
imp 5555 95
imp 109 5556
imp 5549 5557
all 5558
s 4407
* 5560 315
+ 5561 0
= 5562 113
imp 5563 95
all 5564
imp 5565 95
+ 5561 20
+ 5567 0
= 5568 136
imp 5569 95
all 5570
imp 5571 95
imp 109 5572
imp 5566 5573
all 5574
all 5575
spec 145 321 536
spec 5576 321 5577
spec 5559 220 5578
spec 5544 313 5579
spec 98 321 536
mp 5532 5580 5581
mp 320 5582 536
mp 5495 5527 5583
mp 5474 5489 5584
+ 5414 0
= 5586 5415
imp 5587 95
all 5588
imp 5589 95
= 5466 5414
imp 5591 95
all 5592
imp 5593 95
= 5480 5429
imp 5595 95
all 5596
imp 5597 95
+ 5429 0
= 5599 8
imp 5600 95
all 5601
imp 5602 95
imp 5603 5484
imp 5598 5604
+ 5446 5290
+ 5606 0
= 5607 20
imp 5608 95
all 5609
imp 5610 95
= 5607 8
imp 5612 95
all 5613
imp 5614 95
imp 109 5615
imp 5611 5616
all 5617
spec 126 5487 536
spec 5618 324 5619
spec 5605 325 5620
* 316 160
+ 5622 0
= 5623 5414
imp 5624 95
all 5625
imp 5626 95
= 5466 5622
imp 5628 95
all 5629
imp 5630 95
* 5276 220
= 5480 5632
imp 5633 95
all 5634
imp 5635 95
+ 5632 0
= 5637 8
imp 5638 95
all 5639
imp 5640 95
imp 5641 5484
imp 5636 5642
* 313 9
spec 5618 5644 5619
spec 5643 324 5645
= 5487 5644
= 5465 0
imp 5648 5484
spec 111 5487 536
spec 5649 5644 5650
= 0 5622
mulS 313 8
law 5653
refl 5644
law 5655
subst 5652 5644 5487 5654 5656
mp 5647 5651 5657
mp 5631 5646 5658
= 5221 316
imp 5660 95
all 5661
imp 5662 95
= 5277 5276
imp 5664 95
all 5665
imp 5666 95
* 5276 8
= 5637 5668
imp 5669 95
all 5670
imp 5671 95
imp 3005 5672
imp 5667 5673
= 5291 5290
imp 5675 95
all 5676
imp 5677 95
* 5290 20
+ 5679 0
* 5290 8
= 5680 5681
imp 5682 95
all 5683
imp 5684 95
imp 109 5685
imp 5678 5686
all 5687
+ 5560 0
= 5689 113
imp 5690 95
all 5691
imp 5692 95
* 5560 20
+ 5694 0
= 5695 149
imp 5696 95
all 5697
imp 5698 95
imp 109 5699
imp 5693 5700
all 5701
all 5702
spec 158 313 536
spec 5703 313 5704
spec 5688 9 5705
spec 5674 0 5706
spec 98 313 536
mp 5663 5707 5708
mp 178 5709 536
mp 5627 5659 5710
mp 5594 5621 5711
= 325 325
spec 5588 20 536
refl 325
law 5715
mp 5713 5714 5716
intro 5717
mp 5590 5712 5718
mp 5470 5585 5719
mp 5424 5464 5720
= 325 322
= 5415 0
imp 5723 5439
spec 111 325 536
spec 5724 322 5725
= 0 5406
refl 322
law 5728
subst 5727 322 315 536 5729
subst 5723 315 322 5730 536
mp 5722 5726 5731
mp 5420 5721 5732
mp 5412 5413 5733
intro 5734
mp 178 5735 4265
intro 5736
dne 5737
intro 5738
intro 5739
intro 5740
gen 5741
gen 5742
gen 5743
gen 5744
gen 5745
gen 5746
mp 335 5404 5747
intro 5748
imp 4798 95
spec 202 0 536
spec 201 8 5751
imp 122 95
imp 5753 3010
spec 198 8 536
spec 5754 0 5755
mp 192 5756 536
mp 196 5752 5757
imp 358 122
spec 111 8 536
spec 5759 0 5760
subst 4798 0 8 536 4807
mp 105 5761 5762
mp 109 536 5763
intro 5764
mp 5750 5758 5765
intro 5766
gen 5767
gen 5768
mp 312 5749 5769
intro 5770
imp 4032 95
all 5772
imp 5773 95
imp 212 5774
spec 255 8 536
spec 5775 0 5776
spec 4563 0 4564
spec 103 0 536
mp 103 5778 5779
subst 183 1 0 536 2153
mp 183 536 5781
intro 5782
mp 4561 5780 5783
mp 212 5777 5784
imp 4831 95
imp 4878 95
all 5787
imp 5788 95
spec 5787 0 536
imp 380 4878
imp 356 4911
all 5792
imp 4973 4938
all 5794
all 5795
spec 280 113 536
spec 5796 20 5797
spec 5793 8 5798
spec 5791 0 5799
mp 247 5800 536
mp 276 5790 5801
intro 5802
mp 5789 536 5803
intro 5804
gen 5805
mp 249 536 5806
intro 5807
dne 5808
mp 5786 536 5809
intro 5810
gen 5811
mp 252 5785 5812
intro 5813
dne 5814
mp 307 536 5815
intro 5816
= 8 8
imp 183 5818
+ 65 20
= 5820 20
imp 5821 95
all 5822
imp 5823 95
imp 5824 95
imp 178 5825
imp 5826 95
imp 212 5827
imp 5828 95
imp 5819 5829
imp 5830 95
spec 305 8 536
refl 8
law 5833
intro 5834
mp 5819 536 5835
imp 212 4561
spec 181 1 536
spec 5837 0 5838
mp 212 5839 536
subst 4798 0 1 536 4807
mp 1681 5840 5841
intro 5842
dne 5843
intro 5844
mp 5828 5836 5845
intro 5846
mp 5831 5832 5847
intro 5848
mp 307 536 5849
intro 5850
mp 184 5817 5851
intro 5852
dne 5853
gen 5854
gen 5855
mp 309 5771 5856
intro 5857
spec 5837 20 5838
= 208 160
imp 5860 95
all 5861
imp 5862 95
imp 178 212
imp 5863 5864
spec 3568 185 3569
spec 5865 20 5866
spec 5142 0 5143
mp 103 5868 5779
mp 218 5867 5869
mp 242 536 536
intro 5871
intro 5872
mp 246 536 5873
intro 5874
dne 5875
mp 242 5870 5876
mp 263 5859 5877
refl 20
law 5879
subst 258 20 1 536 5880
mp 4559 5878 5881
intro 5882
dne 5883
intro 5884
mp 259 536 5885
mp 242 536 5876
spec 267 8 536
mp 246 536 4988
intro 5889
dne 5890
mp 244 5888 5891
intro 5892
mp 269 5887 5893
intro 5894
intro 5895
mp 273 5886 5896
intro 5897
intro 5898
gen 5899
gen 5900
gen 5901
gen 5902
mp 281 5858 5903
intro 5904
spec 213 0 536
mp 212 5906 536
imp 420 95
all 5908
imp 5909 95
= 243 315
imp 5911 95
imp 242 5912
imp 5913 95
imp 5914 95
all 5915
imp 5916 95
imp 5917 95
all 5918
imp 5919 95
subst 283 8 185 536 5834
= 10 160
imp 5922 95
all 5923
imp 5924 95
+ 5214 8
= 5926 128
imp 5927 95
all 5928
imp 5929 95
imp 5930 95
imp 5925 5931
imp 5932 95
imp 5933 95
all 5934
spec 237 0 536
spec 236 20 5936
= 10 313
imp 5938 95
all 5939
imp 5940 95
+ 5226 0
= 5942 315
imp 5943 95
imp 5941 5944
imp 5945 95
imp 5946 95
all 5947
imp 5948 95
imp 5949 95
all 5950
imp 5951 95
= 10 316
imp 5953 95
all 5954
imp 5955 95
+ 321 0
= 5957 448
imp 5958 95
imp 5956 5959
imp 5960 95
imp 5961 95
all 5962
imp 5963 95
imp 5964 95
all 5965
imp 5966 95
spec 5965 0 536
= 161 220
imp 5969 95
all 5970
imp 5971 95
imp 5972 5928
imp 5973 95
spec 5947 8 536
mp 5972 536 536
mp 5927 5976 536
intro 5977
mp 5974 5975 5978
intro 5979
mp 5949 5968 5980
intro 5981
mp 5967 536 5982
intro 5983
gen 5984
mp 5929 536 5985
intro 5986
dne 5987
intro 5988
mp 5930 536 536
intro 5990
intro 5991
mp 5932 536 5992
intro 5993
dne 5994
mp 5930 5989 5995
intro 5996
mp 5925 536 536
intro 5998
intro 5999
mp 5932 536 6000
intro 6001
dne 6002
mp 5925 5997 6003
intro 6004
mp 5933 6005 536
mp 5952 536 6006
intro 6007
gen 6008
mp 5935 5937 6009
intro 6010
dne 6011
subst 5920 185 8 5921 6012
mp 5910 536 6013
intro 6014
gen 6015
mp 188 5907 6016
intro 6017
dne 6018
intro 6019
gen 6020
gen 6021
mp 256 5905 6022
intro 6023
= 226 160
imp 6025 95
all 6026
imp 6027 95
imp 6028 95
imp 224 6029
imp 6030 95
imp 6031 95
all 6032
imp 6033 95
imp 236 6034
all 6035
= 5926 1
imp 6037 95
all 6038
imp 6039 95
imp 6040 95
imp 5925 6041
imp 6042 95
imp 6043 95
all 6044
imp 6045 95
ind 236
+ 64 1
= 6048 1
imp 6049 95
all 6050
imp 6051 95
imp 6052 95
imp 218 6053
imp 6054 95
spec 6044 1 536
spec 218 0 536
mp 218 536 6057
* 185 1
+ 6059 1
= 6060 1
spec 6050 1 536
* 9 1
+ 6063 1
= 6064 0
mul0 185
law 6066
add0 6059
law 6068
subst 6065 6059 1 6067 6069
mp 6061 6062 6070
intro 6071
mp 6052 6058 6072
intro 6073
mp 6055 6056 6074
intro 6075
mp 6046 6047 6076
+ 324 8
= 6078 220
imp 6079 95
all 6080
imp 6081 95
imp 6082 95
imp 5941 6083
imp 6084 95
imp 6085 95
all 6086
imp 6087 95
mp 230 536 536
intro 6089
intro 6090
mp 232 536 6091
intro 6092
dne 6093
* 316 0
+ 6095 8
= 6096 313
imp 6097 95
all 6098
imp 6099 95
imp 6100 95
imp 5956 6101
imp 6102 95
imp 6103 95
all 6104
imp 6105 95
= 9 220
imp 6107 95
s 160
+ 6109 0
= 6110 313
imp 6111 95
all 6112
imp 6113 95
+ 324 160
= 6115 220
imp 6116 95
all 6117
imp 6118 95
imp 6119 95
imp 6114 6120
imp 6121 95
spec 6104 9 536
= 161 313
imp 6124 95
all 6125
imp 6126 95
= 160 0
imp 6128 95
s 220
+ 6130 0
= 6131 8
imp 6132 95
all 6133
imp 6134 95
imp 6129 6135
imp 3005 6136
spec 202 9 536
spec 6137 220 6138
mp 6127 6139 536
mp 6108 6140 536
mp 6114 536 6141
+ 225 9
= 6143 160
spec 6117 0 536
+ 321 160
= 6146 0
s 226
+ 321 20
s 6149
= 6150 185
refl 6148
law 6152
subst 6151 226 20 536 6153
addS 225 8
law 6155
subst 6147 6148 160 6154 6156
mp 6144 6145 6157
intro 6158
mp 6119 6142 6159
intro 6160
mp 6122 6123 6161
intro 6162
mp 6106 536 6163
intro 6164
+ 324 1
= 6166 220
imp 6167 95
all 6168
imp 6169 95
imp 6170 95
imp 3563 6171
imp 6172 95
spec 6104 1 536
spec 218 113 536
mp 3563 536 6175
* 220 185
+ 6177 1
= 6178 160
spec 6168 185 536
+ 5644 1
= 6181 0
+ 225 220
= 5487 0
+ 70 0
+ 70 160
= 6185 6186
= 0 313
= 0 160
refl 9
law 6190
subst 6189 9 220 536 6191
refl 220
law 6193
subst 6188 220 9 6192 6194
+ 64 9
refl 6196
law 6197
subst 6187 9 220 6195 6198
subst 6184 6143 160 6157 6199
mulS 220 0
law 6201
add0 6177
law 6203
subst 6182 6177 6183 6202 6204
subst 6182 6183 160 6200 6205
mp 6179 6180 6206
intro 6207
mp 6170 6176 6208
intro 6209
mp 6173 6174 6210
intro 6211
mp 6106 536 6212
intro 6213
mp 6108 6165 6214
intro 6215
dne 6216
mp 6106 536 6217
intro 6218
gen 6219
mp 229 6094 6220
intro 6221
dne 6222
intro 6223
mp 224 536 536
intro 6225
intro 6226
mp 232 536 6227
intro 6228
dne 6229
mp 224 6224 6230
mp 6088 536 6231
intro 6232
gen 6233
mp 235 536 6234
intro 6235
dne 6236
intro 6237
gen 6238
mp 6036 6077 6239
gen 6240
mp 238 6024 6241
intro 6242
gen 5869
mp 219 6243 6244
intro 6245
spec 190 0 536
mp 184 6247 5843
intro 6248
gen 6249
mp 214 6246 6250
intro 6251
= 161 20
imp 6253 95
all 6254
imp 6255 95
spec 173 8 536
= 336 20
imp 6258 95
all 6259
imp 6260 95
imp 109 3005
imp 6261 6262
= 314 20
imp 6264 95
all 6265
imp 6266 95
imp 109 3546
imp 6267 6268
all 6269
spec 126 9 536
spec 6270 0 6271
spec 6263 8 6272
imp 359 3005
imp 122 6274
spec 202 8 536
spec 6275 0 6276
mp 109 6277 536
mp 179 6278 536
mp 178 6273 6279
mp 196 6280 536
mp 6256 6257 6281
intro 6282
dne 6283
intro 6284
intro 6285
gen 6286
gen 6287
mp 207 6252 6288
intro 6289
mp 184 6247 536
= 314 113
imp 6292 95
all 6293
imp 6294 95
spec 6293 0 536
+ 313 8
= 6297 0
= 0 134
refl 136
law 6300
subst 6299 136 20 536 6301
subst 258 20 136 6302 5880
= 6297 129
+ 57 4538
+ 113 185
+ 128 9
= 0 6307
= 6307 0
+ 113 208
+ 57 8
+ 128 6311
= 6312 0
+ 57 114
+ 57 2954
= 6315 208
= 129 4221
spec 18 113 536
spec 6317 0 6318
refl 6314
law 6320
subst 6316 114 4538 6319 6321
+ 128 208
+ 57 129
= 6323 6324
+ 315 11
+ 8 2229
= 6326 6327
all 6328
spec 37 113 536
spec 6329 57 6330
spec 6325 0 6331
subst 6313 6314 6305 6322 6332
= 6307 129
refl 6306
law 6335
subst 6334 185 208 4527 6336
subst 6309 6310 6305 6333 6337
subst 6308 6306 6305 6338 6336
+ 1311 0
+ 3636 8
= 6341 0
+ 3636 0
= 6343 6324
+ 6311 0
+ 57 11
= 6345 6346
all 6347
spec 26 57 536
spec 6348 113 6349
spec 6344 0 6350
subst 6342 6314 6305 6322 6351
= 6297 16
= 313 0
+ 113 57
spec 6317 57 6318
+ 128 57
= 0 6357
= 6357 0
+ 113 1
s 6360
+ 128 1
s 6362
= 6363 185
add0 113
law 6365
refl 6361
law 6367
subst 6364 6360 113 6366 6368
addS 113 1
law 6370
subst 6359 6361 220 6369 6371
refl 6355
law 6373
subst 6358 6355 220 6372 6374
subst 6354 6355 1311 6356 6375
refl 336
law 6377
subst 6353 220 1311 6376 6378
subst 6298 6340 6305 6352 6379
subst 6298 6305 6306 6339 6380
subst 6304 185 8 5921 6381
subst 6298 136 20 6303 6382
mp 6258 6296 6383
intro 6384
mp 6295 536 6385
intro 6386
gen 6387
mp 188 6291 6388
intro 6389
dne 6390
mp 6261 536 6391
intro 6392
= 113 114
= 0 6360
refl 1143
law 6396
subst 6395 1143 20 1145 6397
subst 6394 1 0 5841 6398
subst 1108 28 8 536 6399
mp 40 536 6400
intro 6401
dne 6402
mp 6261 536 6403
intro 6404
mp 184 6393 6405
intro 6406
dne 6407
mp 6261 536 6408
intro 6409
gen 6410
mp 108 536 6411
intro 6412
dne 6413
intro 6414
intro 6415
gen 6416
gen 6417
mp 203 6290 6418
intro 6419
= 11 160
imp 6421 95
all 6422
imp 6423 95
imp 481 6424
all 6425
imp 198 6426
all 6427
imp 103 95
imp 6429 3043
all 6430
ind 198
mp 103 536 5779
intro 6433
dne 6434
intro 6435
gen 6436
mp 6431 6432 6437
= 28 220
imp 6439 95
all 6440
imp 6441 95
= 11 313
imp 6443 95
all 6444
imp 6445 95
spec 167 0 536
spec 166 20 6447
imp 3029 95
imp 6449 3033
spec 6450 0 536
imp 3029 5161
spec 167 20 536
spec 6452 0 6453
mp 122 6454 536
subst 3546 185 8 5921 6455
mp 6261 536 6456
intro 6457
mp 5753 6451 6458
mp 3010 6448 6459
subst 6446 185 8 5921 6460
mp 6442 536 6461
intro 6462
gen 6463
mp 188 6291 6464
intro 6465
dne 6466
mp 6424 536 6467
intro 6468
= 11 220
imp 6470 95
all 6471
imp 6472 95
spec 103 9 536
subst 6473 1 0 5841 6474
mp 6424 536 6475
intro 6476
mp 184 6469 6477
intro 6478
dne 6479
intro 6480
gen 6481
intro 6482
gen 6483
mp 6428 6438 6484
mp 199 6420 6485
intro 6486
= 185 1
imp 6488 95
= 9 185
imp 6490 95
all 6491
imp 6492 95
imp 6489 6493
imp 190 6494
all 6495
imp 2147 95
= 1 185
imp 6498 95
all 6499
imp 6500 95
imp 6497 6501
ind 190
mp 2147 536 2153
intro 6504
dne 6505
intro 6506
mp 6502 6503 6507
= 185 185
spec 6491 0 536
refl 185
law 6511
mp 6509 6510 6512
intro 6513
intro 6514
intro 6515
gen 6516
mp 6496 6508 6517
mp 191 6487 6518
intro 6519
mp 178 6273 536
spec 111 0 536
spec 110 8 6522
subst 283 8 0 536 5834
mp 4798 6523 6524
mp 196 6521 6525
mp 6256 6257 6526
intro 6527
intro 6528
gen 6529
gen 6530
mp 182 6520 6531
intro 6532
nz 0
law 6534
+ 8 185
= 6536 1500
+ 0 9
= 6538 2
= 9 1
imp 6539 6540
+ 0 160
= 6542 16
= 160 8
imp 6543 6544
all 6545
spec 49 185 536
spec 6546 1 6547
spec 6541 8 6548
+ 20 9
= 6550 0
+ 160 8
= 6552 0
= 0 1143
refl 1500
law 6555
subst 6554 1500 8 1502 6556
subst 6553 8 1500 6557 536
+ 57 16
= 0 6552
+ 1345 8
= 6561 0
+ 57 21
= 6563 208
= 28 45
spec 18 8 536
spec 6565 0 6566
refl 6346
law 6568
subst 6564 11 16 6567 6569
+ 1345 0
+ 57 28
= 6571 6572
spec 6348 8 6349
spec 6573 0 6574
subst 6562 6346 6559 6570 6575
= 6552 16
spec 6565 57 6566
+ 20 57
= 0 6579
= 6579 0
s 1143
= 6582 185
refl 4514
law 6584
subst 6583 1500 8 1502 6585
addS 8 1
law 6587
subst 6581 4514 9 6586 6588
refl 4510
law 6590
subst 6580 4510 9 6589 6591
subst 6128 4510 6311 6578 6592
refl 10
law 6594
subst 6577 9 6311 6593 6595
subst 6553 6345 6559 6576 6596
subst 6560 10 6559 6597 6595
+ 8 208
+ 20 6311
= 6600 0
+ 20 208
= 6602 6572
+ 113 11
+ 8 114
= 6604 6605
all 6606
spec 37 8 536
spec 6607 57 6608
spec 6603 0 6609
subst 6601 6346 6559 6570 6610
= 6550 28
refl 6536
law 6613
subst 6612 185 208 4527 6614
subst 6551 6599 6559 6611 6615
subst 6551 6559 10 6598 6616
subst 6551 10 1500 6558 6617
mp 6537 6549 6618
mp 6488 6535 6619
mp 95 536 6620
intro 6621
gen 6622
mp 171 536 6623
intro 6624
dne 6625
intro 6626
gen 6627
mp 174 6533 6628
intro 6629
spec 5196 0 536
+ 220 8
= 6632 185
= 0 136
refl 28
law 6635
subst 6634 28 8 536 6636
subst 283 8 28 6637 5834
= 6632 0
+ 57 45
s 28
s 136
= 0 6642
= 6642 0
+ 45 57
+ 8 113
+ 6646 57
= 6647 0
+ 0 1345
= 6599 6346
spec 37 0 536
spec 36 57 6651
spec 6650 20 6652
+ 0 6579
+ 8 6355
= 6655 11
= 114 4538
spec 18 20 536
spec 6657 57 6658
refl 6654
law 6660
subst 6656 6579 1345 6659 6661
+ 6646 0
= 6663 6605
spec 26 0 536
spec 25 20 6665
spec 6664 57 6666
subst 6648 6654 6649 6662 6667
subst 6648 6649 6640 6653 6668
s 45
= 0 6647
+ 45 1
s 6672
+ 6646 1
s 6674
= 6675 185
add0 45
law 6677
refl 6673
law 6679
subst 6676 6672 45 6678 6680
addS 45 1
law 6682
subst 6648 6673 6670 6681 6683
refl 6645
law 6685
subst 6671 6645 6670 6684 6686
= 6642 185
spec 6657 0 6658
refl 6641
law 6690
subst 6688 28 45 6689 6691
subst 6644 6670 6645 6687 6692
subst 6644 6645 6640 6669 6693
subst 6643 6641 6640 6694 6691
+ 1311 8
= 6696 0
+ 57 136
= 6698 208
refl 6572
law 6700
subst 6699 28 45 6689 6701
= 6340 6314
spec 6348 20 6349
spec 6703 0 6704
subst 6697 6572 6640 6702 6705
= 6632 16
= 0 6355
= 6355 0
= 6361 185
refl 6582
law 6711
subst 6710 1143 20 1145 6712
addS 20 1
law 6714
subst 6709 6582 160 6713 6715
refl 6579
law 6717
subst 6708 6579 160 6716 6718
subst 3578 6579 1345 6659 6719
refl 161
law 6721
subst 6707 160 1345 6720 6722
subst 6639 6571 6640 6706 6723
subst 6639 6640 6641 6695 6724
subst 6633 28 8 6638 6725
mp 162 6631 6726
intro 6727
mp 5198 536 6728
intro 6729
gen 6730
mp 108 536 6731
intro 6732
dne 6733
intro 6734
gen 6735
gen 6736
mp 168 6630 6737
intro 6738
= 4633 147
imp 6740 95
all 6741
imp 6742 95
+ 4059 0
= 6744 494
imp 6745 95
all 6746
imp 6747 95
* 8 113
+ 6749 496
+ 494 6750
= 6751 147
spec 6746 6750 536
* 20 128
+ 6754 70
+ 4059 6755
= 6756 1177
+ 448 20
= 0 6758
refl 2966
law 6760
subst 6759 2966 128 536 6761
subst 4898 128 2966 6762 5325
* 6758 8
+ 6754 6764
+ 4059 6765
* 6758 0
= 6766 6767
= 0 2954
refl 114
law 6770
subst 6769 114 20 536 6771
subst 258 20 114 6772 5880
= 6766 0
+ 6749 4076
+ 4098 6775
+ 70 6776
* 2966 114
* 6758 2954
= 0 6779
= 6779 0
+ 8 315
* 6782 4538
+ 20 448
+ 8 128
* 6784 6785
= 6786 0
+ 70 6749
+ 4098 4076
+ 6788 6789
+ 4243 6754
* 128 448
+ 4100 6792
+ 6791 6793
= 6794 0
+ 6749 6789
+ 70 6796
+ 6754 6793
+ 4243 6798
+ 4243 0
= 6799 6800
+ 6754 4355
+ 6754 0
+ 4100 6803
= 6802 6804
+ 4076 11
+ 4076 0
+ 8 6807
= 6806 6808
all 6809
spec 37 6749 536
spec 6810 4098 6811
spec 6805 4076 6812
refl 6797
law 6814
subst 6801 6796 6776 6813 6815
+ 6791 0
+ 4243 6803
= 6817 6818
+ 4244 8
+ 6820 0
+ 4244 11
= 6821 6822
all 6823
spec 26 70 536
spec 6824 6749 6825
spec 6819 6789 6826
subst 6795 6797 6777 6816 6827
* 8 4538
* 315 4538
+ 6829 6830
* 20 6785
* 448 6785
+ 6832 6833
= 6834 0
+ 6788 6830
+ 6791 6833
= 6837 6817
= 6833 0
+ 455 494
+ 4125 4059
= 6841 0
+ 4098 494
+ 4100 4059
= 6844 4355
refl 6843
law 6846
subst 6845 494 4076 4088 6847
= 6841 4092
refl 6840
law 6850
subst 6849 455 4098 4139 6851
subst 6842 6843 6789 6848 6852
* 448 11
+ 4125 453
= 6854 6855
spec 4215 0 4216
spec 6856 113 6857
subst 6839 6840 6789 6853 6858
refl 6836
law 6860
subst 6838 6830 6789 6859 6861
+ 0 6833
= 6834 6863
= 6832 0
+ 65 6749
+ 75 6754
+ 0 6754
= 6867 6868
spec 1956 0 1957
refl 6866
law 6871
subst 6869 65 70 6870 6872
* 113 11
+ 149 264
= 6874 6875
all 6876
spec 80 8 536
spec 6877 0 6878
spec 78 113 6879
subst 6865 6866 6788 6873 6880
refl 6831
law 6882
subst 6864 6829 6788 6881 6883
subst 6835 6836 6790 6862 6884
* 6784 0
+ 76 453
= 6886 6887
* 136 0
+ 264 65
= 6889 6890
all 6891
spec 86 8 536
spec 6892 315 6893
spec 6888 4538 6894
subst 6787 6831 6790 6885 6895
subst 6787 6790 6777 6828 6896
* 6782 114
* 6784 2954
= 6899 6886
refl 6898
law 6901
subst 6900 114 4538 6319 6902
* 0 2954
= 6779 6904
+ 0 448
= 2243 6906
spec 18 315 536
spec 6907 8 6908
refl 6778
law 6910
subst 6905 2966 6782 6909 6911
subst 6781 6898 6783 6903 6912
subst 6781 6783 6777 6897 6913
subst 6780 6778 6777 6914 6911
+ 4098 6749
+ 70 6916
+ 4076 6917
+ 4100 6754
+ 4243 6919
+ 6792 6920
= 6921 0
+ 4076 6916
+ 70 6923
+ 6792 6919
+ 4243 6925
= 6926 6800
= 6925 0
+ 4076 6749
+ 4098 6929
+ 6792 6754
+ 4100 6931
= 6932 4355
+ 6792 0
+ 0 6792
= 6934 6935
spec 18 4076 536
spec 6936 6749 6937
refl 6930
law 6939
subst 6933 6929 6775 6938 6940
+ 6792 4355
+ 4100 6934
= 6942 6943
* 315 4190
+ 6945 11
+ 6945 0
+ 8 6947
= 6946 6948
all 6949
spec 37 4076 536
spec 6950 4098 6951
spec 6944 6749 6952
subst 6928 6930 6776 6941 6953
refl 6924
law 6955
subst 6927 6923 6776 6954 6956
+ 6792 6800
+ 4243 6934
= 6958 6959
spec 6950 70 6951
spec 6960 6916 6961
subst 6922 6924 6777 6957 6962
* 2966 0
+ 6749 6964
+ 4076 6965
+ 6792 6765
= 6967 6934
= 6765 0
+ 70 4098
+ 6749 6970
+ 4243 4100
+ 6754 6972
= 6973 0
+ 6749 4098
+ 70 6975
+ 6754 4100
+ 4243 6977
= 6978 6800
= 6803 6868
spec 18 6749 536
spec 6980 4098 6981
refl 6976
law 6983
subst 6979 6975 6916 6982 6984
+ 6754 6800
= 6986 6818
spec 6810 70 6811
spec 6987 4098 6988
subst 6974 6976 6917 6985 6989
= 6765 6803
= 6764 0
* 6782 0
* 6784 8
= 6994 0
+ 65 455
+ 75 4125
= 6997 0
+ 70 455
+ 4243 4125
= 7000 6800
refl 6999
law 7002
subst 7001 455 4098 4139 7003
+ 0 4125
= 6997 7005
refl 6996
law 7007
subst 7006 65 70 6870 7008
subst 6998 6999 6970 7004 7009
spec 6888 0 6894
subst 6995 6996 6970 7010 7011
= 6764 70
refl 6964
law 7014
subst 7013 2966 6782 6909 7015
subst 6992 6993 6970 7012 7016
refl 6965
law 7018
subst 6991 6964 6970 7017 7019
subst 6969 6971 6917 6990 7020
refl 6966
law 7022
subst 6968 6965 6917 7021 7023
+ 0 6765
= 6766 7025
+ 494 6965
refl 7027
law 7028
subst 7026 494 4076 4088 7029
subst 6774 6966 6918 7024 7030
subst 6774 6918 6777 6963 7031
subst 6774 6777 6778 6915 7032
subst 6768 114 20 6773 7033
subst 6757 2966 128 6763 7034
mp 6752 6753 7035
intro 7036
mp 6748 536 7037
intro 7038
gen 7039
mp 117 536 7040
intro 7041
dne 7042
mp 6743 536 7043
intro 7044
gen 7045
mp 132 536 7046
intro 7047
dne 7048
intro 7049
intro 7050
gen 7051
gen 7052
gen 7053
gen 7054
mp 159 6739 7055
intro 7056
+ 315 113
+ 7058 0
= 7059 134
imp 7060 95
all 7061
imp 7062 95
+ 448 128
+ 7064 0
= 7065 7058
imp 7066 95
all 7067
imp 7068 95
+ 7058 11
= 7070 134
spec 7067 11 536
+ 7064 21
= 7073 4538
+ 6758 0
= 7073 7075
= 7073 0
+ 113 315
+ 8 7078
+ 0 7079
+ 2966 114
+ 6758 2954
= 0 7082
= 7082 0
+ 6782 4538
+ 6784 6785
= 7086 0
+ 0 7078
+ 8 7088
spec 6607 0 6608
spec 35 7078 7090
+ 315 4538
+ 8 7092
+ 448 6785
+ 20 7094
= 7095 28
= 7094 0
+ 0 7058
+ 8 7064
= 7099 11
spec 6907 113 6908
refl 7098
law 7102
subst 7100 7058 7078 7101 7103
+ 4190 11
+ 8 4383
= 7105 7106
all 7107
spec 37 315 536
spec 7108 0 7109
spec 4434 113 7110
subst 7097 7098 7088 7104 7111
refl 7093
law 7113
subst 7096 7092 7088 7112 7114
+ 6784 0
+ 20 2243
= 7116 7117
+ 136 0
= 7119 6604
all 7120
spec 26 8 536
spec 7121 315 7122
spec 7118 4538 7123
subst 7087 7093 7089 7115 7124
subst 7087 7089 7080 7091 7125
+ 6782 114
+ 6784 2954
= 7128 7116
refl 7127
law 7130
subst 7129 114 4538 6319 7131
+ 0 2954
= 7082 7133
refl 7081
law 7135
subst 7134 2966 6782 6909 7136
subst 7084 7127 7085 7132 7137
subst 7084 7085 7080 7126 7138
subst 7083 7081 7080 7139 7136
+ 7078 16
+ 128 448
+ 7142 4532
= 7143 0
+ 0 6782
+ 113 7145
+ 8 6784
+ 128 7147
= 7148 0
+ 113 6782
+ 0 7150
+ 128 6784
+ 8 7152
= 7153 11
+ 128 28
+ 20 129
= 7155 7156
spec 6329 8 6330
spec 7157 315 7158
refl 7151
law 7160
subst 7154 7150 7079 7159 7161
+ 128 11
+ 8 129
= 7163 7164
spec 6329 0 6330
spec 7165 6782 7166
subst 7149 7151 7080 7162 7167
+ 315 16
+ 113 7169
+ 448 4532
+ 128 7171
= 7172 129
= 7171 0
+ 0 2966
+ 8 6758
= 7176 11
refl 7175
law 7178
subst 7177 2966 6782 6909 7179
spec 4434 8 7110
subst 7174 7175 7145 7180 7181
refl 7170
law 7183
subst 7173 7169 7145 7182 7184
+ 7142 0
+ 128 2243
= 7186 7187
+ 2966 0
= 7189 6326
all 7190
spec 26 113 536
spec 7191 315 7192
spec 7188 16 7193
subst 7144 7170 7146 7185 7194
subst 7144 7146 7080 7168 7195
+ 7078 11
+ 7142 21
= 7198 7186
refl 7197
law 7200
subst 7199 11 16 6567 7201
+ 0 21
= 7073 7203
refl 7070
law 7205
subst 7204 7058 7078 7101 7206
subst 7077 7197 7141 7202 7207
subst 7077 7141 7080 7196 7208
subst 7077 7080 7081 7140 7209
subst 7076 114 20 6773 7210
subst 7074 2966 128 6763 7211
mp 7071 7072 7212
intro 7213
mp 7069 536 7214
intro 7215
gen 7216
mp 117 536 7217
intro 7218
dne 7219
mp 7063 536 7220
intro 7221
gen 7222
mp 132 536 7223
intro 7224
dne 7225
intro 7226
intro 7227
gen 7228
gen 7229
gen 7230
gen 7231
mp 146 7057 7232
intro 7233
= 129 20
imp 7235 95
all 7236
imp 7237 95
= 7163 20
spec 5179 11 536
+ 315 21
= 7241 0
= 7241 16
= 0 2117
refl 2954
law 7245
subst 7244 2954 113 536 7246
refl 113
law 7248
subst 4832 113 2954 7247 7249
+ 0 6785
+ 2954 0
+ 2117 8
= 0 7253
= 7253 0
+ 6785 0
+ 20 315
+ 7257 8
= 7258 0
+ 8 4221
spec 35 128 7090
+ 20 2966
= 7262 28
spec 4336 0 4337
refl 7164
law 7265
subst 7263 129 4221 7264 7266
+ 7257 0
+ 20 2229
= 7268 7269
spec 7121 128 7122
spec 7270 0 7271
subst 7259 7164 7260 7267 7272
subst 7259 7260 7251 7261 7273
= 7253 16
spec 4336 8 4337
refl 7252
law 7277
subst 7275 2954 6785 7276 7278
subst 7255 7256 7251 7274 7279
subst 7254 7252 7251 7280 7278
+ 128 16
+ 315 4532
= 7283 0
+ 8 2117
= 7285 11
refl 7133
law 7287
subst 7286 2954 6785 7276 7288
spec 4435 0 4436
spec 6328 8 7290
subst 7284 7133 7251 7289 7291
= 7241 2229
refl 7163
law 7294
subst 7293 11 16 6567 7295
subst 7242 7282 7251 7292 7296
subst 7242 7251 7252 7281 7297
subst 7243 2954 113 7250 7298
subst 7242 114 20 6773 7299
mp 7239 7240 7300
intro 7301
mp 5181 536 7302
intro 7303
gen 7304
mp 117 536 7305
intro 7306
dne 7307
mp 7238 536 7308
intro 7309
gen 7310
mp 117 536 7311
intro 7312
dne 7313
intro 7314
intro 7315
gen 7316
gen 7317
gen 7318
mp 127 7234 7319
intro 7320
= 1500 0
spec 107 1 536
= 1143 0
subst 7324 8 0 536 1502
mp 7322 7323 7325
intro 7326
intro 7327
gen 7328
gen 7329
mp 112 7321 7330
intro 7331
spec 101 0 536
mp 6 7333 4492
intro 7334
gen 7335
mp 104 7332 7336
intro 7337
spec 96 1 536
mp 3 7339 4517
intro 7340
gen 7341
mp 99 7338 7342
intro 7343
* 75 185
* 8 185
* 20 7346
= 7345 7347
imp 90 7348
all 7349
* 65 1
* 8 51
= 7351 7352
ind 90
* 75 1
= 7355 0
* 8 1
* 20 1
= 7358 76
= 0 7357
mul0 0
law 7361
refl 51
law 7363
subst 7360 51 1 7362 7364
refl 7357
law 7366
subst 7359 1 51 7365 7367
= 0 7358
mul0 8
law 7370
subst 7369 7357 1 7371 7367
subst 1681 7357 7352 7368 7372
mul0 65
law 7374
subst 7356 1 7352 7373 7375
mp 7353 7354 7376
* 375 9
= 7378 0
+ 88 75
* 375 8
+ 7381 375
= 7382 0
+ 89 75
* 113 75
+ 7385 375
= 7386 0
+ 65 8
* 20 7388
+ 75 20
* 113 7390
= 7391 264
* 20 9
= 0 7393
mulS 8 0
law 7395
refl 7346
law 7397
subst 7394 7346 7388 7396 7398
refl 7389
law 7400
subst 7392 7388 7346 7399 7401
= 0 7391
* 113 243
+ 7385 264
= 7404 7405
* 128 11
+ 351 496
= 7407 7408
all 7409
spec 80 20 536
spec 7410 65 7411
spec 7406 8 7412
subst 7403 7389 7384 7413 7401
subst 7387 7389 7347 7402 7414
+ 0 375
= 7382 7416
refl 7380
law 7418
subst 7417 88 89 536 7419
subst 7383 7384 7347 7415 7420
mulS 75 0
law 7422
subst 7379 7380 7347 7421 7423
intro 7424
gen 7425
mp 7350 7377 7426
gen 7427
gen 7428
mp 93 7344 7429
intro 7430
* 431 8
= 7432 0
* 0 21
* 8 431
= 7435 0
+ 1955 70
+ 6749 4243
= 7438 0
+ 76 70
+ 149 4243
= 7441 413
spec 72 0 536
spec 71 8 7443
refl 7440
law 7445
subst 7442 70 65 7444 7446
+ 0 4243
= 7438 7448
spec 71 20 7443
refl 7437
law 7451
subst 7449 1955 76 7450 7452
subst 7439 7440 83 7447 7453
* 8 114
+ 6749 65
= 7455 7456
spec 80 0 536
spec 79 20 7458
spec 7457 8 7459
subst 7436 7437 83 7454 7460
* 431 0
* 0 431
= 7462 7463
spec 72 21 536
spec 7464 0 7465
subst 7433 7434 83 7461 7466
gen 7467
gen 7468
gen 7469
mp 87 7431 7470
intro 7471
* 20 6536
* 20 185
+ 75 7474
= 7473 7475
imp 78 7476
all 7477
* 8 2
+ 65 7357
= 7479 7480
ind 78
* 20 1500
= 7483 0
= 75 0
+ 65 1
+ 75 1
= 7487 243
refl 7486
law 7489
subst 7488 1 7357 7372 7490
= 0 7487
add0 65
law 7493
subst 7492 7486 65 7494 7490
subst 7485 7486 7480 7491 7495
= 7483 76
refl 7479
law 7498
subst 7497 2 0 4517 7499
subst 7484 65 7480 7496 7500
mp 7481 7482 7501
* 113 6550
= 7503 0
* 20 12
s 21
* 113 7506
= 7507 0
+ 74 20
* 113 21
+ 7510 113
= 7511 0
+ 77 20
+ 375 149
+ 7514 113
= 7515 0
+ 76 20
+ 75 7517
+ 149 113
+ 375 7519
= 7520 376
* 113 9
= 0 7522
mulS 20 0
law 7524
refl 7474
law 7526
subst 7523 7474 7517 7525 7527
refl 7518
law 7529
subst 7521 7517 7474 7528 7530
+ 7514 0
+ 375 413
= 7532 7533
+ 4615 0
+ 341 11
= 7535 7536
all 7537
spec 26 75 536
spec 7538 76 7539
spec 7534 20 7540
subst 7516 7518 7475 7531 7541
= 7511 4538
refl 7509
law 7544
subst 7543 74 77 536 7545
subst 7512 7513 7475 7542 7546
mulS 20 11
law 7548
subst 7508 7509 7475 7547 7549
= 7503 264
addS 8 0
law 7552
refl 7473
law 7554
subst 7551 6536 12 7553 7555
subst 7504 7505 7475 7550 7556
intro 7557
gen 7558
mp 7478 7502 7559
gen 7560
gen 7561
mp 81 7472 7562
intro 7563
* 185 8
= 7346 7565
imp 71 7566
all 7567
= 51 54
ind 71
= 7357 0
= 0 713
refl 54
law 7573
subst 7572 54 1 1168 7574
subst 7571 1 54 7575 7362
mp 7569 7570 7576
= 7393 0
= 7390 0
+ 70 8
* 9 20
= 0 7581
spec 68 0 536
spec 67 8 7583
refl 7565
law 7585
subst 7582 7565 7580 7584 7586
= 7390 45
refl 7388
law 7589
subst 7588 65 70 536 7590
subst 7579 7580 7565 7587 7591
subst 7578 7388 7565 7592 7396
intro 7593
gen 7594
mp 7568 7577 7595
gen 7596
mp 73 7564 7597
intro 7598
* 9 185
+ 7346 185
= 7600 7601
imp 67 7602
all 7603
+ 51 1
= 6059 7605
ind 67
= 6063 0
+ 7357 1
= 0 7609
add0 51
law 7611
refl 7605
law 7613
subst 7610 7605 51 7612 7614
subst 1681 51 7605 7615 7365
subst 7608 1 7605 7616 6067
mp 7606 7607 7617
* 160 9
= 7619 0
+ 5211 160
= 7621 0
+ 66 9
+ 75 8
+ 7624 160
= 7625 0
+ 66 8
s 7627
+ 7624 20
s 7629
= 7630 0
+ 7388 0
s 7632
+ 7390 8
s 7634
= 7635 0
+ 7388 185
+ 7390 9
= 7638 6538
refl 7637
law 7640
subst 7639 7388 7346 7399 7641
= 0 7638
addS 7388 0
law 7644
subst 7643 7637 7633 7645 7641
subst 7636 7637 7601 7642 7646
= 7630 185
+ 7624 0
+ 243 8
= 7649 7650
+ 4994 0
+ 376 8
= 7652 7653
all 7654
spec 32 65 536
spec 7655 0 7656
spec 7651 8 7657
refl 7628
law 7659
subst 7648 7627 7632 7658 7660
subst 7631 7633 7601 7647 7661
addS 66 8
law 7663
subst 7626 7628 7601 7662 7664
= 7621 6542
subst 7666 64 66 536 6198
subst 7622 7623 7601 7665 7667
mulS 9 0
law 7669
subst 7620 6196 7601 7668 7670
intro 7671
gen 7672
mp 7604 7618 7673
gen 7674
mp 69 7599 7675
intro 7676
* 57 185
= 7678 185
imp 62 7679
all 7680
* 57 1
= 7682 1
ind 62
mul0 57
law 7685
mp 7683 7684 7686
* 57 9
= 7688 0
+ 1389 57
= 7690 0
s 1072
+ 1389 1
s 7693
= 7694 0
s 61
s 1389
= 7697 185
refl 7696
law 7699
subst 7698 61 0 536 7700
= 7694 185
add0 61
law 7703
refl 7692
law 7705
subst 7702 1072 61 7704 7706
subst 7695 7696 185 7701 7707
addS 61 1
law 7709
subst 7691 7692 185 7708 7710
mulS 57 0
law 7712
subst 7689 2645 185 7711 7713
intro 7714
gen 7715
mp 7681 7687 7716
mp 63 7677 7717
intro 7718
* 8 57
= 7720 0
+ 51 0
+ 7357 8
= 7723 0
= 7723 16
refl 7722
law 7726
subst 7725 51 1 7362 7727
subst 7724 5 0 4492 7728
mulS 0 1
law 7730
subst 7721 7722 0 7729 7731
gen 7732
mp 60 7719 7733
intro 7734
* 1 185
= 7736 1
imp 55 7737
all 7738
* 1 1
= 7740 1
ind 55
mul0 1
law 7743
mp 7741 7742 7744
* 1 9
= 7746 0
= 3805 0
add0 54
law 7749
subst 7748 54 1 536 7750
mulS 1 0
law 7752
subst 7747 1296 1 7751 7753
intro 7754
gen 7755
mp 7739 7745 7756
mp 56 7735 7757
intro 7758
gen 7362
mp 53 7759 7760
intro 7761
= 114 28
imp 7763 4609
= 129 11
imp 7765 2111
all 7766
spec 43 20 536
spec 7767 8 7768
spec 7764 0 7769
= 136 0
= 6646 0
spec 17 8 4508
subst 7772 16 11 7773 536
subst 7771 45 11 7774 6689
mp 39 7770 7775
intro 7776
gen 7777
gen 7778
gen 7779
mp 50 7762 7780
intro 7781
+ 20 185
= 7783 6536
imp 7784 40
imp 41 7785
all 7786
= 1500 2
imp 7788 105
ind 41
subst 7324 2 0 4517 536
subst 358 1500 0 7791 6557
intro 7792
mp 7789 7790 7793
= 6641 12
inj 28 11
law 7796
+ 113 9
= 7798 0
subst 7799 6536 12 7553 536
= 0 7798
addS 20 0
law 7802
refl 7783
law 7804
subst 7801 7783 6641 7803 7805
subst 6644 7783 12 7800 7806
mp 7795 7797 7807
mp 39 536 7808
intro 7809
intro 7810
gen 7811
mp 7787 7794 7812
gen 7813
gen 7814
mp 44 7782 7815
intro 7816
+ 113 21
= 7818 0
+ 431 8
= 7820 0
+ 4532 0
+ 4533 0
+ 20 114
= 7823 7824
spec 7121 20 7122
spec 7825 0 7826
= 7820 16
spec 6657 8 6658
refl 22
law 7830
subst 7828 21 4532 7829 7831
subst 7821 7822 34 7827 7832
= 0 7820
+ 431 0
+ 113 28
= 7835 7836
= 7252 7163
all 7838
spec 26 20 536
spec 7839 8 7840
spec 7837 0 7841
subst 7834 22 23 7842 7831
subst 7819 22 34 7833 7843
gen 7844
gen 7845
gen 7846
mp 38 7817 7847
intro 7848
+ 20 16
+ 136 20
= 0 7851
spec 7839 0 7840
spec 7120 8 7853
refl 29
law 7855
subst 7852 29 7850 7854 7856
= 7818 114
refl 23
law 7859
subst 7858 11 16 6567 7860
subst 7819 7850 29 7857 7861
subst 7821 23 29 7862 7842
gen 7863
gen 7864
gen 7865
mp 33 7849 7866
intro 7867
+ 21 185
+ 20 6536
= 7869 7870
imp 24 7871
all 7872
+ 11 1
+ 8 2
= 7874 7875
ind 24
+ 21 1
= 7878 0
= 21 28
= 0 1500
refl 2
law 7882
subst 7881 2 0 4517 7883
refl 11
law 7885
subst 7880 0 2 7884 7886
add0 11
law 7888
subst 7879 11 7875 7887 7889
mp 7876 7877 7890
+ 431 9
= 7892 0
s 22
s 7820
= 7895 0
s 23
s 7818
= 7898 0
+ 20 12
+ 113 7506
= 7901 114
= 0 6550
subst 7903 6536 12 7553 6614
refl 7900
law 7905
subst 7902 12 6536 7904 7906
= 0 7901
addS 20 11
law 7909
subst 7908 7900 7897 7910 7906
subst 7899 7900 7870 7907 7911
= 7895 185
refl 7894
law 7914
subst 7913 22 23 536 7915
subst 7896 7897 7870 7912 7916
addS 21 0
law 7918
subst 7893 7894 7870 7917 7919
intro 7920
gen 7921
mp 7873 7891 7922
gen 7923
gen 7924
mp 27 7868 7925
intro 7926
+ 185 8
= 6536 7928
imp 17 7929
all 7930
= 2 5
ind 17
= 0 1494
refl 5
law 7935
subst 7934 5 0 4492 7936
subst 7322 0 5 7937 4517
mp 7932 7933 7938
= 7506 0
s 16
+ 9 20
= 0 7942
spec 14 0 536
spec 13 8 7944
refl 7928
law 7946
subst 7943 7928 7941 7945 7947
= 7506 185
refl 12
law 7950
subst 7949 11 16 536 7951
subst 7940 7941 7928 7948 7952
subst 6551 12 7928 7953 7553
intro 7954
gen 7955
mp 7931 7939 7956
gen 7957
mp 19 7927 7958
intro 7959
+ 9 185
s 6536
= 7961 7962
imp 13 7963
all 7964
+ 185 1
= 7966 4513
ind 13
+ 9 1
= 7969 0
subst 6490 0 2 7884 6512
add0 185
law 7972
subst 7970 185 4513 7971 7973
mp 7967 7968 7974
+ 160 9
= 7976 0
s 10
s 6552
= 7979 0
s 12
s 7506
= 7982 185
refl 7981
law 7984
subst 7983 12 6536 7904 7985
= 7979 185
refl 7978
law 7988
subst 7987 10 12 536 7989
subst 7980 7981 7962 7986 7990
addS 9 0
law 7992
subst 7977 7978 7962 7991 7993
intro 7994
gen 7995
mp 7965 7975 7996
gen 7997
mp 15 7960 7998
intro 7999
+ 1 185
= 8001 185
imp 6 8002
all 8003
ind 6
mp 724 8005 1508
+ 1 9
= 8007 0
s 5
s 1494
= 8010 185
refl 8009
law 8012
subst 8011 5 0 536 8013
addS 1 0
law 8015
subst 8008 8009 185 8014 8016
intro 8017
gen 8018
mp 8004 8006 8019
mp 7 8000 8020
intro 8021
gen 4517
mp 4 8022 8023"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 4 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n1) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((n0 = 0) → False) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → (∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n1) + n2) = n0))))) → (((n0 = 0) → False) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)))))) :=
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
