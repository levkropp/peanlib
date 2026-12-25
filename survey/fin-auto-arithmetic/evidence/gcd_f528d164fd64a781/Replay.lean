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
+ 0 2
= 3 1
v n0
= 5 1
imp 4 6
+ 2 5
v n3
+ 9 2
= 8 10
bot
imp 11 12
all 13
imp 14 12
v n1
s 16
+ 17 5
= 18 10
imp 19 12
all 20
imp 21 12
* 10 5
+ 23 16
= 24 1
imp 25 12
all 26
imp 27 12
imp 28 12
imp 22 29
imp 30 12
imp 15 31
imp 32 12
imp 7 33
imp 34 12
s 0
+ 36 5
= 37 10
imp 38 12
all 39
imp 40 12
= 16 5
imp 42 12
= 18 0
imp 44 12
all 45
imp 46 12
imp 43 47
imp 41 48
imp 35 49
all 50
all 51
all 52"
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
+ 101 20
= 440 11
imp 340 441
imp 339 442
all 443
all 444
all 445
all 446
= 173 196
all 448
* 1 20
+ 450 0
= 8 451
imp 93 452
all 453
all 454
all 455
v n6
+ 457 297
= 458 20
+ 116 101
= 460 8
* 457 0
+ 462 116
* 297 0
+ 464 101
+ 463 465
= 466 382
imp 461 467
imp 459 468
all 469
all 470
all 471
all 472
all 473
all 474
all 475
= 5 20
imp 477 83
all 478
imp 479 83
imp 480 88
= 28 1
imp 482 83
all 483
imp 484 83
imp 485 171
imp 486 83
imp 481 487
imp 488 83
= 0 8
imp 489 490
all 491
all 492
imp 166 83
imp 494 184
all 495
all 496
= 11 1
imp 498 83
all 499
imp 500 83
+ 101 54
= 196 502
imp 503 83
all 504
imp 505 83
imp 506 171
+ 20 54
= 508 1
imp 509 171
= 10 502
imp 511 83
all 512
imp 513 83
* 502 0
+ 515 8
= 516 1
imp 517 83
all 518
imp 519 83
imp 520 83
imp 514 521
imp 522 83
imp 506 523
hyp
+ 1 20
= 526 8
imp 480 527
imp 485 245
imp 529 83
imp 528 530
imp 531 83
= 5 101
imp 533 83
all 534
imp 535 83
imp 536 477
= 102 1
imp 538 83
all 539
imp 540 83
imp 541 171
imp 542 83
imp 537 543
imp 544 83
imp 545 380
spec 492 8 525
spec 546 20 547
+ 1 101
= 28 549
imp 550 83
all 551
imp 552 83
+ 549 0
= 554 20
imp 555 83
all 556
imp 557 83
+ 1 116
+ 559 0
= 560 8
imp 561 83
all 562
imp 563 83
= 11 559
imp 565 83
all 566
imp 567 83
= 549 0
imp 568 569
imp 564 570
spec 194 526 525
spec 571 8 572
= 149 549
imp 574 83
all 575
imp 576 83
imp 577 83
= 318 8
imp 579 83
all 580
imp 581 83
imp 582 83
imp 583 397
spec 496 8 525
spec 584 526 585
+ 20 549
s 587
+ 588 0
= 589 587
imp 590 83
all 591
imp 592 83
+ 8 526
spec 161 594 525
+ 101 148
+ 596 0
= 597 587
imp 598 83
all 599
imp 600 83
= 589 596
imp 602 83
all 603
imp 604 83
+ 101 559
s 606
+ 607 0
+ 116 208
= 608 609
imp 610 83
all 611
imp 612 83
+ 609 0
= 614 8
imp 615 83
all 616
imp 617 83
= 608 8
imp 619 83
all 620
imp 621 83
imp 618 622
imp 613 623
+ 1 297
+ 116 625
s 626
+ 627 0
= 628 20
imp 629 83
all 630
imp 631 83
= 628 8
imp 633 83
all 634
imp 635 83
imp 97 636
imp 632 637
all 638
+ 20 9
s 594
spec 114 641 525
spec 639 640 642
spec 624 594 643
+ 641 1
= 645 640
spec 603 1 525
+ 588 1
= 648 0
* 54 8
* 54 20
* 1 101
+ 652 54
+ 651 653
+ 650 654
+ 51 655
= 0 596
= 596 0
* 1 8
+ 652 1
+ 651 660
+ 659 661
+ 51 662
+ 450 653
+ 650 664
+ 51 665
+ 663 666
+ 662 665
= 668 655
+ 1 1
= 670 1
* 54 101
* 1 116
+ 673 1
+ 672 674
+ 450 675
+ 673 54
+ 652 677
+ 651 678
+ 676 679
+ 672 677
+ 651 681
= 680 682
+ 51 676
+ 51 679
+ 684 685
+ 51 682
= 686 687
imp 683 688
imp 671 689
* 54 116
* 1 297
+ 692 1
+ 691 693
+ 652 694
+ 692 54
+ 673 696
+ 672 697
+ 695 698
= 699 8
+ 51 695
+ 51 698
+ 701 702
+ 51 8
= 703 704
imp 700 705
imp 671 706
all 707
= 670 20
* 54 297
* 1 457
+ 711 1
+ 710 712
+ 673 713
+ 711 54
+ 692 715
+ 691 716
+ 714 717
= 718 8
+ 51 714
+ 51 717
+ 720 721
= 722 382
imp 719 723
imp 709 724
all 725
all 726
* 54 457
v n7
* 1 729
+ 730 1
+ 728 731
+ 692 732
+ 733 101
= 734 8
+ 51 733
+ 51 101
+ 736 737
= 738 382
imp 735 739
imp 709 740
all 741
all 742
all 743
+ 51 116
+ 745 737
= 746 382
imp 461 747
imp 709 748
all 749
all 750
all 751
all 752
= 625 20
+ 745 465
= 755 382
imp 461 756
imp 754 757
all 758
all 759
all 760
all 761
all 762
spec 475 1 525
spec 763 1 764
spec 753 662 765
spec 744 665 766
spec 727 1 767
spec 708 655 768
spec 690 0 769
spec 3 1 525
mp 671 770 771
+ 661 664
= 773 654
+ 1 54
= 775 54
+ 675 678
= 777 681
+ 51 675
+ 55 678
+ 779 780
+ 55 681
= 781 782
imp 778 783
imp 776 784
+ 694 697
= 786 8
+ 51 694
+ 55 697
+ 788 789
+ 55 8
= 790 791
imp 787 792
imp 776 793
all 794
= 775 20
+ 713 716
= 797 8
+ 51 713
+ 55 716
+ 799 800
= 801 382
imp 798 802
imp 796 803
all 804
all 805
+ 732 101
= 807 8
+ 51 732
+ 55 101
+ 809 810
= 811 382
imp 808 812
imp 796 813
all 814
all 815
all 816
+ 745 810
= 818 382
imp 461 819
imp 796 820
all 821
all 822
all 823
all 824
spec 763 54 764
spec 825 661 826
spec 817 664 827
spec 806 54 828
spec 795 654 829
spec 785 8 830
spec 6 54 525
mp 776 831 832
+ 660 653
= 834 653
+ 54 1
= 836 54
+ 674 677
= 838 677
+ 55 674
+ 51 677
+ 840 841
+ 55 677
= 842 843
imp 839 844
imp 837 845
+ 693 696
= 847 8
+ 55 693
+ 51 696
+ 849 850
= 851 791
imp 848 852
imp 837 853
all 854
= 836 20
+ 712 715
= 857 8
+ 55 712
+ 51 715
+ 859 860
= 861 382
imp 858 862
imp 856 863
all 864
all 865
+ 731 101
= 867 8
+ 55 731
+ 869 737
= 870 382
imp 868 871
imp 856 872
all 873
all 874
all 875
+ 55 116
+ 877 737
= 878 382
imp 461 879
imp 856 880
all 881
all 882
all 883
all 884
+ 54 297
= 886 20
+ 877 465
= 888 382
imp 461 889
imp 887 890
all 891
all 892
all 893
all 894
all 895
spec 475 54 525
spec 896 1 897
spec 885 660 898
spec 876 653 899
spec 866 54 900
spec 855 653 901
spec 846 20 902
spec 3 54 525
mp 837 903 904
+ 51 1
+ 51 54
+ 906 907
= 908 907
imp 776 909
imp 671 910
= 775 8
= 908 704
imp 912 913
imp 671 914
all 915
= 908 382
imp 912 917
imp 709 918
all 919
all 920
= 549 8
+ 906 737
= 923 382
imp 922 924
imp 709 925
all 926
all 927
all 928
spec 753 1 765
spec 929 54 930
spec 921 1 931
spec 916 54 932
spec 911 101 933
mp 671 934 771
mp 776 935 832
mp 835 905 936
mp 774 833 937
mp 669 772 938
= 9 666
= 20 663
+ 659 676
= 101 942
= 148 0
+ 942 0
= 596 945
imp 944 946
imp 943 947
= 116 8
= 208 0
= 609 11
imp 950 951
imp 949 952
all 953
= 297 8
+ 297 20
= 956 11
imp 340 957
imp 955 958
all 959
all 960
spec 446 20 525
spec 961 9 962
spec 954 663 963
spec 948 666 964
= 0 942
= 942 0
spec 6 20 525
+ 1 662
+ 1 676
= 970 5
= 676 0
+ 1 661
+ 1 675
= 974 5
= 675 0
+ 20 1
add0 20
law 978
+ 20 660
+ 101 674
= 981 102
= 674 0
add0 1
law 984
= 674 2
spec 52 101 525
refl 660
law 988
subst 986 652 1 987 989
subst 983 670 1 985 990
refl 980
law 992
subst 982 660 1 991 993
+ 0 674
= 675 995
spec 56 20 525
refl 661
law 998
subst 996 651 20 997 999
subst 976 980 977 994 1000
subst 976 977 20 979 1001
refl 973
law 1003
subst 975 661 20 1002 1004
+ 0 675
= 676 1006
spec 52 8 525
refl 662
law 1009
subst 1007 659 1 1008 1010
subst 972 973 526 1005 1011
subst 972 526 20 968 1012
refl 969
law 1014
subst 971 662 20 1013 1015
+ 0 676
= 942 1017
spec 52 0 525
refl 663
law 1020
subst 1018 51 1 1019 1021
subst 967 969 526 1016 1022
subst 967 526 20 968 1023
subst 966 663 20 1024 1021
mp 941 965 1025
+ 54 8
+ 54 20
= 1028 0
+ 659 664
+ 51 1030
+ 450 660
+ 650 1032
+ 51 1033
+ 1031 1034
+ 1030 1033
= 1036 665
+ 450 678
+ 652 674
+ 651 1039
+ 1038 1040
= 1041 679
+ 51 1038
+ 51 1040
+ 1043 1044
= 1045 685
imp 1042 1046
imp 671 1047
+ 652 697
+ 673 693
+ 672 1050
+ 1049 1051
= 1052 8
+ 51 1049
+ 51 1051
+ 1054 1055
= 1056 704
imp 1053 1057
imp 671 1058
all 1059
+ 673 716
+ 692 712
+ 691 1062
+ 1061 1063
= 1064 8
+ 51 1061
+ 51 1063
+ 1066 1067
= 1068 382
imp 1065 1069
imp 709 1070
all 1071
all 1072
+ 730 54
+ 711 1074
+ 692 1075
+ 1076 101
= 1077 8
+ 51 1076
+ 1079 737
= 1080 382
imp 1078 1081
imp 709 1082
all 1083
all 1084
all 1085
spec 753 1030 765
spec 1086 1033 1087
spec 1073 1 1088
spec 1060 665 1089
spec 1048 0 1090
mp 671 1091 771
+ 664 1032
= 1093 664
+ 678 1039
= 1095 678
+ 51 678
+ 55 1039
+ 1097 1098
= 1099 780
imp 1096 1100
imp 776 1101
+ 697 1050
= 1103 8
+ 51 697
+ 55 1050
+ 1105 1106
= 1107 791
imp 1104 1108
imp 776 1109
all 1110
+ 716 1062
= 1112 8
+ 51 716
+ 55 1062
+ 1114 1115
= 1116 382
imp 1113 1117
imp 796 1118
all 1119
all 1120
+ 1075 101
= 1122 8
+ 51 1075
+ 1124 810
= 1125 382
imp 1123 1126
imp 796 1127
all 1128
all 1129
all 1130
spec 825 664 826
spec 1131 1032 1132
spec 1121 54 1133
spec 1111 664 1134
spec 1102 8 1135
mp 776 1136 832
+ 653 660
= 1138 653
+ 677 674
= 1140 677
+ 51 674
+ 841 1142
= 1143 841
imp 1141 1144
imp 671 1145
+ 696 693
= 1147 8
+ 51 693
+ 850 1149
= 1150 704
imp 1148 1151
imp 671 1152
all 1153
+ 715 712
= 1155 8
+ 51 712
+ 860 1157
= 1158 382
imp 1156 1159
imp 709 1160
all 1161
all 1162
+ 1074 101
= 1164 8
+ 51 1074
+ 1166 737
= 1167 382
imp 1165 1168
imp 709 1169
all 1170
all 1171
all 1172
spec 753 653 765
spec 1173 660 1174
spec 1163 1 1175
spec 1154 653 1176
spec 1146 20 1177
mp 671 1178 771
+ 907 906
= 1180 907
imp 837 1181
imp 671 1182
= 836 8
= 1180 704
imp 1184 1185
imp 671 1186
all 1187
= 1180 382
imp 1184 1189
imp 709 1190
all 1191
all 1192
+ 54 101
= 1194 8
+ 907 737
= 1196 382
imp 1195 1197
imp 709 1198
all 1199
all 1200
all 1201
spec 753 54 765
spec 1202 1 1203
spec 1193 1 1204
spec 1188 54 1205
spec 1183 101 1206
mp 671 1207 771
mp 837 1208 904
mp 1139 1179 1209
mp 1094 1137 1210
mp 1037 1092 1211
= 8 1034
= 54 1031
+ 659 1038
= 54 1215
+ 1215 0
= 1028 1217
imp 340 1218
imp 1216 1219
= 54 8
= 101 0
= 1194 11
imp 1222 1223
imp 1221 1224
all 1225
= 1028 11
imp 340 1227
imp 1221 1228
all 1229
all 1230
spec 446 54 525
spec 1231 8 1232
spec 1226 1031 1233
spec 1220 1034 1234
= 54 1030
= 54 0
+ 659 0
= 54 1238
imp 1237 1239
spec 455 0 525
spec 454 54 1241
spec 1240 1030 1242
= 54 664
= 54 451
imp 1237 1245
+ 652 0
= 8 1247
imp 93 1248
all 1249
spec 455 8 525
spec 1250 54 1251
spec 1246 664 1252
= 54 653
= 54 1247
imp 1237 1255
+ 673 0
= 8 1257
imp 93 1258
all 1259
spec 455 20 525
spec 1260 54 1261
spec 1256 653 1262
= 54 54
= 54 1257
imp 1237 1265
+ 692 0
= 8 1267
imp 93 1268
all 1269
spec 455 101 525
spec 1270 54 1271
spec 1266 54 1272
refl 54
law 1274
mp 1264 1273 1275
mp 1254 1263 1276
mp 1244 1253 1277
mp 1236 1243 1278
mp 1214 1235 1279
+ 659 1040
= 0 1281
= 1281 0
+ 1 8
spec 6 8 525
+ 1 1033
+ 1 1040
= 1287 5
= 1040 0
+ 8 1
add0 8
law 1291
+ 8 1032
+ 20 1039
= 1294 28
= 1039 0
+ 1 660
+ 1 674
= 1298 5
refl 1297
law 1300
subst 1299 660 1 991 1301
= 1039 995
spec 52 20 525
refl 1032
law 1305
subst 1303 450 1 1304 1306
subst 1296 1297 670 1302 1307
subst 1296 670 1 985 1308
refl 1293
law 1310
subst 1295 1032 1 1309 1311
+ 0 1039
= 1040 1313
spec 56 8 525
refl 1033
law 1316
subst 1314 650 8 1315 1317
subst 1289 1293 1290 1312 1318
subst 1289 1290 8 1292 1319
refl 1286
law 1321
subst 1288 1033 8 1320 1322
+ 0 1040
= 1281 1324
refl 1034
law 1326
subst 1325 51 1 1019 1327
subst 1283 1286 1284 1323 1328
subst 1283 1284 8 1285 1329
subst 1282 1034 8 1330 1327
mp 1213 1280 1331
subst 1029 1035 666 1212 1332
spec 448 8 525
subst 944 1027 666 1333 1334
mp 940 1026 1335
subst 658 667 656 939 1336
refl 640
law 1338
subst 657 640 656 1337 1339
+ 659 1032
+ 51 1341
+ 656 1342
+ 655 1341
= 1344 655
+ 450 1039
+ 682 1346
= 1347 682
+ 51 1346
+ 687 1349
= 1350 687
imp 1348 1351
imp 671 1352
+ 691 696
+ 672 1354
+ 652 1050
+ 1355 1356
= 1357 8
+ 51 1355
+ 51 1356
+ 1359 1360
= 1361 704
imp 1358 1362
imp 671 1363
all 1364
+ 710 715
+ 691 1366
+ 673 1062
+ 1367 1368
= 1369 8
+ 51 1367
+ 51 1368
+ 1371 1372
= 1373 382
imp 1370 1374
imp 709 1375
all 1376
all 1377
+ 728 1074
+ 710 1379
+ 1380 101
= 1381 8
+ 51 1380
+ 1383 737
= 1384 382
imp 1382 1385
imp 709 1386
all 1387
all 1388
all 1389
spec 753 655 765
spec 1390 1341 1391
spec 1378 1 1392
spec 1365 655 1393
spec 1353 0 1394
mp 671 1395 771
+ 654 1032
= 1397 654
+ 681 1039
= 1399 681
+ 51 1039
+ 782 1401
= 1402 782
imp 1400 1403
imp 837 1404
+ 1354 1050
= 1406 8
+ 55 1354
+ 51 1050
+ 1408 1409
= 1410 791
imp 1407 1411
imp 837 1412
all 1413
+ 1366 1062
= 1415 8
+ 55 1366
+ 51 1062
+ 1417 1418
= 1419 382
imp 1416 1420
imp 856 1421
all 1422
all 1423
+ 1379 101
= 1425 8
+ 55 1379
+ 1427 737
= 1428 382
imp 1426 1429
imp 856 1430
all 1431
all 1432
all 1433
spec 885 654 898
spec 1434 1032 1435
spec 1424 54 1436
spec 1414 654 1437
spec 1405 8 1438
mp 837 1439 904
+ 843 1142
= 1441 843
imp 1141 1442
imp 837 1443
+ 55 696
+ 1445 1149
= 1446 791
imp 1148 1447
imp 837 1448
all 1449
+ 55 715
+ 1451 1157
= 1452 382
imp 1156 1453
imp 856 1454
all 1455
all 1456
+ 55 1074
+ 1458 737
= 1459 382
imp 1165 1460
imp 856 1461
all 1462
all 1463
all 1464
spec 885 653 898
spec 1465 660 1466
spec 1457 54 1467
spec 1450 653 1468
spec 1444 20 1469
mp 837 1470 904
mp 1139 1471 1209
mp 1398 1440 1472
mp 1345 1396 1473
= 1 1342
= 641 656
+ 659 682
= 588 1477
= 1 0
+ 1477 0
= 648 1480
imp 1479 1481
imp 1478 1482
= 607 8
+ 607 1
= 1485 11
imp 1479 1486
imp 1484 1487
all 1488
= 627 8
+ 627 20
= 1491 11
imp 340 1492
imp 1490 1493
all 1494
all 1495
spec 446 641 525
spec 1496 1 1497
spec 1489 656 1498
spec 1483 1342 1499
= 588 0
+ 54 594
+ 54 587
= 1503 0
+ 650 661
+ 51 1505
+ 1031 1506
+ 1030 1505
= 1508 655
+ 651 675
+ 1038 1510
= 1511 682
+ 51 1510
+ 1043 1513
= 1514 687
imp 1512 1515
imp 671 1516
+ 672 694
+ 1049 1518
= 1519 8
+ 51 1518
+ 1054 1521
= 1522 704
imp 1520 1523
imp 671 1524
all 1525
+ 691 713
+ 1061 1527
= 1528 8
+ 51 1527
+ 1066 1530
= 1531 382
imp 1529 1532
imp 709 1533
all 1534
all 1535
spec 1086 1505 1087
spec 1536 1 1537
spec 1526 655 1538
spec 1517 0 1539
mp 671 1540 771
+ 664 661
= 1542 654
+ 678 675
= 1544 681
+ 55 675
+ 1097 1546
= 1547 782
imp 1545 1548
imp 776 1549
+ 697 694
= 1551 8
+ 55 694
+ 1105 1553
= 1554 791
imp 1552 1555
imp 776 1556
all 1557
+ 716 713
= 1559 8
+ 55 713
+ 1114 1561
= 1562 382
imp 1560 1563
imp 796 1564
all 1565
all 1566
spec 1131 661 1132
spec 1567 54 1568
spec 1558 654 1569
spec 1550 8 1570
mp 776 1571 832
+ 841 840
= 1573 843
imp 1141 1574
imp 776 1575
+ 850 849
= 1577 791
imp 1148 1578
imp 776 1579
all 1580
+ 860 859
= 1582 382
imp 1156 1583
imp 796 1584
all 1585
all 1586
+ 1166 810
= 1588 382
imp 1165 1589
imp 796 1590
all 1591
all 1592
all 1593
spec 825 653 826
spec 1594 660 1595
spec 1587 54 1596
spec 1581 653 1597
spec 1576 20 1598
mp 776 1599 832
mp 1139 1600 1209
mp 1543 1572 1601
mp 1509 1541 1602
= 594 1506
= 587 0
= 1503 1217
imp 1605 1606
imp 1216 1607
= 606 0
+ 54 606
= 1610 11
imp 1609 1611
imp 1221 1612
all 1613
spec 1231 594 1232
spec 1614 1031 1615
spec 1608 1506 1616
mp 1214 1617 1279
+ 1034 663
+ 1033 662
= 1620 1505
+ 1040 676
= 1622 1510
+ 1044 684
= 1624 1513
imp 1623 1625
imp 671 1626
+ 1051 695
= 1628 8
+ 1055 701
= 1630 704
imp 1629 1631
imp 671 1632
all 1633
+ 1063 714
= 1635 8
+ 1067 720
= 1637 382
imp 1636 1638
imp 709 1639
all 1640
all 1641
+ 711 731
+ 710 1643
+ 1644 101
= 1645 8
+ 51 1644
+ 1647 737
= 1648 382
imp 1646 1649
imp 709 1650
all 1651
all 1652
all 1653
spec 753 1033 765
spec 1654 662 1655
spec 1642 1 1656
spec 1634 1505 1657
spec 1627 0 1658
mp 671 1659 771
+ 1032 661
= 1661 661
+ 1039 675
= 1663 675
+ 1098 779
= 1665 1546
imp 1664 1666
imp 837 1667
+ 1050 694
= 1669 8
+ 1106 788
= 1671 791
imp 1670 1672
imp 837 1673
all 1674
+ 1062 713
= 1676 8
+ 1115 799
= 1678 382
imp 1677 1679
imp 856 1680
all 1681
all 1682
+ 1643 101
= 1684 8
+ 55 1643
+ 1686 737
= 1687 382
imp 1685 1688
imp 856 1689
all 1690
all 1691
all 1692
spec 885 1032 898
spec 1693 661 1694
spec 1683 54 1695
spec 1675 661 1696
spec 1668 8 1697
mp 837 1698 904
+ 660 660
= 1700 660
+ 674 674
= 1702 674
+ 1142 840
= 1704 840
imp 1703 1705
imp 776 1706
+ 693 693
= 1708 8
+ 1149 849
= 1710 791
imp 1709 1711
imp 776 1712
all 1713
+ 712 712
= 1715 8
+ 1157 859
= 1717 382
imp 1716 1718
imp 796 1719
all 1720
all 1721
+ 51 731
+ 1723 810
= 1724 382
imp 868 1725
imp 796 1726
all 1727
all 1728
all 1729
spec 825 660 826
spec 1730 660 1731
spec 1722 54 1732
spec 1714 660 1733
spec 1707 20 1734
mp 776 1735 832
+ 906 906
= 1737 906
imp 671 1738
imp 671 1739
= 670 8
= 1737 704
imp 1741 1742
imp 671 1743
all 1744
= 1737 382
imp 1741 1746
imp 709 1747
all 1748
all 1749
spec 929 1 930
spec 1750 1 1751
spec 1745 1 1752
spec 1740 101 1753
mp 671 1754 771
mp 671 1755 771
mp 1701 1736 1756
mp 1662 1699 1757
mp 1621 1660 1758
= 526 663
= 20 1281
+ 1281 0
= 587 1762
imp 569 1763
imp 1761 1764
= 559 0
= 606 11
imp 1766 1767
imp 339 1768
all 1769
= 122 11
imp 340 1771
imp 949 1772
all 1773
all 1774
spec 446 8 525
spec 1775 526 1776
spec 1770 1034 1777
spec 1765 663 1778
mp 1213 1779 1331
+ 1342 663
+ 1341 662
= 1782 662
+ 1346 676
= 1784 676
+ 1349 684
= 1786 684
imp 1785 1787
imp 671 1788
+ 1356 695
= 1790 8
+ 1360 701
= 1792 704
imp 1791 1793
imp 671 1794
all 1795
+ 1368 714
= 1797 8
+ 1372 720
= 1799 382
imp 1798 1800
imp 709 1801
all 1802
all 1803
+ 692 1643
+ 1805 101
= 1806 8
+ 51 1805
+ 1808 737
= 1809 382
imp 1807 1810
imp 709 1811
all 1812
all 1813
all 1814
spec 753 1341 765
spec 1815 662 1816
spec 1804 1 1817
spec 1796 662 1818
spec 1789 0 1819
mp 671 1820 771
+ 1401 779
= 1822 779
imp 1664 1823
imp 671 1824
+ 1409 788
= 1826 704
imp 1670 1827
imp 671 1828
all 1829
+ 1418 799
= 1831 382
imp 1677 1832
imp 709 1833
all 1834
all 1835
+ 51 1643
+ 1837 737
= 1838 382
imp 1685 1839
imp 709 1840
all 1841
all 1842
all 1843
spec 753 1032 765
spec 1844 661 1845
spec 1836 1 1846
spec 1830 661 1847
spec 1825 8 1848
mp 671 1849 771
mp 1662 1850 1757
mp 1783 1821 1851
+ 659 1346
= 1 1853
+ 1853 0
= 549 1855
imp 1222 1856
imp 1854 1857
= 1 8
= 116 0
= 559 11
imp 1860 1861
imp 1859 1862
all 1863
= 526 11
imp 340 1865
imp 1859 1866
all 1867
all 1868
spec 446 1 525
spec 1869 20 1870
spec 1864 1342 1871
spec 1858 663 1872
= 1 1341
= 1 1238
imp 1479 1875
spec 454 1 1241
spec 1876 1341 1877
= 1 1032
= 1 451
imp 1479 1880
spec 1250 1 1251
spec 1881 1032 1882
= 1 660
= 1 1247
imp 1479 1885
spec 1260 1 1261
spec 1886 660 1887
= 1 1
= 1 1257
imp 1479 1890
spec 1270 1 1271
spec 1891 1 1892
refl 1
law 1894
mp 1889 1893 1895
mp 1884 1888 1896
mp 1879 1883 1897
mp 1874 1878 1898
mp 1475 1873 1899
mp 941 1900 1025
subst 569 1781 663 1852 1901
mp 1760 1780 1902
subst 1605 1619 1506 1759 1903
mp 1604 1618 1904
subst 1504 1507 656 1603 1905
spec 448 594 525
subst 1501 1502 656 1906 1907
mp 1476 1500 1908
mp 1475 1909 1899
subst 649 1343 656 1474 1910
subst 649 656 640 1340 1911
mp 646 647 1912
intro 1913
mp 605 644 1914
= 614 124
imp 1916 83
all 1917
imp 1918 83
imp 582 1919
imp 121 1920
+ 297 0
= 1922 116
imp 1923 83
all 1924
imp 1925 83
+ 956 0
+ 116 8
= 1927 1928
imp 1929 83
all 1930
imp 1931 83
imp 97 1932
imp 1926 1933
all 1934
+ 457 0
= 1936 101
imp 1937 83
all 1938
imp 1939 83
+ 457 20
+ 1941 0
= 1942 124
imp 1943 83
all 1944
imp 1945 83
imp 97 1946
imp 1940 1947
all 1948
all 1949
spec 133 20 525
spec 1950 8 1951
spec 1935 9 1952
spec 1921 526 1953
mp 106 1954 525
mp 577 1955 525
mp 601 1915 1956
mp 593 595 1957
intro 1958
mp 578 586 1959
mp 558 573 1960
s 549
+ 1962 0
= 1963 20
imp 1964 83
all 1965
imp 1966 83
imp 1967 83
s 559
+ 1969 0
= 1970 8
imp 1971 83
all 1972
imp 1973 83
imp 1974 83
imp 1975 568
spec 496 526 525
spec 1976 8 1977
s 526
+ 1979 0
= 1980 526
imp 1981 83
all 1982
imp 1983 83
spec 161 1284 525
+ 20 1962
+ 1986 0
= 1987 526
imp 1988 83
all 1989
imp 1990 83
= 1980 1986
imp 1992 83
all 1993
imp 1994 83
+ 101 1969
= 1963 1996
imp 1997 83
all 1998
imp 1999 83
+ 1996 0
= 2001 8
imp 2002 83
all 2003
imp 2004 83
= 1963 8
imp 2006 83
all 2007
imp 2008 83
imp 2005 2009
imp 2000 2010
= 1970 20
imp 2012 83
all 2013
imp 2014 83
imp 97 1974
imp 2015 2016
all 2017
+ 8 1979
s 1284
spec 114 2020 525
spec 2018 2019 2021
spec 2011 1284 2022
+ 2020 20
= 2024 2019
spec 1993 20 525
+ 1979 101
= 2027 0
= 0 1986
= 1986 0
+ 659 654
+ 51 2031
+ 1034 2032
+ 1033 2031
= 2034 655
+ 450 681
+ 1040 2036
= 2037 682
+ 51 2036
+ 1044 2039
= 2040 687
imp 2038 2041
imp 671 2042
+ 652 1354
+ 1051 2044
= 2045 8
+ 51 2044
+ 1055 2047
= 2048 704
imp 2046 2049
imp 671 2050
all 2051
+ 673 1366
+ 1063 2053
= 2054 8
+ 51 2053
+ 1067 2056
= 2057 382
imp 2055 2058
imp 709 2059
all 2060
all 2061
spec 1654 2031 1655
spec 2062 1 2063
spec 2052 655 2064
spec 2043 0 2065
mp 671 2066 771
+ 1032 654
= 2068 654
+ 1039 681
= 2070 681
+ 51 681
+ 1098 2072
= 2073 782
imp 2071 2074
imp 837 2075
+ 1050 1354
= 2077 8
+ 51 1354
+ 1106 2079
= 2080 791
imp 2078 2081
imp 837 2082
all 2083
+ 1062 1366
= 2085 8
+ 51 1366
+ 1115 2087
= 2088 382
imp 2086 2089
imp 856 2090
all 2091
all 2092
spec 1693 654 1694
spec 2093 54 2094
spec 2084 654 2095
spec 2076 8 2096
mp 837 2097 904
+ 1142 843
= 2099 843
imp 839 2100
imp 776 2101
+ 1149 1445
= 2103 791
imp 848 2104
imp 776 2105
all 2106
+ 1157 1451
= 2108 382
imp 858 2109
imp 796 2110
all 2111
all 2112
spec 1730 653 1731
spec 2113 54 2114
spec 2107 653 2115
spec 2102 20 2116
mp 776 2117 832
mp 835 2118 936
mp 2069 2098 2119
mp 2035 2067 2120
= 1979 2032
= 1962 0
= 1986 1762
imp 2123 2124
imp 1761 2125
= 1969 0
= 1996 11
imp 2127 2128
imp 339 2129
all 2130
spec 1775 1979 1776
spec 2131 1034 2132
spec 2126 2032 2133
mp 1213 2134 1331
+ 54 526
+ 54 549
= 2137 0
+ 1031 663
+ 1030 662
= 2140 2031
+ 1038 676
= 2142 2036
+ 1043 684
= 2144 2039
imp 2143 2145
imp 671 2146
+ 1049 695
= 2148 8
+ 1054 701
= 2150 704
imp 2149 2151
imp 671 2152
all 2153
+ 1061 714
= 2155 8
+ 1066 720
= 2157 382
imp 2156 2158
imp 709 2159
all 2160
all 2161
spec 1086 662 1087
spec 2162 1 2163
spec 2154 2031 2164
spec 2147 0 2165
mp 671 2166 771
+ 1097 779
= 2168 2072
imp 1545 2169
imp 671 2170
+ 1105 788
= 2172 704
imp 1552 2173
imp 671 2174
all 2175
+ 1114 799
= 2177 382
imp 1560 2178
imp 709 2179
all 2180
all 2181
+ 1124 737
= 2183 382
imp 1123 2184
imp 709 2185
all 2186
all 2187
all 2188
spec 753 664 765
spec 2189 661 2190
spec 2182 1 2191
spec 2176 654 2192
spec 2171 8 2193
mp 671 2194 771
mp 1543 2195 1601
mp 2141 2167 2196
= 2137 1217
imp 569 2198
imp 1216 2199
+ 54 559
= 2201 11
imp 1766 2202
imp 1221 2203
all 2204
spec 1231 526 1232
spec 2205 1031 2206
spec 2200 663 2207
mp 1214 2208 1279
mp 1760 2209 1902
subst 2138 2139 2032 2197 2210
spec 448 526 525
subst 2123 2136 2032 2211 2212
mp 2122 2135 2213
subst 2030 2033 656 2121 2214
refl 2019
law 2216
subst 2029 2019 656 2215 2217
+ 666 663
+ 665 662
= 2220 655
+ 679 676
= 2222 682
+ 685 684
= 2224 687
imp 2223 2225
imp 671 2226
+ 698 695
= 2228 8
+ 702 701
= 2230 704
imp 2229 2231
imp 671 2232
all 2233
+ 717 714
= 2235 8
+ 721 720
= 2237 382
imp 2236 2238
imp 709 2239
all 2240
all 2241
+ 710 1075
+ 2243 101
= 2244 8
+ 51 2243
+ 2246 737
= 2247 382
imp 2245 2248
imp 709 2249
all 2250
all 2251
all 2252
spec 753 665 765
spec 2253 662 2254
spec 2242 1 2255
spec 2234 655 2256
spec 2227 0 2257
mp 671 2258 771
+ 780 779
= 2260 782
imp 1545 2261
imp 837 2262
+ 789 788
= 2264 791
imp 1552 2265
imp 837 2266
all 2267
+ 800 799
= 2269 382
imp 1560 2270
imp 856 2271
all 2272
all 2273
+ 55 1075
+ 2275 737
= 2276 382
imp 1123 2277
imp 856 2278
all 2279
all 2280
all 2281
spec 885 664 898
spec 2282 661 2283
spec 2274 54 2284
spec 2268 654 2285
spec 2263 8 2286
mp 837 2287 904
mp 1543 2288 1601
mp 2221 2259 2289
= 2020 666
+ 659 679
= 1979 2292
+ 2292 0
= 2027 2294
imp 1222 2295
imp 2293 2296
= 1962 8
+ 1962 116
= 2299 11
imp 1860 2300
imp 2298 2301
all 2302
= 1969 8
+ 1969 20
= 2305 11
imp 340 2306
imp 2304 2307
all 2308
all 2309
spec 446 2020 525
spec 2310 20 2311
spec 2303 666 2312
spec 2297 663 2313
= 1979 0
+ 54 1284
= 2136 0
= 1284 1034
= 526 0
= 2136 1217
imp 2319 2320
imp 1216 2321
= 2137 11
imp 569 2323
imp 1221 2324
all 2325
spec 1231 1284 1232
spec 2326 1031 2327
spec 2322 1034 2328
mp 1214 2329 1279
+ 1342 1034
+ 1341 1033
= 2332 1033
+ 1346 1040
= 2334 1040
+ 1349 1044
= 2336 1044
imp 2335 2337
imp 671 2338
+ 1356 1051
= 2340 8
+ 1360 1055
= 2342 704
imp 2341 2343
imp 671 2344
all 2345
+ 1368 1063
= 2347 8
+ 1372 1067
= 2349 382
imp 2348 2350
imp 709 2351
all 2352
all 2353
spec 1815 1033 1816
spec 2354 1 2355
spec 2346 1033 2356
spec 2339 0 2357
mp 671 2358 771
+ 1032 1032
= 2360 1032
+ 1039 1039
= 2362 1039
+ 1401 1098
= 2364 1098
imp 2363 2365
imp 776 2366
+ 1050 1050
= 2368 8
+ 1409 1106
= 2370 791
imp 2369 2371
imp 776 2372
all 2373
+ 1062 1062
= 2375 8
+ 1418 1115
= 2377 382
imp 2376 2378
imp 796 2379
all 2380
all 2381
+ 1837 810
= 2383 382
imp 1685 2384
imp 796 2385
all 2386
all 2387
all 2388
spec 825 1032 826
spec 2389 1032 2390
spec 2382 54 2391
spec 2374 1032 2392
spec 2367 8 2393
mp 776 2394 832
+ 1142 1142
= 2396 1142
imp 1703 2397
imp 671 2398
+ 1149 1149
= 2400 704
imp 1709 2401
imp 671 2402
all 2403
+ 1157 1157
= 2405 382
imp 1716 2406
imp 709 2407
all 2408
all 2409
+ 1723 737
= 2411 382
imp 868 2412
imp 709 2413
all 2414
all 2415
all 2416
spec 753 660 765
spec 2417 660 2418
spec 2410 1 2419
spec 2404 660 2420
spec 2399 20 2421
mp 671 2422 771
mp 1701 2423 1756
mp 2361 2395 2424
mp 2333 2359 2425
= 526 1855
imp 340 2427
imp 1854 2428
= 549 11
imp 1222 2430
imp 1859 2431
all 2432
spec 1869 8 1870
spec 2433 1342 2434
spec 2429 1034 2435
mp 1475 2436 1899
mp 1213 2437 1331
subst 2319 2331 1034 2426 2438
mp 2318 2330 2439
subst 2317 1035 666 1212 2440
spec 448 1284 525
subst 2315 2316 666 2441 2442
mp 2291 2314 2443
mp 941 2444 1025
subst 2028 2219 656 2290 2445
subst 2028 656 2019 2218 2446
mp 2025 2026 2447
intro 2448
mp 1995 2023 2449
= 2001 1284
imp 2451 83
all 2452
imp 2453 83
imp 1974 2454
imp 541 2455
= 117 1
imp 2457 83
all 2458
imp 2459 83
= 123 1284
imp 2461 83
all 2462
imp 2463 83
imp 97 2464
imp 2460 2465
all 2466
= 1922 101
imp 2468 83
all 2469
imp 2470 83
= 1927 124
imp 2472 83
all 2473
imp 2474 83
imp 97 2475
imp 2471 2476
all 2477
all 2478
spec 133 8 525
spec 2479 1 2480
spec 2467 1979 2481
spec 2456 8 2482
mp 485 2483 525
mp 1967 2484 525
mp 1991 2450 2485
mp 1984 1985 2486
intro 2487
mp 1968 1978 2488
mp 553 1961 2489
intro 2490
imp 407 83
spec 584 20 585
mp 2492 2493 525
mp 106 2491 2494
intro 2495
mp 528 525 2496
= 117 8
imp 2498 83
all 2499
imp 2500 83
= 11 116
imp 2502 83
all 2503
imp 2504 83
imp 2505 1222
imp 2501 2506
spec 194 20 525
spec 2507 1 2508
imp 251 83
imp 200 83
imp 2511 501
spec 496 1 525
spec 2512 20 2513
+ 526 101
s 2515
+ 2516 0
= 2517 2515
imp 2518 83
all 2519
imp 2520 83
+ 1284 20
spec 161 2522 525
+ 20 101
+ 2524 54
+ 2525 0
= 2526 2515
imp 2527 83
all 2528
imp 2529 83
= 2517 2525
imp 2531 83
all 2532
imp 2533 83
+ 549 116
s 2535
+ 2536 0
+ 101 116
+ 2538 54
= 2537 2539
imp 2540 83
all 2541
imp 2542 83
+ 2539 0
= 2544 8
imp 2545 83
all 2546
imp 2547 83
= 2537 8
imp 2549 83
all 2550
imp 2551 83
imp 2548 2552
imp 2543 2553
+ 559 297
s 2555
+ 2556 0
= 2557 20
imp 2558 83
all 2559
imp 2560 83
= 2557 8
imp 2562 83
all 2563
imp 2564 83
imp 97 2565
imp 2561 2566
all 2567
+ 8 20
+ 2569 54
s 2522
spec 114 2571 525
spec 2568 2570 2572
spec 2554 2522 2573
+ 2571 1
= 2575 2570
spec 2532 1 525
+ 2516 1
= 2578 0
= 0 2525
= 2525 0
+ 1506 1031
+ 1505 1030
= 2583 655
+ 1510 1038
= 2585 682
+ 1513 1043
= 2587 687
imp 2586 2588
imp 671 2589
+ 1518 1049
= 2591 8
+ 1521 1054
= 2593 704
imp 2592 2594
imp 671 2595
all 2596
+ 1527 1061
= 2598 8
+ 1530 1066
= 2600 382
imp 2599 2601
imp 709 2602
all 2603
all 2604
+ 710 732
+ 2606 101
= 2607 8
+ 51 2606
+ 2609 737
= 2610 382
imp 2608 2611
imp 709 2612
all 2613
all 2614
all 2615
spec 753 1505 765
spec 2616 1030 2617
spec 2605 1 2618
spec 2597 655 2619
spec 2590 0 2620
mp 671 2621 771
+ 1546 1097
= 2623 782
imp 778 2624
imp 837 2625
+ 1553 1105
= 2627 791
imp 787 2628
imp 837 2629
all 2630
+ 1561 1114
= 2632 382
imp 798 2633
imp 856 2634
all 2635
all 2636
+ 55 732
+ 2638 737
= 2639 382
imp 808 2640
imp 856 2641
all 2642
all 2643
all 2644
spec 885 661 898
spec 2645 664 2646
spec 2637 54 2647
spec 2631 654 2648
spec 2626 8 2649
mp 837 2650 904
mp 774 2651 937
mp 2584 2622 2652
= 2569 1506
+ 659 1510
= 2524 2655
+ 2655 0
= 2525 2657
imp 1237 2658
imp 2656 2659
= 2538 8
= 2539 11
imp 1237 2662
imp 2661 2663
all 2664
+ 116 297
= 2666 8
+ 2666 20
= 2668 11
imp 340 2669
imp 2667 2670
all 2671
all 2672
spec 446 2569 525
spec 2673 54 2674
spec 2665 1506 2675
spec 2660 1031 2676
= 2524 0
= 2524 1762
imp 1222 2679
imp 1761 2680
= 2538 11
imp 1860 2682
imp 339 2683
all 2684
spec 1775 20 1776
spec 2685 1034 2686
spec 2681 663 2687
mp 1213 2688 1331
mp 941 2689 1025
subst 2678 1619 1506 1759 2690
mp 2654 2677 2691
= 836 0
+ 1031 1342
+ 1030 1341
= 2695 1030
+ 1038 1346
= 2697 1038
+ 1043 1349
= 2699 1043
imp 2698 2700
imp 671 2701
+ 1049 1356
= 2703 8
+ 1054 1360
= 2705 704
imp 2704 2706
imp 671 2707
all 2708
+ 1061 1368
= 2710 8
+ 1066 1372
= 2712 382
imp 2711 2713
imp 709 2714
all 2715
all 2716
spec 1086 1341 1087
spec 2717 1 2718
spec 2709 1030 2719
spec 2702 0 2720
mp 671 2721 771
+ 1097 1401
= 2723 1097
imp 1096 2724
imp 671 2725
+ 1105 1409
= 2727 704
imp 1104 2728
imp 671 2729
all 2730
+ 1114 1418
= 2732 382
imp 1113 2733
imp 709 2734
all 2735
all 2736
spec 2189 1032 2190
spec 2737 1 2738
spec 2731 664 2739
spec 2726 8 2740
mp 671 2741 771
mp 1094 2742 1210
mp 2696 2722 2743
= 836 1217
imp 1479 2745
imp 1216 2746
= 836 11
imp 1479 2748
imp 1221 2749
all 2750
spec 1231 1 1232
spec 2751 1031 2752
spec 2747 1342 2753
mp 1214 2754 1279
mp 1475 2755 1899
subst 2693 2694 1031 2744 2756
spec 448 1 525
subst 1237 836 1031 2757 2758
mp 1214 2692 2759
subst 2581 2582 656 2653 2760
refl 2570
law 2762
subst 2580 2570 656 2761 2763
= 2571 656
= 2516 1477
= 2578 1480
imp 1479 2767
imp 2766 2768
= 2536 8
+ 2536 1
= 2771 11
imp 1479 2772
imp 2770 2773
all 2774
= 2556 8
+ 2556 20
= 2777 11
imp 340 2778
imp 2776 2779
all 2780
all 2781
spec 446 2571 525
spec 2782 1 2783
spec 2775 656 2784
spec 2769 1342 2785
= 2516 0
+ 54 2522
+ 54 2515
= 2789 0
= 2522 1506
= 2515 0
= 2789 1217
imp 2792 2793
imp 1216 2794
= 2535 0
+ 54 2535
= 2797 11
imp 2796 2798
imp 1221 2799
all 2800
spec 1231 2522 1232
spec 2801 1031 2802
spec 2795 1506 2803
mp 1214 2804 1279
= 526 1281
= 2515 1762
imp 1222 2807
imp 2806 2808
= 2535 11
imp 1860 2810
imp 922 2811
all 2812
= 559 8
+ 559 20
= 2815 11
imp 340 2816
imp 2814 2817
all 2818
all 2819
spec 446 1284 525
spec 2820 20 2821
spec 2813 1034 2822
spec 2809 663 2823
mp 2318 2824 2439
mp 941 2825 1025
subst 2792 1619 1506 1759 2826
mp 2791 2805 2827
subst 2790 1507 656 1603 2828
spec 448 2522 525
subst 2787 2788 656 2829 2830
mp 2765 2786 2831
mp 1475 2832 1899
subst 2579 1343 656 1474 2833
subst 2579 656 2570 2764 2834
mp 2576 2577 2835
intro 2836
mp 2534 2574 2837
+ 2524 0
= 2839 526
imp 2840 83
all 2841
imp 2842 83
+ 2538 0
= 2844 549
imp 2845 83
all 2846
imp 2847 83
+ 549 8
= 2544 2849
imp 2850 83
all 2851
imp 2852 83
imp 200 2853
imp 2848 2854
+ 2666 0
= 2856 559
imp 2857 83
all 2858
imp 2859 83
+ 2668 0
+ 559 8
= 2861 2862
imp 2863 83
all 2864
imp 2865 83
imp 97 2866
imp 2860 2867
all 2868
+ 297 457
+ 2870 0
= 2871 101
imp 2872 83
all 2873
imp 2874 83
+ 2870 20
+ 2876 0
= 2877 124
imp 2878 83
all 2879
imp 2880 83
imp 97 2881
imp 2875 2882
all 2883
all 2884
spec 133 2569 525
spec 2885 1284 2886
spec 2869 54 2887
spec 2855 20 2888
= 2844 1284
imp 2890 83
all 2891
imp 2892 83
imp 2501 2893
imp 541 2894
spec 2467 20 2481
spec 2895 8 2896
mp 485 2897 525
mp 106 2898 525
mp 2843 2889 2899
mp 251 2900 525
mp 2530 2838 2901
mp 2521 2523 2902
intro 2903
mp 2510 2514 2904
mp 541 2509 2905
= 318 1
imp 2907 83
all 2908
imp 2909 83
imp 2910 83
= 296 8
imp 2912 83
all 2913
imp 2914 83
imp 2915 83
imp 2916 2505
spec 496 20 525
spec 2917 1 2918
= 196 1
imp 2920 83
all 2921
imp 2922 83
spec 161 1 525
= 196 208
imp 2925 83
all 2926
imp 2927 83
= 196 295
imp 2929 83
all 2930
imp 2931 83
imp 2915 200
imp 2932 2933
imp 97 200
imp 278 2935
all 2936
spec 114 54 525
spec 2937 148 2938
spec 2934 1 2939
= 1028 148
spec 2926 20 525
= 1194 0
= 0 208
= 1194 1217
imp 1222 2945
imp 1216 2946
+ 54 116
= 2948 11
imp 1860 2949
imp 1221 2950
all 2951
spec 1231 20 1232
spec 2952 1031 2953
spec 2947 663 2954
mp 1214 2955 1279
mp 941 2956 1025
subst 2943 2139 2032 2197 2957
spec 448 20 525
subst 950 1028 2032 2958 2959
refl 148
law 2961
subst 2944 148 2032 2960 2962
mp 1214 2955 2759
mp 941 2964 1025
subst 2943 2139 2032 2197 2965
subst 2943 2032 148 2963 2966
mp 2941 2942 2967
intro 2968
mp 2928 2940 2969
mp 2910 2970 525
mp 2923 2924 2971
intro 2972
mp 2911 2919 2973
mp 536 2906 2974
intro 2975
mp 106 2976 2494
intro 2977
mp 529 2497 2978
intro 2979
mp 532 548 2980
mp 40 525 2981
intro 2982
dne 2983
mp 407 525 2984
intro 2985
gen 2986
mp 519 525 2987
intro 2988
dne 2989
intro 2990
mp 520 525 525
intro 2992
intro 2993
mp 522 525 2994
intro 2995
dne 2996
mp 520 2991 2997
intro 2998
mp 514 525 525
intro 3000
intro 3001
mp 522 525 3002
intro 3003
dne 3004
mp 514 2999 3005
intro 3006
+ 502 0
= 3008 1
imp 3009 83
all 3010
imp 3011 83
imp 3012 83
+ 116 54
+ 3014 0
= 3015 8
imp 3016 83
all 3017
imp 3018 83
imp 3019 83
= 10 3014
imp 3021 83
all 3022
imp 3023 83
imp 3020 3024
spec 293 508 525
spec 3025 1 3026
= 196 3014
imp 3028 83
all 3029
imp 3030 83
imp 3019 200
imp 3031 3032
spec 2937 508 2938
spec 3033 1 3034
= 1028 508
spec 504 20 525
+ 651 54
+ 659 3038
+ 51 3039
= 0 502
= 502 0
+ 651 1
+ 659 3043
+ 51 3044
+ 450 54
+ 659 3046
+ 51 3047
+ 3045 3048
+ 3044 3047
= 3050 3039
+ 672 1
+ 450 3052
+ 3053 664
+ 672 54
+ 450 3055
= 3054 3056
+ 51 3053
+ 51 664
+ 3058 3059
+ 51 3056
= 3060 3061
imp 3057 3062
imp 671 3063
+ 691 1
+ 652 3065
+ 3066 678
= 3067 8
+ 51 3066
+ 3069 1097
= 3070 704
imp 3068 3071
imp 671 3072
all 3073
+ 710 1
+ 673 3075
+ 3076 697
= 3077 8
+ 51 3076
+ 3079 1105
= 3080 382
imp 3078 3081
imp 709 3082
all 3083
all 3084
+ 728 1
+ 692 3086
+ 3087 101
= 3088 8
+ 51 3087
+ 3090 737
= 3091 382
imp 3089 3092
imp 709 3093
all 3094
all 3095
all 3096
spec 753 3044 765
spec 3097 3047 3098
spec 3085 1 3099
spec 3074 3039 3100
spec 3064 0 3101
mp 671 3102 771
+ 3043 3046
= 3104 3038
+ 3052 653
= 3106 3055
+ 51 3052
+ 51 653
+ 3108 3109
+ 51 3055
= 3110 3111
imp 3107 3112
imp 671 3113
+ 3065 677
= 3115 8
+ 51 3065
+ 3117 841
= 3118 704
imp 3116 3119
imp 671 3120
all 3121
+ 3075 696
= 3123 8
+ 51 3075
+ 3125 850
= 3126 382
imp 3124 3127
imp 709 3128
all 3129
all 3130
+ 3086 101
= 3132 8
+ 51 3086
+ 3134 737
= 3135 382
imp 3133 3136
imp 709 3137
all 3138
all 3139
all 3140
spec 753 3043 765
spec 3141 3046 3142
spec 3131 1 3143
spec 3122 3038 3144
spec 3114 8 3145
mp 671 3146 771
+ 55 1
+ 3148 907
+ 55 54
= 3149 3150
imp 776 3151
imp 837 3152
= 3149 791
imp 912 3154
imp 837 3155
all 3156
= 3149 382
imp 912 3158
imp 856 3159
all 3160
all 3161
+ 3148 737
= 3163 382
imp 922 3164
imp 856 3165
all 3166
all 3167
all 3168
spec 885 1 898
spec 3169 54 3170
spec 3162 54 3171
spec 3157 54 3172
spec 3153 20 3173
mp 837 3174 904
mp 776 3175 832
mp 3105 3147 3176
mp 3051 3103 3177
= 54 3048
= 20 3045
+ 659 3053
= 101 3181
+ 3181 0
= 502 3183
imp 1237 3184
imp 3182 3185
= 3014 11
imp 1237 3187
imp 949 3188
all 3189
spec 961 54 962
spec 3190 3045 3191
spec 3186 3048 3192
= 0 3181
= 3181 0
+ 1 3044
+ 1 3053
= 3197 5
= 3053 0
+ 1 3043
+ 1 3052
= 3201 5
= 3052 0
= 3052 2
refl 3043
law 3205
subst 3204 651 20 997 3206
subst 3203 977 20 979 3207
refl 3200
law 3209
subst 3202 3043 20 3208 3210
+ 0 3052
= 3053 3212
refl 3044
law 3214
subst 3213 659 1 1008 3215
subst 3199 3200 526 3211 3216
subst 3199 526 20 968 3217
refl 3196
law 3219
subst 3198 3044 20 3218 3220
+ 0 3053
= 3181 3222
refl 3045
law 3224
subst 3223 51 1 1019 3225
subst 3195 3196 526 3221 3226
subst 3195 526 20 968 3227
subst 3194 3045 20 3228 3225
mp 3180 3193 3229
= 54 3047
spec 1240 3047 1242
= 54 3046
spec 1246 3046 1252
spec 1256 54 1262
mp 1264 3235 1275
mp 3233 3234 3236
mp 3231 3232 3237
mp 3179 3230 3238
subst 3042 3049 3040 3178 3239
refl 508
law 3241
subst 3041 508 3040 3240 3242
+ 3048 3045
+ 3047 3044
= 3245 3039
+ 664 3053
= 3247 3056
+ 3059 3058
= 3249 3061
imp 3248 3250
imp 671 3251
+ 678 3066
= 3253 8
+ 1097 3069
= 3255 704
imp 3254 3256
imp 671 3257
all 3258
+ 697 3076
= 3260 8
+ 1105 3079
= 3262 382
imp 3261 3263
imp 709 3264
all 3265
all 3266
+ 716 101
= 3268 8
+ 1114 737
= 3270 382
imp 3269 3271
imp 709 3272
all 3273
all 3274
all 3275
spec 753 3047 765
spec 3276 3044 3277
spec 3267 1 3278
spec 3259 3039 3279
spec 3252 0 3280
mp 671 3281 771
+ 3046 3043
= 3283 3038
+ 653 3052
= 3285 3055
+ 3109 3108
= 3287 3111
imp 3286 3288
imp 671 3289
+ 677 3065
= 3291 8
+ 841 3117
= 3293 704
imp 3292 3294
imp 671 3295
all 3296
+ 696 3075
= 3298 8
+ 850 3125
= 3300 382
imp 3299 3301
imp 709 3302
all 3303
all 3304
+ 715 101
= 3306 8
+ 860 737
= 3308 382
imp 3307 3309
imp 709 3310
all 3311
all 3312
all 3313
spec 753 3046 765
spec 3314 3043 3315
spec 3305 1 3316
spec 3297 3038 3317
spec 3290 8 3318
mp 671 3319 771
+ 907 3148
= 3321 3150
imp 837 3322
imp 776 3323
= 3321 791
imp 1184 3325
imp 776 3326
all 3327
= 3321 382
imp 1184 3329
imp 796 3330
all 3331
all 3332
+ 907 810
= 3334 382
imp 1195 3335
imp 796 3336
all 3337
all 3338
all 3339
spec 825 54 826
spec 3340 1 3341
spec 3333 54 3342
spec 3328 54 3343
spec 3324 20 3344
mp 776 3345 832
mp 837 3346 904
mp 3284 3320 3347
mp 3246 3282 3348
+ 1030 0
= 1194 3350
imp 1222 3351
imp 1236 3352
spec 2952 3048 2953
spec 3353 3045 3354
+ 450 1
+ 659 3356
+ 51 3357
+ 3048 3358
+ 3047 3357
= 3360 3047
+ 51 1032
+ 3059 3362
= 3363 3059
imp 1094 3364
imp 671 3365
= 1095 8
= 2723 704
imp 3367 3368
imp 671 3369
all 3370
= 2727 382
imp 1104 3372
imp 709 3373
all 3374
all 3375
spec 3276 3357 3277
spec 3376 1 3377
spec 3371 3047 3378
spec 3366 0 3379
mp 671 3380 771
+ 3046 3356
= 3382 3046
+ 51 660
+ 3109 3384
= 3385 3109
imp 1139 3386
imp 671 3387
= 1140 8
= 1143 704
imp 3389 3390
imp 671 3391
all 3392
= 1150 382
imp 1148 3394
imp 709 3395
all 3396
all 3397
spec 3314 3356 3315
spec 3398 1 3399
spec 3393 3046 3400
spec 3388 8 3401
mp 671 3402 771
spec 1183 20 1206
mp 671 3404 771
mp 837 3405 904
mp 3383 3403 3406
mp 3361 3381 3407
= 1 3358
= 836 3350
imp 1479 3410
imp 1236 3411
spec 2751 3048 2752
spec 3412 3358 3413
mp 3179 3414 3238
= 1 3357
spec 1876 3357 1877
= 1 3356
spec 1881 3356 1882
spec 1886 1 1887
mp 1889 3420 1895
mp 3418 3419 3421
mp 3416 3417 3422
mp 3409 3415 3423
subst 2693 3359 3048 3408 3424
subst 1237 836 3048 3425 2758
mp 3179 3355 3426
mp 3180 3427 3229
subst 2943 3244 3040 3349 3428
subst 2943 3040 508 3243 3429
mp 3036 3037 3430
intro 3431
mp 506 3035 3432
mp 3012 3433 525
mp 2923 2924 3434
intro 3435
mp 3013 3027 3436
mp 506 525 3437
mp 523 3007 3438
intro 3439
imp 524 83
imp 510 3441
mp 524 525 525
intro 3443
intro 3444
mp 3442 525 3445
intro 3446
dne 3447
mp 524 3440 3448
intro 3449
mp 510 525 525
intro 3451
intro 3452
mp 3442 525 3453
intro 3454
dne 3455
mp 510 3450 3456
intro 3457
imp 509 1889
+ 515 1
= 3460 1
imp 3461 83
all 3462
imp 3463 83
imp 3464 83
imp 506 3465
imp 3466 83
imp 506 3467
imp 3468 83
imp 3459 3469
imp 3470 83
imp 3442 83
= 502 1
imp 3473 246
= 149 3014
imp 3475 83
all 3476
imp 3477 83
* 3014 0
+ 3479 20
= 3480 1
imp 3481 83
all 3482
imp 3483 83
imp 3484 83
imp 3478 3485
imp 3486 83
imp 3031 3487
imp 3488 83
imp 3474 3489
imp 3490 83
imp 3473 171
+ 3479 8
= 3493 1
imp 3494 83
all 3495
imp 3496 83
imp 3497 83
imp 3024 3498
imp 3499 83
imp 3031 3500
imp 3501 83
imp 3492 3502
imp 3503 83
imp 3504 93
imp 3491 3505
= 3014 1
imp 3507 246
+ 297 54
= 196 3509
imp 3510 83
all 3511
imp 3512 83
= 149 3509
imp 3514 83
all 3515
imp 3516 83
* 3509 0
+ 3518 20
= 3519 1
imp 3520 83
all 3521
imp 3522 83
imp 3523 83
imp 3517 3524
imp 3525 83
imp 3513 3526
imp 3527 83
imp 3508 3528
imp 3529 83
imp 3507 171
= 10 3509
imp 3532 83
all 3533
imp 3534 83
+ 3518 8
= 3536 1
imp 3537 83
all 3538
imp 3539 83
imp 3540 83
imp 3535 3541
imp 3542 83
imp 3513 3543
imp 3544 83
imp 3531 3545
imp 3546 83
imp 3547 93
imp 3530 3548
all 3549
= 408 1
imp 3551 83
all 3552
imp 3553 83
imp 3554 83
imp 407 3555
imp 3556 83
imp 251 3557
imp 3558 83
imp 247 3559
imp 3560 83
imp 245 171
= 355 1
imp 3563 83
all 3564
imp 3565 83
imp 3566 83
imp 230 3567
imp 3568 83
imp 251 3569
imp 3570 83
imp 3562 3571
imp 3572 83
imp 3573 93
imp 3561 3574
all 3575
all 3576
spec 424 1 525
spec 3577 508 3578
spec 3550 0 3579
spec 3506 1 3580
mp 3472 3581 525
intro 1895
mp 3459 525 3583
mp 506 525 525
* 508 1
+ 3586 1
= 3587 1
spec 3462 1 525
* 502 1
+ 3590 1
= 3591 0
= 3591 2
= 3590 0
* 1028 1
mul0 1028
law 3596
* 0 1
= 3590 3598
+ 0 101
= 102 3600
spec 18 20 525
spec 3601 54 3602
refl 3586
law 3604
subst 3599 508 1028 3603 3605
subst 3594 3595 1 3597 3606
refl 3587
law 3608
subst 3593 3586 1 3607 3609
subst 3592 670 1 985 3610
mp 3588 3589 3611
intro 3612
mp 3464 3585 3613
intro 3614
intro 3615
mp 3468 3584 3616
intro 3617
mp 3471 3582 3618
intro 3619
mp 507 3458 3620
intro 3621
imp 3504 171
spec 438 508 525
spec 3623 0 3624
mp 3472 3625 525
mp 171 3622 3626
intro 3627
imp 3504 501
imp 436 501
all 3630
spec 400 1 525
spec 3631 508 3632
spec 3629 0 3633
mp 3472 3634 525
mp 501 3628 3635
intro 3636
intro 3637
intro 3638
gen 3639
gen 3640
gen 3641
intro 3642
imp 184 83
spec 293 0 525
spec 292 8 3645
mp 3644 3646 525
mp 166 525 3647
intro 3648
dne 3649
intro 3650
gen 3651
gen 3652
mp 497 3643 3653
intro 3654
mp 481 525 525
intro 3656
intro 3657
mp 488 525 3658
intro 3659
dne 3660
spec 91 8 525
mp 480 3661 3662
= 0 1284
spec 6 0 525
refl 5
law 3666
subst 3664 5 0 3665 3667
subst 93 5 8 3663 3668
intro 3669
gen 3670
gen 3671
mp 493 3655 3672
intro 3673
* 729 8
+ 3675 297
* 457 8
+ 3677 116
+ 3676 3678
= 3679 0
* 458 0
+ 3681 460
+ 729 457
* 3683 8
+ 297 116
+ 3684 3685
= 3686 0
+ 70 460
+ 137 3685
+ 137 0
= 3689 3690
refl 3688
law 3692
subst 3691 460 8 525 3693
+ 64 3685
= 3686 3695
refl 3682
law 3697
subst 3696 458 20 525 3698
subst 3687 3688 382 3694 3699
* 0 297
* 0 457
+ 3702 2538
+ 3701 3703
= 0 3686
+ 3701 3702
+ 3706 2538
* 8 457
* 8 729
+ 3708 3709
+ 3710 0
+ 3709 0
+ 3708 3712
= 3711 3713
* 20 729
+ 3715 8
+ 3716 0
+ 3715 11
= 3717 3718
all 3719
spec 26 3701 525
spec 3720 3702 3721
spec 3714 2538 3722
+ 3706 460
+ 3710 3685
= 3725 3711
+ 0 297
= 1922 3727
spec 18 116 525
spec 3728 101 3729
refl 3724
law 3731
subst 3726 460 2538 3730 3732
+ 0 3685
= 3686 3734
= 3684 0
* 2870 0
+ 457 729
* 3738 8
= 3739 0
+ 464 462
+ 3677 3675
= 3742 0
+ 3701 462
+ 3708 3675
+ 3708 0
= 3745 3746
* 729 0
* 0 729
= 3748 3749
spec 66 457 525
spec 3750 0 3751
refl 3744
law 3753
subst 3747 462 3702 3752 3754
+ 0 3675
= 3742 3756
= 462 3702
spec 66 297 525
spec 3758 0 3759
refl 3741
law 3761
subst 3757 464 3701 3760 3762
subst 3743 3744 3706 3755 3763
* 3738 0
+ 462 3748
= 3765 3766
+ 729 8
* 3768 0
+ 3748 59
= 3769 3770
all 3771
spec 80 297 525
spec 3772 457 3773
spec 3767 0 3774
subst 3740 3741 3706 3764 3775
= 3684 64
+ 729 0
+ 0 729
= 3778 3779
spec 18 457 525
spec 3780 297 3781
refl 3681
law 3783
subst 3777 458 2870 3782 3784
subst 3736 3737 3706 3776 3785
subst 3735 3681 3706 3786 3698
subst 3687 3724 3707 3733 3787
subst 3687 3707 3704 3723 3788
subst 3705 3682 3704 3789 3698
+ 3702 116
+ 3701 101
+ 3791 3792
+ 3709 297
+ 3708 116
+ 3794 3795
= 3796 0
+ 3701 2538
+ 3702 3798
+ 3709 3746
= 3800 3713
v n8
* 20 3802
+ 3803 11
+ 3803 0
+ 8 3805
= 3804 3806
all 3807
spec 37 3702 525
spec 3808 3701 3809
spec 3801 2538 3810
+ 116 3792
+ 3702 3812
+ 297 3795
+ 3709 3814
= 3815 3712
= 3814 0
+ 3701 460
+ 3708 3685
= 3819 3746
refl 3818
law 3821
subst 3820 460 2538 3730 3822
+ 297 3746
+ 3708 1922
= 3824 3825
+ 457 11
+ 8 1936
= 3827 3828
all 3829
spec 37 116 525
spec 3830 3701 3831
spec 3826 101 3832
subst 3817 3818 3798 3823 3833
refl 3813
law 3835
subst 3816 3812 3798 3834 3836
+ 3794 0
+ 3709 1922
= 3838 3839
+ 3803 8
+ 3841 0
= 3842 3804
all 3843
spec 26 3702 525
spec 3844 116 3845
spec 3840 3792 3846
subst 3797 3813 3799 3837 3847
subst 3797 3799 3704 3811 3848
+ 3791 465
+ 3794 3678
= 3851 3838
+ 0 116
= 3678 3853
refl 465
law 3855
subst 3854 464 3701 3760 3856
refl 3850
law 3858
subst 3852 465 3792 3857 3859
+ 0 3678
= 3679 3861
= 3676 3727
refl 463
law 3864
subst 3863 462 3702 3752 3865
refl 466
law 3867
subst 3862 463 3791 3866 3868
subst 3680 3850 3793 3860 3869
subst 3680 3793 3704 3849 3870
subst 3680 3704 3682 3790 3871
subst 3680 3682 382 3700 3872
intro 3873
intro 3874
gen 3875
gen 3876
gen 3877
gen 3878
gen 3879
gen 3880
gen 3881
mp 476 3674 3882
intro 3883
+ 652 8
= 0 3885
= 3885 0
= 3885 16
refl 451
law 3889
subst 3888 450 1 1304 3890
subst 3887 5 0 3665 3891
subst 3886 451 0 3892 3890
subst 340 0 451 3893 525
intro 3894
gen 3895
gen 3896
gen 3897
mp 456 3884 3898
intro 3899
= 9 0
+ 0 54
spec 18 0 525
spec 17 54 3903
+ 8 54
= 0 3905
= 3905 0
s 2
s 1290
= 3909 173
add0 0
law 3911
refl 3908
law 3913
subst 3910 2 0 3912 3914
addS 0 1
law 3916
subst 3907 3908 173 3915 3917
refl 3902
law 3919
subst 3906 3902 173 3918 3920
subst 3901 3902 196 3904 3921
gen 3922
mp 449 3900 3923
intro 3924
= 460 0
= 2524 28
refl 2569
law 3928
subst 3927 20 0 525 3929
= 460 3600
refl 440
law 3932
subst 3931 101 8 525 3933
subst 3926 2569 11 3930 3934
intro 3935
intro 3936
gen 3937
gen 3938
gen 3939
gen 3940
mp 447 3925 3941
intro 3942
imp 246 1889
+ 70 1
= 3945 1
imp 3946 83
all 3947
imp 3948 83
imp 3949 83
imp 278 3950
imp 3951 83
imp 278 3952
imp 3953 83
imp 3944 3954
imp 3955 83
= 101 1
imp 3957 246
= 196 116
imp 3959 83
all 3960
imp 3961 83
= 149 116
imp 3963 83
all 3964
imp 3965 83
* 116 0
+ 3967 20
= 3968 1
imp 3969 83
all 3970
imp 3971 83
imp 3972 83
imp 3966 3973
imp 3974 83
imp 3962 3975
imp 3976 83
imp 3958 3977
imp 3978 83
imp 3957 171
+ 3967 8
= 3981 1
imp 3982 83
all 3983
imp 3984 83
imp 3985 83
imp 255 3986
imp 3987 83
imp 3962 3988
imp 3989 83
imp 3980 3990
imp 3991 83
imp 3992 93
imp 3979 3993
all 3994
spec 3577 8 3578
spec 3995 0 3996
spec 3575 1 3997
mp 436 3998 525
mp 3944 525 3583
mp 278 525 525
* 8 1
+ 4002 1
= 4003 1
spec 3947 1 525
* 20 1
+ 4006 1
= 4007 0
= 4007 2
mul0 8
law 4010
refl 4003
law 4012
subst 4009 4002 1 4011 4013
subst 4008 670 1 985 4014
mp 4004 4005 4015
intro 4016
mp 3949 4001 4017
intro 4018
intro 4019
mp 3953 4000 4020
intro 4021
mp 3956 3999 4022
intro 4023
gen 4024
gen 4025
mp 439 3943 4026
intro 4027
imp 245 83
= 318 116
imp 4030 83
all 4031
imp 4032 83
imp 4033 410
imp 4034 83
= 3968 297
imp 4036 83
all 4037
imp 4038 83
imp 4039 83
imp 3966 4040
imp 4041 83
= 101 20
imp 322 4037
imp 4044 83
imp 4043 83
imp 93 4046
= 296 297
imp 4048 83
all 4049
imp 4050 83
+ 333 101
= 4052 297
imp 4053 83
imp 4051 4054
imp 4055 83
+ 298 0
= 4057 457
imp 4058 83
all 4059
imp 4060 83
* 297 20
+ 4062 116
= 4063 457
imp 4064 83
imp 4061 4065
imp 4066 83
= 10 457
imp 4068 83
all 4069
imp 4070 83
* 297 8
+ 4072 0
= 4073 457
imp 4074 83
imp 4071 4075
imp 4076 83
imp 1860 83
imp 40 4078
imp 4079 83
imp 4077 4080
imp 4067 4081
s 457
+ 4083 0
= 4084 729
imp 4085 83
all 4086
imp 4087 83
* 457 101
+ 4089 297
= 4090 729
imp 4091 83
imp 4088 4092
imp 4093 83
= 10 729
imp 4095 83
all 4096
imp 4097 83
+ 3677 0
= 4099 729
imp 4100 83
imp 4098 4101
imp 4102 83
= 297 0
imp 4104 83
imp 339 4105
imp 4106 83
imp 4103 4107
imp 4094 4108
all 4109
= 318 3802
imp 4111 83
all 4112
imp 4113 83
* 729 116
+ 4115 20
= 4116 3802
imp 4117 83
imp 4114 4118
imp 4119 83
= 10 3802
imp 4121 83
all 4122
imp 4123 83
+ 3675 0
= 4125 3802
imp 4126 83
imp 4124 4127
imp 4128 83
imp 949 341
imp 4130 83
imp 4129 4131
imp 4120 4132
all 4133
all 4134
v n9
= 318 4136
imp 4137 83
all 4138
imp 4139 83
* 3802 101
+ 4141 20
= 4142 4136
imp 4143 83
imp 4140 4144
imp 4145 83
= 10 4136
imp 4147 83
all 4148
imp 4149 83
* 3802 8
+ 4151 0
= 4152 4136
imp 4153 83
imp 4150 4154
imp 4155 83
imp 4156 343
imp 4146 4157
all 4158
all 4159
all 4160
v n10
= 324 4162
imp 4163 83
imp 322 4164
imp 4165 83
= 334 4162
imp 4167 83
imp 332 4168
imp 4169 83
imp 4170 343
imp 4166 4171
all 4172
all 4173
all 4174
all 4175
spec 350 297 525
spec 4176 116 4177
spec 4161 8 4178
spec 4135 101 4179
spec 4110 0 4180
spec 4082 20 4181
mp 4056 4182 525
mp 4045 4183 525
mp 4043 525 525
intro 4185
intro 4186
mp 4047 4184 4187
intro 4188
dne 4189
intro 4190
mp 322 525 525
mp 4036 4192 525
intro 4193
mp 4045 4191 4194
mp 4043 525 4195
intro 4196
gen 4197
mp 4038 525 4198
intro 4199
dne 4200
intro 4201
mp 4039 525 525
intro 4203
intro 4204
mp 4041 525 4205
intro 4206
dne 4207
mp 4039 4202 4208
intro 4209
mp 3966 525 525
intro 4211
intro 4212
mp 4041 525 4213
intro 4214
dne 4215
mp 3966 4210 4216
intro 4217
= 8 116
imp 3957 4219
imp 3962 4042
imp 4221 83
imp 4220 4222
mp 4221 525 525
intro 4224
intro 4225
mp 4223 525 4226
intro 4227
dne 4228
= 1 101
imp 4230 83
= 5 116
imp 4232 83
all 4233
imp 4234 83
imp 1479 83
imp 4236 200
imp 91 4237
spec 190 1 525
spec 4238 101 4239
spec 91 101 525
mp 4235 4240 4241
subst 171 1 101 525 1895
mp 3957 525 4243
intro 4244
mp 4231 4242 4245
mp 3962 4229 4246
mp 4042 4218 4247
intro 4248
mp 4033 525 525
mp 409 4250 525
intro 4251
mp 4035 4249 4252
mp 40 525 4253
intro 4254
gen 4255
mp 411 525 4256
intro 4257
dne 4258
intro 4259
mp 412 525 525
intro 4261
intro 4262
mp 414 525 4263
intro 4264
dne 4265
mp 412 4260 4266
intro 4267
mp 407 525 525
intro 4269
intro 4270
mp 414 525 4271
intro 4272
dne 4273
mp 407 4268 4274
intro 4275
mp 416 525 525
intro 4277
intro 4278
mp 418 525 4279
intro 4280
dne 4281
= 1 20
imp 4283 83
spec 4238 20 4239
spec 91 20 525
mp 536 4285 4286
subst 171 1 20 525 1895
mp 245 525 4288
intro 4289
mp 4284 4287 4290
mp 251 4282 4291
mp 415 4276 4292
mp 93 525 4293
intro 4294
mp 353 525 525
intro 4296
intro 4297
mp 365 525 4298
intro 4299
dne 4300
mp 245 4301 525
refl 0
law 4303
subst 490 0 101 4302 4304
mp 403 525 525
intro 4306
intro 4307
mp 418 525 4308
intro 4309
dne 4310
mp 245 4311 525
subst 340 101 0 4305 4312
mp 93 525 4313
intro 4314
mp 4029 4295 4315
intro 4316
dne 4317
intro 4318
intro 4319
gen 4320
gen 4321
gen 4322
gen 4323
mp 425 4028 4324
intro 4325
= 3690 116
imp 4327 83
imp 255 4328
imp 4329 83
imp 4330 83
all 4331
imp 4332 83
imp 251 4333
imp 4334 83
imp 3562 4335
imp 4336 83
imp 4337 83
all 4338
= 231 297
imp 4340 83
imp 230 4341
imp 4342 83
imp 4343 83
all 4344
imp 4345 83
imp 278 4346
imp 4347 83
imp 274 4348
imp 4349 83
imp 4350 83
all 4351
imp 4352 83
spec 286 20 525
spec 4353 8 4354
= 28 116
imp 4356 83
all 4357
imp 4358 83
+ 8 70
= 4360 101
spec 4357 70 525
+ 20 137
= 4363 0
= 136 297
imp 4365 83
imp 332 4366
imp 4367 83
imp 4368 83
all 4369
imp 4370 83
imp 3962 4371
imp 4372 83
imp 3958 4373
imp 4374 83
= 0 116
imp 3957 4376
= 3981 297
imp 4378 83
all 4379
imp 4380 83
imp 4381 83
imp 255 4382
imp 4383 83
imp 3962 4384
imp 4385 83
imp 4377 4386
imp 4387 83
imp 4388 4327
imp 4375 4389
= 116 1
imp 4391 246
= 196 297
imp 4393 83
all 4394
imp 4395 83
+ 4062 0
= 4397 457
imp 4398 83
imp 4071 4399
imp 4400 83
imp 4401 83
all 4402
imp 4403 83
imp 4396 4404
imp 4405 83
imp 4392 4406
imp 4407 83
= 0 297
imp 4391 4409
+ 464 8
= 4411 457
imp 4412 83
all 4413
imp 4414 83
imp 4415 83
imp 332 4416
imp 4417 83
imp 4396 4418
imp 4419 83
imp 4410 4420
imp 4421 83
imp 4422 335
imp 4408 4423
all 4424
= 257 729
imp 4426 83
imp 255 4427
imp 4428 83
imp 4429 83
all 4430
imp 4431 83
imp 251 4432
imp 4433 83
imp 247 4434
imp 4435 83
= 0 457
imp 245 4437
= 355 729
imp 4439 83
all 4440
imp 4441 83
imp 4442 83
imp 230 4443
imp 4444 83
imp 251 4445
imp 4446 83
imp 4438 4447
imp 4448 83
= 231 457
imp 4449 4450
imp 4436 4451
all 4452
all 4453
spec 378 101 525
spec 4454 20 4455
spec 4425 0 4456
spec 4390 8 4457
mp 4337 4458 525
mp 419 4459 525
* 0 20
+ 4461 8
+ 137 20
= 0 4463
= 4463 45
* 0 101
= 354 4466
spec 66 20 525
spec 4467 0 4468
refl 382
law 4470
subst 4465 70 4461 4469 4471
subst 4464 382 4462 4472 4471
+ 8 4461
= 28 45
spec 18 8 525
spec 4475 4461 4476
= 4363 28
refl 4360
law 4479
subst 4478 70 4461 4469 4480
subst 4364 4474 4462 4477 4481
subst 4364 4462 382 4473 4482
subst 4364 382 101 4460 4483
mp 4361 4362 4484
intro 4485
mp 4359 525 4486
intro 4487
gen 4488
mp 4339 4355 4489
intro 4490
dne 4491
intro 4492
gen 4493
gen 4494
gen 4495
mp 401 4326 4496
intro 4497
imp 3957 245
+ 323 0
= 4500 297
imp 4501 83
imp 332 4502
imp 4503 83
imp 4504 83
all 4505
imp 4506 83
imp 3962 4507
imp 4508 83
imp 4499 4509
imp 4510 83
imp 4388 261
imp 4511 4512
imp 3962 4513
imp 4422 338
imp 4408 4515
imp 4396 4516
all 4517
imp 4450 83
imp 230 4519
imp 4520 83
imp 4449 4521
imp 4436 4522
imp 251 4523
all 4524
all 4525
spec 372 101 525
spec 4526 20 4527
spec 4518 8 4528
spec 4514 0 4529
mp 251 4530 4291
mp 268 4531 525
mp 366 4532 525
mp 232 525 525
intro 4534
intro 4535
mp 234 4533 4536
intro 4537
dne 4538
mp 232 525 4539
intro 4540
+ 256 8
= 4542 0
= 4542 16
= 256 0
= 256 4461
refl 69
law 4547
subst 4546 20 1 525 4548
subst 4545 659 1 1008 4549
refl 231
law 4551
subst 4544 69 1 4550 4552
subst 4543 5 0 3665 4553
subst 4543 0 101 4302 4554
mp 232 525 4555
intro 4556
mp 4029 4541 4557
intro 4558
dne 4559
intro 4560
intro 4561
gen 4562
gen 4563
gen 4564
gen 4565
mp 379 4498 4566
intro 4567
mp 265 525 525
intro 4569
intro 4570
mp 267 525 4571
intro 4572
dne 4573
mp 251 4574 525
= 4542 116
imp 4576 83
imp 3966 4577
imp 4578 83
* 297 116
+ 4580 0
= 4581 457
imp 4582 83
imp 4071 4583
imp 4584 83
= 8 20
imp 4586 83
imp 1222 4587
= 149 297
imp 4589 83
all 4590
imp 4591 83
+ 323 8
= 4593 297
imp 4594 83
imp 4592 4595
imp 4596 83
= 318 457
imp 4598 83
all 4599
imp 4600 83
+ 4580 20
= 4602 457
imp 4603 83
imp 4601 4604
imp 4605 83
imp 4077 4131
imp 4606 4607
= 296 729
imp 4609 83
all 4610
imp 4611 83
* 457 297
+ 4613 101
= 4614 729
imp 4615 83
imp 4612 4616
imp 4617 83
imp 1222 83
imp 955 4619
imp 4620 83
imp 4103 4621
imp 4618 4622
all 4623
* 729 457
+ 4625 20
= 4626 3802
imp 4627 83
imp 4114 4628
imp 4629 83
= 457 8
imp 4631 341
imp 4632 83
imp 4129 4633
imp 4630 4634
all 4635
all 4636
spec 4161 101 4178
spec 4637 8 4638
spec 4624 0 4639
spec 4608 20 4640
mp 4597 4641 525
mp 4045 4642 525
mp 4586 525 525
intro 4644
intro 4645
mp 4588 4643 4646
intro 4647
dne 4648
subst 4585 8 20 4649 525
intro 4650
mp 4045 4651 4194
mp 328 525 4652
intro 4653
gen 4654
mp 4038 525 4655
intro 4656
dne 4657
intro 4658
mp 4039 4659 4208
intro 4660
mp 3966 4661 4216
intro 4662
mp 3962 4229 525
mp 4042 4663 4664
intro 4665
mp 258 525 525
intro 4667
intro 4668
mp 260 525 4669
intro 4670
dne 4671
mp 258 4666 4672
intro 4673
mp 255 525 525
intro 4675
intro 4676
mp 260 525 4677
intro 4678
dne 4679
mp 255 4674 4680
intro 4681
mp 261 4682 525
mp 4579 525 4683
intro 4684
gen 4685
mp 263 4575 4686
intro 4687
dne 4688
intro 4689
intro 4690
intro 4691
gen 4692
gen 4693
gen 4694
gen 4695
mp 373 4568 4696
intro 4697
= 297 173
imp 4699 83
all 4700
spec 201 116 525
spec 2934 116 2939
imp 91 206
spec 155 1 525
spec 4704 20 4705
mp 536 4706 4286
mp 2928 4703 4707
intro 4192
intro 4709
mp 327 525 4710
intro 4711
dne 4712
mp 322 4708 4713
mp 4396 4702 4714
= 116 20
imp 339 83
imp 4716 4717
imp 4718 83
= 296 9
imp 4720 83
all 4721
imp 4722 83
* 173 116
+ 4724 101
= 4725 457
imp 4726 83
imp 4723 4727
imp 4728 83
* 173 20
+ 4730 8
= 4731 457
imp 4732 83
imp 153 4733
imp 4734 83
= 102 297
imp 4736 83
all 4737
imp 4738 83
= 1936 8
imp 4740 83
all 4741
imp 4742 83
= 11 457
imp 4744 83
all 4745
imp 4746 83
imp 4747 4104
imp 4743 4748
spec 194 116 525
spec 4749 20 4750
= 318 148
imp 4752 83
all 4753
imp 4754 83
* 9 101
+ 4756 20
= 4757 729
+ 58 116
= 4759 729
imp 4760 2505
imp 4758 4761
imp 4755 4762
= 296 208
imp 4764 83
all 4765
imp 4766 83
* 148 8
+ 4768 101
= 4769 3802
* 148 0
+ 4771 297
= 4772 3802
imp 4773 184
imp 4770 4774
imp 4767 4775
all 4776
= 4057 295
imp 4778 83
all 4779
imp 4780 83
* 208 8
+ 4782 116
= 4783 4136
+ 213 20
= 4785 4136
imp 4786 184
imp 4784 4787
imp 4781 4788
all 4789
all 4790
= 304 4162
= 307 4162
imp 4793 184
imp 4792 4794
imp 302 4795
all 4796
all 4797
all 4798
v n11
= 304 4800
= 307 4800
imp 4802 184
imp 4801 4803
imp 302 4804
all 4805
all 4806
all 4807
all 4808
spec 316 457 525
spec 4809 0 4810
spec 4799 8 4811
spec 4791 101 4812
spec 4777 20 4813
spec 4763 116 4814
mp 153 4815 525
mp 4732 4816 525
mp 4726 4817 525
mp 2471 4751 4818
= 4057 148
imp 4820 83
all 4821
imp 4822 83
* 9 297
+ 4824 116
= 4825 729
+ 58 20
= 4827 729
imp 4828 4747
imp 4826 4829
imp 4823 4830
= 4084 208
imp 4832 83
all 4833
imp 4834 83
+ 4768 297
= 4836 3802
+ 4771 101
= 4838 3802
imp 4839 184
imp 4837 4840
imp 4835 4841
all 4842
s 729
+ 4844 0
= 4845 295
imp 4846 83
all 4847
imp 4848 83
+ 4782 457
= 4850 4136
imp 4851 4787
imp 4849 4852
all 4853
all 4854
spec 4799 101 4811
spec 4855 8 4856
spec 4843 116 4857
spec 4831 20 4858
mp 4723 4859 525
mp 4726 4860 525
mp 4732 4861 525
mp 4739 4819 4862
mp 4716 525 4863
+ 4724 8
= 4725 4865
= 3853 45
imp 4867 4716
= 3727 16
imp 4869 955
all 4870
spec 49 101 525
spec 4871 8 4872
spec 4868 4724 4873
= 4825 0
= 729 0
= 4757 4827
refl 116
law 4878
subst 4409 116 20 4863 4879
refl 4731
law 4881
subst 4877 20 116 4880 4882
= 0 4757
subst 4884 4731 457 525 4882
subst 4876 4731 4865 4883 4885
subst 4875 457 4865 4886 525
mp 4866 4874 4887
mp 339 4864 4888
intro 4889
intro 4890
mp 4732 525 525
intro 4892
intro 4893
mp 4734 525 4894
intro 4895
dne 4896
mp 4732 4891 4897
intro 4898
mp 153 525 525
intro 4900
intro 4901
mp 4734 525 4902
intro 4903
dne 4904
mp 153 4899 4905
intro 4906
+ 4466 20
= 4908 729
imp 4909 83
imp 582 4910
imp 4911 83
subst 4912 297 173 525 525
mp 4735 4907 4913
intro 4914
mp 4726 525 525
intro 4916
intro 4917
mp 4728 525 4918
intro 4919
dne 4920
mp 4726 4915 4921
intro 4922
mp 4723 525 525
intro 4924
intro 4925
mp 4728 525 4926
intro 4927
dne 4928
mp 4723 4923 4929
intro 4930
= 4057 8
imp 4932 83
all 4933
imp 4934 83
+ 3701 116
= 4936 729
imp 4937 83
imp 4935 4938
imp 4939 83
subst 4940 297 173 525 525
mp 4729 4931 4941
mp 4719 525 4942
intro 4943
gen 4944
mp 4701 4715 4945
intro 4946
dne 4947
intro 4948
intro 4949
gen 4950
gen 4951
gen 4952
gen 4953
gen 4954
gen 4955
mp 351 4698 4956
intro 4957
* 298 20
+ 4959 116
s 4960
+ 4961 0
= 4962 4960
imp 4963 83
all 4964
imp 4965 83
spec 161 304 525
* 298 8
+ 4968 101
+ 4969 0
= 4970 4960
imp 4971 83
all 4972
imp 4973 83
= 4962 4969
imp 4975 83
all 4976
imp 4977 83
* 4083 101
+ 4979 297
s 4980
+ 4981 0
* 4083 20
+ 4983 116
= 4982 4984
imp 4985 83
all 4986
imp 4987 83
+ 4984 0
= 4989 8
imp 4990 83
all 4991
imp 4992 83
= 4982 8
imp 4994 83
all 4995
imp 4996 83
imp 4993 4997
imp 4988 4998
* 4844 116
+ 5000 457
s 5001
+ 5002 0
= 5003 20
imp 5004 83
all 5005
imp 5006 83
= 5003 8
imp 5008 83
all 5009
imp 5010 83
imp 97 5011
imp 5007 5012
all 5013
s 304
spec 114 5015 525
spec 5014 307 5016
spec 4999 304 5017
+ 4959 298
+ 5019 0
= 5020 4969
imp 5021 83
all 5022
imp 5023 83
= 4962 5019
imp 5025 83
all 5026
imp 5027 83
+ 4979 4083
= 4982 5029
imp 5030 83
all 5031
imp 5032 83
+ 5029 0
= 5034 8
imp 5035 83
all 5036
imp 5037 83
imp 5038 4997
imp 5033 5039
+ 303 295
spec 5014 5041 5016
spec 5040 307 5042
+ 4959 295
+ 5044 0
= 5045 5019
imp 5046 83
all 5047
imp 5048 83
= 4962 5044
imp 5050 83
all 5051
imp 5052 83
+ 4979 298
= 4982 5054
imp 5055 83
all 5056
imp 5057 83
+ 5054 0
= 5059 8
imp 5060 83
all 5061
imp 5062 83
imp 5063 4997
imp 5058 5064
+ 303 208
spec 5014 5066 5016
spec 5065 5041 5067
= 5015 5066
= 4961 0
imp 5070 4997
spec 99 5015 525
spec 5071 5066 5072
= 0 5044
addS 303 101
law 5075
refl 5066
law 5077
subst 5074 5066 5015 5076 5078
mp 5069 5073 5079
mp 5053 5068 5080
+ 4959 0
= 5082 4959
imp 5083 83
all 5084
imp 5085 83
+ 4979 0
= 5087 4979
imp 5088 83
all 5089
imp 5090 83
+ 4979 8
= 5059 5092
imp 5093 83
all 5094
imp 5095 83
imp 4935 5096
imp 5091 5097
+ 5000 0
= 5099 5000
imp 5100 83
all 5101
imp 5102 83
+ 5000 20
+ 5104 0
+ 5000 8
= 5105 5106
imp 5107 83
all 5108
imp 5109 83
imp 97 5110
imp 5103 5111
all 5112
s 3802
* 5114 297
+ 5115 0
= 5116 101
imp 5117 83
all 5118
imp 5119 83
+ 5115 20
+ 5121 0
= 5122 124
imp 5123 83
all 5124
imp 5125 83
imp 97 5126
imp 5120 5127
all 5128
all 5129
spec 133 303 525
spec 5130 303 5131
spec 5113 208 5132
spec 5098 295 5133
spec 86 303 525
mp 5086 5134 5135
mp 302 5136 525
mp 5049 5081 5137
mp 5028 5043 5138
+ 4968 0
= 5140 4969
imp 5141 83
all 5142
imp 5143 83
= 5020 4968
imp 5145 83
all 5146
imp 5147 83
= 5034 4983
imp 5149 83
all 5150
imp 5151 83
+ 4983 0
= 5153 8
imp 5154 83
all 5155
imp 5156 83
imp 5157 5038
imp 5152 5158
+ 5000 4844
+ 5160 0
= 5161 20
imp 5162 83
all 5163
imp 5164 83
= 5161 8
imp 5166 83
all 5167
imp 5168 83
imp 97 5169
imp 5165 5170
all 5171
spec 114 5041 525
spec 5172 306 5173
spec 5159 307 5174
* 298 148
+ 5176 0
= 5177 4968
imp 5178 83
all 5179
imp 5180 83
= 5020 5176
imp 5182 83
all 5183
imp 5184 83
* 4083 208
= 5034 5186
imp 5187 83
all 5188
imp 5189 83
+ 5186 0
= 5191 8
imp 5192 83
all 5193
imp 5194 83
imp 5195 5038
imp 5190 5196
* 295 9
spec 5172 5198 5173
spec 5197 306 5199
= 5041 5198
= 5019 0
imp 5202 5038
spec 99 5041 525
spec 5203 5198 5204
= 0 5176
mulS 295 8
law 5207
refl 5198
law 5209
subst 5206 5198 5041 5208 5210
mp 5201 5205 5211
mp 5185 5200 5212
= 4057 298
imp 5214 83
all 5215
imp 5216 83
= 4084 4083
imp 5218 83
all 5219
imp 5220 83
* 4083 8
= 5191 5222
imp 5223 83
all 5224
imp 5225 83
imp 582 5226
imp 5221 5227
= 4845 4844
imp 5229 83
all 5230
imp 5231 83
* 4844 20
+ 5233 0
* 4844 8
= 5234 5235
imp 5236 83
all 5237
imp 5238 83
imp 97 5239
imp 5232 5240
all 5241
+ 5114 0
= 5243 101
imp 5244 83
all 5245
imp 5246 83
* 5114 20
+ 5248 0
= 5249 137
imp 5250 83
all 5251
imp 5252 83
imp 97 5253
imp 5247 5254
all 5255
all 5256
spec 146 295 525
spec 5257 295 5258
spec 5242 9 5259
spec 5228 0 5260
spec 86 295 525
mp 5217 5261 5262
mp 166 5263 525
mp 5181 5213 5264
mp 5148 5175 5265
= 307 307
spec 5142 20 525
refl 307
law 5269
mp 5267 5268 5270
intro 5271
mp 5144 5266 5272
mp 5024 5139 5273
mp 4978 5018 5274
= 307 304
= 4969 0
imp 5277 4993
spec 99 307 525
spec 5278 304 5279
= 0 4960
refl 304
law 5282
subst 5281 304 297 525 5283
subst 5277 297 304 5284 525
mp 5276 5280 5285
mp 4974 5275 5286
mp 4966 4967 5287
intro 5288
mp 166 5289 3647
intro 5290
dne 5291
intro 5292
intro 5293
intro 5294
gen 5295
gen 5296
gen 5297
gen 5298
gen 5299
gen 5300
mp 317 4958 5301
intro 5302
imp 490 83
spec 190 0 525
spec 189 8 5305
imp 110 83
imp 5307 397
spec 186 8 525
spec 5308 0 5309
mp 180 5310 525
mp 184 5306 5311
imp 340 110
spec 99 8 525
spec 5313 0 5314
subst 490 0 8 525 4304
mp 93 5315 5316
mp 97 525 5317
intro 5318
mp 5304 5312 5319
intro 5320
gen 5321
gen 5322
mp 294 5303 5323
intro 5324
= 231 116
imp 5326 83
imp 230 5327
imp 5328 83
imp 5329 83
all 5330
imp 5331 83
imp 5332 83
all 5333
imp 5334 83
imp 200 5335
spec 243 8 525
spec 5336 0 5337
spec 4238 0 4239
spec 91 0 525
mp 91 5339 5340
subst 171 1 0 525 1895
mp 171 525 5342
intro 5343
mp 4236 5341 5344
mp 200 5338 5345
imp 4339 83
imp 338 83
all 5348
imp 5349 83
imp 3962 5350
imp 5351 83
imp 3980 5352
imp 5353 83
imp 5354 83
all 5355
imp 5356 83
spec 5355 8 525
imp 261 4511
imp 338 4408
all 5360
imp 4521 4436
all 5362
all 5363
spec 272 101 525
spec 5364 20 5365
spec 5361 8 5366
spec 5359 0 5367
mp 235 5368 525
mp 268 5358 5369
intro 5370
mp 5357 525 5371
intro 5372
gen 5373
mp 237 525 5374
intro 5375
dne 5376
mp 5347 525 5377
intro 5378
gen 5379
mp 240 5346 5380
intro 5381
dne 5382
mp 285 525 5383
intro 5384
imp 171 1889
+ 4002 0
= 5387 20
imp 5388 83
imp 291 5389
imp 5390 83
imp 5391 83
all 5392
imp 5393 83
imp 200 5394
imp 5395 83
imp 5386 5396
imp 5397 83
spec 283 1 525
mp 5386 525 3583
imp 200 4236
spec 169 1 525
spec 5401 0 5402
mp 200 5403 525
subst 490 0 1 525 4304
mp 1479 5404 5405
intro 5406
dne 5407
intro 5408
mp 5395 5400 5409
intro 5410
mp 5398 5399 5411
intro 5412
mp 285 525 5413
intro 5414
mp 172 5385 5415
intro 5416
dne 5417
gen 5418
gen 5419
mp 287 5325 5420
intro 5421
spec 5401 20 5402
= 196 148
imp 5424 83
all 5425
imp 5426 83
imp 166 200
imp 5427 5428
spec 2937 173 2938
spec 5429 20 5430
spec 4704 0 4705
mp 91 5432 5340
mp 206 5431 5433
mp 230 525 525
intro 5435
intro 5436
mp 234 525 5437
intro 5438
dne 5439
mp 230 5434 5440
mp 251 5423 5441
refl 20
law 5443
subst 352 20 1 525 5444
mp 4283 5442 5445
intro 5446
dne 5447
intro 5448
mp 247 525 5449
spec 262 0 525
mp 235 5451 525
intro 5452
intro 5453
mp 265 5450 5454
intro 5455
intro 5456
gen 5457
gen 5458
gen 5459
gen 5460
mp 273 5422 5461
intro 5462
spec 201 0 525
mp 200 5464 525
imp 4333 83
all 5466
imp 5467 83
imp 4346 83
all 5469
imp 5470 83
refl 8
law 5472
subst 380 8 173 525 5473
= 10 148
imp 5475 83
all 5476
imp 5477 83
+ 4771 8
= 5479 116
imp 5480 83
all 5481
imp 5482 83
imp 5483 83
imp 5478 5484
imp 5485 83
imp 5486 83
all 5487
spec 225 0 525
spec 224 20 5489
= 10 295
imp 5491 83
all 5492
imp 5493 83
+ 4782 0
= 5495 297
imp 5496 83
imp 5494 5497
imp 5498 83
imp 5499 83
all 5500
imp 5501 83
imp 5502 83
all 5503
imp 5504 83
= 10 298
imp 5506 83
all 5507
imp 5508 83
+ 303 0
= 5510 457
imp 5511 83
imp 5509 5512
imp 5513 83
imp 5514 83
all 5515
imp 5516 83
imp 5517 83
all 5518
imp 5519 83
spec 5518 0 525
= 149 208
imp 5522 83
all 5523
imp 5524 83
imp 5525 5481
imp 5526 83
spec 5500 8 525
mp 5525 525 525
mp 5480 5529 525
intro 5530
mp 5527 5528 5531
intro 5532
mp 5502 5521 5533
intro 5534
mp 5520 525 5535
intro 5536
gen 5537
mp 5482 525 5538
intro 5539
dne 5540
intro 5541
mp 5483 525 525
intro 5543
intro 5544
mp 5485 525 5545
intro 5546
dne 5547
mp 5483 5542 5548
intro 5549
mp 5478 525 525
intro 5551
intro 5552
mp 5485 525 5553
intro 5554
dne 5555
mp 5478 5550 5556
intro 5557
mp 5486 5558 525
mp 5505 525 5559
intro 5560
gen 5561
mp 5488 5490 5562
intro 5563
dne 5564
subst 5471 173 8 5474 5565
mp 5468 525 5566
intro 5567
gen 5568
mp 176 5465 5569
intro 5570
dne 5571
intro 5572
gen 5573
gen 5574
mp 244 5463 5575
intro 5576
= 214 148
imp 5578 83
all 5579
imp 5580 83
imp 5581 83
imp 212 5582
imp 5583 83
imp 5584 83
all 5585
imp 5586 83
imp 224 5587
all 5588
= 5479 1
imp 5590 83
all 5591
imp 5592 83
imp 5593 83
imp 5478 5594
imp 5595 83
imp 5596 83
all 5597
imp 5598 83
ind 224
+ 58 1
= 5601 1
imp 5602 83
all 5603
imp 5604 83
imp 5605 83
imp 206 5606
imp 5607 83
spec 5597 1 525
spec 206 0 525
mp 206 525 5610
* 173 1
+ 5612 1
= 5613 1
spec 5603 1 525
* 9 1
+ 5616 1
= 5617 0
mul0 173
law 5619
add0 5612
law 5621
subst 5618 5612 1 5620 5622
mp 5614 5615 5623
intro 5624
mp 5605 5611 5625
intro 5626
mp 5608 5609 5627
intro 5628
mp 5599 5600 5629
+ 306 8
= 5631 208
imp 5632 83
all 5633
imp 5634 83
imp 5635 83
imp 5494 5636
imp 5637 83
imp 5638 83
all 5639
imp 5640 83
mp 218 525 525
intro 5642
intro 5643
mp 220 525 5644
intro 5645
dne 5646
* 298 0
+ 5648 8
= 5649 295
imp 5650 83
all 5651
imp 5652 83
imp 5653 83
imp 5509 5654
imp 5655 83
imp 5656 83
all 5657
imp 5658 83
= 9 208
imp 5660 83
s 148
+ 5662 0
= 5663 295
imp 5664 83
all 5665
imp 5666 83
+ 306 148
= 5668 208
imp 5669 83
all 5670
imp 5671 83
imp 5672 83
imp 5667 5673
imp 5674 83
spec 5657 9 525
= 149 295
imp 5677 83
all 5678
imp 5679 83
imp 944 83
s 208
+ 5682 0
= 5683 8
imp 5684 83
all 5685
imp 5686 83
imp 5681 5687
imp 582 5688
spec 190 9 525
spec 5689 208 5690
mp 5680 5691 525
mp 5661 5692 525
mp 5667 525 5693
+ 213 9
= 5695 148
spec 5670 0 525
+ 303 148
= 5698 0
s 214
+ 303 20
s 5701
= 5702 173
refl 5700
law 5704
subst 5703 214 20 525 5705
addS 213 8
law 5707
subst 5699 5700 148 5706 5708
mp 5696 5697 5709
intro 5710
mp 5672 5694 5711
intro 5712
mp 5675 5676 5713
intro 5714
mp 5659 525 5715
intro 5716
+ 306 1
= 5718 208
imp 5719 83
all 5720
imp 5721 83
imp 5722 83
imp 2932 5723
imp 5724 83
spec 5657 1 525
spec 206 101 525
mp 2932 525 5727
* 208 173
+ 5729 1
= 5730 148
spec 5720 173 525
+ 5198 1
= 5733 0
+ 213 208
= 5041 0
+ 64 0
+ 64 148
= 5737 5738
= 0 295
= 0 148
refl 9
law 5742
subst 5741 9 208 525 5743
refl 208
law 5745
subst 5740 208 9 5744 5746
+ 58 9
refl 5748
law 5749
subst 5739 9 208 5747 5750
subst 5736 5695 148 5709 5751
mulS 208 0
law 5753
add0 5729
law 5755
subst 5734 5729 5735 5754 5756
subst 5734 5735 148 5752 5757
mp 5731 5732 5758
intro 5759
mp 5722 5728 5760
intro 5761
mp 5725 5726 5762
intro 5763
mp 5659 525 5764
intro 5765
mp 5661 5717 5766
intro 5767
dne 5768
mp 5659 525 5769
intro 5770
gen 5771
mp 217 5647 5772
intro 5773
dne 5774
intro 5775
mp 212 525 525
intro 5777
intro 5778
mp 220 525 5779
intro 5780
dne 5781
mp 212 5776 5782
mp 5641 525 5783
intro 5784
gen 5785
mp 223 525 5786
intro 5787
dne 5788
intro 5789
gen 5790
mp 5589 5630 5791
gen 5792
mp 226 5577 5793
intro 5794
gen 5433
mp 207 5795 5796
intro 5797
spec 178 0 525
mp 172 5799 5407
intro 5800
gen 5801
mp 202 5798 5802
intro 5803
= 149 20
imp 5805 83
all 5806
imp 5807 83
spec 161 8 525
= 318 20
imp 5810 83
all 5811
imp 5812 83
imp 97 582
imp 5813 5814
= 296 20
imp 5816 83
all 5817
imp 5818 83
imp 97 2915
imp 5819 5820
all 5821
spec 114 9 525
spec 5822 0 5823
spec 5815 8 5824
imp 341 582
imp 110 5826
spec 190 8 525
spec 5827 0 5828
mp 97 5829 525
mp 167 5830 525
mp 166 5825 5831
mp 184 5832 525
mp 5808 5809 5833
intro 5834
dne 5835
intro 5836
intro 5837
gen 5838
gen 5839
mp 195 5804 5840
intro 5841
mp 172 5799 525
= 296 101
imp 5844 83
all 5845
imp 5846 83
spec 5845 0 525
+ 295 8
= 5849 0
= 0 122
refl 124
law 5852
subst 5851 124 20 525 5853
subst 352 20 124 5854 5444
= 5849 117
+ 54 3600
+ 101 173
+ 116 9
= 0 5859
= 5859 0
+ 101 196
+ 116 1027
= 5863 0
+ 54 102
+ 54 1928
= 5866 196
= 117 3853
spec 18 101 525
spec 5868 0 5869
refl 5865
law 5871
subst 5867 102 3600 5870 5872
+ 116 196
+ 54 117
= 5874 5875
+ 297 11
+ 8 1922
= 5877 5878
all 5879
spec 37 101 525
spec 5880 54 5881
spec 5876 0 5882
subst 5864 5865 5857 5873 5883
= 5859 117
refl 5858
law 5886
subst 5885 173 196 3922 5887
subst 5861 5862 5857 5884 5888
subst 5860 5858 5857 5889 5887
+ 1194 0
+ 2948 8
= 5892 0
+ 2948 0
= 5894 5875
+ 1027 0
+ 54 11
= 5896 5897
all 5898
spec 26 54 525
spec 5899 101 5900
spec 5895 0 5901
subst 5893 5865 5857 5873 5902
= 5849 16
= 295 0
spec 5868 54 5869
= 0 3014
= 3014 0
+ 101 1
s 5909
+ 116 1
s 5911
= 5912 173
add0 101
law 5914
refl 5910
law 5916
subst 5913 5909 101 5915 5917
addS 101 1
law 5919
subst 5908 5910 208 5918 5920
refl 502
law 5922
subst 5907 502 208 5921 5923
subst 5905 502 1194 5906 5924
refl 318
law 5926
subst 5904 208 1194 5925 5927
subst 5850 5891 5857 5903 5928
subst 5850 5857 5858 5890 5929
subst 5856 173 8 5474 5930
subst 5850 124 20 5855 5931
mp 5810 5848 5932
intro 5933
mp 5847 525 5934
intro 5935
gen 5936
mp 176 5843 5937
intro 5938
dne 5939
mp 5813 525 5940
intro 5941
= 101 102
= 0 5909
refl 977
law 5945
subst 5944 977 20 979 5946
subst 5943 1 0 5405 5947
subst 1222 28 8 525 5948
mp 40 525 5949
intro 5950
dne 5951
mp 5813 525 5952
intro 5953
mp 172 5942 5954
intro 5955
dne 5956
mp 5813 525 5957
intro 5958
gen 5959
mp 96 525 5960
intro 5961
dne 5962
intro 5963
intro 5964
gen 5965
gen 5966
mp 191 5842 5967
intro 5968
= 11 148
imp 5970 83
all 5971
imp 5972 83
imp 494 5973
all 5974
imp 186 5975
all 5976
imp 91 83
imp 5978 501
all 5979
ind 186
mp 91 525 5340
intro 5982
dne 5983
intro 5984
gen 5985
mp 5980 5981 5986
= 28 208
imp 5988 83
all 5989
imp 5990 83
= 11 295
imp 5992 83
all 5993
imp 5994 83
spec 155 0 525
spec 154 20 5996
imp 2501 83
imp 5998 2505
spec 5999 0 525
imp 2501 4723
spec 155 20 525
spec 6001 0 6002
mp 110 6003 525
subst 2915 173 8 5474 6004
mp 5813 525 6005
intro 6006
mp 5307 6000 6007
mp 397 5997 6008
subst 5995 173 8 5474 6009
mp 5991 525 6010
intro 6011
gen 6012
mp 176 5843 6013
intro 6014
dne 6015
mp 5973 525 6016
intro 6017
= 11 208
imp 6019 83
all 6020
imp 6021 83
spec 91 9 525
subst 6022 1 0 5405 6023
mp 5973 525 6024
intro 6025
mp 172 6018 6026
intro 6027
dne 6028
intro 6029
gen 6030
intro 6031
gen 6032
mp 5977 5987 6033
mp 187 5969 6034
intro 6035
= 173 1
imp 6037 83
= 9 173
imp 6039 83
all 6040
imp 6041 83
imp 6038 6042
imp 178 6043
all 6044
imp 1889 83
= 1 173
imp 6047 83
all 6048
imp 6049 83
imp 6046 6050
ind 178
mp 1889 525 1895
intro 6053
dne 6054
intro 6055
mp 6051 6052 6056
= 173 173
spec 6040 0 525
refl 173
law 6060
mp 6058 6059 6061
intro 6062
intro 6063
intro 6064
gen 6065
mp 6045 6057 6066
mp 179 6036 6067
intro 6068
mp 166 5825 525
spec 99 0 525
spec 98 8 6071
subst 380 8 0 525 5473
mp 490 6072 6073
mp 184 6070 6074
mp 5808 5809 6075
intro 6076
intro 6077
gen 6078
gen 6079
mp 170 6069 6080
intro 6081
nz 0
law 6083
+ 8 173
= 6085 1290
+ 0 9
= 6087 2
= 9 1
imp 6088 6089
+ 0 148
= 6091 16
= 148 8
imp 6092 6093
all 6094
spec 49 173 525
spec 6095 1 6096
spec 6090 8 6097
= 640 0
+ 148 8
= 6100 0
= 0 977
refl 1290
law 6103
subst 6102 1290 8 1292 6104
subst 6101 8 1290 6105 525
+ 54 16
= 0 6100
+ 1028 8
= 6109 0
+ 54 21
= 6111 196
spec 4475 0 4476
refl 5897
law 6114
subst 6112 11 16 6113 6115
+ 1028 0
+ 54 28
= 6117 6118
spec 5899 8 5900
spec 6119 0 6120
subst 6110 5897 6107 6116 6121
= 6100 16
spec 4475 54 4476
= 0 508
= 508 0
s 977
= 6127 173
refl 3909
law 6129
subst 6128 1290 8 1292 6130
addS 8 1
law 6132
subst 6126 3909 9 6131 6133
refl 3905
law 6135
subst 6125 3905 9 6134 6136
subst 944 3905 1027 6124 6137
refl 10
law 6139
subst 6123 9 1027 6138 6140
subst 6101 5896 6107 6122 6141
subst 6108 10 6107 6142 6140
+ 8 196
+ 20 1027
= 6145 0
+ 20 196
= 6147 6118
+ 101 11
+ 8 102
= 6149 6150
all 6151
spec 37 8 525
spec 6152 54 6153
spec 6148 0 6154
subst 6146 5897 6107 6116 6155
= 640 28
refl 6085
law 6158
subst 6157 173 196 3922 6159
subst 6099 6144 6107 6156 6160
subst 6099 6107 10 6143 6161
subst 6099 10 1290 6106 6162
mp 6086 6098 6163
mp 6037 6084 6164
mp 83 525 6165
intro 6166
gen 6167
mp 159 525 6168
intro 6169
dne 6170
intro 6171
gen 6172
mp 162 6082 6173
intro 6174
spec 4753 0 525
+ 208 8
= 6177 173
= 0 124
refl 28
law 6180
subst 6179 28 8 525 6181
subst 380 8 28 6182 5473
= 6177 0
+ 54 45
s 28
s 124
= 0 6187
= 6187 0
+ 45 54
+ 8 101
+ 6191 54
= 6192 0
+ 0 1028
= 6144 5897
spec 37 0 525
spec 36 54 6196
spec 6195 20 6197
+ 0 508
+ 8 502
= 6200 11
refl 6199
law 6202
subst 6201 508 1028 3603 6203
+ 6191 0
= 6205 6150
spec 26 0 525
spec 25 20 6207
spec 6206 54 6208
subst 6193 6199 6194 6204 6209
subst 6193 6194 6185 6198 6210
s 45
= 0 6192
+ 45 1
s 6214
+ 6191 1
s 6216
= 6217 173
add0 45
law 6219
refl 6215
law 6221
subst 6218 6214 45 6220 6222
addS 45 1
law 6224
subst 6193 6215 6212 6223 6225
refl 6190
law 6227
subst 6213 6190 6212 6226 6228
= 6187 173
spec 3601 0 3602
refl 6186
law 6232
subst 6230 28 45 6231 6233
subst 6189 6212 6190 6229 6234
subst 6189 6190 6185 6211 6235
subst 6188 6186 6185 6236 6233
+ 1194 8
= 6238 0
+ 54 124
= 6240 196
refl 6118
law 6242
subst 6241 28 45 6231 6243
= 5891 5865
spec 5899 20 5900
spec 6245 0 6246
subst 6239 6118 6185 6244 6247
= 6177 16
= 5910 173
refl 6127
law 6251
subst 6250 977 20 979 6252
addS 20 1
law 6254
subst 3042 6127 148 6253 6255
subst 3041 508 148 6256 3242
subst 950 508 1028 3603 6257
refl 149
law 6259
subst 6249 148 1028 6258 6260
subst 6184 6117 6185 6248 6261
subst 6184 6185 6186 6237 6262
subst 6178 28 8 6183 6263
mp 150 6176 6264
intro 6265
mp 4755 525 6266
intro 6267
gen 6268
mp 96 525 6269
intro 6270
dne 6271
intro 6272
gen 6273
gen 6274
mp 156 6175 6275
intro 6276
* 297 101
+ 6278 0
= 6279 135
imp 6280 83
all 6281
imp 6282 83
* 457 116
+ 6284 0
= 6285 6278
imp 6286 83
all 6287
imp 6288 83
* 8 101
+ 6290 3967
+ 6278 6291
= 6292 135
spec 6287 6291 525
* 20 116
+ 6295 64
+ 6284 6296
= 6297 4466
+ 297 8
= 0 1941
refl 6299
law 6301
subst 6300 6299 116 525 6302
subst 4409 116 6299 6303 4879
* 1941 8
+ 6295 6305
+ 6284 6306
* 1941 0
= 6307 6308
= 0 1928
refl 102
law 6311
subst 6310 102 20 525 6312
subst 352 20 102 6313 5444
= 6307 0
* 101 297
+ 6290 6316
+ 3701 6317
+ 64 6318
* 6299 102
* 1941 1928
= 0 6321
= 6321 0
+ 8 297
* 6324 3600
+ 20 457
+ 8 116
* 6326 6327
= 6328 0
+ 64 6290
+ 3701 6316
+ 6330 6331
* 8 20
+ 6333 6295
* 116 457
+ 3708 6335
+ 6334 6336
= 6337 0
+ 6290 6331
+ 64 6339
+ 6295 6336
+ 6333 6341
+ 6333 0
= 6342 6343
+ 6295 3746
+ 6295 0
+ 3708 6346
= 6345 6347
+ 6316 11
+ 6316 0
+ 8 6350
= 6349 6351
all 6352
spec 37 6290 525
spec 6353 3701 6354
spec 6348 6316 6355
refl 6340
law 6357
subst 6344 6339 6318 6356 6358
+ 6334 0
+ 6333 6346
= 6360 6361
* 20 101
+ 6363 8
+ 6364 0
+ 6363 11
= 6365 6366
all 6367
spec 26 64 525
spec 6368 6290 6369
spec 6362 6331 6370
subst 6338 6340 6319 6359 6371
* 8 3600
* 297 3600
+ 6373 6374
* 20 6327
* 457 6327
+ 6376 6377
= 6378 0
+ 6330 6374
+ 6334 6377
= 6381 6360
= 6377 0
+ 464 6278
+ 3677 6284
= 6385 0
+ 3701 6278
+ 3708 6284
= 6388 3746
spec 3758 101 3759
refl 6387
law 6391
subst 6389 6278 6316 6390 6392
+ 0 6284
= 6385 6394
refl 6384
law 6396
subst 6395 464 3701 3760 6397
subst 6386 6387 6331 6393 6398
* 457 11
+ 3677 462
= 6400 6401
* 729 11
+ 3675 3748
= 6403 6404
all 6405
spec 74 297 525
spec 6406 0 6407
spec 6402 101 6408
subst 6383 6384 6331 6399 6409
refl 6380
law 6411
subst 6382 6374 6331 6410 6412
+ 0 6377
= 6378 6414
= 6376 0
+ 59 6290
+ 69 6295
+ 0 6295
= 6418 6419
= 70 4461
spec 66 8 525
spec 6421 0 6422
refl 6417
law 6424
subst 6420 59 64 6423 6425
* 101 11
+ 137 354
= 6427 6428
all 6429
spec 74 8 525
spec 6430 0 6431
spec 72 101 6432
subst 6416 6417 6330 6426 6433
refl 6375
law 6435
subst 6415 6373 6330 6434 6436
subst 6379 6380 6332 6413 6437
* 6326 0
+ 70 462
= 6439 6440
* 124 0
+ 354 59
= 6442 6443
all 6444
spec 80 8 525
spec 6445 297 6446
spec 6441 3600 6447
subst 6329 6375 6332 6438 6448
subst 6329 6332 6319 6372 6449
* 6324 102
* 6326 1928
= 6452 6439
refl 6451
law 6454
subst 6453 102 3600 5870 6455
* 0 1928
= 6321 6457
+ 0 457
= 1936 6459
spec 18 297 525
spec 6460 8 6461
refl 6320
law 6463
subst 6458 6299 6324 6462 6464
subst 6323 6451 6325 6456 6465
subst 6323 6325 6319 6450 6466
subst 6322 6320 6319 6467 6464
+ 3701 6290
+ 64 6469
+ 6316 6470
+ 3708 6295
+ 6333 6472
+ 6335 6473
= 6474 0
+ 6316 6469
+ 64 6476
+ 6335 6472
+ 6333 6478
= 6479 6343
= 6478 0
+ 6316 6290
+ 3701 6482
+ 6335 6295
+ 3708 6484
= 6485 3746
+ 6335 0
+ 0 6335
= 6487 6488
spec 18 6316 525
spec 6489 6290 6490
refl 6483
law 6492
subst 6486 6482 6317 6491 6493
+ 6335 3746
+ 3708 6487
= 6495 6496
* 297 729
+ 6498 11
+ 6498 0
+ 8 6500
= 6499 6501
all 6502
spec 37 6316 525
spec 6503 3701 6504
spec 6497 6290 6505
subst 6481 6483 6318 6494 6506
refl 6477
law 6508
subst 6480 6476 6318 6507 6509
+ 6335 6343
+ 6333 6487
= 6511 6512
spec 6503 64 6504
spec 6513 6469 6514
subst 6475 6477 6319 6510 6515
* 6299 0
+ 6290 6517
+ 6316 6518
+ 6335 6306
= 6520 6487
= 6306 0
+ 64 3701
+ 6290 6523
+ 6333 3708
+ 6295 6525
= 6526 0
+ 6290 3701
+ 64 6528
+ 6295 3708
+ 6333 6530
= 6531 6343
= 6346 6419
spec 18 6290 525
spec 6533 3701 6534
refl 6529
law 6536
subst 6532 6528 6469 6535 6537
+ 6295 6343
= 6539 6361
spec 6353 64 6354
spec 6540 3701 6541
subst 6527 6529 6470 6538 6542
= 6306 6346
= 6305 0
* 6324 0
* 6326 8
= 6547 0
+ 59 464
+ 69 3677
= 6550 0
+ 64 464
+ 6333 3677
= 6553 6343
refl 6552
law 6555
subst 6554 464 3701 3760 6556
+ 0 3677
= 6550 6558
refl 6549
law 6560
subst 6559 59 64 6423 6561
subst 6551 6552 6523 6557 6562
spec 6441 0 6447
subst 6548 6549 6523 6563 6564
= 6305 64
refl 6517
law 6567
subst 6566 6299 6324 6462 6568
subst 6545 6546 6523 6565 6569
refl 6518
law 6571
subst 6544 6517 6523 6570 6572
subst 6522 6524 6470 6543 6573
refl 6519
law 6575
subst 6521 6518 6470 6574 6576
+ 0 6306
= 6307 6578
+ 6278 6518
refl 6580
law 6581
subst 6579 6278 6316 6390 6582
subst 6315 6519 6471 6577 6583
subst 6315 6471 6319 6516 6584
subst 6315 6319 6320 6468 6585
subst 6309 102 20 6314 6586
subst 6298 6299 116 6304 6587
mp 6293 6294 6588
intro 6589
mp 6289 525 6590
intro 6591
gen 6592
mp 105 525 6593
intro 6594
dne 6595
mp 6283 525 6596
intro 6597
gen 6598
mp 120 525 6599
intro 6600
dne 6601
intro 6602
intro 6603
gen 6604
gen 6605
gen 6606
gen 6607
mp 147 6277 6608
intro 6609
+ 297 101
+ 6611 0
= 6612 122
imp 6613 83
all 6614
imp 6615 83
+ 457 116
+ 6617 0
= 6618 6611
imp 6619 83
all 6620
imp 6621 83
+ 6611 11
= 6623 122
spec 6620 11 525
+ 6617 21
= 6626 3600
= 6626 1942
= 6626 0
+ 101 297
+ 8 6630
+ 0 6631
+ 6299 102
+ 1941 1928
= 0 6634
= 6634 0
+ 6324 3600
+ 6326 6327
= 6638 0
+ 0 6630
+ 8 6640
spec 6152 0 6153
spec 35 6630 6642
+ 297 3600
+ 8 6644
+ 457 6327
+ 20 6646
= 6647 28
= 6646 0
+ 0 6611
+ 8 6617
= 6651 11
spec 6460 101 6461
refl 6650
law 6654
subst 6652 6611 6630 6653 6655
+ 729 11
+ 8 3778
= 6657 6658
all 6659
spec 37 297 525
spec 6660 0 6661
spec 3829 101 6662
subst 6649 6650 6640 6656 6663
refl 6645
law 6665
subst 6648 6644 6640 6664 6666
+ 6326 0
+ 20 1936
= 6668 6669
+ 124 0
= 6671 6149
all 6672
spec 26 8 525
spec 6673 297 6674
spec 6670 3600 6675
subst 6639 6645 6641 6667 6676
subst 6639 6641 6632 6643 6677
+ 6324 102
+ 6326 1928
= 6680 6668
refl 6679
law 6682
subst 6681 102 3600 5870 6683
+ 0 1928
= 6634 6685
refl 6633
law 6687
subst 6686 6299 6324 6462 6688
subst 6636 6679 6637 6684 6689
subst 6636 6637 6632 6678 6690
subst 6635 6633 6632 6691 6688
+ 6630 16
+ 116 457
+ 6694 2569
= 6695 0
+ 0 6324
+ 101 6697
+ 8 6326
+ 116 6699
= 6700 0
+ 101 6324
+ 0 6702
+ 116 6326
+ 8 6704
= 6705 11
+ 116 28
+ 20 117
= 6707 6708
spec 5880 8 5881
spec 6709 297 6710
refl 6703
law 6712
subst 6706 6702 6631 6711 6713
+ 116 11
+ 8 117
= 6715 6716
spec 5880 0 5881
spec 6717 6324 6718
subst 6701 6703 6632 6714 6719
+ 297 16
+ 101 6721
+ 457 2569
+ 116 6723
= 6724 117
= 6723 0
+ 0 6299
+ 8 1941
= 6728 11
refl 6727
law 6730
subst 6729 6299 6324 6462 6731
spec 3829 8 6662
subst 6726 6727 6697 6732 6733
refl 6722
law 6735
subst 6725 6721 6697 6734 6736
+ 6694 0
+ 116 1936
= 6738 6739
+ 6299 0
= 6741 5877
all 6742
spec 26 101 525
spec 6743 297 6744
spec 6740 16 6745
subst 6696 6722 6698 6737 6746
subst 6696 6698 6632 6720 6747
+ 6630 11
+ 6694 21
= 6750 6738
refl 6749
law 6752
subst 6751 11 16 6113 6753
+ 0 21
= 6626 6755
refl 6623
law 6757
subst 6756 6611 6630 6653 6758
subst 6629 6749 6693 6754 6759
subst 6629 6693 6632 6748 6760
subst 6629 6632 6633 6692 6761
subst 6628 102 20 6314 6762
subst 6627 6299 116 6304 6763
mp 6624 6625 6764
intro 6765
mp 6622 525 6766
intro 6767
gen 6768
mp 105 525 6769
intro 6770
dne 6771
mp 6616 525 6772
intro 6773
gen 6774
mp 120 525 6775
intro 6776
dne 6777
intro 6778
intro 6779
gen 6780
gen 6781
gen 6782
gen 6783
mp 134 6610 6784
intro 6785
= 117 20
imp 6787 83
all 6788
imp 6789 83
= 6715 20
spec 2469 11 525
+ 297 21
= 6793 0
= 6793 16
= 0 956
refl 1928
law 6797
subst 6796 1928 101 525 6798
refl 101
law 6800
subst 4376 101 1928 6799 6801
+ 0 6327
+ 1928 0
+ 956 8
= 0 6805
= 6805 0
+ 6327 0
+ 20 297
+ 6809 8
= 6810 0
+ 8 3853
spec 35 116 6642
+ 20 6299
= 6814 28
spec 3728 0 3729
refl 6716
law 6817
subst 6815 117 3853 6816 6818
+ 6809 0
+ 20 1922
= 6820 6821
spec 6673 116 6674
spec 6822 0 6823
subst 6811 6716 6812 6819 6824
subst 6811 6812 6803 6813 6825
= 6805 16
spec 3728 8 3729
refl 6804
law 6829
subst 6827 1928 6327 6828 6830
subst 6807 6808 6803 6826 6831
subst 6806 6804 6803 6832 6830
+ 116 16
+ 297 2569
= 6835 0
+ 8 956
= 6837 11
refl 6685
law 6839
subst 6838 1928 6327 6828 6840
spec 3830 0 3831
spec 5879 8 6842
subst 6836 6685 6803 6841 6843
= 6793 1922
refl 6715
law 6846
subst 6845 11 16 6113 6847
subst 6794 6834 6803 6844 6848
subst 6794 6803 6804 6833 6849
subst 6795 1928 101 6802 6850
subst 6794 102 20 6314 6851
mp 6791 6792 6852
intro 6853
mp 2471 525 6854
intro 6855
gen 6856
mp 105 525 6857
intro 6858
dne 6859
mp 6790 525 6860
intro 6861
gen 6862
mp 105 525 6863
intro 6864
dne 6865
intro 6866
intro 6867
gen 6868
gen 6869
gen 6870
mp 115 6786 6871
intro 6872
= 1290 0
spec 95 1 525
= 977 0
subst 6876 8 0 525 1292
mp 6874 6875 6877
intro 6878
intro 6879
gen 6880
gen 6881
mp 100 6873 6882
intro 6883
spec 89 0 525
mp 6 6885 3665
intro 6886
gen 6887
mp 92 6884 6888
intro 6889
spec 84 1 525
mp 3 6891 3912
intro 6892
gen 6893
mp 87 6890 6894
intro 6895
* 440 8
= 6897 0
* 0 21
* 8 440
= 6900 0
+ 4461 64
+ 6290 6333
= 6903 0
+ 70 64
+ 137 6333
= 6906 3690
spec 66 0 525
spec 65 8 6908
refl 6905
law 6910
subst 6907 64 59 6909 6911
+ 0 6333
= 6903 6913
spec 65 20 6908
refl 6902
law 6916
subst 6914 4461 70 6915 6917
subst 6904 6905 77 6912 6918
* 8 102
+ 6290 59
= 6920 6921
spec 74 0 525
spec 73 20 6923
spec 6922 8 6924
subst 6901 6902 77 6919 6925
* 440 0
* 0 440
= 6927 6928
spec 66 21 525
spec 6929 0 6930
subst 6898 6899 77 6926 6931
gen 6932
gen 6933
gen 6934
mp 81 6896 6935
intro 6936
* 20 6085
* 20 173
+ 69 6939
= 6938 6940
imp 72 6941
all 6942
* 8 2
+ 59 4002
= 6944 6945
ind 72
* 20 1290
= 6948 0
= 69 0
+ 59 1
+ 69 1
= 6952 231
= 0 4006
refl 4002
law 6955
subst 6954 4002 1 4011 6956
refl 6951
law 6958
subst 6953 1 4002 6957 6959
= 0 6952
add0 59
law 6962
subst 6961 6951 59 6963 6959
subst 6950 6951 6945 6960 6964
= 6948 70
refl 6944
law 6967
subst 6966 2 0 3912 6968
subst 6949 59 6945 6965 6969
mp 6946 6947 6970
* 101 640
= 6972 0
* 20 12
s 21
* 101 6975
= 6976 0
+ 68 20
* 101 21
+ 6979 101
= 6980 0
+ 71 20
+ 256 137
+ 6983 101
= 6984 0
+ 70 20
+ 69 6986
+ 137 101
+ 256 6988
= 6989 257
* 101 9
= 0 6991
mulS 20 0
law 6993
refl 6939
law 6995
subst 6992 6939 6986 6994 6996
refl 6987
law 6998
subst 6990 6986 6939 6997 6999
+ 6983 0
+ 256 3690
= 7001 7002
+ 4593 0
+ 323 11
= 7004 7005
all 7006
spec 26 69 525
spec 7007 70 7008
spec 7003 20 7009
subst 6985 6987 6940 7000 7010
= 6980 3600
refl 6978
law 7013
subst 7012 68 71 525 7014
subst 6981 6982 6940 7011 7015
mulS 20 11
law 7017
subst 6977 6978 6940 7016 7018
= 6972 354
addS 8 0
law 7021
refl 6938
law 7023
subst 7020 6085 12 7022 7024
subst 6973 6974 6940 7019 7025
intro 7026
gen 7027
mp 6943 6971 7028
gen 7029
gen 7030
mp 75 6937 7031
intro 7032
* 8 173
* 173 8
= 7034 7035
imp 65 7036
all 7037
= 3598 51
ind 65
= 4002 0
= 0 659
refl 51
law 7043
subst 7042 51 1 1019 7044
mul0 0
law 7046
subst 7041 1 51 7045 7047
mp 7039 7040 7048
* 20 9
= 7050 0
+ 59 8
+ 69 20
= 7053 0
+ 64 8
* 9 20
= 0 7056
spec 62 0 525
spec 61 8 7058
refl 7035
law 7060
subst 7057 7035 7055 7059 7061
= 7053 45
refl 7052
law 7064
subst 7063 59 64 525 7065
subst 7054 7055 7035 7062 7066
mulS 8 0
law 7068
subst 7051 7052 7035 7067 7069
intro 7070
gen 7071
mp 7038 7049 7072
gen 7073
mp 67 7033 7074
intro 7075
* 9 173
+ 7034 173
= 7077 7078
imp 61 7079
all 7080
+ 3598 1
= 5612 7082
ind 61
= 5616 0
= 0 4003
add0 3598
law 7087
refl 7082
law 7089
subst 7086 7082 3598 7088 7090
= 0 4002
refl 3598
law 7093
subst 7092 3598 1 7047 7094
subst 1479 3598 7082 7091 7095
subst 7085 1 7082 7096 5620
mp 7083 7084 7097
* 148 9
= 7099 0
+ 4768 148
= 7101 0
+ 60 9
+ 69 8
+ 7104 148
= 7105 0
+ 60 8
s 7107
+ 7104 20
s 7109
= 7110 0
+ 7052 0
s 7112
+ 7053 8
s 7114
= 7115 0
+ 7052 173
+ 7053 9
= 7118 6087
= 0 7050
refl 7034
law 7121
subst 7120 7034 7052 7069 7122
refl 7117
law 7124
subst 7119 7052 7034 7123 7125
= 0 7118
addS 7052 0
law 7128
subst 7127 7117 7113 7129 7125
subst 7116 7117 7078 7126 7130
= 7110 173
+ 7104 0
+ 231 8
= 7133 7134
+ 4542 0
+ 257 8
= 7136 7137
all 7138
spec 32 59 525
spec 7139 0 7140
spec 7135 8 7141
refl 7108
law 7143
subst 7132 7107 7112 7142 7144
subst 7111 7113 7078 7131 7145
addS 60 8
law 7147
subst 7106 7108 7078 7146 7148
= 7101 6091
subst 7150 58 60 525 5750
subst 7102 7103 7078 7149 7151
mulS 9 0
law 7153
subst 7100 5748 7078 7152 7154
intro 7155
gen 7156
mp 7081 7098 7157
gen 7158
mp 63 7076 7159
intro 7160
* 54 173
= 7162 173
imp 56 7163
all 7164
* 54 1
= 7166 1
ind 56
mul0 54
law 7169
mp 7167 7168 7170
* 54 9
= 7172 0
+ 650 54
= 7174 0
s 3148
+ 650 1
s 7177
= 7178 0
s 55
s 650
= 7181 173
refl 7180
law 7183
subst 7182 55 0 525 7184
= 7178 173
add0 55
law 7187
refl 7176
law 7189
subst 7186 3148 55 7188 7190
subst 7179 7180 173 7185 7191
addS 55 1
law 7193
subst 7175 7176 173 7192 7194
mulS 54 0
law 7196
subst 7173 3150 173 7195 7197
intro 7198
gen 7199
mp 7165 7171 7200
mp 57 7161 7201
intro 7202
* 1 173
= 7204 1
imp 52 7205
all 7206
* 1 1
= 7208 1
ind 52
mul0 1
law 7211
mp 7209 7210 7212
* 1 9
= 7214 0
+ 659 1
= 7216 0
add0 51
law 7218
subst 7217 51 1 525 7219
mulS 1 0
law 7221
subst 7215 906 1 7220 7222
intro 7223
gen 7224
mp 7207 7213 7225
mp 53 7203 7226
intro 7227
= 102 28
imp 7229 4043
= 117 11
imp 7231 949
all 7232
spec 43 20 525
spec 7233 8 7234
spec 7230 0 7235
= 124 0
= 6191 0
spec 17 8 3903
subst 7238 16 11 7239 525
subst 7237 45 11 7240 6231
mp 39 7236 7241
intro 7242
gen 7243
gen 7244
gen 7245
mp 50 7228 7246
intro 7247
+ 20 173
= 7249 6085
imp 7250 40
imp 41 7251
all 7252
= 1290 2
imp 7254 93
ind 41
subst 6876 2 0 3912 525
subst 340 1290 0 7257 6105
intro 7258
mp 7255 7256 7259
= 6186 12
inj 28 11
law 7262
+ 101 9
= 7264 0
subst 7265 6085 12 7022 525
= 0 7264
addS 20 0
law 7268
refl 7249
law 7270
subst 7267 7249 6186 7269 7271
subst 6189 7249 12 7266 7272
mp 7261 7263 7273
mp 39 525 7274
intro 7275
intro 7276
gen 7277
mp 7253 7260 7278
gen 7279
gen 7280
mp 44 7248 7281
intro 7282
+ 101 21
= 7284 0
+ 440 8
= 7286 0
+ 2569 0
+ 20 102
= 2839 7289
spec 6673 20 6674
spec 7290 0 7291
= 7286 16
spec 3601 8 3602
refl 22
law 7295
subst 7293 21 2569 7294 7296
subst 7287 7288 34 7292 7297
= 0 7286
+ 440 0
+ 101 28
= 7300 7301
= 6804 6715
all 7303
spec 26 20 525
spec 7304 8 7305
spec 7302 0 7306
subst 7299 22 23 7307 7296
subst 7285 22 34 7298 7308
gen 7309
gen 7310
gen 7311
mp 38 7283 7312
intro 7313
+ 20 16
+ 124 20
= 0 7316
spec 7304 0 7305
spec 6672 8 7318
refl 29
law 7320
subst 7317 29 7315 7319 7321
= 7284 102
refl 23
law 7324
subst 7323 11 16 6113 7325
subst 7285 7315 29 7322 7326
subst 7287 23 29 7327 7307
gen 7328
gen 7329
gen 7330
mp 33 7314 7331
intro 7332
+ 21 173
+ 20 6085
= 7334 7335
imp 24 7336
all 7337
+ 11 1
+ 8 2
= 7339 7340
ind 24
+ 21 1
= 7343 0
= 21 28
= 0 1290
refl 2
law 7347
subst 7346 2 0 3912 7348
refl 11
law 7350
subst 7345 0 2 7349 7351
add0 11
law 7353
subst 7344 11 7340 7352 7354
mp 7341 7342 7355
+ 440 9
= 7357 0
s 22
s 7286
= 7360 0
s 23
s 7284
= 7363 0
+ 20 12
+ 101 6975
= 7366 102
= 0 640
subst 7368 6085 12 7022 6159
refl 7365
law 7370
subst 7367 12 6085 7369 7371
= 0 7366
addS 20 11
law 7374
subst 7373 7365 7362 7375 7371
subst 7364 7365 7335 7372 7376
= 7360 173
refl 7359
law 7379
subst 7378 22 23 525 7380
subst 7361 7362 7335 7377 7381
addS 21 0
law 7383
subst 7358 7359 7335 7382 7384
intro 7385
gen 7386
mp 7338 7356 7387
gen 7388
gen 7389
mp 27 7333 7390
intro 7391
+ 173 8
= 6085 7393
imp 17 7394
all 7395
= 2 5
ind 17
subst 6874 0 5 3668 3912
mp 7397 7398 7399
= 6975 0
s 16
+ 9 20
= 0 7403
spec 14 0 525
spec 13 8 7405
refl 7393
law 7407
subst 7404 7393 7402 7406 7408
= 6975 173
refl 12
law 7411
subst 7410 11 16 525 7412
subst 7401 7402 7393 7409 7413
subst 6099 12 7393 7414 7022
intro 7415
gen 7416
mp 7396 7400 7417
gen 7418
mp 19 7392 7419
intro 7420
+ 9 173
s 6085
= 7422 7423
imp 13 7424
all 7425
+ 173 1
= 7427 3908
ind 13
+ 9 1
= 7430 0
subst 6039 0 2 7349 6061
add0 173
law 7433
subst 7431 173 3908 7432 7434
mp 7428 7429 7435
+ 148 9
= 7437 0
s 10
s 6100
= 7440 0
s 12
s 6975
= 7443 173
refl 7442
law 7445
subst 7444 12 6085 7369 7446
= 7440 173
refl 7439
law 7449
subst 7448 10 12 525 7450
subst 7441 7442 7423 7447 7451
addS 9 0
law 7453
subst 7438 7439 7423 7452 7454
intro 7455
gen 7456
mp 7426 7436 7457
gen 7458
mp 15 7421 7459
intro 7460
+ 1 173
= 7462 173
imp 6 7463
all 7464
ind 6
mp 671 7466 985
+ 1 9
= 7468 0
s 5
= 2020 173
refl 7470
law 7472
subst 7471 5 0 525 7473
addS 1 0
law 7475
subst 7469 7470 173 7474 7476
intro 7477
gen 7478
mp 7465 7467 7479
mp 7 7461 7480
intro 7481
gen 3912
mp 4 7482 7483"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((n0 + (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((n0 + (Nat.succ 0)) * n3) + n2) = 0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (n0 + (Nat.succ 0))) → False)) → False) → (((n1 = n2) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 + (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (n0 + (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (n0 + (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((n0 + (Nat.succ 0)) * n3) + n2) = 0))))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = (n0 + (Nat.succ 0)))) → (((n1 = n2) → False) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)))))))) :=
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
