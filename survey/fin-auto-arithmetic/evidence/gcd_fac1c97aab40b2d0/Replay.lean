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
z
s 1
+ 0 2
= 3 1
v n1
= 5 1
imp 4 6
v n0
+ 2 8
v n5
+ 10 2
= 9 11
bot
imp 12 13
all 14
imp 15 13
v n2
s 17
+ 18 8
= 19 11
imp 20 13
all 21
imp 22 13
* 11 8
+ 24 17
= 25 1
imp 26 13
all 27
imp 28 13
imp 29 13
imp 23 30
imp 31 13
imp 16 32
imp 33 13
imp 7 34
imp 35 13
v n3
= 9 37
imp 38 13
all 39
imp 40 13
= 9 17
imp 41 42
+ 37 8
= 44 2
imp 45 13
all 46
imp 47 13
= 8 1
imp 48 49
imp 50 13
imp 43 51
imp 52 13
s 0
+ 54 8
= 55 10
imp 56 13
all 57
imp 58 13
s 37
+ 60 8
= 61 11
imp 62 13
all 63
imp 64 13
= 17 5
imp 66 13
s 5
+ 68 8
= 69 0
imp 70 13
all 71
imp 72 13
= 61 3
imp 74 13
all 75
imp 76 13
imp 73 77
imp 77 73
imp 79 13
imp 78 80
imp 81 13
imp 67 82
imp 65 83
imp 59 84
imp 53 85
imp 36 86
all 87
all 88
all 89
all 90
all 91"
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
+ 297 54
= 196 511
imp 512 83
all 513
imp 514 83
imp 515 246
+ 116 54
= 318 517
imp 518 83
all 519
imp 520 83
imp 521 255
imp 255 521
hyp
= 517 1
imp 525 246
= 149 511
imp 527 83
all 528
imp 529 83
* 511 0
+ 531 20
= 532 1
imp 533 83
all 534
imp 535 83
imp 536 83
imp 530 537
imp 538 83
imp 515 539
imp 251 275
= 102 54
imp 542 83
all 543
imp 544 83
imp 545 171
= 296 511
imp 547 83
all 548
imp 549 83
= 101 20
= 5 101
imp 552 83
all 553
imp 554 83
+ 1 101
= 556 20
imp 555 557
= 102 1
imp 559 83
all 560
imp 561 83
= 101 1
imp 562 563
imp 564 83
imp 558 565
imp 566 83
= 5 116
imp 568 83
all 569
imp 570 83
imp 571 552
= 117 1
imp 573 83
all 574
imp 575 83
imp 576 171
imp 577 83
imp 572 578
imp 579 83
imp 580 352
spec 505 20 524
spec 581 101 582
+ 511 0
= 584 116
imp 585 83
all 586
imp 587 83
+ 54 8
= 589 101
+ 1 116
= 102 591
imp 592 83
all 593
imp 594 83
+ 591 0
= 596 101
imp 597 83
all 598
imp 599 83
+ 1 297
+ 601 0
= 602 8
imp 603 83
all 604
imp 605 83
= 11 601
imp 607 83
all 608
imp 609 83
= 591 0
imp 610 611
imp 606 612
spec 194 556 524
spec 613 20 614
= 318 591
imp 616 83
all 617
imp 618 83
imp 619 83
= 296 8
imp 621 83
all 622
imp 623 83
imp 624 83
= 11 116
imp 626 83
all 627
imp 628 83
imp 625 629
spec 509 20 524
spec 630 556 631
+ 297 116
+ 54 20
+ 633 634
s 635
+ 636 0
= 637 635
imp 638 83
all 639
imp 640 83
+ 473 589
spec 161 642 524
+ 148 511
+ 644 116
+ 645 0
= 646 635
imp 647 83
all 648
imp 649 83
= 637 645
imp 651 83
all 652
imp 653 83
+ 54 101
+ 471 655
s 656
+ 657 0
+ 470 54
+ 208 659
+ 660 297
= 658 661
imp 662 83
all 663
imp 664 83
+ 661 0
= 666 8
imp 667 83
all 668
imp 669 83
= 658 8
imp 671 83
all 672
imp 673 83
imp 670 674
imp 665 675
v n7
+ 677 470
+ 54 116
+ 678 679
s 680
+ 681 0
= 682 20
imp 683 83
all 684
imp 685 83
= 682 8
imp 687 83
all 688
imp 689 83
imp 97 690
imp 686 691
all 692
+ 9 517
+ 694 101
s 642
spec 114 696 524
spec 693 695 697
spec 676 642 698
+ 696 1
= 700 695
spec 652 1 524
+ 636 1
= 703 0
* 54 8
* 54 101
* 54 116
* 1 297
s 54
+ 708 709
+ 707 710
+ 706 711
+ 463 712
+ 705 713
+ 51 714
= 0 645
= 645 0
* 1 101
+ 718 711
+ 463 719
+ 705 720
+ 51 721
* 1 8
* 1 116
+ 708 1
+ 724 725
+ 706 726
+ 463 727
+ 723 728
+ 51 729
+ 722 730
+ 721 729
= 732 714
+ 1 1
= 734 1
* 54 20
* 54 297
* 1 470
+ 738 709
+ 737 739
+ 724 740
+ 718 741
+ 736 742
+ 738 1
+ 708 744
+ 707 745
+ 718 746
+ 463 747
+ 743 748
+ 707 740
+ 718 750
+ 736 751
= 749 752
+ 51 743
+ 51 748
+ 754 755
+ 51 752
= 756 757
imp 753 758
imp 735 759
* 54 470
* 1 677
+ 762 709
+ 761 763
+ 708 764
+ 724 765
+ 706 766
+ 762 1
+ 738 768
+ 737 769
+ 724 770
+ 718 771
+ 767 772
= 773 8
+ 51 767
+ 51 772
+ 775 776
+ 51 8
= 777 778
imp 774 779
imp 735 780
all 781
= 734 20
* 54 677
v n8
* 1 785
+ 786 709
+ 784 787
+ 738 788
+ 708 789
+ 707 790
+ 786 1
+ 762 792
+ 761 793
+ 708 794
+ 724 795
+ 791 796
= 797 8
+ 51 791
+ 51 796
+ 799 800
= 801 382
imp 798 802
imp 783 803
all 804
all 805
* 54 785
v n9
* 1 808
+ 809 709
+ 807 810
+ 762 811
+ 738 812
+ 737 813
+ 814 101
= 815 8
+ 51 814
+ 51 101
+ 817 818
= 819 382
imp 816 820
imp 783 821
all 822
all 823
all 824
+ 51 116
+ 826 818
= 827 382
imp 474 828
imp 783 829
all 830
all 831
all 832
all 833
= 601 20
+ 826 478
= 836 382
imp 474 837
imp 835 838
all 839
all 840
all 841
all 842
all 843
spec 488 1 524
spec 844 1 845
spec 834 721 846
spec 825 729 847
spec 806 1 848
spec 782 714 849
spec 760 0 850
spec 3 1 524
mp 735 851 852
+ 720 728
= 854 713
+ 54 1
= 856 54
+ 742 747
= 858 751
+ 55 742
+ 51 747
+ 860 861
+ 55 751
= 862 863
imp 859 864
imp 857 865
+ 766 771
= 867 8
+ 55 766
+ 51 771
+ 869 870
+ 55 8
= 871 872
imp 868 873
imp 857 874
all 875
= 856 20
+ 790 795
= 878 8
+ 55 790
+ 51 795
+ 880 881
= 882 382
imp 879 883
imp 877 884
all 885
all 886
+ 813 101
= 888 8
+ 55 813
+ 890 818
= 891 382
imp 889 892
imp 877 893
all 894
all 895
all 896
+ 55 116
+ 898 818
= 899 382
imp 474 900
imp 877 901
all 902
all 903
all 904
all 905
+ 54 297
= 907 20
+ 898 478
= 909 382
imp 474 910
imp 908 911
all 912
all 913
all 914
all 915
all 916
spec 488 54 524
spec 917 1 918
spec 906 720 919
spec 897 728 920
spec 887 54 921
spec 876 713 922
spec 866 8 923
spec 3 54 524
mp 857 924 925
+ 719 727
= 927 712
+ 741 746
= 929 750
+ 51 741
+ 51 746
+ 931 932
+ 51 750
= 933 934
imp 930 935
imp 735 936
+ 765 770
= 938 8
+ 51 765
+ 51 770
+ 940 941
= 942 778
imp 939 943
imp 735 944
all 945
+ 789 794
= 947 8
+ 51 789
+ 51 794
+ 949 950
= 951 382
imp 948 952
imp 783 953
all 954
all 955
+ 812 101
= 957 8
+ 51 812
+ 959 818
= 960 382
imp 958 961
imp 783 962
all 963
all 964
all 965
spec 834 719 846
spec 966 727 967
spec 956 1 968
spec 946 712 969
spec 937 20 970
mp 735 971 852
+ 711 726
= 973 711
+ 1 54
= 975 54
+ 740 745
= 977 740
+ 51 740
+ 55 745
+ 979 980
+ 55 740
= 981 982
imp 978 983
imp 976 984
+ 764 769
= 986 8
+ 51 764
+ 55 769
+ 988 989
= 990 872
imp 987 991
imp 976 992
all 993
= 975 20
+ 788 793
= 996 8
+ 51 788
+ 55 793
+ 998 999
= 1000 382
imp 997 1001
imp 995 1002
all 1003
all 1004
+ 811 101
= 1006 8
+ 51 811
+ 55 101
+ 1008 1009
= 1010 382
imp 1007 1011
imp 995 1012
all 1013
all 1014
all 1015
+ 826 1009
= 1017 382
imp 474 1018
imp 995 1019
all 1020
all 1021
all 1022
all 1023
spec 844 54 845
spec 1024 711 1025
spec 1016 726 1026
spec 1005 54 1027
spec 994 711 1028
spec 985 101 1029
spec 6 54 524
mp 976 1030 1031
+ 710 725
= 1033 710
+ 739 744
= 1035 739
+ 55 739
+ 51 744
+ 1037 1038
= 1039 1037
imp 1036 1040
imp 857 1041
+ 763 768
= 1043 8
+ 55 763
+ 51 768
+ 1045 1046
= 1047 872
imp 1044 1048
imp 857 1049
all 1050
+ 787 792
= 1052 8
+ 55 787
+ 51 792
+ 1054 1055
= 1056 382
imp 1053 1057
imp 877 1058
all 1059
all 1060
+ 810 101
= 1062 8
+ 55 810
+ 1064 818
= 1065 382
imp 1063 1066
imp 877 1067
all 1068
all 1069
all 1070
spec 906 710 919
spec 1071 725 1072
spec 1061 54 1073
spec 1051 710 1074
spec 1042 116 1075
mp 857 1076 925
+ 709 1
= 1078 709
+ 51 709
+ 51 1
+ 1080 1081
= 1082 1080
imp 1079 1083
imp 735 1084
= 1078 8
= 1082 778
imp 1086 1087
imp 735 1088
all 1089
= 1082 382
imp 1086 1091
imp 783 1092
all 1093
all 1094
+ 709 101
= 1096 8
+ 1080 818
= 1098 382
imp 1097 1099
imp 783 1100
all 1101
all 1102
all 1103
spec 834 709 846
spec 1104 1 1105
spec 1095 1 1106
spec 1090 709 1107
spec 1085 297 1108
mp 735 1109 852
spec 3 709 524
mp 1079 1110 1111
mp 1034 1077 1112
mp 974 1032 1113
mp 928 972 1114
mp 855 926 1115
mp 733 853 1116
= 101 730
= 694 722
+ 723 743
= 644 1120
= 116 0
+ 1120 0
= 645 1123
imp 1122 1124
imp 1121 1125
= 660 8
= 297 0
= 661 11
imp 1128 1129
imp 1127 1130
all 1131
+ 677 54
+ 295 1133
= 1134 8
+ 1134 20
= 1136 11
imp 340 1137
imp 1135 1138
all 1139
all 1140
spec 459 694 524
spec 1141 101 1142
spec 1132 722 1143
spec 1126 730 1144
= 644 0
+ 708 54
+ 724 1147
+ 718 1148
+ 463 1149
+ 705 1150
+ 51 1151
+ 707 1147
+ 718 1153
+ 463 1154
+ 723 1155
+ 51 1156
+ 1152 1157
+ 1151 1156
= 1159 721
+ 738 54
+ 708 1161
+ 724 1162
+ 718 1163
+ 736 1164
+ 737 1161
+ 724 1166
+ 718 1167
+ 463 1168
+ 1165 1169
= 1170 743
+ 51 1165
+ 51 1169
+ 1172 1173
= 1174 754
imp 1171 1175
imp 735 1176
+ 762 54
+ 738 1178
+ 708 1179
+ 724 1180
+ 706 1181
+ 761 1178
+ 708 1183
+ 724 1184
+ 718 1185
+ 1182 1186
= 1187 8
+ 51 1182
+ 51 1186
+ 1189 1190
= 1191 778
imp 1188 1192
imp 735 1193
all 1194
+ 786 54
+ 762 1196
+ 738 1197
+ 708 1198
+ 707 1199
+ 784 1196
+ 738 1201
+ 708 1202
+ 724 1203
+ 1200 1204
= 1205 8
+ 51 1200
+ 51 1204
+ 1207 1208
= 1209 382
imp 1206 1210
imp 783 1211
all 1212
all 1213
+ 809 54
+ 786 1215
+ 762 1216
+ 738 1217
+ 737 1218
+ 1219 101
= 1220 8
+ 51 1219
+ 1222 818
= 1223 382
imp 1221 1224
imp 783 1225
all 1226
all 1227
all 1228
spec 834 1151 846
spec 1229 1156 1230
spec 1214 1 1231
spec 1195 721 1232
spec 1177 0 1233
mp 735 1234 852
+ 1150 1155
= 1236 720
+ 1164 1168
= 1238 742
+ 55 1164
+ 51 1168
+ 1240 1241
= 1242 860
imp 1239 1243
imp 857 1244
+ 1181 1185
= 1246 8
+ 55 1181
+ 51 1185
+ 1248 1249
= 1250 872
imp 1247 1251
imp 857 1252
all 1253
+ 1199 1203
= 1255 8
+ 55 1199
+ 51 1203
+ 1257 1258
= 1259 382
imp 1256 1260
imp 877 1261
all 1262
all 1263
+ 1218 101
= 1265 8
+ 55 1218
+ 1267 818
= 1268 382
imp 1266 1269
imp 877 1270
all 1271
all 1272
all 1273
spec 906 1150 919
spec 1274 1155 1275
spec 1264 54 1276
spec 1254 720 1277
spec 1245 8 1278
mp 857 1279 925
+ 1149 1154
= 1281 719
+ 1163 1167
= 1283 741
+ 51 1163
+ 51 1167
+ 1285 1286
= 1287 931
imp 1284 1288
imp 735 1289
+ 1180 1184
= 1291 8
+ 51 1180
+ 51 1184
+ 1293 1294
= 1295 778
imp 1292 1296
imp 735 1297
all 1298
+ 1198 1202
= 1300 8
+ 51 1198
+ 51 1202
+ 1302 1303
= 1304 382
imp 1301 1305
imp 783 1306
all 1307
all 1308
+ 1217 101
= 1310 8
+ 51 1217
+ 1312 818
= 1313 382
imp 1311 1314
imp 783 1315
all 1316
all 1317
all 1318
spec 834 1149 846
spec 1319 1154 1320
spec 1309 1 1321
spec 1299 719 1322
spec 1290 20 1323
mp 735 1324 852
+ 1148 1153
= 1326 711
+ 1162 1166
= 1328 740
+ 51 1162
+ 51 1166
+ 1330 1331
= 1332 979
imp 1329 1333
imp 735 1334
+ 1179 1183
= 1336 8
+ 51 1179
+ 51 1183
+ 1338 1339
= 1340 778
imp 1337 1341
imp 735 1342
all 1343
+ 1197 1201
= 1345 8
+ 51 1197
+ 51 1201
+ 1347 1348
= 1349 382
imp 1346 1350
imp 783 1351
all 1352
all 1353
+ 1216 101
= 1355 8
+ 51 1216
+ 1357 818
= 1358 382
imp 1356 1359
imp 783 1360
all 1361
all 1362
all 1363
spec 834 1148 846
spec 1364 1153 1365
spec 1354 1 1366
spec 1344 711 1367
spec 1335 101 1368
mp 735 1369 852
+ 1147 1147
= 1371 710
+ 1161 1161
= 1373 739
+ 51 1161
+ 55 1161
+ 1375 1376
= 1377 1037
imp 1374 1378
imp 976 1379
+ 1178 1178
= 1381 8
+ 51 1178
+ 55 1178
+ 1383 1384
= 1385 872
imp 1382 1386
imp 976 1387
all 1388
+ 1196 1196
= 1390 8
+ 51 1196
+ 55 1196
+ 1392 1393
= 1394 382
imp 1391 1395
imp 995 1396
all 1397
all 1398
+ 1215 101
= 1400 8
+ 51 1215
+ 1402 1009
= 1403 382
imp 1401 1404
imp 995 1405
all 1406
all 1407
all 1408
spec 1024 1147 1025
spec 1409 1147 1410
spec 1399 54 1411
spec 1389 710 1412
spec 1380 116 1413
mp 976 1414 1031
+ 54 54
= 1416 709
+ 51 54
+ 1418 1418
= 1419 1080
imp 1417 1420
imp 735 1421
= 1416 8
= 1419 778
imp 1423 1424
imp 735 1425
all 1426
= 1419 382
imp 1423 1428
imp 783 1429
all 1430
all 1431
= 655 8
+ 1418 818
= 1434 382
imp 1433 1435
imp 783 1436
all 1437
all 1438
all 1439
spec 834 54 846
spec 1440 54 1441
spec 1432 1 1442
spec 1427 709 1443
spec 1422 297 1444
mp 735 1445 852
= 1416 0
s 856
= 1448 173
refl 1448
law 1450
subst 1449 856 54 925 1451
addS 54 1
law 1453
subst 1447 1448 709 1452 1454
mp 1417 1446 1455
mp 1372 1415 1456
mp 1327 1370 1457
mp 1282 1325 1458
mp 1237 1280 1459
mp 1160 1235 1460
= 517 1157
= 9 1152
+ 723 1165
= 148 1464
= 511 0
+ 1464 0
= 644 1467
imp 1466 1468
imp 1465 1469
= 208 8
= 659 0
= 660 11
imp 1472 1473
imp 1471 1474
all 1475
= 295 8
+ 295 20
= 1478 11
imp 340 1479
imp 1477 1480
all 1481
all 1482
spec 459 9 524
spec 1483 517 1484
spec 1476 1152 1485
spec 1470 1157 1486
= 148 0
= 634 0
+ 723 1150
+ 51 1490
+ 718 726
+ 463 1492
+ 705 1493
+ 51 1494
+ 1491 1495
+ 1490 1494
= 1497 1151
+ 463 1164
+ 724 745
+ 718 1500
+ 736 1501
+ 1499 1502
= 1503 1165
+ 51 1499
+ 51 1502
+ 1505 1506
= 1507 1172
imp 1504 1508
imp 735 1509
+ 718 1181
+ 708 769
+ 724 1512
+ 706 1513
+ 1511 1514
= 1515 8
+ 51 1511
+ 51 1514
+ 1517 1518
= 1519 778
imp 1516 1520
imp 735 1521
all 1522
+ 724 1199
+ 738 793
+ 708 1525
+ 707 1526
+ 1524 1527
= 1528 8
+ 51 1524
+ 51 1527
+ 1530 1531
= 1532 382
imp 1529 1533
imp 783 1534
all 1535
all 1536
+ 708 1218
+ 1538 101
= 1539 8
+ 51 1538
+ 1541 818
= 1542 382
imp 1540 1543
imp 783 1544
all 1545
all 1546
all 1547
spec 834 1490 846
spec 1548 1494 1549
spec 1537 1 1550
spec 1523 1151 1551
spec 1510 0 1552
mp 735 1553 852
+ 1150 1493
= 1555 1150
+ 1164 1501
= 1557 1164
+ 51 1164
+ 55 1501
+ 1559 1560
= 1561 1240
imp 1558 1562
imp 976 1563
+ 1181 1513
= 1565 8
+ 51 1181
+ 55 1513
+ 1567 1568
= 1569 872
imp 1566 1570
imp 976 1571
all 1572
+ 1199 1526
= 1574 8
+ 51 1199
+ 55 1526
+ 1576 1577
= 1578 382
imp 1575 1579
imp 995 1580
all 1581
all 1582
+ 51 1218
+ 1584 1009
= 1585 382
imp 1266 1586
imp 995 1587
all 1588
all 1589
all 1590
spec 1024 1150 1025
spec 1591 1493 1592
spec 1583 54 1593
spec 1573 1150 1594
spec 1564 8 1595
mp 976 1596 1031
+ 1149 1492
= 1598 1149
+ 1163 1500
= 1600 1163
+ 51 1500
+ 1285 1602
= 1603 1285
imp 1601 1604
imp 735 1605
+ 1180 1512
= 1607 8
+ 51 1512
+ 1293 1609
= 1610 778
imp 1608 1611
imp 735 1612
all 1613
+ 1198 1525
= 1615 8
+ 51 1525
+ 1302 1617
= 1618 382
imp 1616 1619
imp 783 1620
all 1621
all 1622
spec 1319 1492 1320
spec 1623 1 1624
spec 1614 1149 1625
spec 1606 20 1626
mp 735 1627 852
+ 1148 726
= 1629 1148
+ 1162 745
= 1631 1162
+ 51 745
+ 1330 1633
= 1634 1330
imp 1632 1635
imp 735 1636
+ 1179 769
= 1638 8
+ 51 769
+ 1338 1640
= 1641 778
imp 1639 1642
imp 735 1643
all 1644
+ 1197 793
= 1646 8
+ 51 793
+ 1347 1648
= 1649 382
imp 1647 1650
imp 783 1651
all 1652
all 1653
spec 1364 726 1365
spec 1654 1 1655
spec 1645 1148 1656
spec 1637 101 1657
mp 735 1658 852
+ 1147 725
= 1660 1147
+ 1161 744
= 1662 1161
+ 1375 1038
= 1664 1375
imp 1663 1665
imp 735 1666
+ 1178 768
= 1668 8
+ 1383 1046
= 1670 778
imp 1669 1671
imp 735 1672
all 1673
+ 1196 792
= 1675 8
+ 1392 1055
= 1677 382
imp 1676 1678
imp 783 1679
all 1680
all 1681
+ 1402 818
= 1683 382
imp 1401 1684
imp 783 1685
all 1686
all 1687
all 1688
spec 834 1147 846
spec 1689 725 1690
spec 1682 1 1691
spec 1674 1147 1692
spec 1667 116 1693
mp 735 1694 852
+ 1418 1081
= 1696 1418
imp 857 1697
imp 735 1698
= 856 8
= 1696 778
imp 1700 1701
imp 735 1702
all 1703
= 1696 382
imp 1700 1705
imp 783 1706
all 1707
all 1708
spec 1440 1 1441
spec 1709 1 1710
spec 1704 54 1711
spec 1699 297 1712
mp 735 1713 852
mp 857 1714 925
mp 1661 1695 1715
mp 1630 1659 1716
mp 1599 1628 1717
mp 1556 1597 1718
mp 1498 1554 1719
= 8 1495
= 54 1491
+ 723 1499
= 54 1723
+ 1723 0
= 634 1725
imp 340 1726
imp 1724 1727
= 54 8
= 101 0
= 655 11
imp 1730 1731
imp 1729 1732
all 1733
= 634 11
imp 340 1735
imp 1729 1736
all 1737
all 1738
spec 459 54 524
spec 1739 8 1740
spec 1734 1491 1741
spec 1728 1495 1742
= 54 1490
= 54 0
+ 723 0
= 54 1746
imp 1745 1747
spec 468 0 524
spec 467 54 1749
spec 1748 1490 1750
= 54 1150
= 54 464
imp 1745 1753
+ 718 0
= 8 1755
imp 93 1756
all 1757
spec 468 8 524
spec 1758 54 1759
spec 1754 1150 1760
= 54 1149
= 54 1755
imp 1745 1763
+ 724 0
= 8 1765
imp 93 1766
all 1767
spec 468 20 524
spec 1768 54 1769
spec 1764 1149 1770
= 54 1148
= 54 1765
imp 1745 1773
+ 708 0
= 8 1775
imp 93 1776
all 1777
spec 468 101 524
spec 1778 54 1779
spec 1774 1148 1780
= 54 1147
= 54 1775
imp 1745 1783
+ 738 0
= 8 1785
imp 93 1786
all 1787
spec 468 116 524
spec 1788 54 1789
spec 1784 1147 1790
= 54 54
= 54 1785
imp 1745 1793
+ 762 0
= 8 1795
imp 93 1796
all 1797
spec 468 297 524
spec 1798 54 1799
spec 1794 54 1800
refl 54
law 1802
mp 1792 1801 1803
mp 1782 1791 1804
mp 1772 1781 1805
mp 1762 1771 1806
mp 1752 1761 1807
mp 1744 1751 1808
mp 1722 1743 1809
+ 723 1502
= 0 1811
= 1811 0
+ 1 8
spec 6 8 524
+ 1 1494
+ 1 1502
= 1817 5
= 1502 0
+ 8 1
add0 8
law 1821
+ 8 1493
+ 20 1501
= 1824 28
= 1501 0
add0 1
law 1827
+ 1 1492
+ 1 1500
= 1830 5
= 1500 0
+ 1 726
+ 1 745
= 1834 5
= 745 0
+ 1 725
+ 1 744
= 1838 5
= 744 0
= 744 2
spec 52 297 524
refl 725
law 1843
subst 1841 708 1 1842 1844
subst 1840 734 1 1828 1845
refl 1837
law 1847
subst 1839 725 1 1846 1848
+ 0 744
= 745 1850
spec 52 116 524
refl 726
law 1853
subst 1851 724 1 1852 1854
subst 1836 1837 734 1849 1855
subst 1836 734 1 1828 1856
refl 1833
law 1858
subst 1835 726 1 1857 1859
+ 0 745
= 1500 1861
spec 52 101 524
refl 1492
law 1864
subst 1862 718 1 1863 1865
subst 1832 1833 734 1860 1866
subst 1832 734 1 1828 1867
refl 1829
law 1869
subst 1831 1492 1 1868 1870
+ 0 1500
= 1501 1872
spec 52 20 524
refl 1493
law 1875
subst 1873 463 1 1874 1876
subst 1826 1829 734 1871 1877
subst 1826 734 1 1828 1878
refl 1823
law 1880
subst 1825 1493 1 1879 1881
+ 0 1501
= 1502 1883
spec 56 8 524
refl 1494
law 1886
subst 1884 705 8 1885 1887
subst 1819 1823 1820 1882 1888
subst 1819 1820 8 1822 1889
refl 1816
law 1891
subst 1818 1494 8 1890 1892
+ 0 1502
= 1811 1894
spec 52 0 524
refl 1495
law 1897
subst 1895 51 1 1896 1898
subst 1813 1816 1814 1893 1899
subst 1813 1814 8 1815 1900
subst 1812 1495 8 1901 1898
mp 1721 1810 1902
subst 1489 1496 1152 1720 1903
spec 461 8 524
subst 1488 589 1152 1904 1905
mp 1463 1487 1906
+ 707 725
+ 718 1908
+ 463 1909
+ 723 1910
+ 51 1911
+ 1912 1491
+ 1911 1490
= 1914 1156
+ 737 744
+ 724 1916
+ 718 1917
+ 463 1918
+ 1919 1499
= 1920 1169
+ 51 1919
+ 1922 1505
= 1923 1173
imp 1921 1924
imp 735 1925
+ 761 768
+ 708 1927
+ 724 1928
+ 718 1929
+ 1930 1511
= 1931 8
+ 51 1930
+ 1933 1517
= 1934 778
imp 1932 1935
imp 735 1936
all 1937
+ 784 792
+ 738 1939
+ 708 1940
+ 724 1941
+ 1942 1524
= 1943 8
+ 51 1942
+ 1945 1530
= 1946 382
imp 1944 1947
imp 783 1948
all 1949
all 1950
+ 809 1
+ 807 1952
+ 762 1953
+ 738 1954
+ 708 1955
+ 1956 101
= 1957 8
+ 51 1956
+ 1959 818
= 1960 382
imp 1958 1961
imp 783 1962
all 1963
all 1964
all 1965
spec 834 1911 846
spec 1966 1490 1967
spec 1951 1 1968
spec 1938 1156 1969
spec 1926 0 1970
mp 735 1971 852
+ 1910 1150
= 1973 1155
+ 1918 1164
= 1975 1168
+ 51 1918
+ 1977 1559
= 1978 1241
imp 1976 1979
imp 735 1980
+ 1929 1181
= 1982 8
+ 51 1929
+ 1984 1567
= 1985 778
imp 1983 1986
imp 735 1987
all 1988
+ 1941 1199
= 1990 8
+ 51 1941
+ 1992 1576
= 1993 382
imp 1991 1994
imp 783 1995
all 1996
all 1997
+ 1955 101
= 1999 8
+ 51 1955
+ 2001 818
= 2002 382
imp 2000 2003
imp 783 2004
all 2005
all 2006
all 2007
spec 834 1910 846
spec 2008 1150 2009
spec 1998 1 2010
spec 1989 1155 2011
spec 1981 8 2012
mp 735 2013 852
+ 1909 1149
= 2015 1154
+ 1917 1163
= 2017 1167
+ 51 1917
+ 2019 1285
= 2020 1286
imp 2018 2021
imp 735 2022
+ 1928 1180
= 2024 8
+ 51 1928
+ 2026 1293
= 2027 778
imp 2025 2028
imp 735 2029
all 2030
+ 1940 1198
= 2032 8
+ 51 1940
+ 2034 1302
= 2035 382
imp 2033 2036
imp 783 2037
all 2038
all 2039
+ 1954 101
= 2041 8
+ 51 1954
+ 2043 818
= 2044 382
imp 2042 2045
imp 783 2046
all 2047
all 2048
all 2049
spec 834 1909 846
spec 2050 1149 2051
spec 2040 1 2052
spec 2031 1154 2053
spec 2023 20 2054
mp 735 2055 852
+ 1908 1148
= 2057 1153
+ 1916 1162
= 2059 1166
+ 51 1916
+ 2061 1330
= 2062 1331
imp 2060 2063
imp 735 2064
+ 1927 1179
= 2066 8
+ 51 1927
+ 2068 1338
= 2069 778
imp 2067 2070
imp 735 2071
all 2072
+ 1939 1197
= 2074 8
+ 51 1939
+ 2076 1347
= 2077 382
imp 2075 2078
imp 783 2079
all 2080
all 2081
+ 1953 101
= 2083 8
+ 51 1953
+ 2085 818
= 2086 382
imp 2084 2087
imp 783 2088
all 2089
all 2090
all 2091
spec 834 1908 846
spec 2092 1148 2093
spec 2082 1 2094
spec 2073 1153 2095
spec 2065 101 2096
mp 735 2097 852
+ 725 1147
= 2099 1147
+ 744 1161
= 2101 1161
+ 55 744
+ 2103 1375
= 2104 1376
imp 2102 2105
imp 857 2106
+ 768 1178
= 2108 8
+ 55 768
+ 2110 1383
= 2111 872
imp 2109 2112
imp 857 2113
all 2114
+ 792 1196
= 2116 8
+ 55 792
+ 2118 1392
= 2119 382
imp 2117 2120
imp 877 2121
all 2122
all 2123
+ 1952 101
= 2125 8
+ 55 1952
+ 2127 818
= 2128 382
imp 2126 2129
imp 877 2130
all 2131
all 2132
all 2133
spec 906 725 919
spec 2134 1147 2135
spec 2124 54 2136
spec 2115 1147 2137
spec 2107 116 2138
mp 857 2139 925
+ 1081 1418
= 2141 1418
imp 976 2142
imp 735 2143
= 975 8
= 2141 778
imp 2145 2146
imp 735 2147
all 2148
= 2141 382
imp 2145 2150
imp 783 2151
all 2152
all 2153
= 556 8
+ 1081 818
= 2156 382
imp 2155 2157
imp 783 2158
all 2159
all 2160
all 2161
spec 834 1 846
spec 2162 54 2163
spec 2154 1 2164
spec 2149 54 2165
spec 2144 297 2166
mp 735 2167 852
mp 976 2168 1031
mp 2100 2140 2169
mp 2058 2098 2170
mp 2016 2056 2171
mp 1974 2014 2172
mp 1915 1972 2173
= 116 1912
+ 723 1919
= 297 2176
+ 2176 0
= 511 2178
imp 1745 2179
imp 2177 2180
= 470 8
= 659 11
imp 1745 2183
imp 2182 2184
all 2185
= 677 8
+ 677 20
= 2188 11
imp 340 2189
imp 2187 2190
all 2191
all 2192
spec 459 116 524
spec 2193 54 2194
spec 2186 1912 2195
spec 2181 1491 2196
= 0 2176
= 2176 0
spec 6 116 524
+ 1 1911
+ 1 1919
= 2202 5
= 1919 0
+ 1 1910
+ 1 1918
= 2206 5
= 1918 0
+ 1 1909
+ 1 1917
= 2210 5
= 1917 0
+ 1 1908
+ 1 1916
= 2214 5
= 1916 0
+ 116 1
add0 116
law 2218
+ 116 725
+ 297 744
+ 297 0
= 2221 2222
refl 2220
law 2224
subst 2223 725 1 1846 2225
= 1916 1850
spec 56 116 524
refl 1908
law 2229
subst 2227 707 116 2228 2230
subst 2216 2220 2217 2226 2231
subst 2216 2217 116 2219 2232
refl 2213
law 2234
subst 2215 1908 116 2233 2235
+ 0 1916
= 1917 2237
refl 1909
law 2239
subst 2238 718 1 1863 2240
subst 2212 2213 591 2236 2241
subst 2212 591 116 2200 2242
refl 2209
law 2244
subst 2211 1909 116 2243 2245
+ 0 1917
= 1918 2247
refl 1910
law 2249
subst 2248 463 1 1874 2250
subst 2208 2209 591 2246 2251
subst 2208 591 116 2200 2252
refl 2205
law 2254
subst 2207 1910 116 2253 2255
+ 0 1918
= 1919 2257
spec 52 8 524
refl 1911
law 2260
subst 2258 723 1 2259 2261
subst 2204 2205 591 2256 2262
subst 2204 591 116 2200 2263
refl 2201
law 2265
subst 2203 1911 116 2264 2266
+ 0 1919
= 2176 2268
refl 1912
law 2270
subst 2269 51 1 1896 2271
subst 2199 2201 591 2267 2272
subst 2199 591 116 2200 2273
subst 2198 1912 116 2274 2271
mp 2175 2197 2275
mp 1722 2276 1809
subst 1466 1913 1157 2174 2277
mp 1462 1907 2278
subst 1146 1158 722 1461 2279
mp 1119 1145 2280
+ 723 748
= 0 2282
= 2282 0
spec 6 101 524
+ 1 729
+ 1 748
= 2287 5
= 748 0
+ 1 728
+ 1 747
= 2291 5
= 747 0
+ 1 727
+ 1 746
= 2295 5
= 746 0
+ 101 1
add0 101
law 2299
+ 101 726
+ 116 745
= 2302 117
refl 2301
law 2304
subst 2303 726 1 1857 2305
= 746 1861
spec 56 101 524
refl 727
law 2309
subst 2307 706 101 2308 2310
subst 2297 2301 2298 2306 2311
subst 2297 2298 101 2300 2312
refl 2294
law 2314
subst 2296 727 101 2313 2315
+ 0 746
= 747 2317
refl 728
law 2319
subst 2318 463 1 1874 2320
subst 2293 2294 556 2316 2321
subst 2293 556 101 2285 2322
refl 2290
law 2324
subst 2292 728 101 2323 2325
+ 0 747
= 748 2327
refl 729
law 2329
subst 2328 723 1 2259 2330
subst 2289 2290 556 2326 2331
subst 2289 556 101 2285 2332
refl 2286
law 2334
subst 2288 729 101 2333 2335
+ 0 748
= 2282 2337
refl 730
law 2339
subst 2338 51 1 1896 2340
subst 2284 2286 556 2336 2341
subst 2284 556 101 2285 2342
subst 2283 730 101 2343 2340
mp 1118 2281 2344
subst 717 731 715 1117 2345
refl 695
law 2347
subst 716 695 715 2346 2348
+ 723 1493
+ 51 2350
+ 715 2351
+ 714 2350
= 2353 714
+ 463 1501
+ 752 2355
= 2356 752
+ 51 2355
+ 757 2358
= 2359 757
imp 2357 2360
imp 735 2361
+ 737 764
+ 724 2363
+ 706 2364
+ 718 1513
+ 2365 2366
= 2367 8
+ 51 2365
+ 51 2366
+ 2369 2370
= 2371 778
imp 2368 2372
imp 735 2373
all 2374
+ 761 788
+ 708 2376
+ 707 2377
+ 724 1526
+ 2378 2379
= 2380 8
+ 51 2378
+ 51 2379
+ 2382 2383
= 2384 382
imp 2381 2385
imp 783 2386
all 2387
all 2388
+ 784 811
+ 738 2390
+ 737 2391
+ 2392 101
= 2393 8
+ 51 2392
+ 2395 818
= 2396 382
imp 2394 2397
imp 783 2398
all 2399
all 2400
all 2401
spec 834 714 846
spec 2402 2350 2403
spec 2389 1 2404
spec 2375 714 2405
spec 2362 0 2406
mp 735 2407 852
+ 713 1493
= 2409 713
+ 751 1501
= 2411 751
+ 51 1501
+ 863 2413
= 2414 863
imp 2412 2415
imp 857 2416
+ 2364 1513
= 2418 8
+ 55 2364
+ 51 1513
+ 2420 2421
= 2422 872
imp 2419 2423
imp 857 2424
all 2425
+ 2377 1526
= 2427 8
+ 55 2377
+ 51 1526
+ 2429 2430
= 2431 382
imp 2428 2432
imp 877 2433
all 2434
all 2435
+ 2391 101
= 2437 8
+ 55 2391
+ 2439 818
= 2440 382
imp 2438 2441
imp 877 2442
all 2443
all 2444
all 2445
spec 906 713 919
spec 2446 1493 2447
spec 2436 54 2448
spec 2426 713 2449
spec 2417 8 2450
mp 857 2451 925
+ 712 1492
= 2453 712
+ 750 1500
= 2455 750
+ 934 1602
= 2457 934
imp 2456 2458
imp 735 2459
+ 2363 1512
= 2461 8
+ 51 2363
+ 2463 1609
= 2464 778
imp 2462 2465
imp 735 2466
all 2467
+ 2376 1525
= 2469 8
+ 51 2376
+ 2471 1617
= 2472 382
imp 2470 2473
imp 783 2474
all 2475
all 2476
+ 2390 101
= 2478 8
+ 51 2390
+ 2480 818
= 2481 382
imp 2479 2482
imp 783 2483
all 2484
all 2485
all 2486
spec 834 712 846
spec 2487 1492 2488
spec 2477 1 2489
spec 2468 712 2490
spec 2460 20 2491
mp 735 2492 852
+ 982 1633
= 2494 982
imp 978 2495
imp 857 2496
+ 55 764
+ 2498 1640
= 2499 872
imp 987 2500
imp 857 2501
all 2502
+ 55 788
+ 2504 1648
= 2505 382
imp 997 2506
imp 877 2507
all 2508
all 2509
+ 55 811
+ 2511 818
= 2512 382
imp 1007 2513
imp 877 2514
all 2515
all 2516
all 2517
spec 906 711 919
spec 2518 726 2519
spec 2510 54 2520
spec 2503 711 2521
spec 2497 101 2522
mp 857 2523 925
mp 974 2524 1113
mp 2454 2493 2525
mp 2410 2452 2526
mp 2354 2408 2527
= 1 2351
= 696 715
+ 723 752
= 636 2531
= 1 0
+ 2531 0
= 703 2534
imp 2533 2535
imp 2532 2536
= 657 8
+ 657 1
= 2539 11
imp 2533 2540
imp 2538 2541
all 2542
= 681 8
+ 681 20
= 2545 11
imp 340 2546
imp 2544 2547
all 2548
all 2549
spec 459 696 524
spec 2550 1 2551
spec 2543 715 2552
spec 2537 2351 2553
= 636 0
+ 54 642
+ 54 635
= 2557 0
+ 706 1153
+ 463 2559
+ 705 2560
+ 51 2561
+ 1491 2562
+ 1490 2561
= 2564 714
+ 707 1166
+ 718 2566
+ 736 2567
+ 1499 2568
= 2569 752
+ 51 2568
+ 1505 2571
= 2572 757
imp 2570 2573
imp 735 2574
+ 737 1183
+ 724 2576
+ 706 2577
+ 1511 2578
= 2579 8
+ 51 2578
+ 1517 2581
= 2582 778
imp 2580 2583
imp 735 2584
all 2585
+ 761 1201
+ 708 2587
+ 707 2588
+ 1524 2589
= 2590 8
+ 51 2589
+ 1530 2592
= 2593 382
imp 2591 2594
imp 783 2595
all 2596
all 2597
spec 1548 2561 1549
spec 2598 1 2599
spec 2586 714 2600
spec 2575 0 2601
mp 735 2602 852
+ 1150 2560
= 2604 713
+ 1164 2567
= 2606 751
+ 55 2567
+ 1559 2608
= 2609 863
imp 2607 2610
imp 976 2611
+ 1181 2577
= 2613 8
+ 55 2577
+ 1567 2615
= 2616 872
imp 2614 2617
imp 976 2618
all 2619
+ 1199 2588
= 2621 8
+ 55 2588
+ 1576 2623
= 2624 382
imp 2622 2625
imp 995 2626
all 2627
all 2628
spec 1591 2560 1592
spec 2629 54 2630
spec 2620 713 2631
spec 2612 8 2632
mp 976 2633 1031
+ 1149 2559
= 2635 712
+ 1163 2566
= 2637 750
+ 51 2566
+ 1285 2639
= 2640 934
imp 2638 2641
imp 735 2642
+ 1180 2576
= 2644 8
+ 51 2576
+ 1293 2646
= 2647 778
imp 2645 2648
imp 735 2649
all 2650
+ 1198 2587
= 2652 8
+ 51 2587
+ 1302 2654
= 2655 382
imp 2653 2656
imp 783 2657
all 2658
all 2659
spec 1319 2559 1320
spec 2660 1 2661
spec 2651 712 2662
spec 2643 20 2663
mp 735 2664 852
+ 55 1166
+ 1330 2666
= 2667 982
imp 1329 2668
imp 976 2669
+ 55 1183
+ 1338 2671
= 2672 872
imp 1337 2673
imp 976 2674
all 2675
+ 55 1201
+ 1347 2677
= 2678 382
imp 1346 2679
imp 995 2680
all 2681
all 2682
+ 1357 1009
= 2684 382
imp 1356 2685
imp 995 2686
all 2687
all 2688
all 2689
spec 1024 1148 1025
spec 2690 1153 2691
spec 2683 54 2692
spec 2676 711 2693
spec 2670 101 2694
mp 976 2695 1031
mp 1327 2696 1457
mp 2636 2665 2697
mp 2605 2634 2698
mp 2565 2603 2699
= 642 2562
= 635 0
= 2557 1725
imp 2702 2703
imp 1724 2704
= 656 0
+ 54 656
= 2707 11
imp 2706 2708
imp 1729 2709
all 2710
spec 1739 642 1740
spec 2711 1491 2712
spec 2705 2562 2713
mp 1722 2714 1809
+ 706 1908
+ 463 2716
+ 723 2717
+ 51 2718
+ 2719 1152
+ 2718 1151
= 2721 2561
+ 707 1916
+ 718 2723
+ 463 2724
+ 2725 1165
= 2726 2568
+ 51 2725
+ 2728 1172
= 2729 2571
imp 2727 2730
imp 735 2731
+ 737 1927
+ 724 2733
+ 718 2734
+ 2735 1182
= 2736 8
+ 51 2735
+ 2738 1189
= 2739 778
imp 2737 2740
imp 735 2741
all 2742
+ 761 1939
+ 708 2744
+ 724 2745
+ 2746 1200
= 2747 8
+ 51 2746
+ 2749 1207
= 2750 382
imp 2748 2751
imp 783 2752
all 2753
all 2754
+ 784 1953
+ 738 2756
+ 708 2757
+ 2758 101
= 2759 8
+ 51 2758
+ 2761 818
= 2762 382
imp 2760 2763
imp 783 2764
all 2765
all 2766
all 2767
spec 834 2718 846
spec 2768 1151 2769
spec 2755 1 2770
spec 2743 2561 2771
spec 2732 0 2772
mp 735 2773 852
+ 2717 1150
= 2775 2560
+ 2724 1164
= 2777 2567
+ 51 2724
+ 2779 1240
= 2780 2608
imp 2778 2781
imp 976 2782
+ 2734 1181
= 2784 8
+ 51 2734
+ 2786 1248
= 2787 872
imp 2785 2788
imp 976 2789
all 2790
+ 2745 1199
= 2792 8
+ 51 2745
+ 2794 1257
= 2795 382
imp 2793 2796
imp 995 2797
all 2798
all 2799
+ 2757 101
= 2801 8
+ 51 2757
+ 2803 1009
= 2804 382
imp 2802 2805
imp 995 2806
all 2807
all 2808
all 2809
spec 1024 2717 1025
spec 2810 1150 2811
spec 2800 54 2812
spec 2791 2560 2813
spec 2783 8 2814
mp 976 2815 1031
+ 2716 1149
= 2817 2559
+ 2723 1163
= 2819 2566
+ 51 2723
+ 2821 1285
= 2822 2639
imp 2820 2823
imp 735 2824
+ 2733 1180
= 2826 8
+ 51 2733
+ 2828 1293
= 2829 778
imp 2827 2830
imp 735 2831
all 2832
+ 2744 1198
= 2834 8
+ 51 2744
+ 2836 1302
= 2837 382
imp 2835 2838
imp 783 2839
all 2840
all 2841
+ 2756 101
= 2843 8
+ 51 2756
+ 2845 818
= 2846 382
imp 2844 2847
imp 783 2848
all 2849
all 2850
all 2851
spec 834 2716 846
spec 2852 1149 2853
spec 2842 1 2854
spec 2833 2559 2855
spec 2825 20 2856
mp 735 2857 852
+ 55 1916
+ 2859 1330
= 2860 2666
imp 2060 2861
imp 857 2862
+ 55 1927
+ 2864 1338
= 2865 872
imp 2067 2866
imp 857 2867
all 2868
+ 55 1939
+ 2870 1347
= 2871 382
imp 2075 2872
imp 877 2873
all 2874
all 2875
+ 55 1953
+ 2877 818
= 2878 382
imp 2084 2879
imp 877 2880
all 2881
all 2882
all 2883
spec 906 1908 919
spec 2884 1148 2885
spec 2876 54 2886
spec 2869 1153 2887
spec 2863 101 2888
mp 857 2889 925
mp 2058 2890 2170
mp 2818 2858 2891
mp 2776 2816 2892
mp 2722 2774 2893
= 589 1152
= 473 2719
+ 723 2725
= 633 2897
+ 2897 0
= 635 2899
imp 1489 2900
imp 2898 2901
= 471 8
= 655 0
= 656 11
imp 2904 2905
imp 2903 2906
all 2907
= 678 8
+ 678 20
= 2910 11
imp 340 2911
imp 2909 2912
all 2913
all 2914
spec 459 473 524
spec 2915 589 2916
spec 2908 2719 2917
spec 2902 1152 2918
= 633 0
+ 1912 730
+ 1911 729
= 2922 2718
+ 1919 748
= 2924 2725
+ 1922 755
= 2926 2728
imp 2925 2927
imp 735 2928
+ 1930 772
= 2930 8
+ 1933 776
= 2932 778
imp 2931 2933
imp 735 2934
all 2935
+ 1942 796
= 2937 8
+ 1945 800
= 2939 382
imp 2938 2940
imp 783 2941
all 2942
all 2943
spec 1966 729 1967
spec 2944 1 2945
spec 2936 2718 2946
spec 2929 0 2947
mp 735 2948 852
+ 1910 728
= 2950 2717
+ 1918 747
= 2952 2724
+ 1977 861
= 2954 2779
imp 2953 2955
imp 735 2956
+ 1929 771
= 2958 8
+ 1984 870
= 2960 778
imp 2959 2961
imp 735 2962
all 2963
+ 1941 795
= 2965 8
+ 1992 881
= 2967 382
imp 2966 2968
imp 783 2969
all 2970
all 2971
spec 2008 728 2009
spec 2972 1 2973
spec 2964 2717 2974
spec 2957 8 2975
mp 735 2976 852
+ 1909 727
= 2978 2716
+ 1917 746
= 2980 2723
+ 2019 932
= 2982 2821
imp 2981 2983
imp 735 2984
+ 1928 770
= 2986 8
+ 2026 941
= 2988 778
imp 2987 2989
imp 735 2990
all 2991
+ 1940 794
= 2993 8
+ 2034 950
= 2995 382
imp 2994 2996
imp 783 2997
all 2998
all 2999
spec 2050 727 2051
spec 3000 1 3001
spec 2992 2716 3002
spec 2985 20 3003
mp 735 3004 852
+ 1908 726
= 3006 1908
+ 1916 745
= 3008 1916
+ 2061 980
= 3010 2859
imp 3009 3011
imp 976 3012
+ 1927 769
= 3014 8
+ 2068 989
= 3016 872
imp 3015 3017
imp 976 3018
all 3019
+ 1939 793
= 3021 8
+ 2076 999
= 3023 382
imp 3022 3024
imp 995 3025
all 3026
all 3027
+ 2085 1009
= 3029 382
imp 2084 3030
imp 995 3031
all 3032
all 3033
all 3034
spec 1024 1908 1025
spec 3035 726 3036
spec 3028 54 3037
spec 3020 1908 3038
spec 3013 101 3039
mp 976 3040 1031
+ 725 725
= 3042 725
+ 744 744
= 3044 744
+ 2103 1038
= 3046 2103
imp 3045 3047
imp 857 3048
+ 768 768
= 3050 8
+ 2110 1046
= 3052 872
imp 3051 3053
imp 857 3054
all 3055
+ 792 792
= 3057 8
+ 2118 1055
= 3059 382
imp 3058 3060
imp 877 3061
all 3062
all 3063
spec 2134 725 2135
spec 3064 54 3065
spec 3056 725 3066
spec 3049 116 3067
mp 857 3068 925
+ 1081 1081
= 3070 1081
imp 735 3071
imp 735 3072
= 734 8
= 3070 778
imp 3074 3075
imp 735 3076
all 3077
= 3070 382
imp 3074 3079
imp 783 3080
all 3081
all 3082
spec 2162 1 2163
spec 3083 1 3084
spec 3078 1 3085
spec 3073 297 3086
mp 735 3087 852
mp 735 3088 852
mp 3043 3069 3089
mp 3007 3041 3090
mp 2979 3005 3091
mp 2951 2977 3092
mp 2923 2949 3093
= 633 2178
imp 1122 3095
imp 2177 3096
= 471 11
imp 1128 3098
imp 2182 3099
all 3100
spec 2193 101 2194
spec 3101 1912 3102
spec 3097 730 3103
mp 2175 3104 2275
mp 1118 3105 2344
subst 2920 2921 2719 3094 3106
mp 2896 2919 3107
mp 2895 3108 1904
subst 2702 2720 2562 2894 3109
mp 2701 2715 3110
subst 2558 2563 715 2700 3111
spec 461 642 524
subst 2555 2556 715 3112 3113
mp 2530 2554 3114
= 1 2350
= 1 1746
imp 2533 3117
spec 467 1 1749
spec 3118 2350 3119
= 1 1493
= 1 464
imp 2533 3122
spec 1758 1 1759
spec 3123 1493 3124
= 1 1492
= 1 1755
imp 2533 3127
spec 1768 1 1769
spec 3128 1492 3129
= 1 726
= 1 1765
imp 2533 3132
spec 1778 1 1779
spec 3133 726 3134
= 1 725
= 1 1775
imp 2533 3137
spec 1788 1 1789
spec 3138 725 3139
= 1 1
= 1 1785
imp 2533 3142
spec 1798 1 1799
spec 3143 1 3144
refl 1
law 3146
mp 3141 3145 3147
mp 3136 3140 3148
mp 3131 3135 3149
mp 3126 3130 3150
mp 3121 3125 3151
mp 3116 3120 3152
mp 2529 3115 3153
subst 704 2352 715 2528 3154
subst 704 715 695 2349 3155
mp 701 702 3156
intro 3157
mp 654 699 3158
= 117 634
imp 3160 83
all 3161
imp 3162 83
+ 644 0
= 3164 633
imp 3165 83
all 3166
imp 3167 83
+ 660 0
= 3169 471
imp 3170 83
all 3171
imp 3172 83
= 2222 8
imp 3174 83
all 3175
imp 3176 83
+ 471 8
= 666 3178
imp 3179 83
all 3180
imp 3181 83
imp 3177 3182
imp 3173 3183
+ 1134 0
= 3185 678
imp 3186 83
all 3187
imp 3188 83
+ 1136 0
+ 678 8
= 3190 3191
imp 3192 83
all 3193
imp 3194 83
imp 97 3195
imp 3189 3196
all 3197
+ 785 54
+ 298 3199
+ 3200 0
= 3201 101
imp 3202 83
all 3203
imp 3204 83
+ 3200 20
+ 3206 0
= 3207 124
imp 3208 83
all 3209
imp 3210 83
imp 97 3211
imp 3205 3212
all 3213
all 3214
spec 133 694 524
spec 3215 473 3216
spec 3198 101 3217
spec 3184 589 3218
= 149 297
imp 3220 83
all 3221
imp 3222 83
= 318 470
imp 3224 83
all 3225
imp 3226 83
+ 659 0
= 3228 8
imp 3229 83
all 3230
imp 3231 83
+ 470 8
= 3169 3233
imp 3234 83
all 3235
imp 3236 83
imp 3232 3237
imp 3227 3238
= 296 677
imp 3240 83
all 3241
imp 3242 83
+ 1478 0
+ 677 8
= 3244 3245
imp 3246 83
all 3247
imp 3248 83
imp 97 3249
imp 3243 3250
all 3251
+ 298 0
= 3253 101
imp 3254 83
all 3255
imp 3256 83
+ 298 20
+ 3258 0
= 3259 124
imp 3260 83
all 3261
imp 3262 83
imp 97 3263
imp 3257 3264
all 3265
all 3266
spec 133 9 524
spec 3267 116 3268
spec 3252 517 3269
spec 3239 101 3270
mp 3223 3271 524
mp 588 3272 524
mp 3168 3219 3273
= 101 589
imp 1122 3177
spec 99 101 524
spec 3276 589 3277
= 0 634
refl 589
law 3280
subst 3279 589 101 524 3281
mp 3275 3278 3282
mp 3163 3274 3283
mp 650 3159 3284
mp 641 643 3285
intro 3286
mp 620 632 3287
mp 600 615 3288
s 591
+ 3290 0
= 3291 101
imp 3292 83
all 3293
imp 3294 83
imp 3295 83
s 601
+ 3297 0
= 3298 8
imp 3299 83
all 3300
imp 3301 83
imp 3302 83
imp 3303 610
spec 509 556 524
spec 3304 20 3305
s 556
+ 3307 0
= 3308 556
imp 3309 83
all 3310
imp 3311 83
+ 1 20
spec 161 3313 524
+ 101 3290
+ 3315 0
= 3316 556
imp 3317 83
all 3318
imp 3319 83
= 3308 3315
imp 3321 83
all 3322
imp 3323 83
+ 116 3297
= 3291 3325
imp 3326 83
all 3327
imp 3328 83
+ 3325 0
= 3330 8
imp 3331 83
all 3332
imp 3333 83
= 3291 8
imp 3335 83
all 3336
imp 3337 83
imp 3334 3338
imp 3329 3339
= 3298 20
imp 3341 83
all 3342
imp 3343 83
imp 97 3302
imp 3344 3345
all 3346
+ 20 3307
s 3313
spec 114 3349 524
spec 3347 3348 3350
spec 3340 3313 3351
+ 3349 101
= 3353 3348
spec 3322 101 524
+ 3307 116
= 3356 0
+ 706 1148
+ 736 3358
+ 723 3359
+ 51 3360
= 0 3315
= 3315 0
+ 736 1492
+ 723 3364
+ 51 3365
+ 463 3358
+ 723 3367
+ 51 3368
+ 3366 3369
+ 3365 3368
= 3371 3360
+ 706 1500
+ 463 3373
+ 707 1162
+ 718 3375
+ 463 3376
+ 3374 3377
+ 706 3375
+ 463 3379
= 3378 3380
+ 51 3374
+ 51 3377
+ 3382 3383
+ 51 3380
= 3384 3385
imp 3381 3386
imp 735 3387
+ 707 1512
+ 718 3389
+ 737 1179
+ 724 3391
+ 718 3392
+ 3390 3393
= 3394 8
+ 51 3390
+ 51 3393
+ 3396 3397
= 3398 778
imp 3395 3399
imp 735 3400
all 3401
+ 737 1525
+ 724 3403
+ 761 1197
+ 708 3405
+ 724 3406
+ 3404 3407
= 3408 8
+ 51 3404
+ 51 3407
+ 3410 3411
= 3412 382
imp 3409 3413
imp 783 3414
all 3415
all 3416
+ 786 1952
+ 762 3418
+ 761 3419
+ 708 3420
+ 3421 101
= 3422 8
+ 51 3421
+ 3424 818
= 3425 382
imp 3423 3426
imp 783 3427
all 3428
all 3429
all 3430
spec 834 3365 846
spec 3431 3368 3432
spec 3417 1 3433
spec 3402 3360 3434
spec 3388 0 3435
mp 735 3436 852
+ 3364 3367
= 3438 3359
+ 3373 3376
= 3440 3379
+ 51 3373
+ 51 3376
+ 3442 3443
+ 51 3379
= 3444 3445
imp 3441 3446
imp 735 3447
+ 3389 3392
= 3449 8
+ 51 3389
+ 51 3392
+ 3451 3452
= 3453 778
imp 3450 3454
imp 735 3455
all 3456
+ 3403 3406
= 3458 8
+ 51 3403
+ 51 3406
+ 3460 3461
= 3462 382
imp 3459 3463
imp 783 3464
all 3465
all 3466
+ 3420 101
= 3468 8
+ 51 3420
+ 3470 818
= 3471 382
imp 3469 3472
imp 783 3473
all 3474
all 3475
all 3476
spec 834 3364 846
spec 3477 3367 3478
spec 3467 1 3479
spec 3457 3359 3480
spec 3448 8 3481
mp 735 3482 852
+ 1492 3358
= 3484 3358
+ 1500 3375
= 3486 3375
+ 55 1500
+ 51 3375
+ 3488 3489
+ 55 3375
= 3490 3491
imp 3487 3492
imp 857 3493
+ 1512 3391
= 3495 8
+ 55 1512
+ 51 3391
+ 3497 3498
= 3499 872
imp 3496 3500
imp 857 3501
all 3502
+ 1525 3405
= 3504 8
+ 55 1525
+ 51 3405
+ 3506 3507
= 3508 382
imp 3505 3509
imp 877 3510
all 3511
all 3512
+ 3419 101
= 3514 8
+ 55 3419
+ 3516 818
= 3517 382
imp 3515 3518
imp 877 3519
all 3520
all 3521
all 3522
spec 906 1492 919
spec 3523 3358 3524
spec 3513 54 3525
spec 3503 3358 3526
spec 3494 20 3527
mp 857 3528 925
+ 726 1148
= 3530 1148
+ 745 1162
= 3532 1162
+ 55 1162
+ 1633 3534
= 3535 3534
imp 3533 3536
imp 976 3537
+ 769 1179
= 3539 8
+ 55 1179
+ 1640 3541
= 3542 872
imp 3540 3543
imp 976 3544
all 3545
+ 793 1197
= 3547 8
+ 55 1197
+ 1648 3549
= 3550 382
imp 3548 3551
imp 995 3552
all 3553
all 3554
+ 3418 101
= 3556 8
+ 51 3418
+ 3558 1009
= 3559 382
imp 3557 3560
imp 995 3561
all 3562
all 3563
all 3564
spec 1024 726 1025
spec 3565 1148 3566
spec 3555 54 3567
spec 3546 1148 3568
spec 3538 101 3569
mp 976 3570 1031
+ 1038 1375
= 3572 1375
imp 2102 3573
imp 735 3574
+ 1046 1383
= 3576 778
imp 2109 3577
imp 735 3578
all 3579
+ 1055 1392
= 3581 382
imp 2117 3582
imp 783 3583
all 3584
all 3585
+ 51 1952
+ 3587 818
= 3588 382
imp 2126 3589
imp 783 3590
all 3591
all 3592
all 3593
spec 834 725 846
spec 3594 1147 3595
spec 3586 1 3596
spec 3580 1147 3597
spec 3575 116 3598
mp 735 3599 852
mp 2100 3600 2169
mp 3531 3571 3601
mp 3485 3529 3602
mp 3439 3483 3603
mp 3372 3437 3604
= 3307 3369
= 20 3366
+ 723 3374
= 101 3608
= 3290 0
+ 3608 0
= 3315 3611
imp 3610 3612
imp 3609 3613
= 116 8
= 3297 0
= 3325 11
imp 3616 3617
imp 3615 3618
all 3619
= 297 8
+ 297 20
= 3622 11
imp 340 3623
imp 3621 3624
all 3625
all 3626
spec 459 20 524
spec 3627 3307 3628
spec 3620 3366 3629
spec 3614 3369 3630
= 0 3608
= 3608 0
spec 6 20 524
+ 1 3365
+ 1 3374
= 3636 5
= 3374 0
+ 1 3364
+ 1 3373
= 3640 5
= 3373 0
+ 20 1
add0 20
law 3644
+ 20 1492
+ 101 1500
= 3647 102
refl 3646
law 3649
subst 3648 1492 1 1868 3650
= 3373 1872
spec 56 20 524
refl 3364
law 3654
subst 3652 736 20 3653 3655
subst 3642 3646 3643 3651 3656
subst 3642 3643 20 3645 3657
refl 3639
law 3659
subst 3641 3364 20 3658 3660
+ 0 3373
= 3374 3662
refl 3365
law 3664
subst 3663 723 1 2259 3665
subst 3638 3639 3313 3661 3666
subst 3638 3313 20 3634 3667
refl 3635
law 3669
subst 3637 3365 20 3668 3670
+ 0 3374
= 3608 3672
refl 3366
law 3674
subst 3673 51 1 1896 3675
subst 3633 3635 3313 3671 3676
subst 3633 3313 20 3634 3677
subst 3632 3366 20 3678 3675
mp 3607 3631 3679
+ 54 556
+ 54 591
= 3682 0
+ 1491 730
+ 1490 729
= 3685 3368
+ 1499 748
= 3687 3377
+ 1505 755
= 3689 3383
imp 3688 3690
imp 735 3691
+ 1511 772
= 3693 8
+ 1517 776
= 3695 778
imp 3694 3696
imp 735 3697
all 3698
+ 1524 796
= 3700 8
+ 1530 800
= 3702 382
imp 3701 3703
imp 783 3704
all 3705
all 3706
spec 1548 729 1549
spec 3707 1 3708
spec 3699 3368 3709
spec 3692 0 3710
mp 735 3711 852
+ 1150 728
= 3713 3367
+ 1164 747
= 3715 3376
+ 1559 861
= 3717 3443
imp 3716 3718
imp 735 3719
+ 1181 771
= 3721 8
+ 1567 870
= 3723 778
imp 3722 3724
imp 735 3725
all 3726
+ 1199 795
= 3728 8
+ 1576 881
= 3730 382
imp 3729 3731
imp 783 3732
all 3733
all 3734
+ 1584 818
= 3736 382
imp 1266 3737
imp 783 3738
all 3739
all 3740
all 3741
spec 834 1150 846
spec 3742 728 3743
spec 3735 1 3744
spec 3727 3367 3745
spec 3720 8 3746
mp 735 3747 852
+ 1149 727
= 3749 3358
+ 1163 746
= 3751 3375
+ 1285 932
= 3753 3489
imp 3752 3754
imp 735 3755
+ 1180 770
= 3757 8
+ 1293 941
= 3759 778
imp 3758 3760
imp 735 3761
all 3762
+ 1198 794
= 3764 8
+ 1302 950
= 3766 382
imp 3765 3767
imp 783 3768
all 3769
all 3770
spec 1319 727 1320
spec 3771 1 3772
spec 3763 3358 3773
spec 3756 20 3774
mp 735 3775 852
+ 1330 980
= 3777 3534
imp 1632 3778
imp 976 3779
+ 1338 989
= 3781 872
imp 1639 3782
imp 976 3783
all 3784
+ 1347 999
= 3786 382
imp 1647 3787
imp 995 3788
all 3789
all 3790
spec 2690 726 2691
spec 3791 54 3792
spec 3785 1148 3793
spec 3780 101 3794
mp 976 3795 1031
mp 1630 3796 1716
mp 3750 3776 3797
mp 3714 3748 3798
mp 3686 3712 3799
= 556 730
= 3682 1725
imp 611 3802
imp 1724 3803
= 601 0
+ 54 601
= 3806 11
imp 3805 3807
imp 1729 3808
all 3809
spec 1739 556 1740
spec 3810 1491 3811
spec 3804 730 3812
mp 1722 3813 1809
+ 2351 730
+ 2350 729
= 3816 729
+ 2355 748
= 3818 748
+ 2358 755
= 3820 755
imp 3819 3821
imp 735 3822
+ 2366 772
= 3824 8
+ 2370 776
= 3826 778
imp 3825 3827
imp 735 3828
all 3829
+ 2379 796
= 3831 8
+ 2383 800
= 3833 382
imp 3832 3834
imp 783 3835
all 3836
all 3837
+ 738 3419
+ 708 3839
+ 3840 101
= 3841 8
+ 51 3840
+ 3843 818
= 3844 382
imp 3842 3845
imp 783 3846
all 3847
all 3848
all 3849
spec 834 2350 846
spec 3850 729 3851
spec 3838 1 3852
spec 3830 729 3853
spec 3823 0 3854
mp 735 3855 852
+ 1493 728
= 3857 728
+ 1501 747
= 3859 747
+ 2413 861
= 3861 861
imp 3860 3862
imp 735 3863
+ 1513 771
= 3865 8
+ 2421 870
= 3867 778
imp 3866 3868
imp 735 3869
all 3870
+ 1526 795
= 3872 8
+ 2430 881
= 3874 382
imp 3873 3875
imp 783 3876
all 3877
all 3878
+ 3839 101
= 3880 8
+ 51 3839
+ 3882 818
= 3883 382
imp 3881 3884
imp 783 3885
all 3886
all 3887
all 3888
spec 834 1493 846
spec 3889 728 3890
spec 3879 1 3891
spec 3871 728 3892
spec 3864 8 3893
mp 735 3894 852
+ 1492 727
= 3896 727
+ 1500 746
= 3898 746
+ 1602 932
= 3900 932
imp 3899 3901
imp 735 3902
+ 1512 770
= 3904 8
+ 1609 941
= 3906 778
imp 3905 3907
imp 735 3908
all 3909
+ 1525 794
= 3911 8
+ 1617 950
= 3913 382
imp 3912 3914
imp 783 3915
all 3916
all 3917
+ 51 3419
+ 3919 818
= 3920 382
imp 3515 3921
imp 783 3922
all 3923
all 3924
all 3925
spec 834 1492 846
spec 3926 727 3927
spec 3918 1 3928
spec 3910 727 3929
spec 3903 20 3930
mp 735 3931 852
+ 726 726
= 3933 726
+ 745 745
= 3935 745
+ 1633 980
= 3937 980
imp 3936 3938
imp 976 3939
+ 769 769
= 3941 8
+ 1640 989
= 3943 872
imp 3942 3944
imp 976 3945
all 3946
+ 793 793
= 3948 8
+ 1648 999
= 3950 382
imp 3949 3951
imp 995 3952
all 3953
all 3954
spec 3565 726 3566
spec 3955 54 3956
spec 3947 726 3957
spec 3940 101 3958
mp 976 3959 1031
+ 1038 1038
= 3961 1038
imp 3045 3962
imp 735 3963
+ 1046 1046
= 3965 778
imp 3051 3966
imp 735 3967
all 3968
+ 1055 1055
= 3970 382
imp 3058 3971
imp 783 3972
all 3973
all 3974
spec 3594 725 3595
spec 3975 1 3976
spec 3969 725 3977
spec 3964 116 3978
mp 735 3979 852
mp 3043 3980 3089
mp 3934 3960 3981
mp 3897 3932 3982
mp 3858 3895 3983
mp 3817 3856 3984
+ 723 2355
= 1 3986
+ 3986 0
= 591 3988
imp 1122 3989
imp 3987 3990
= 1 8
= 601 11
imp 1128 3993
imp 3992 3994
all 3995
= 3313 11
imp 340 3997
imp 3992 3998
all 3999
all 4000
spec 459 1 524
spec 4001 101 4002
spec 3996 2351 4003
spec 3991 730 4004
mp 2529 4005 3153
mp 1118 4006 2344
subst 611 3815 730 3985 4007
mp 3801 3814 4008
subst 3683 3684 3369 3800 4009
spec 461 556 524
subst 3610 3681 3369 4010 4011
mp 3606 3680 4012
subst 3363 3370 3361 3605 4013
refl 3348
law 4015
subst 3362 3348 3361 4014 4016
+ 736 1149
+ 723 4018
+ 51 4019
+ 4020 730
+ 4019 729
= 4022 3360
+ 706 1163
+ 463 4024
+ 4025 748
= 4026 3380
+ 51 4025
+ 4028 755
= 4029 3385
imp 4027 4030
imp 735 4031
+ 707 1180
+ 718 4033
+ 4034 772
= 4035 8
+ 51 4034
+ 4037 776
= 4038 778
imp 4036 4039
imp 735 4040
all 4041
+ 737 1198
+ 724 4043
+ 4044 796
= 4045 8
+ 51 4044
+ 4047 800
= 4048 382
imp 4046 4049
imp 783 4050
all 4051
all 4052
+ 761 1217
+ 708 4054
+ 4055 101
= 4056 8
+ 51 4055
+ 4058 818
= 4059 382
imp 4057 4060
imp 783 4061
all 4062
all 4063
all 4064
spec 834 4019 846
spec 4065 729 4066
spec 4053 1 4067
spec 4042 3360 4068
spec 4032 0 4069
mp 735 4070 852
+ 4018 728
= 4072 3359
+ 4024 747
= 4074 3379
+ 51 4024
+ 4076 861
= 4077 3445
imp 4075 4078
imp 735 4079
+ 4033 771
= 4081 8
+ 51 4033
+ 4083 870
= 4084 778
imp 4082 4085
imp 735 4086
all 4087
+ 4043 795
= 4089 8
+ 51 4043
+ 4091 881
= 4092 382
imp 4090 4093
imp 783 4094
all 4095
all 4096
+ 4054 101
= 4098 8
+ 51 4054
+ 4100 818
= 4101 382
imp 4099 4102
imp 783 4103
all 4104
all 4105
all 4106
spec 834 4018 846
spec 4107 728 4108
spec 4097 1 4109
spec 4088 3359 4110
spec 4080 8 4111
mp 735 4112 852
+ 55 1163
+ 4114 932
= 4115 3491
imp 3752 4116
imp 857 4117
+ 55 1180
+ 4119 941
= 4120 872
imp 3758 4121
imp 857 4122
all 4123
+ 55 1198
+ 4125 950
= 4126 382
imp 3765 4127
imp 877 4128
all 4129
all 4130
+ 55 1217
+ 4132 818
= 4133 382
imp 1311 4134
imp 877 4135
all 4136
all 4137
all 4138
spec 906 1149 919
spec 4139 727 4140
spec 4131 54 4141
spec 4124 3358 4142
spec 4118 20 4143
mp 857 4144 925
mp 3750 4145 3797
mp 4073 4113 4146
mp 4023 4071 4147
= 3349 4020
+ 723 4025
= 3307 4150
+ 4150 0
= 3356 4152
imp 1122 4153
imp 4151 4154
= 3290 8
+ 3290 297
= 4157 11
imp 1128 4158
imp 4156 4159
all 4160
= 3297 8
+ 3297 20
= 4163 11
imp 340 4164
imp 4162 4165
all 4166
all 4167
spec 459 3349 524
spec 4168 101 4169
spec 4161 4020 4170
spec 4155 730 4171
= 3307 0
+ 54 3313
= 3681 0
+ 1491 3366
+ 1490 3365
= 4177 4019
+ 1499 3374
= 4179 4025
+ 1505 3382
= 4181 4028
imp 4180 4182
imp 735 4183
+ 1511 3390
= 4185 8
+ 1517 3396
= 4187 778
imp 4186 4188
imp 735 4189
all 4190
+ 1524 3404
= 4192 8
+ 1530 3410
= 4194 382
imp 4193 4195
imp 783 4196
all 4197
all 4198
spec 1548 3365 1549
spec 4199 1 4200
spec 4191 4019 4201
spec 4184 0 4202
mp 735 4203 852
+ 1150 3364
= 4205 4018
+ 1164 3373
= 4207 4024
+ 1559 3442
= 4209 4076
imp 4208 4210
imp 735 4211
+ 1181 3389
= 4213 8
+ 1567 3451
= 4215 778
imp 4214 4216
imp 735 4217
all 4218
+ 1199 3403
= 4220 8
+ 1576 3460
= 4222 382
imp 4221 4223
imp 783 4224
all 4225
all 4226
spec 3742 3364 3743
spec 4227 1 4228
spec 4219 4018 4229
spec 4212 8 4230
mp 735 4231 852
+ 1285 3488
= 4233 4114
imp 1601 4234
imp 976 4235
+ 1293 3497
= 4237 872
imp 1608 4238
imp 976 4239
all 4240
+ 1302 3506
= 4242 382
imp 1616 4243
imp 995 4244
all 4245
all 4246
+ 1312 1009
= 4248 382
imp 1311 4249
imp 995 4250
all 4251
all 4252
all 4253
spec 1024 1149 1025
spec 4254 1492 4255
spec 4247 54 4256
spec 4241 1149 4257
spec 4236 20 4258
mp 976 4259 1031
mp 1599 4260 1717
mp 4206 4232 4261
mp 4178 4204 4262
= 3313 3366
= 556 0
= 3681 1725
imp 4265 4266
imp 1724 4267
= 3682 11
imp 611 4269
imp 1729 4270
all 4271
spec 1739 3313 1740
spec 4272 1491 4273
spec 4268 3366 4274
mp 1722 4275 1809
+ 2351 3366
+ 2350 3365
= 4278 3365
+ 2355 3374
= 4280 3374
+ 2358 3382
= 4282 3382
imp 4281 4283
imp 735 4284
+ 2366 3390
= 4286 8
+ 2370 3396
= 4288 778
imp 4287 4289
imp 735 4290
all 4291
+ 2379 3404
= 4293 8
+ 2383 3410
= 4295 382
imp 4294 4296
imp 783 4297
all 4298
all 4299
spec 3850 3365 3851
spec 4300 1 4301
spec 4292 3365 4302
spec 4285 0 4303
mp 735 4304 852
+ 1493 3364
= 4306 3364
+ 1501 3373
= 4308 3373
+ 2413 3442
= 4310 3442
imp 4309 4311
imp 735 4312
+ 1513 3389
= 4314 8
+ 2421 3451
= 4316 778
imp 4315 4317
imp 735 4318
all 4319
+ 1526 3403
= 4321 8
+ 2430 3460
= 4323 382
imp 4322 4324
imp 783 4325
all 4326
all 4327
spec 3889 3364 3890
spec 4328 1 4329
spec 4320 3364 4330
spec 4313 8 4331
mp 735 4332 852
+ 1492 1492
= 4334 1492
+ 1500 1500
= 4336 1500
+ 1602 3488
= 4338 3488
imp 4337 4339
imp 976 4340
+ 1512 1512
= 4342 8
+ 1609 3497
= 4344 872
imp 4343 4345
imp 976 4346
all 4347
+ 1525 1525
= 4349 8
+ 1617 3506
= 4351 382
imp 4350 4352
imp 995 4353
all 4354
all 4355
+ 3919 1009
= 4357 382
imp 3515 4358
imp 995 4359
all 4360
all 4361
all 4362
spec 1024 1492 1025
spec 4363 1492 4364
spec 4356 54 4365
spec 4348 1492 4366
spec 4341 20 4367
mp 976 4368 1031
+ 1633 1633
= 4370 1633
imp 3936 4371
imp 735 4372
+ 1640 1640
= 4374 778
imp 3942 4375
imp 735 4376
all 4377
+ 1648 1648
= 4379 382
imp 3949 4380
imp 783 4381
all 4382
all 4383
+ 3558 818
= 4385 382
imp 3557 4386
imp 783 4387
all 4388
all 4389
all 4390
spec 834 726 846
spec 4391 726 4392
spec 4384 1 4393
spec 4378 726 4394
spec 4373 101 4395
mp 735 4396 852
mp 3934 4397 3981
mp 4335 4369 4398
mp 4307 4333 4399
mp 4279 4305 4400
= 556 3988
imp 1730 4402
imp 3987 4403
= 591 11
imp 1122 4405
imp 3992 4406
all 4407
spec 4001 20 4002
spec 4408 2351 4409
spec 4404 3366 4410
mp 2529 4411 3153
mp 3607 4412 3679
subst 4265 4277 3366 4401 4413
mp 4264 4276 4414
subst 4175 4176 4020 4263 4415
spec 461 3313 524
subst 4173 4174 4020 4416 4417
mp 4149 4172 4418
mp 1118 4419 2344
subst 3357 4021 3361 4148 4420
subst 3357 3361 3348 4017 4421
mp 3354 3355 4422
intro 4423
mp 3324 3352 4424
= 3330 1814
imp 4426 83
all 4427
imp 4428 83
imp 3302 4429
imp 576 4430
= 2222 1
imp 4432 83
all 4433
imp 4434 83
+ 3622 0
= 4436 1814
imp 4437 83
all 4438
imp 4439 83
imp 97 4440
imp 4435 4441
all 4442
+ 470 0
= 4444 101
imp 4445 83
all 4446
imp 4447 83
+ 470 20
+ 4449 0
= 4450 124
imp 4451 83
all 4452
imp 4453 83
imp 97 4454
imp 4448 4455
all 4456
all 4457
spec 133 20 524
spec 4458 1 4459
spec 4443 3307 4460
spec 4431 20 4461
mp 562 4462 524
mp 3295 4463 524
mp 3320 4425 4464
mp 3312 3314 4465
intro 4466
mp 3296 3306 4467
mp 595 3289 4468
intro 4469
= 196 116
imp 4471 83
all 4472
imp 4473 83
= 296 54
imp 4475 83
all 4476
imp 4477 83
imp 4478 83
= 3253 8
imp 4480 83
all 4481
imp 4482 83
imp 4483 83
= 11 297
imp 4485 83
all 4486
imp 4487 83
imp 4484 4488
spec 509 101 524
spec 4489 54 4490
s 517
+ 4492 0
= 4493 517
imp 4494 83
all 4495
imp 4496 83
+ 101 54
spec 161 4498 524
+ 511 295
+ 4500 0
= 4501 517
imp 4502 83
all 4503
imp 4504 83
= 4493 4500
imp 4506 83
all 4507
imp 4508 83
s 511
+ 4510 0
+ 659 298
= 4511 4512
imp 4513 83
all 4514
imp 4515 83
+ 4512 0
= 4517 8
imp 4518 83
all 4519
imp 4520 83
= 4511 8
imp 4522 83
all 4523
imp 4524 83
imp 4521 4525
imp 4516 4526
s 659
+ 4528 0
= 4529 20
imp 4530 83
all 4531
imp 4532 83
= 4529 8
imp 4534 83
all 4535
imp 4536 83
imp 97 4537
imp 4533 4538
all 4539
+ 517 208
s 4498
spec 114 4542 524
spec 4540 4541 4543
spec 4527 4498 4544
+ 4542 116
= 4546 4541
spec 4507 116 524
+ 4492 297
= 4549 0
+ 723 713
+ 51 4551
= 0 4500
= 4500 0
+ 1157 3369
+ 1156 3368
= 4556 4551
+ 1169 3377
+ 463 751
= 4558 4559
+ 1173 3383
+ 51 4559
= 4561 4562
imp 4560 4563
imp 735 4564
+ 1186 3393
= 4566 8
+ 1190 3397
= 4568 778
imp 4567 4569
imp 735 4570
all 4571
+ 1204 3407
= 4573 8
+ 1208 3411
= 4575 382
imp 4574 4576
imp 783 4577
all 4578
all 4579
+ 807 1215
+ 762 4581
+ 738 4582
+ 708 4583
+ 4584 101
= 4585 8
+ 51 4584
+ 4587 818
= 4588 382
imp 4586 4589
imp 783 4590
all 4591
all 4592
all 4593
spec 834 1156 846
spec 4594 3368 4595
spec 4580 1 4596
spec 4572 4551 4597
spec 4565 0 4598
mp 735 4599 852
+ 1155 3367
= 4601 713
+ 1168 3376
= 4603 751
+ 1241 3443
+ 51 751
= 4605 4606
imp 4604 4607
imp 735 4608
+ 1185 3392
= 4610 8
+ 1249 3452
= 4612 778
imp 4611 4613
imp 735 4614
all 4615
+ 1203 3406
= 4617 8
+ 1258 3461
= 4619 382
imp 4618 4620
imp 783 4621
all 4622
all 4623
+ 4583 101
= 4625 8
+ 51 4583
+ 4627 818
= 4628 382
imp 4626 4629
imp 783 4630
all 4631
all 4632
all 4633
spec 834 1155 846
spec 4634 3367 4635
spec 4624 1 4636
spec 4616 713 4637
spec 4609 8 4638
mp 735 4639 852
+ 1154 3358
= 4641 712
+ 1167 3375
= 4643 750
+ 1286 3489
= 4645 934
imp 4644 4646
imp 735 4647
+ 1184 3391
= 4649 8
+ 1294 3498
= 4651 778
imp 4650 4652
imp 735 4653
all 4654
+ 1202 3405
= 4656 8
+ 1303 3507
= 4658 382
imp 4657 4659
imp 783 4660
all 4661
all 4662
+ 4582 101
= 4664 8
+ 51 4582
+ 4666 818
= 4667 382
imp 4665 4668
imp 783 4669
all 4670
all 4671
all 4672
spec 834 1154 846
spec 4673 3358 4674
spec 4663 1 4675
spec 4655 712 4676
spec 4648 20 4677
mp 735 4678 852
+ 1153 1148
= 4680 711
+ 1166 1162
= 4682 740
+ 1331 3534
= 4684 982
imp 4683 4685
imp 976 4686
+ 1183 1179
= 4688 8
+ 1339 3541
= 4690 872
imp 4689 4691
imp 976 4692
all 4693
+ 1201 1197
= 4695 8
+ 1348 3549
= 4697 382
imp 4696 4698
imp 995 4699
all 4700
all 4701
+ 4581 101
= 4703 8
+ 51 4581
+ 4705 1009
= 4706 382
imp 4704 4707
imp 995 4708
all 4709
all 4710
all 4711
spec 1024 1153 1025
spec 4712 1148 4713
spec 4702 54 4714
spec 4694 711 4715
spec 4687 101 4716
mp 976 4717 1031
+ 1376 1375
= 4719 1037
imp 1374 4720
imp 857 4721
+ 1384 1383
= 4723 872
imp 1382 4724
imp 857 4725
all 4726
+ 1393 1392
= 4728 382
imp 1391 4729
imp 877 4730
all 4731
all 4732
+ 55 1215
+ 4734 818
= 4735 382
imp 1401 4736
imp 877 4737
all 4738
all 4739
all 4740
spec 906 1147 919
spec 4741 1147 4742
spec 4733 54 4743
spec 4727 710 4744
spec 4722 116 4745
mp 857 4746 925
mp 1372 4747 1456
mp 4681 4718 4748
mp 4642 4679 4749
mp 4602 4640 4750
mp 4557 4600 4751
= 208 3369
+ 723 1169
= 511 4754
= 295 0
+ 4754 0
= 4500 4757
imp 4756 4758
imp 4755 4759
= 659 8
= 298 0
= 4512 11
imp 4762 4763
imp 4761 4764
all 4765
= 1133 8
+ 1133 20
= 4768 11
imp 340 4769
imp 4767 4770
all 4771
all 4772
spec 459 517 524
spec 4773 208 4774
spec 4766 1157 4775
spec 4760 3369 4776
mp 1462 4777 2278
= 679 0
= 679 1725
imp 1122 4780
imp 1724 4781
= 907 11
imp 1128 4783
imp 1729 4784
all 4785
spec 1739 101 1740
spec 4786 1491 4787
spec 4782 730 4788
mp 1722 4789 1809
mp 1118 4790 2344
subst 4779 3684 3369 3800 4791
spec 461 101 524
subst 4756 655 3369 4792 4793
mp 4753 4778 4794
subst 4554 4555 4552 4752 4795
refl 4541
law 4797
subst 4553 4541 4552 4796 4798
+ 724 710
+ 706 4800
+ 463 4801
+ 723 4802
+ 51 4803
+ 4804 1912
+ 4803 1911
= 4806 4551
+ 708 739
+ 707 4808
+ 718 4809
+ 463 4810
+ 4811 1919
= 4812 4559
+ 51 4811
+ 4814 1922
= 4815 4562
imp 4813 4816
imp 735 4817
+ 738 763
+ 737 4819
+ 724 4820
+ 718 4821
+ 4822 1930
= 4823 8
+ 51 4822
+ 4825 1933
= 4826 778
imp 4824 4827
imp 735 4828
all 4829
+ 762 787
+ 761 4831
+ 708 4832
+ 724 4833
+ 4834 1942
= 4835 8
+ 51 4834
+ 4837 1945
= 4838 382
imp 4836 4839
imp 783 4840
all 4841
all 4842
+ 786 810
+ 784 4844
+ 738 4845
+ 708 4846
+ 4847 101
= 4848 8
+ 51 4847
+ 4850 818
= 4851 382
imp 4849 4852
imp 783 4853
all 4854
all 4855
all 4856
spec 834 4803 846
spec 4857 1911 4858
spec 4843 1 4859
spec 4830 4551 4860
spec 4818 0 4861
mp 735 4862 852
+ 4802 1910
= 4864 713
+ 4810 1918
= 4866 751
+ 51 4810
+ 4868 1977
= 4869 4606
imp 4867 4870
imp 735 4871
+ 4821 1929
= 4873 8
+ 51 4821
+ 4875 1984
= 4876 778
imp 4874 4877
imp 735 4878
all 4879
+ 4833 1941
= 4881 8
+ 51 4833
+ 4883 1992
= 4884 382
imp 4882 4885
imp 783 4886
all 4887
all 4888
+ 4846 101
= 4890 8
+ 51 4846
+ 4892 818
= 4893 382
imp 4891 4894
imp 783 4895
all 4896
all 4897
all 4898
spec 834 4802 846
spec 4899 1910 4900
spec 4889 1 4901
spec 4880 713 4902
spec 4872 8 4903
mp 735 4904 852
+ 4801 1909
= 4906 712
+ 4809 1917
= 4908 750
+ 51 4809
+ 4910 2019
= 4911 934
imp 4909 4912
imp 735 4913
+ 4820 1928
= 4915 8
+ 51 4820
+ 4917 2026
= 4918 778
imp 4916 4919
imp 735 4920
all 4921
+ 4832 1940
= 4923 8
+ 51 4832
+ 4925 2034
= 4926 382
imp 4924 4927
imp 783 4928
all 4929
all 4930
+ 4845 101
= 4932 8
+ 51 4845
+ 4934 818
= 4935 382
imp 4933 4936
imp 783 4937
all 4938
all 4939
all 4940
spec 834 4801 846
spec 4941 1909 4942
spec 4931 1 4943
spec 4922 712 4944
spec 4914 20 4945
mp 735 4946 852
+ 4800 1908
= 4948 711
+ 4808 1916
= 4950 740
+ 55 4808
+ 4952 2061
= 4953 982
imp 4951 4954
imp 857 4955
+ 4819 1927
= 4957 8
+ 55 4819
+ 4959 2068
= 4960 872
imp 4958 4961
imp 857 4962
all 4963
+ 4831 1939
= 4965 8
+ 55 4831
+ 4967 2076
= 4968 382
imp 4966 4969
imp 877 4970
all 4971
all 4972
+ 4844 101
= 4974 8
+ 55 4844
+ 4976 818
= 4977 382
imp 4975 4978
imp 877 4979
all 4980
all 4981
all 4982
spec 906 4800 919
spec 4983 1908 4984
spec 4973 54 4985
spec 4964 711 4986
spec 4956 101 4987
mp 857 4988 925
+ 51 739
+ 4990 2103
= 4991 1037
imp 1036 4992
imp 976 4993
+ 51 763
+ 4995 2110
= 4996 872
imp 1044 4997
imp 976 4998
all 4999
+ 51 787
+ 5001 2118
= 5002 382
imp 1053 5003
imp 995 5004
all 5005
all 5006
+ 51 810
+ 5008 1009
= 5009 382
imp 1063 5010
imp 995 5011
all 5012
all 5013
all 5014
spec 1024 710 1025
spec 5015 725 5016
spec 5007 54 5017
spec 5000 710 5018
spec 4994 116 5019
mp 976 5020 1031
mp 1034 5021 1112
mp 4949 4989 5022
mp 4907 4947 5023
mp 4865 4905 5024
mp 4807 4863 5025
= 4542 4804
+ 723 4811
= 4492 5028
+ 5028 0
= 4549 5030
imp 1128 5031
imp 5029 5032
= 4510 8
= 470 0
+ 4510 470
= 5036 11
imp 5035 5037
imp 5034 5038
all 5039
= 4528 8
+ 4528 20
= 5042 11
imp 340 5043
imp 5041 5044
all 5045
all 5046
spec 459 4542 524
spec 5047 116 5048
spec 5040 4804 5049
spec 5033 1912 5050
= 4492 0
+ 54 4498
+ 54 517
= 5054 0
+ 1491 3369
+ 1490 3368
= 5057 4803
+ 1499 3377
= 5059 4811
+ 1505 3383
= 5061 4814
imp 5060 5062
imp 735 5063
+ 1511 3393
= 5065 8
+ 1517 3397
= 5067 778
imp 5066 5068
imp 735 5069
all 5070
+ 1524 3407
= 5072 8
+ 1530 3411
= 5074 382
imp 5073 5075
imp 783 5076
all 5077
all 5078
spec 1548 3368 1549
spec 5079 1 5080
spec 5071 4803 5081
spec 5064 0 5082
mp 735 5083 852
+ 1150 3367
= 5085 4802
+ 1164 3376
= 5087 4810
+ 1559 3443
= 5089 4868
imp 5088 5090
imp 735 5091
+ 1181 3392
= 5093 8
+ 1567 3452
= 5095 778
imp 5094 5096
imp 735 5097
all 5098
+ 1199 3406
= 5100 8
+ 1576 3461
= 5102 382
imp 5101 5103
imp 783 5104
all 5105
all 5106
spec 3742 3367 3743
spec 5107 1 5108
spec 5099 4802 5109
spec 5092 8 5110
mp 735 5111 852
+ 1149 3358
= 5113 4801
+ 1163 3375
= 5115 4809
+ 1285 3489
= 5117 4910
imp 5116 5118
imp 735 5119
+ 1180 3391
= 5121 8
+ 1293 3498
= 5123 778
imp 5122 5124
imp 735 5125
all 5126
+ 1198 3405
= 5128 8
+ 1302 3507
= 5130 382
imp 5129 5131
imp 783 5132
all 5133
all 5134
spec 1319 3358 1320
spec 5135 1 5136
spec 5127 4801 5137
spec 5120 20 5138
mp 735 5139 852
+ 1148 1148
= 5141 4800
+ 1162 1162
= 5143 4808
+ 1330 3534
= 5145 4952
imp 5144 5146
imp 976 5147
+ 1179 1179
= 5149 8
+ 1338 3541
= 5151 872
imp 5150 5152
imp 976 5153
all 5154
+ 1197 1197
= 5156 8
+ 1347 3549
= 5158 382
imp 5157 5159
imp 995 5160
all 5161
all 5162
spec 2690 1148 2691
spec 5163 54 5164
spec 5155 4800 5165
spec 5148 101 5166
mp 976 5167 1031
+ 1375 1375
= 5169 4990
imp 1374 5170
imp 735 5171
+ 1383 1383
= 5173 778
imp 1382 5174
imp 735 5175
all 5176
+ 1392 1392
= 5178 382
imp 1391 5179
imp 783 5180
all 5181
all 5182
spec 1689 1147 1690
spec 5183 1 5184
spec 5177 710 5185
spec 5172 116 5186
mp 735 5187 852
mp 1372 5188 1456
mp 5142 5168 5189
mp 5114 5140 5190
mp 5086 5112 5191
mp 5058 5084 5192
= 4498 3369
= 517 0
= 5054 1725
imp 5195 5196
imp 1724 5197
+ 54 511
= 5199 11
imp 1466 5200
imp 1729 5201
all 5202
spec 1739 4498 1740
spec 5203 1491 5204
spec 5198 3369 5205
mp 1722 5206 1809
+ 730 1491
+ 729 1490
= 5209 3368
+ 748 1499
= 5211 3377
+ 755 1505
= 5213 3383
imp 5212 5214
imp 735 5215
+ 772 1511
= 5217 8
+ 776 1517
= 5219 778
imp 5218 5220
imp 735 5221
all 5222
+ 796 1524
= 5224 8
+ 800 1530
= 5226 382
imp 5225 5227
imp 783 5228
all 5229
all 5230
+ 784 3418
+ 738 5232
+ 708 5233
+ 5234 101
= 5235 8
+ 51 5234
+ 5237 818
= 5238 382
imp 5236 5239
imp 783 5240
all 5241
all 5242
all 5243
spec 834 729 846
spec 5244 1490 5245
spec 5231 1 5246
spec 5223 3368 5247
spec 5216 0 5248
mp 735 5249 852
+ 728 1150
= 5251 3367
+ 747 1164
= 5253 3376
+ 861 1559
= 5255 3443
imp 5254 5256
imp 735 5257
+ 771 1181
= 5259 8
+ 870 1567
= 5261 778
imp 5260 5262
imp 735 5263
all 5264
+ 795 1199
= 5266 8
+ 881 1576
= 5268 382
imp 5267 5269
imp 783 5270
all 5271
all 5272
+ 5233 101
= 5274 8
+ 51 5233
+ 5276 818
= 5277 382
imp 5275 5278
imp 783 5279
all 5280
all 5281
all 5282
spec 834 728 846
spec 5283 1150 5284
spec 5273 1 5285
spec 5265 3367 5286
spec 5258 8 5287
mp 735 5288 852
+ 727 1149
= 5290 3358
+ 746 1163
= 5292 3375
+ 932 1285
= 5294 3489
imp 5293 5295
imp 735 5296
+ 770 1180
= 5298 8
+ 941 1293
= 5300 778
imp 5299 5301
imp 735 5302
all 5303
+ 794 1198
= 5305 8
+ 950 1302
= 5307 382
imp 5306 5308
imp 783 5309
all 5310
all 5311
+ 5232 101
= 5313 8
+ 51 5232
+ 5315 818
= 5316 382
imp 5314 5317
imp 783 5318
all 5319
all 5320
all 5321
spec 834 727 846
spec 5322 1149 5323
spec 5312 1 5324
spec 5304 3358 5325
spec 5297 20 5326
mp 735 5327 852
+ 980 1330
= 5329 3534
imp 3533 5330
imp 857 5331
+ 989 1338
= 5333 872
imp 3540 5334
imp 857 5335
all 5336
+ 999 1347
= 5338 382
imp 3548 5339
imp 877 5340
all 5341
all 5342
+ 55 3418
+ 5344 818
= 5345 382
imp 3557 5346
imp 877 5347
all 5348
all 5349
all 5350
spec 906 726 919
spec 5351 1148 5352
spec 5343 54 5353
spec 5337 1148 5354
spec 5332 101 5355
mp 857 5356 925
mp 3531 5357 3601
mp 5291 5328 5358
mp 5252 5289 5359
mp 5210 5250 5360
= 116 2282
+ 2282 0
= 517 5363
imp 1745 5364
imp 5362 5365
= 511 11
imp 1745 5367
imp 3621 5368
all 5369
= 4449 11
imp 340 5371
imp 2182 5372
all 5373
all 5374
spec 459 101 524
spec 5375 54 5376
spec 5370 730 5377
spec 5366 1491 5378
mp 1118 5379 2344
mp 1722 5380 1809
subst 5195 5208 3369 5361 5381
mp 5194 5207 5382
subst 5055 5056 4804 5193 5383
spec 461 4498 524
subst 5052 5053 4804 5384 5385
mp 5027 5051 5386
mp 2175 5387 2275
subst 4550 4805 4552 5026 5388
subst 4550 4552 4541 4799 5389
mp 4547 4548 5390
intro 5391
mp 4509 4545 5392
= 3228 297
imp 5394 83
all 5395
imp 5396 83
+ 297 8
= 4517 5398
imp 5399 83
all 5400
imp 5401 83
imp 4483 5402
imp 5397 5403
+ 1133 0
= 5405 470
imp 5406 83
all 5407
imp 5408 83
+ 4768 0
= 5410 3233
imp 5411 83
all 5412
imp 5413 83
imp 97 5414
imp 5409 5415
all 5416
+ 3199 0
= 5418 101
imp 5419 83
all 5420
imp 5421 83
+ 3199 20
+ 5423 0
= 5424 124
imp 5425 83
all 5426
imp 5427 83
imp 97 5428
imp 5422 5429
all 5430
all 5431
spec 133 517 524
spec 5432 101 5433
spec 5417 208 5434
spec 5404 54 5435
mp 588 5436 524
mp 4478 5437 524
mp 4505 5393 5438
mp 4497 4499 5439
intro 5440
mp 4479 4491 5441
mp 4474 524 5442
mp 590 4470 5443
intro 5444
imp 550 83
spec 4489 517 4490
mp 5446 5447 524
mp 588 5445 5448
intro 5449
mp 558 524 5450
imp 4488 1122
imp 3177 5452
spec 194 101 524
spec 5453 1 5454
imp 4474 83
imp 200 83
= 11 1
imp 5458 83
all 5459
imp 5460 83
imp 5457 5461
spec 509 1 524
spec 5462 101 5463
mp 5456 5464 3287
mp 576 5455 5465
= 296 1
imp 5467 83
all 5468
imp 5469 83
imp 5470 83
spec 4489 1 4490
= 196 1
imp 5473 83
all 5474
imp 5475 83
spec 161 1 524
= 196 295
imp 5478 83
all 5479
imp 5480 83
= 196 298
imp 5482 83
all 5483
imp 5484 83
imp 4483 200
imp 5485 5486
imp 97 200
imp 278 5488
all 5489
spec 114 54 524
spec 5490 208 5491
spec 5487 1 5492
= 655 208
spec 5479 101 524
= 0 295
refl 208
law 5497
subst 5496 208 3369 4794 5498
= 856 0
+ 1491 2351
+ 1490 2350
= 5502 1490
+ 1499 2355
= 5504 1499
+ 1505 2358
= 5506 1505
imp 5505 5507
imp 735 5508
+ 1511 2366
= 5510 8
+ 1517 2370
= 5512 778
imp 5511 5513
imp 735 5514
all 5515
+ 1524 2379
= 5517 8
+ 1530 2383
= 5519 382
imp 5518 5520
imp 783 5521
all 5522
all 5523
spec 1548 2350 1549
spec 5524 1 5525
spec 5516 1490 5526
spec 5509 0 5527
mp 735 5528 852
+ 1559 2413
= 5530 1559
imp 1558 5531
imp 735 5532
+ 1567 2421
= 5534 778
imp 1566 5535
imp 735 5536
all 5537
+ 1576 2430
= 5539 382
imp 1575 5540
imp 783 5541
all 5542
all 5543
spec 3742 1493 3743
spec 5544 1 5545
spec 5538 1150 5546
spec 5533 8 5547
mp 735 5548 852
mp 1556 5549 1718
mp 5503 5529 5550
= 856 1725
imp 2533 5552
imp 1724 5553
= 856 11
imp 2533 5555
imp 1729 5556
all 5557
spec 1739 1 1740
spec 5558 1491 5559
spec 5554 2351 5560
mp 1722 5561 1809
mp 2529 5562 3153
subst 5500 5501 1491 5551 5563
spec 461 1 524
subst 1745 856 1491 5564 5565
mp 1722 4789 5566
mp 1118 5567 2344
subst 4779 3684 3369 3800 5568
subst 4779 3369 208 5499 5569
mp 5494 5495 5570
intro 5571
mp 5481 5493 5572
mp 5470 5573 524
mp 5476 5477 5574
intro 5575
mp 5471 5472 5576
mp 571 5466 5577
intro 5578
mp 590 5579 5443
intro 5580
mp 588 5581 5448
intro 5582
mp 564 5451 5583
intro 5584
mp 567 583 5585
mp 551 524 5586
intro 5587
dne 5588
mp 550 524 5589
intro 5590
gen 5591
mp 535 524 5592
intro 5593
dne 5594
intro 5595
mp 536 524 524
intro 5597
intro 5598
mp 538 524 5599
intro 5600
dne 5601
mp 536 5596 5602
intro 5603
mp 530 524 524
intro 5605
intro 5606
mp 538 524 5607
intro 5608
dne 5609
mp 530 5604 5610
intro 5611
= 584 1
imp 5613 83
all 5614
imp 5615 83
imp 5616 83
imp 3232 83
= 10 659
imp 5619 83
all 5620
imp 5621 83
imp 5618 5622
spec 293 517 524
spec 5623 1 5624
= 196 659
imp 5626 83
all 5627
imp 5628 83
imp 3232 200
imp 5629 5630
spec 5490 517 5491
spec 5631 1 5632
= 679 517
spec 513 116 524
= 907 0
+ 707 54
+ 718 5637
+ 463 5638
+ 723 5639
+ 51 5640
= 0 511
+ 707 1
+ 718 5643
+ 463 5644
+ 723 5645
+ 51 5646
+ 724 54
+ 718 5648
+ 463 5649
+ 723 5650
+ 51 5651
+ 5647 5652
+ 5646 5651
= 5654 5640
+ 737 1
+ 724 5656
+ 718 5657
+ 463 5658
+ 5659 1150
+ 737 54
+ 724 5661
+ 718 5662
+ 463 5663
= 5660 5664
+ 51 5659
+ 51 1150
+ 5666 5667
+ 51 5664
= 5668 5669
imp 5665 5670
imp 735 5671
+ 761 1
+ 708 5673
+ 724 5674
+ 718 5675
+ 5676 1164
= 5677 8
+ 51 5676
+ 5679 1559
= 5680 778
imp 5678 5681
imp 735 5682
all 5683
+ 784 1
+ 738 5685
+ 708 5686
+ 724 5687
+ 5688 1181
= 5689 8
+ 51 5688
+ 5691 1567
= 5692 382
imp 5690 5693
imp 783 5694
all 5695
all 5696
+ 807 1
+ 762 5698
+ 738 5699
+ 708 5700
+ 5701 101
= 5702 8
+ 51 5701
+ 5704 818
= 5705 382
imp 5703 5706
imp 783 5707
all 5708
all 5709
all 5710
spec 834 5646 846
spec 5711 5651 5712
spec 5697 1 5713
spec 5684 5640 5714
spec 5672 0 5715
mp 735 5716 852
+ 5645 5650
= 5718 5639
+ 5658 1149
= 5720 5663
+ 51 5658
+ 51 1149
+ 5722 5723
+ 51 5663
= 5724 5725
imp 5721 5726
imp 735 5727
+ 5675 1163
= 5729 8
+ 51 5675
+ 5731 1285
= 5732 778
imp 5730 5733
imp 735 5734
all 5735
+ 5687 1180
= 5737 8
+ 51 5687
+ 5739 1293
= 5740 382
imp 5738 5741
imp 783 5742
all 5743
all 5744
+ 5700 101
= 5746 8
+ 51 5700
+ 5748 818
= 5749 382
imp 5747 5750
imp 783 5751
all 5752
all 5753
all 5754
spec 834 5645 846
spec 5755 5650 5756
spec 5745 1 5757
spec 5736 5639 5758
spec 5728 8 5759
mp 735 5760 852
+ 5644 5649
= 5762 5638
+ 5657 1148
= 5764 5662
+ 51 5657
+ 51 1148
+ 5766 5767
+ 51 5662
= 5768 5769
imp 5765 5770
imp 735 5771
+ 5674 1162
= 5773 8
+ 51 5674
+ 5775 1330
= 5776 778
imp 5774 5777
imp 735 5778
all 5779
+ 5686 1179
= 5781 8
+ 51 5686
+ 5783 1338
= 5784 382
imp 5782 5785
imp 783 5786
all 5787
all 5788
+ 5699 101
= 5790 8
+ 51 5699
+ 5792 818
= 5793 382
imp 5791 5794
imp 783 5795
all 5796
all 5797
all 5798
spec 834 5644 846
spec 5799 5649 5800
spec 5789 1 5801
spec 5780 5638 5802
spec 5772 20 5803
mp 735 5804 852
+ 5643 5648
= 5806 5637
+ 5656 1147
= 5808 5661
+ 51 5656
+ 51 1147
+ 5810 5811
+ 51 5661
= 5812 5813
imp 5809 5814
imp 735 5815
+ 5673 1161
= 5817 8
+ 51 5673
+ 5819 1375
= 5820 778
imp 5818 5821
imp 735 5822
all 5823
+ 5685 1178
= 5825 8
+ 51 5685
+ 5827 1383
= 5828 382
imp 5826 5829
imp 783 5830
all 5831
all 5832
+ 5698 101
= 5834 8
+ 51 5698
+ 5836 818
= 5837 382
imp 5835 5838
imp 783 5839
all 5840
all 5841
all 5842
spec 834 5643 846
spec 5843 5648 5844
spec 5833 1 5845
spec 5824 5637 5846
spec 5816 101 5847
mp 735 5848 852
+ 55 1
+ 5850 1418
+ 55 54
= 5851 5852
imp 976 5853
imp 857 5854
= 5851 872
imp 2145 5856
imp 857 5857
all 5858
= 5851 382
imp 2145 5860
imp 877 5861
all 5862
all 5863
+ 5850 818
= 5865 382
imp 2155 5866
imp 877 5867
all 5868
all 5869
all 5870
spec 906 1 919
spec 5871 54 5872
spec 5864 54 5873
spec 5859 54 5874
spec 5855 116 5875
mp 857 5876 925
mp 976 5877 1031
mp 5807 5849 5878
mp 5763 5805 5879
mp 5719 5761 5880
mp 5655 5717 5881
= 54 5652
= 116 5647
+ 723 5659
= 297 5885
+ 5885 0
= 511 5887
imp 1745 5888
imp 5886 5889
spec 2186 5647 2195
spec 5890 5652 5891
= 0 5885
= 5885 0
+ 1 5646
+ 1 5659
= 5896 5
= 5659 0
+ 1 5645
+ 1 5658
= 5900 5
= 5658 0
+ 1 5644
+ 1 5657
= 5904 5
= 5657 0
+ 1 5643
+ 1 5656
= 5908 5
= 5656 0
= 5656 2
refl 5643
law 5912
subst 5911 707 116 2228 5913
subst 5910 2217 116 2219 5914
refl 5907
law 5916
subst 5909 5643 116 5915 5917
+ 0 5656
= 5657 5919
refl 5644
law 5921
subst 5920 718 1 1863 5922
subst 5906 5907 591 5918 5923
subst 5906 591 116 2200 5924
refl 5903
law 5926
subst 5905 5644 116 5925 5927
+ 0 5657
= 5658 5929
refl 5645
law 5931
subst 5930 463 1 1874 5932
subst 5902 5903 591 5928 5933
subst 5902 591 116 2200 5934
refl 5899
law 5936
subst 5901 5645 116 5935 5937
+ 0 5658
= 5659 5939
refl 5646
law 5941
subst 5940 723 1 2259 5942
subst 5898 5899 591 5938 5943
subst 5898 591 116 2200 5944
refl 5895
law 5946
subst 5897 5646 116 5945 5947
+ 0 5659
= 5885 5949
refl 5647
law 5951
subst 5950 51 1 1896 5952
subst 5894 5895 591 5948 5953
subst 5894 591 116 2200 5954
subst 5893 5647 116 5955 5952
mp 5884 5892 5956
= 54 5651
spec 1748 5651 1750
= 54 5650
spec 1754 5650 1760
= 54 5649
spec 1764 5649 1770
= 54 5648
spec 1774 5648 1780
spec 1784 54 1790
mp 1792 5966 1803
mp 5964 5965 5967
mp 5962 5963 5968
mp 5960 5961 5969
mp 5958 5959 5970
mp 5883 5957 5971
subst 1466 5653 5641 5882 5972
refl 517
law 5974
subst 5642 517 5641 5973 5975
+ 5652 5647
+ 5651 5646
= 5978 5640
+ 1150 5659
= 5980 5664
+ 5667 5666
= 5982 5669
imp 5981 5983
imp 735 5984
+ 1164 5676
= 5986 8
+ 1559 5679
= 5988 778
imp 5987 5989
imp 735 5990
all 5991
+ 1181 5688
= 5993 8
+ 1567 5691
= 5995 382
imp 5994 5996
imp 783 5997
all 5998
all 5999
+ 1199 101
= 6001 8
+ 1576 818
= 6003 382
imp 6002 6004
imp 783 6005
all 6006
all 6007
all 6008
spec 834 5651 846
spec 6009 5646 6010
spec 6000 1 6011
spec 5992 5640 6012
spec 5985 0 6013
mp 735 6014 852
+ 5650 5645
= 6016 5639
+ 1149 5658
= 6018 5663
+ 5723 5722
= 6020 5725
imp 6019 6021
imp 735 6022
+ 1163 5675
= 6024 8
+ 1285 5731
= 6026 778
imp 6025 6027
imp 735 6028
all 6029
+ 1180 5687
= 6031 8
+ 1293 5739
= 6033 382
imp 6032 6034
imp 783 6035
all 6036
all 6037
+ 1198 101
= 6039 8
+ 1302 818
= 6041 382
imp 6040 6042
imp 783 6043
all 6044
all 6045
all 6046
spec 834 5650 846
spec 6047 5645 6048
spec 6038 1 6049
spec 6030 5639 6050
spec 6023 8 6051
mp 735 6052 852
+ 5649 5644
= 6054 5638
+ 1148 5657
= 6056 5662
+ 5767 5766
= 6058 5769
imp 6057 6059
imp 735 6060
+ 1162 5674
= 6062 8
+ 1330 5775
= 6064 778
imp 6063 6065
imp 735 6066
all 6067
+ 1179 5686
= 6069 8
+ 1338 5783
= 6071 382
imp 6070 6072
imp 783 6073
all 6074
all 6075
+ 1197 101
= 6077 8
+ 1347 818
= 6079 382
imp 6078 6080
imp 783 6081
all 6082
all 6083
all 6084
spec 834 5649 846
spec 6085 5644 6086
spec 6076 1 6087
spec 6068 5638 6088
spec 6061 20 6089
mp 735 6090 852
+ 5648 5643
= 6092 5637
+ 1147 5656
= 6094 5661
+ 5811 5810
= 6096 5813
imp 6095 6097
imp 735 6098
+ 1161 5673
= 6100 8
+ 1375 5819
= 6102 778
imp 6101 6103
imp 735 6104
all 6105
+ 1178 5685
= 6107 8
+ 1383 5827
= 6109 382
imp 6108 6110
imp 783 6111
all 6112
all 6113
+ 1196 101
= 6115 8
+ 1392 818
= 6117 382
imp 6116 6118
imp 783 6119
all 6120
all 6121
all 6122
spec 834 5648 846
spec 6123 5643 6124
spec 6114 1 6125
spec 6106 5637 6126
spec 6099 101 6127
mp 735 6128 852
+ 1418 5850
= 6130 5852
imp 857 6131
imp 976 6132
= 6130 872
imp 1700 6134
imp 976 6135
all 6136
= 6130 382
imp 1700 6138
imp 995 6139
all 6140
all 6141
+ 1418 1009
= 6143 382
imp 1433 6144
imp 995 6145
all 6146
all 6147
all 6148
spec 1024 54 1025
spec 6149 1 6150
spec 6142 54 6151
spec 6137 54 6152
spec 6133 116 6153
mp 976 6154 1031
mp 857 6155 925
mp 6093 6129 6156
mp 6055 6091 6157
mp 6017 6053 6158
mp 5979 6015 6159
+ 1490 0
= 907 6161
imp 1128 6162
imp 1744 6163
+ 54 470
= 6165 11
imp 5035 6166
imp 1729 6167
all 6168
spec 1739 116 1740
spec 6169 5652 6170
spec 6164 5647 6171
+ 724 1
+ 718 6173
+ 463 6174
+ 723 6175
+ 51 6176
+ 5652 6177
+ 5651 6176
= 6179 5651
+ 51 1493
+ 5667 6181
= 6182 5667
imp 1556 6183
imp 735 6184
= 1557 8
= 5530 778
imp 6186 6187
imp 735 6188
all 6189
= 5534 382
imp 1566 6191
imp 783 6192
all 6193
all 6194
spec 6009 6176 6010
spec 6195 1 6196
spec 6190 5651 6197
spec 6185 0 6198
mp 735 6199 852
+ 5650 6175
= 6201 5650
+ 51 1492
+ 5723 6203
= 6204 5723
imp 1599 6205
imp 735 6206
= 1600 8
= 1603 778
imp 6208 6209
imp 735 6210
all 6211
= 1610 382
imp 1608 6213
imp 783 6214
all 6215
all 6216
spec 6047 6175 6048
spec 6217 1 6218
spec 6212 5650 6219
spec 6207 8 6220
mp 735 6221 852
+ 5649 6174
= 6223 5649
+ 51 726
+ 5767 6225
= 6226 5767
imp 1630 6227
imp 735 6228
= 1631 8
= 1634 778
imp 6230 6231
imp 735 6232
all 6233
= 1641 382
imp 1639 6235
imp 783 6236
all 6237
all 6238
spec 6085 6174 6086
spec 6239 1 6240
spec 6234 5649 6241
spec 6229 20 6242
mp 735 6243 852
+ 5648 6173
= 6245 5648
+ 51 725
+ 5811 6247
= 6248 5811
imp 1661 6249
imp 735 6250
= 1662 8
= 1664 778
imp 6252 6253
imp 735 6254
all 6255
= 1670 382
imp 1669 6257
imp 783 6258
all 6259
all 6260
spec 6123 6173 6124
spec 6261 1 6262
spec 6256 5648 6263
spec 6251 101 6264
mp 735 6265 852
spec 1699 116 1712
mp 735 6267 852
mp 857 6268 925
mp 6246 6266 6269
mp 6224 6244 6270
mp 6202 6222 6271
mp 6180 6200 6272
= 1 6177
= 856 6161
imp 2533 6275
imp 1744 6276
spec 5558 5652 5559
spec 6277 6177 6278
mp 5883 6279 5971
= 1 6176
spec 3118 6176 3119
= 1 6175
spec 3123 6175 3124
= 1 6174
spec 3128 6174 3129
= 1 6173
spec 3133 6173 3134
spec 3138 1 3139
mp 3141 6289 3147
mp 6287 6288 6290
mp 6285 6286 6291
mp 6283 6284 6292
mp 6281 6282 6293
mp 6274 6280 6294
subst 5500 6178 5652 6273 6295
subst 1745 856 5652 6296 5565
mp 5883 6172 6297
mp 5884 6298 5956
subst 5636 5977 5641 6160 6299
subst 5636 5641 517 5976 6300
mp 5634 5635 6301
intro 6302
mp 515 5633 6303
mp 5616 6304 524
mp 5476 5477 6305
intro 6306
mp 5617 5625 6307
mp 515 524 6308
mp 539 5612 6309
intro 6310
imp 546 83
imp 541 6312
mp 546 524 524
intro 6314
intro 6315
mp 6313 524 6316
intro 6317
dne 6318
mp 546 6311 6319
intro 6320
mp 541 524 524
intro 6322
intro 6323
mp 6313 524 6324
intro 6325
dne 6326
mp 541 6321 6327
intro 6328
imp 540 83
imp 526 6330
mp 540 524 524
intro 6332
intro 6333
mp 6331 524 6334
intro 6335
dne 6336
mp 540 6329 6337
intro 6338
mp 526 524 524
intro 6340
intro 6341
mp 6331 524 6342
intro 6343
dne 6344
mp 526 6339 6345
intro 6346
mp 523 524 6347
= 2222 20
imp 6349 83
all 6350
imp 6351 83
imp 5629 83
= 3228 1
imp 6354 83
all 6355
imp 6356 83
= 196 1133
imp 6358 83
all 6359
imp 6360 83
= 5405 8
imp 6362 83
all 6363
imp 6364 83
imp 6365 200
imp 6361 6366
spec 5490 511 5491
spec 6367 1 6368
= 907 511
spec 5627 297 524
= 6165 0
+ 723 5664
+ 51 6373
= 0 659
+ 51 5885
+ 6376 1491
+ 5885 1490
= 6378 6373
+ 463 5676
+ 6380 1499
+ 761 54
+ 708 6382
+ 724 6383
+ 718 6384
+ 463 6385
= 6381 6386
+ 51 6380
+ 6388 1505
+ 51 6386
= 6389 6390
imp 6387 6391
imp 735 6392
+ 718 5688
+ 6394 1511
= 6395 8
+ 51 6394
+ 6397 1517
= 6398 778
imp 6396 6399
imp 735 6400
all 6401
+ 724 5701
+ 6403 1524
= 6404 8
+ 51 6403
+ 6406 1530
= 6407 382
imp 6405 6408
imp 783 6409
all 6410
all 6411
* 54 808
+ 6413 1
+ 786 6414
+ 762 6415
+ 738 6416
+ 708 6417
+ 6418 101
= 6419 8
+ 51 6418
+ 6421 818
= 6422 382
imp 6420 6423
imp 783 6424
all 6425
all 6426
all 6427
spec 834 5885 846
spec 6428 1490 6429
spec 6412 1 6430
spec 6402 6373 6431
spec 6393 0 6432
mp 735 6433 852
= 5677 6385
+ 51 6385
= 5680 6436
imp 6435 6437
imp 735 6438
= 5692 778
imp 5690 6440
imp 735 6441
all 6442
+ 5701 1199
= 6444 8
+ 5704 1576
= 6446 382
imp 6445 6447
imp 783 6448
all 6449
all 6450
+ 6417 101
= 6452 8
+ 51 6417
+ 6454 818
= 6455 382
imp 6453 6456
imp 783 6457
all 6458
all 6459
all 6460
spec 834 5659 846
spec 6461 1150 6462
spec 6451 1 6463
spec 6443 5664 6464
spec 6439 8 6465
mp 735 6466 852
= 5729 6384
+ 51 6384
= 5732 6469
imp 6468 6470
imp 735 6471
= 5740 778
imp 5738 6473
imp 735 6474
all 6475
+ 5700 1198
= 6477 8
+ 5748 1302
= 6479 382
imp 6478 6480
imp 783 6481
all 6482
all 6483
+ 6416 101
= 6485 8
+ 51 6416
+ 6487 818
= 6488 382
imp 6486 6489
imp 783 6490
all 6491
all 6492
all 6493
spec 834 5658 846
spec 6494 1149 6495
spec 6484 1 6496
spec 6476 5663 6497
spec 6472 20 6498
mp 735 6499 852
= 5773 6383
+ 51 6383
= 5776 6502
imp 6501 6503
imp 735 6504
= 5784 778
imp 5782 6506
imp 735 6507
all 6508
+ 5699 1197
= 6510 8
+ 5792 1347
= 6512 382
imp 6511 6513
imp 783 6514
all 6515
all 6516
+ 6415 101
= 6518 8
+ 51 6415
+ 6520 818
= 6521 382
imp 6519 6522
imp 783 6523
all 6524
all 6525
all 6526
spec 834 5657 846
spec 6527 1148 6528
spec 6517 1 6529
spec 6509 5662 6530
spec 6505 101 6531
mp 735 6532 852
= 5817 6382
+ 51 6382
= 5820 6535
imp 6534 6536
imp 735 6537
= 5828 778
imp 5826 6539
imp 735 6540
all 6541
+ 5698 1196
= 6543 8
+ 5836 1392
= 6545 382
imp 6544 6546
imp 783 6547
all 6548
all 6549
+ 6414 101
= 6551 8
+ 51 6414
+ 6553 818
= 6554 382
imp 6552 6555
imp 783 6556
all 6557
all 6558
all 6559
spec 834 5656 846
spec 6560 1147 6561
spec 6550 1 6562
spec 6542 5661 6563
spec 6538 116 6564
mp 735 6565 852
spec 5855 297 5875
mp 857 6567 925
mp 976 6568 1031
mp 5809 6566 6569
mp 5765 6533 6570
mp 5721 6500 6571
mp 5665 6467 6572
mp 6379 6434 6573
= 297 6376
+ 723 6380
= 470 6576
+ 6576 0
= 659 6578
imp 1745 6579
imp 6577 6580
= 1133 11
imp 1745 6582
imp 2187 6583
all 6584
= 785 8
+ 785 20
= 6587 11
imp 340 6588
imp 6586 6589
all 6590
all 6591
spec 459 297 524
spec 6592 54 6593
spec 6585 6376 6594
spec 6581 1491 6595
= 0 6576
= 6576 0
spec 6 297 524
+ 1 5885
+ 1 6380
= 6601 5
= 6380 0
+ 1 5676
= 6604 5
= 5676 0
+ 1 5675
= 6607 5
= 5675 0
+ 1 5674
= 6610 5
= 5674 0
+ 1 5673
= 6613 5
= 5673 0
+ 297 1
add0 297
law 6617
= 5673 2
spec 56 297 524
refl 5656
law 6621
subst 6619 737 297 6620 6622
subst 6615 6616 297 6618 6623
refl 5908
law 6625
subst 6614 5656 297 6624 6626
+ 0 5673
= 5674 6628
refl 5657
law 6630
subst 6629 724 1 1852 6631
subst 6612 5908 601 6627 6632
subst 6612 601 297 6599 6633
refl 5904
law 6635
subst 6611 5657 297 6634 6636
+ 0 5674
= 5675 6638
refl 5658
law 6640
subst 6639 718 1 1863 6641
subst 6609 5904 601 6637 6642
subst 6609 601 297 6599 6643
refl 5900
law 6645
subst 6608 5658 297 6644 6646
+ 0 5675
= 5676 6648
refl 5659
law 6650
subst 6649 463 1 1874 6651
subst 6606 5900 601 6647 6652
subst 6606 601 297 6599 6653
refl 5896
law 6655
subst 6605 5659 297 6654 6656
+ 0 5676
= 6380 6658
refl 5885
law 6660
subst 6659 723 1 2259 6661
subst 6603 5896 601 6657 6662
subst 6603 601 297 6599 6663
refl 6600
law 6665
subst 6602 5885 297 6664 6666
+ 0 6380
= 6576 6668
refl 6376
law 6670
subst 6669 51 1 1896 6671
subst 6598 6600 601 6667 6672
subst 6598 601 297 6599 6673
subst 6597 6376 297 6674 6671
mp 6575 6596 6675
mp 1722 6676 1809
subst 1472 6377 6374 6574 6677
refl 511
law 6679
subst 6375 511 6374 6678 6680
+ 1491 6376
+ 1490 5885
= 6683 6373
+ 1499 6380
= 6685 6386
+ 1505 6388
= 6687 6390
imp 6686 6688
imp 735 6689
+ 1511 6394
= 6691 8
+ 1517 6397
= 6693 778
imp 6692 6694
imp 735 6695
all 6696
+ 1524 6403
= 6698 8
+ 1530 6406
= 6700 382
imp 6699 6701
imp 783 6702
all 6703
all 6704
spec 1548 5885 1549
spec 6705 1 6706
spec 6697 6373 6707
spec 6690 0 6708
mp 735 6709 852
= 5986 6385
= 5988 6436
imp 6711 6712
imp 735 6713
= 5995 778
imp 5994 6715
imp 735 6716
all 6717
+ 1199 5701
= 6719 8
+ 1576 5704
= 6721 382
imp 6720 6722
imp 783 6723
all 6724
all 6725
spec 3742 5659 3743
spec 6726 1 6727
spec 6718 5664 6728
spec 6714 8 6729
mp 735 6730 852
= 6024 6384
= 6026 6469
imp 6732 6733
imp 735 6734
= 6033 778
imp 6032 6736
imp 735 6737
all 6738
+ 1198 5700
= 6740 8
+ 1302 5748
= 6742 382
imp 6741 6743
imp 783 6744
all 6745
all 6746
spec 1319 5658 1320
spec 6747 1 6748
spec 6739 5663 6749
spec 6735 20 6750
mp 735 6751 852
= 6062 6383
= 6064 6502
imp 6753 6754
imp 735 6755
= 6071 778
imp 6070 6757
imp 735 6758
all 6759
+ 1197 5699
= 6761 8
+ 1347 5792
= 6763 382
imp 6762 6764
imp 783 6765
all 6766
all 6767
spec 1364 5657 1365
spec 6768 1 6769
spec 6760 5662 6770
spec 6756 101 6771
mp 735 6772 852
= 6100 6382
= 6102 6535
imp 6774 6775
imp 735 6776
= 6109 778
imp 6108 6778
imp 735 6779
all 6780
+ 1196 5698
= 6782 8
+ 1392 5836
= 6784 382
imp 6783 6785
imp 783 6786
all 6787
all 6788
spec 1689 5656 1690
spec 6789 1 6790
spec 6781 5661 6791
spec 6777 116 6792
mp 735 6793 852
spec 6133 297 6153
mp 976 6795 1031
mp 857 6796 925
mp 6095 6794 6797
mp 6057 6773 6798
mp 6019 6752 6799
mp 5981 6731 6800
mp 6684 6710 6801
= 6165 1725
imp 5035 6803
imp 1724 6804
= 677 0
+ 54 677
= 6807 11
imp 6806 6808
imp 1729 6809
all 6810
spec 1739 297 1740
spec 6811 1491 6812
spec 6805 6376 6813
mp 1722 6814 5566
mp 6575 6815 6675
subst 6372 6682 6374 6802 6816
subst 6372 6374 511 6681 6817
mp 6370 6371 6818
intro 6819
mp 5629 6369 6820
mp 6357 6821 524
mp 5476 5477 6822
intro 6823
mp 620 632 6824
mp 600 615 6825
mp 3296 3306 6824
mp 595 6826 6827
intro 6828
spec 5462 511 5463
mp 6353 6830 524
mp 6357 6829 6831
mp 557 524 6832
intro 6833
= 511 1
imp 6835 83
s 3682
+ 6837 0
= 6838 3682
imp 6839 83
all 6840
imp 6841 83
spec 161 3681 524
+ 295 208
+ 6844 0
= 6845 3682
imp 6846 83
all 6847
imp 6848 83
= 6838 6844
imp 6850 83
all 6851
imp 6852 83
s 3806
+ 6854 0
+ 298 295
= 6855 6856
imp 6857 83
all 6858
imp 6859 83
+ 6856 0
= 6861 8
imp 6862 83
all 6863
imp 6864 83
= 6855 8
imp 6866 83
all 6867
imp 6868 83
imp 6865 6869
imp 6860 6870
+ 1 470
+ 54 6872
s 6873
+ 6874 0
= 6875 20
imp 6876 83
all 6877
imp 6878 83
= 6875 8
imp 6880 83
all 6881
imp 6882 83
imp 97 6883
imp 6879 6884
all 6885
+ 208 148
s 3681
spec 114 6888 524
spec 6886 6887 6889
spec 6871 3681 6890
+ 6888 20
= 6892 6887
spec 6851 20 524
+ 6837 101
= 6895 0
+ 736 4801
+ 723 6897
+ 51 6898
= 0 6844
= 6844 0
+ 3369 4020
+ 3368 4019
= 6903 6898
+ 3377 4025
+ 706 4809
+ 463 6906
= 6905 6907
+ 3383 4028
+ 51 6907
= 6909 6910
imp 6908 6911
imp 735 6912
+ 3393 4034
= 6914 8
+ 3397 4037
= 6916 778
imp 6915 6917
imp 735 6918
all 6919
+ 3407 4044
= 6921 8
+ 3411 4047
= 6923 382
imp 6922 6924
imp 783 6925
all 6926
all 6927
+ 784 1216
+ 738 6929
+ 708 6930
+ 6931 101
= 6932 8
+ 51 6931
+ 6934 818
= 6935 382
imp 6933 6936
imp 783 6937
all 6938
all 6939
all 6940
spec 834 3368 846
spec 6941 4019 6942
spec 6928 1 6943
spec 6920 6898 6944
spec 6913 0 6945
mp 735 6946 852
+ 3367 4018
= 6948 6897
+ 3376 4024
= 6950 6906
+ 3443 4076
+ 51 6906
= 6952 6953
imp 6951 6954
imp 735 6955
+ 3392 4033
= 6957 8
+ 3452 4083
= 6959 778
imp 6958 6960
imp 735 6961
all 6962
+ 3406 4043
= 6964 8
+ 3461 4091
= 6966 382
imp 6965 6967
imp 783 6968
all 6969
all 6970
+ 6930 101
= 6972 8
+ 51 6930
+ 6974 818
= 6975 382
imp 6973 6976
imp 783 6977
all 6978
all 6979
all 6980
spec 834 3367 846
spec 6981 4018 6982
spec 6971 1 6983
spec 6963 6897 6984
spec 6956 8 6985
mp 735 6986 852
+ 3358 1149
= 6988 4801
+ 3375 1163
= 6990 4809
+ 3489 4114
+ 55 4809
= 6992 6993
imp 6991 6994
imp 976 6995
+ 3391 1180
= 6997 8
+ 3498 4119
= 6999 872
imp 6998 7000
imp 976 7001
all 7002
+ 3405 1198
= 7004 8
+ 3507 4125
= 7006 382
imp 7005 7007
imp 995 7008
all 7009
all 7010
+ 6929 101
= 7012 8
+ 51 6929
+ 7014 1009
= 7015 382
imp 7013 7016
imp 995 7017
all 7018
all 7019
all 7020
spec 1024 3358 1025
spec 7021 1149 7022
spec 7011 54 7023
spec 7003 4801 7024
spec 6996 20 7025
mp 976 7026 1031
+ 3534 1330
= 7028 4952
imp 5144 7029
imp 857 7030
+ 3541 1338
= 7032 872
imp 5150 7033
imp 857 7034
all 7035
+ 3549 1347
= 7037 382
imp 5157 7038
imp 877 7039
all 7040
all 7041
+ 55 1216
+ 7043 818
= 7044 382
imp 1356 7045
imp 877 7046
all 7047
all 7048
all 7049
spec 906 1148 919
spec 7050 1148 7051
spec 7042 54 7052
spec 7036 4800 7053
spec 7031 101 7054
mp 857 7055 925
mp 5142 7056 5189
mp 6989 7027 7057
mp 6949 6987 7058
mp 6904 6947 7059
= 148 4020
+ 723 3377
= 295 7062
= 208 0
+ 7062 0
= 6844 7065
imp 7064 7066
imp 7063 7067
= 298 8
= 6856 11
imp 4756 7070
imp 7069 7071
all 7072
s 470
= 7074 8
+ 7074 20
= 7076 11
imp 340 7077
imp 7075 7078
all 7079
all 7080
spec 459 208 524
spec 7081 148 7082
spec 7073 3369 7083
spec 7068 4020 7084
mp 4753 7085 4794
= 655 1725
imp 1730 7087
imp 1724 7088
= 679 11
imp 1122 7090
imp 1729 7091
all 7092
spec 1739 20 1740
spec 7093 1491 7094
spec 7089 3366 7095
mp 1722 7096 1809
mp 3607 7097 3679
subst 2904 4176 4020 4263 7098
spec 461 20 524
subst 7064 634 4020 7099 7100
mp 7061 7086 7101
subst 6901 6902 6899 7060 7102
refl 6887
law 7104
subst 6900 6887 6899 7103 7105
+ 4804 3366
+ 4803 3365
= 7108 6898
+ 4811 3374
= 7110 6907
+ 4814 3382
= 7112 6910
imp 7111 7113
imp 735 7114
+ 4822 3390
= 7116 8
+ 4825 3396
= 7118 778
imp 7117 7119
imp 735 7120
all 7121
+ 4834 3404
= 7123 8
+ 4837 3410
= 7125 382
imp 7124 7126
imp 783 7127
all 7128
all 7129
spec 4857 3365 4858
spec 7130 1 7131
spec 7122 6898 7132
spec 7115 0 7133
mp 735 7134 852
+ 4802 3364
= 7136 6897
+ 4810 3373
= 7138 6906
+ 4868 3442
= 7140 6953
imp 7139 7141
imp 735 7142
+ 4821 3389
= 7144 8
+ 4875 3451
= 7146 778
imp 7145 7147
imp 735 7148
all 7149
+ 4833 3403
= 7151 8
+ 4883 3460
= 7153 382
imp 7152 7154
imp 783 7155
all 7156
all 7157
spec 4899 3364 4900
spec 7158 1 7159
spec 7150 6897 7160
spec 7143 8 7161
mp 735 7162 852
+ 4801 1492
= 7164 4801
+ 4809 1500
= 7166 4809
+ 4910 3488
= 7168 6993
imp 7167 7169
imp 976 7170
+ 4820 1512
= 7172 8
+ 4917 3497
= 7174 872
imp 7173 7175
imp 976 7176
all 7177
+ 4832 1525
= 7179 8
+ 4925 3506
= 7181 382
imp 7180 7182
imp 995 7183
all 7184
all 7185
+ 4934 1009
= 7187 382
imp 4933 7188
imp 995 7189
all 7190
all 7191
all 7192
spec 1024 4801 1025
spec 7193 1492 7194
spec 7186 54 7195
spec 7178 4801 7196
spec 7171 20 7197
mp 976 7198 1031
+ 4800 726
= 7200 4800
+ 4808 745
= 7202 4808
+ 4952 1633
= 7204 4952
imp 7203 7205
imp 857 7206
+ 4819 769
= 7208 8
+ 4959 1640
= 7210 872
imp 7209 7211
imp 857 7212
all 7213
+ 4831 793
= 7215 8
+ 4967 1648
= 7217 382
imp 7216 7218
imp 877 7219
all 7220
all 7221
spec 4983 726 4984
spec 7222 54 7223
spec 7214 4800 7224
spec 7207 101 7225
mp 857 7226 925
+ 4990 1038
= 7228 4990
imp 1036 7229
imp 735 7230
+ 4995 1046
= 7232 778
imp 1044 7233
imp 735 7234
all 7235
+ 5001 1055
= 7237 382
imp 1053 7238
imp 783 7239
all 7240
all 7241
+ 5008 818
= 7243 382
imp 1063 7244
imp 783 7245
all 7246
all 7247
all 7248
spec 834 710 846
spec 7249 725 7250
spec 7242 1 7251
spec 7236 710 7252
spec 7231 116 7253
mp 735 7254 852
mp 1034 7255 1112
mp 7201 7227 7256
mp 7165 7199 7257
mp 7137 7163 7258
mp 7109 7135 7259
= 6888 4804
= 6837 5028
= 6895 5030
imp 1730 7263
imp 7262 7264
= 6854 8
+ 6854 116
= 7267 11
imp 1122 7268
imp 7266 7269
all 7270
= 6874 8
+ 6874 20
= 7273 11
imp 340 7274
imp 7272 7275
all 7276
all 7277
spec 459 6888 524
spec 7278 20 7279
spec 7271 4804 7280
spec 7265 3366 7281
= 6837 0
+ 54 3681
+ 54 3682
= 7285 0
= 3681 3369
= 7285 1725
imp 3683 7288
imp 1724 7289
= 3806 0
+ 54 3806
= 7292 11
imp 7291 7293
imp 1729 7294
all 7295
spec 1739 3681 1740
spec 7296 1491 7297
spec 7290 3369 7298
mp 1722 7299 1809
mp 7287 7300 4010
subst 7286 5056 4804 5193 7301
spec 461 3681 524
subst 7283 7284 4804 7302 7303
mp 7261 7282 7304
mp 3607 7305 3679
subst 6896 7107 6899 7260 7306
subst 6896 6899 6887 7106 7307
mp 6893 6894 7308
intro 7309
mp 6853 6891 7310
= 3253 54
imp 7312 83
all 7313
imp 7314 83
= 6861 589
imp 7316 83
all 7317
imp 7318 83
imp 624 7319
imp 7315 7320
+ 7074 0
= 7322 54
imp 7323 83
all 7324
imp 7325 83
+ 7076 0
= 7327 589
imp 7328 83
all 7329
imp 7330 83
imp 97 7331
imp 7326 7332
all 7333
s 677
+ 7335 0
= 7336 101
imp 7337 83
all 7338
imp 7339 83
+ 7335 20
+ 7341 0
= 7342 124
imp 7343 83
all 7344
imp 7345 83
imp 97 7346
imp 7340 7347
all 7348
all 7349
spec 133 208 524
spec 7350 54 7351
spec 7334 148 7352
spec 7321 556 7353
mp 4478 7354 524
mp 619 7355 524
mp 6849 7311 7356
mp 6842 6843 7357
intro 7358
mp 620 632 7359
mp 600 615 7360
mp 595 7361 4468
intro 7362
= 10 54
imp 7364 83
all 7365
imp 7366 83
imp 5457 7367
spec 293 54 524
spec 7368 101 7369
mp 5456 7370 524
mp 4478 7363 7371
mp 557 524 7372
intro 7373
+ 511 20
+ 7375 116
s 7376
+ 7377 0
= 7378 7376
imp 7379 83
all 7380
imp 7381 83
+ 517 8
+ 7383 101
spec 161 7384 524
+ 295 297
+ 7386 634
+ 7387 0
= 7388 7376
imp 7389 83
all 7390
imp 7391 83
= 7378 7387
imp 7393 83
all 7394
imp 7395 83
+ 659 101
+ 7397 297
s 7398
+ 7399 0
+ 298 470
+ 7401 655
= 7400 7402
imp 7403 83
all 7404
imp 7405 83
+ 7402 0
= 7407 8
imp 7408 83
all 7409
imp 7410 83
= 7400 8
imp 7412 83
all 7413
imp 7414 83
imp 7411 7415
imp 7406 7416
+ 1133 116
+ 7418 470
s 7419
+ 7420 0
= 7421 20
imp 7422 83
all 7423
imp 7424 83
= 7421 8
imp 7426 83
all 7427
imp 7428 83
imp 97 7429
imp 7425 7430
all 7431
+ 208 116
+ 7433 589
s 7384
spec 114 7435 524
spec 7432 7434 7436
spec 7417 7384 7437
+ 7435 1
= 7439 7434
spec 7394 1 524
+ 7377 1
= 7442 0
= 0 7387
= 7387 0
+ 723 2560
+ 51 7446
+ 7447 1152
+ 7446 1151
= 7449 714
+ 463 2567
+ 7451 1165
= 7452 752
+ 51 7451
+ 7454 1172
= 7455 757
imp 7453 7456
imp 735 7457
+ 718 2577
+ 7459 1182
= 7460 8
+ 51 7459
+ 7462 1189
= 7463 778
imp 7461 7464
imp 735 7465
all 7466
+ 724 2588
+ 7468 1200
= 7469 8
+ 51 7468
+ 7471 1207
= 7472 382
imp 7470 7473
imp 783 7474
all 7475
all 7476
+ 784 4581
+ 738 7478
+ 708 7479
+ 7480 101
= 7481 8
+ 51 7480
+ 7483 818
= 7484 382
imp 7482 7485
imp 783 7486
all 7487
all 7488
all 7489
spec 834 7446 846
spec 7490 1151 7491
spec 7477 1 7492
spec 7467 714 7493
spec 7458 0 7494
mp 735 7495 852
+ 2560 1150
= 7497 713
+ 2567 1164
= 7499 751
+ 51 2567
+ 7501 1240
= 7502 863
imp 7500 7503
imp 976 7504
+ 2577 1181
= 7506 8
+ 51 2577
+ 7508 1248
= 7509 872
imp 7507 7510
imp 976 7511
all 7512
+ 2588 1199
= 7514 8
+ 51 2588
+ 7516 1257
= 7517 382
imp 7515 7518
imp 995 7519
all 7520
all 7521
+ 7479 101
= 7523 8
+ 51 7479
+ 7525 1009
= 7526 382
imp 7524 7527
imp 995 7528
all 7529
all 7530
all 7531
spec 1024 2560 1025
spec 7532 1150 7533
spec 7522 54 7534
spec 7513 713 7535
spec 7505 8 7536
mp 976 7537 1031
+ 2559 1149
= 7539 712
+ 2566 1163
= 7541 750
+ 2639 1285
= 7543 934
imp 7542 7544
imp 735 7545
+ 2576 1180
= 7547 8
+ 2646 1293
= 7549 778
imp 7548 7550
imp 735 7551
all 7552
+ 2587 1198
= 7554 8
+ 2654 1302
= 7556 382
imp 7555 7557
imp 783 7558
all 7559
all 7560
+ 7478 101
= 7562 8
+ 51 7478
+ 7564 818
= 7565 382
imp 7563 7566
imp 783 7567
all 7568
all 7569
all 7570
spec 834 2559 846
spec 7571 1149 7572
spec 7561 1 7573
spec 7553 712 7574
spec 7546 20 7575
mp 735 7576 852
+ 2666 1330
= 7578 982
imp 4683 7579
imp 857 7580
+ 2671 1338
= 7582 872
imp 4689 7583
imp 857 7584
all 7585
+ 2677 1347
= 7587 382
imp 4696 7588
imp 877 7589
all 7590
all 7591
+ 55 4581
+ 7593 818
= 7594 382
imp 4704 7595
imp 877 7596
all 7597
all 7598
all 7599
spec 906 1153 919
spec 7600 1148 7601
spec 7592 54 7602
spec 7586 711 7603
spec 7581 101 7604
mp 857 7605 925
mp 4681 7606 4748
mp 7540 7577 7607
mp 7498 7538 7608
mp 7450 7496 7609
= 7433 7447
+ 723 7451
= 7386 7612
+ 7612 0
= 7387 7614
imp 1489 7615
imp 7613 7616
= 7401 8
= 7402 11
imp 2904 7619
imp 7618 7620
all 7621
+ 7074 677
= 7623 8
+ 7623 20
= 7625 11
imp 340 7626
imp 7624 7627
all 7628
all 7629
spec 459 7433 524
spec 7630 589 7631
spec 7622 7447 7632
spec 7617 1152 7633
= 7386 0
+ 3369 1912
+ 3368 1911
= 7637 7446
+ 3377 1919
= 7639 7451
+ 3383 1922
= 7641 7454
imp 7640 7642
imp 735 7643
+ 3393 1930
= 7645 8
+ 3397 1933
= 7647 778
imp 7646 7648
imp 735 7649
all 7650
+ 3407 1942
= 7652 8
+ 3411 1945
= 7654 382
imp 7653 7655
imp 783 7656
all 7657
all 7658
spec 6941 1911 6942
spec 7659 1 7660
spec 7651 7446 7661
spec 7644 0 7662
mp 735 7663 852
+ 3367 1910
= 7665 2560
+ 3376 1918
= 7667 2567
+ 3443 1977
= 7669 7501
imp 7668 7670
imp 735 7671
+ 3392 1929
= 7673 8
+ 3452 1984
= 7675 778
imp 7674 7676
imp 735 7677
all 7678
+ 3406 1941
= 7680 8
+ 3461 1992
= 7682 382
imp 7681 7683
imp 783 7684
all 7685
all 7686
spec 6981 1910 6982
spec 7687 1 7688
spec 7679 2560 7689
spec 7672 8 7690
mp 735 7691 852
+ 3358 1909
= 7693 2559
+ 3375 1917
= 7695 2566
+ 3489 2019
= 7697 2639
imp 7696 7698
imp 735 7699
+ 3391 1928
= 7701 8
+ 3498 2026
= 7703 778
imp 7702 7704
imp 735 7705
all 7706
+ 3405 1940
= 7708 8
+ 3507 2034
= 7710 382
imp 7709 7711
imp 783 7712
all 7713
all 7714
+ 7014 818
= 7716 382
imp 7013 7717
imp 783 7718
all 7719
all 7720
all 7721
spec 834 3358 846
spec 7722 1909 7723
spec 7715 1 7724
spec 7707 2559 7725
spec 7700 20 7726
mp 735 7727 852
+ 1148 1908
= 7729 1153
+ 1162 1916
= 7731 1166
+ 3534 2061
= 7733 2666
imp 7732 7734
imp 857 7735
+ 1179 1927
= 7737 8
+ 3541 2068
= 7739 872
imp 7738 7740
imp 857 7741
all 7742
+ 1197 1939
= 7744 8
+ 3549 2076
= 7746 382
imp 7745 7747
imp 877 7748
all 7749
all 7750
spec 7050 1908 7051
spec 7751 54 7752
spec 7743 1153 7753
spec 7736 101 7754
mp 857 7755 925
+ 1375 2103
= 7757 1376
imp 1663 7758
imp 976 7759
+ 1383 2110
= 7761 872
imp 1669 7762
imp 976 7763
all 7764
+ 1392 2118
= 7766 382
imp 1676 7767
imp 995 7768
all 7769
all 7770
spec 1409 725 1410
spec 7771 54 7772
spec 7765 1147 7773
spec 7760 116 7774
mp 976 7775 1031
mp 1661 7776 1715
mp 7730 7756 7777
mp 7694 7728 7778
mp 7666 7692 7779
mp 7638 7664 7780
= 7386 7065
imp 1128 7782
imp 7063 7783
= 7401 11
imp 5035 7785
imp 7069 7786
all 7787
spec 7081 116 7082
spec 7788 3369 7789
spec 7784 1912 7790
mp 4753 7791 4794
mp 2175 7792 2275
subst 7635 7636 7447 7781 7793
mp 7611 7634 7794
mp 2895 7795 1904
subst 7445 7448 715 7610 7796
refl 7434
law 7798
subst 7444 7434 715 7797 7799
= 7435 715
= 7377 2531
= 7442 2534
imp 2533 7803
imp 7802 7804
= 7399 8
+ 7399 1
= 7807 11
imp 2533 7808
imp 7806 7809
all 7810
= 7420 8
+ 7420 20
= 7813 11
imp 340 7814
imp 7812 7815
all 7816
all 7817
spec 459 7435 524
spec 7818 1 7819
spec 7811 715 7820
spec 7805 2351 7821
= 7377 0
+ 54 7384
+ 54 7376
= 7825 0
= 7384 2562
= 7376 0
= 7825 1725
imp 7828 7829
imp 1724 7830
= 7398 0
+ 54 7398
= 7833 11
imp 7832 7834
imp 1729 7835
all 7836
spec 1739 7384 1740
spec 7837 1491 7838
spec 7831 2562 7839
mp 1722 7840 1809
+ 705 1155
+ 51 7842
+ 7843 730
+ 7842 729
= 7845 2561
+ 736 1168
+ 7847 748
= 7848 2568
+ 51 7847
+ 7850 755
= 7851 2571
imp 7849 7852
imp 735 7853
+ 706 1185
+ 7855 772
= 7856 8
+ 51 7855
+ 7858 776
= 7859 778
imp 7857 7860
imp 735 7861
all 7862
+ 707 1203
+ 7864 796
= 7865 8
+ 51 7864
+ 7867 800
= 7868 382
imp 7866 7869
imp 783 7870
all 7871
all 7872
+ 737 4583
+ 7874 101
= 7875 8
+ 51 7874
+ 7877 818
= 7878 382
imp 7876 7879
imp 783 7880
all 7881
all 7882
all 7883
spec 834 7842 846
spec 7884 729 7885
spec 7873 1 7886
spec 7863 2561 7887
spec 7854 0 7888
mp 735 7889 852
+ 1155 728
= 7891 2560
+ 1168 747
= 7893 2567
+ 55 1168
+ 7895 861
= 7896 2608
imp 7894 7897
imp 857 7898
+ 1185 771
= 7900 8
+ 55 1185
+ 7902 870
= 7903 872
imp 7901 7904
imp 857 7905
all 7906
+ 1203 795
= 7908 8
+ 55 1203
+ 7910 881
= 7911 382
imp 7909 7912
imp 877 7913
all 7914
all 7915
+ 55 4583
+ 7917 818
= 7918 382
imp 4626 7919
imp 877 7920
all 7921
all 7922
all 7923
spec 906 1155 919
spec 7924 728 7925
spec 7916 54 7926
spec 7907 2560 7927
spec 7899 8 7928
mp 857 7929 925
+ 1154 727
= 7931 2559
+ 1167 746
= 7933 2566
+ 1286 932
= 7935 2639
imp 7934 7936
imp 735 7937
+ 1184 770
= 7939 8
+ 1294 941
= 7941 778
imp 7940 7942
imp 735 7943
all 7944
+ 1202 794
= 7946 8
+ 1303 950
= 7948 382
imp 7947 7949
imp 783 7950
all 7951
all 7952
spec 4673 727 4674
spec 7953 1 7954
spec 7945 2559 7955
spec 7938 20 7956
mp 735 7957 852
+ 1153 726
= 7959 1153
+ 1166 745
= 7961 1166
+ 1331 980
= 7963 2666
imp 7962 7964
imp 976 7965
+ 1183 769
= 7967 8
+ 1339 989
= 7969 872
imp 7968 7970
imp 976 7971
all 7972
+ 1201 793
= 7974 8
+ 1348 999
= 7976 382
imp 7975 7977
imp 995 7978
all 7979
all 7980
spec 4712 726 4713
spec 7981 54 7982
spec 7973 1153 7983
spec 7966 101 7984
mp 976 7985 1031
+ 1376 1038
= 7987 1376
imp 1663 7988
imp 857 7989
+ 1384 1046
= 7991 872
imp 1669 7992
imp 857 7993
all 7994
+ 1393 1055
= 7996 382
imp 1676 7997
imp 877 7998
all 7999
all 8000
spec 4741 725 4742
spec 8001 54 8002
spec 7995 1147 8003
spec 7990 116 8004
mp 857 8005 925
mp 1661 8006 1715
mp 7960 7986 8007
mp 7932 7958 8008
mp 7892 7930 8009
mp 7846 7890 8010
= 7383 7843
+ 723 7847
= 7375 8013
+ 8013 0
= 7376 8015
imp 1122 8016
imp 8014 8017
= 7397 8
= 7398 11
imp 1128 8020
imp 8019 8021
all 8022
= 7418 8
+ 7418 20
= 8025 11
imp 340 8026
imp 8024 8027
all 8028
all 8029
spec 459 7383 524
spec 8030 101 8031
spec 8023 7843 8032
spec 8018 730 8033
= 7375 0
+ 1157 1495
+ 1156 1494
= 8037 7842
+ 1169 1502
= 8039 7847
+ 1173 1506
= 8041 7850
imp 8040 8042
imp 735 8043
+ 1186 1514
= 8045 8
+ 1190 1518
= 8047 778
imp 8046 8048
imp 735 8049
all 8050
+ 1204 1527
= 8052 8
+ 1208 1531
= 8054 382
imp 8053 8055
imp 783 8056
all 8057
all 8058
spec 4594 1494 4595
spec 8059 1 8060
spec 8051 7842 8061
spec 8044 0 8062
mp 735 8063 852
+ 1155 1493
= 8065 1155
+ 1168 1501
= 8067 1168
+ 1241 1560
= 8069 7895
imp 8068 8070
imp 976 8071
+ 1185 1513
= 8073 8
+ 1249 1568
= 8075 872
imp 8074 8076
imp 976 8077
all 8078
+ 1203 1526
= 8080 8
+ 1258 1577
= 8082 382
imp 8081 8083
imp 995 8084
all 8085
all 8086
+ 4627 1009
= 8088 382
imp 4626 8089
imp 995 8090
all 8091
all 8092
all 8093
spec 1024 1155 1025
spec 8094 1493 8095
spec 8087 54 8096
spec 8079 1155 8097
spec 8072 8 8098
mp 976 8099 1031
+ 1154 1492
= 8101 1154
+ 1167 1500
= 8103 1167
+ 1286 1602
= 8105 1286
imp 8104 8106
imp 735 8107
+ 1184 1512
= 8109 8
+ 1294 1609
= 8111 778
imp 8110 8112
imp 735 8113
all 8114
+ 1202 1525
= 8116 8
+ 1303 1617
= 8118 382
imp 8117 8119
imp 783 8120
all 8121
all 8122
spec 4673 1492 4674
spec 8123 1 8124
spec 8115 1154 8125
spec 8108 20 8126
mp 735 8127 852
+ 1331 1633
= 8129 1331
imp 7962 8130
imp 735 8131
+ 1339 1640
= 8133 778
imp 7968 8134
imp 735 8135
all 8136
+ 1348 1648
= 8138 382
imp 7975 8139
imp 783 8140
all 8141
all 8142
+ 4705 818
= 8144 382
imp 4704 8145
imp 783 8146
all 8147
all 8148
all 8149
spec 834 1153 846
spec 8150 726 8151
spec 8143 1 8152
spec 8137 1153 8153
spec 8132 101 8154
mp 735 8155 852
mp 7960 8156 8007
mp 8102 8128 8157
mp 8066 8100 8158
mp 8038 8064 8159
= 7375 4757
imp 340 8161
imp 4755 8162
= 7397 11
imp 1730 8164
imp 4761 8165
all 8166
spec 4773 8 4774
spec 8167 1157 8168
spec 8163 1495 8169
mp 1462 8170 2278
mp 1721 8171 1902
subst 8035 8036 7843 8160 8172
mp 8012 8034 8173
mp 1118 8174 2344
subst 7828 7844 2562 8011 8175
mp 7827 7841 8176
subst 7826 2563 715 2700 8177
spec 461 7384 524
subst 7823 7824 715 8178 8179
mp 7801 7822 8180
mp 2529 8181 3153
subst 7443 2352 715 2528 8182
subst 7443 715 7434 7800 8183
mp 7440 7441 8184
intro 8185
mp 7396 7438 8186
+ 634 0
= 8188 116
imp 8189 83
all 8190
imp 8191 83
+ 7386 0
= 8193 7375
imp 8194 83
all 8195
imp 8196 83
+ 7401 0
= 8198 7397
imp 8199 83
all 8200
imp 8201 83
+ 655 0
= 8203 8
imp 8204 83
all 8205
imp 8206 83
+ 7397 8
= 7407 8208
imp 8209 83
all 8210
imp 8211 83
imp 8207 8212
imp 8202 8213
+ 7623 0
= 8215 7418
imp 8216 83
all 8217
imp 8218 83
+ 7625 0
+ 7418 8
= 8220 8221
imp 8222 83
all 8223
imp 8224 83
imp 97 8225
imp 8219 8226
all 8227
+ 7335 785
+ 8229 0
= 8230 101
imp 8231 83
all 8232
imp 8233 83
+ 8229 20
+ 8235 0
= 8236 124
imp 8237 83
all 8238
imp 8239 83
imp 97 8240
imp 8234 8241
all 8242
all 8243
spec 133 7433 524
spec 8244 7383 8245
spec 8228 589 8246
spec 8214 101 8247
= 3253 659
imp 8249 83
all 8250
imp 8251 83
= 4444 8
imp 8253 83
all 8254
imp 8255 83
+ 659 8
= 8198 8257
imp 8258 83
all 8259
imp 8260 83
imp 8256 8261
imp 8252 8262
= 7322 1133
imp 8264 83
all 8265
imp 8266 83
+ 1133 8
= 7327 8268
imp 8269 83
all 8270
imp 8271 83
imp 97 8272
imp 8267 8273
all 8274
spec 7350 517 7351
spec 8275 116 8276
spec 8263 8 8277
mp 550 8278 524
mp 6352 8279 524
mp 8197 8248 8280
imp 1489 8207
spec 99 589 524
spec 8282 101 8283
mp 590 8284 524
mp 8192 8281 8285
mp 7392 8187 8286
mp 7382 7385 8287
intro 8288
mp 620 632 8289
mp 600 615 8290
mp 595 8291 4468
intro 8292
+ 54 295
+ 8294 0
= 8295 517
imp 8296 83
all 8297
imp 8298 83
= 4493 8294
imp 8300 83
all 8301
imp 8302 83
+ 54 298
= 4511 8304
imp 8305 83
all 8306
imp 8307 83
+ 8304 0
= 8309 8
imp 8310 83
all 8311
imp 8312 83
imp 8313 4525
imp 8308 8314
+ 54 208
spec 4540 8316 4543
spec 8315 4498 8317
+ 4542 1
= 8319 8316
spec 8301 1 524
+ 4492 1
= 8322 0
= 0 8294
= 8294 0
= 8294 1725
imp 4756 8326
imp 1724 8327
= 8304 11
imp 4762 8329
imp 1729 8330
all 8331
spec 1739 208 1740
spec 8332 1491 8333
spec 8328 3369 8334
mp 1722 8335 1809
mp 4753 8336 4794
subst 8325 5056 4804 5193 8337
refl 8316
law 8339
subst 8324 8316 4804 8338 8340
+ 4804 2351
+ 4803 2350
= 8343 4803
+ 4811 2355
= 8345 4811
+ 4814 2358
= 8347 4814
imp 8346 8348
imp 735 8349
+ 4822 2366
= 8351 8
+ 4825 2370
= 8353 778
imp 8352 8354
imp 735 8355
all 8356
+ 4834 2379
= 8358 8
+ 4837 2383
= 8360 382
imp 8359 8361
imp 783 8362
all 8363
all 8364
spec 4857 2350 4858
spec 8365 1 8366
spec 8357 4803 8367
spec 8350 0 8368
mp 735 8369 852
+ 4802 1493
= 8371 4802
+ 4810 1501
= 8373 4810
+ 4868 2413
= 8375 4868
imp 8374 8376
imp 735 8377
+ 4821 1513
= 8379 8
+ 4875 2421
= 8381 778
imp 8380 8382
imp 735 8383
all 8384
+ 4833 1526
= 8386 8
+ 4883 2430
= 8388 382
imp 8387 8389
imp 783 8390
all 8391
all 8392
spec 4899 1493 4900
spec 8393 1 8394
spec 8385 4802 8395
spec 8378 8 8396
mp 735 8397 852
+ 4910 1602
= 8399 4910
imp 7167 8400
imp 735 8401
+ 4917 1609
= 8403 778
imp 7173 8404
imp 735 8405
all 8406
+ 4925 1617
= 8408 382
imp 7180 8409
imp 783 8410
all 8411
all 8412
spec 4941 1492 4942
spec 8413 1 8414
spec 8407 4801 8415
spec 8402 20 8416
mp 735 8417 852
mp 7165 8418 7257
mp 8372 8398 8419
mp 8344 8370 8420
= 8322 5030
imp 2533 8422
imp 5029 8423
+ 4510 1
= 8425 11
imp 2533 8426
imp 5034 8427
all 8428
spec 5047 1 5048
spec 8429 4804 8430
spec 8424 2351 8431
mp 5027 8432 5386
mp 2529 8433 3153
subst 8323 8342 4804 8421 8434
subst 8323 4804 8316 8341 8435
mp 8320 8321 8436
intro 8437
mp 8303 8318 8438
= 196 297
imp 8440 83
all 8441
imp 8442 83
= 8309 5398
imp 8444 83
all 8445
imp 8446 83
imp 4483 8447
imp 8443 8448
= 196 470
imp 8450 83
all 8451
imp 8452 83
= 8188 3233
imp 8454 83
all 8455
imp 8456 83
imp 97 8457
imp 8453 8458
all 8459
= 8188 124
imp 8461 83
all 8462
imp 8463 83
imp 97 8464
imp 251 8465
all 8466
all 8467
spec 133 54 524
spec 8468 101 8469
spec 8460 208 8470
spec 8449 54 8471
mp 4474 8472 524
mp 4478 8473 524
mp 8299 8439 8474
mp 4497 4499 8475
intro 8476
mp 4479 4491 8477
mp 4474 524 8478
mp 590 8293 8479
mp 557 524 8480
intro 8481
mp 5456 7374 8482
intro 8483
dne 8484
mp 557 524 8485
intro 8486
imp 1472 6365
spec 99 511 524
spec 8488 1 8489
mp 6835 8490 524
mp 6357 6821 8491
mp 5476 5477 8492
intro 8493
mp 620 632 8494
mp 600 615 8495
mp 3296 3306 8494
mp 595 8496 8497
mp 557 524 8498
intro 8499
mp 6836 8487 8500
intro 8501
dne 8502
mp 557 524 8503
intro 8504
mp 6353 6834 8505
intro 8506
dne 8507
intro 8508
imp 3223 83
= 318 8
imp 8511 83
all 8512
imp 8513 83
imp 8514 83
imp 8515 397
spec 509 8 524
spec 8516 116 8517
mp 8510 8518 524
mp 6352 8509 8519
intro 8520
mp 558 524 8521
mp 5456 5464 6824
mp 576 5455 8523
mp 5471 5472 6824
mp 571 8524 8525
intro 8526
mp 6357 8527 6831
mp 563 524 8528
intro 8529
s 679
+ 8531 0
= 8532 679
imp 8533 83
all 8534
imp 8535 83
spec 161 655 524
+ 295 54
+ 8538 0
= 8539 679
imp 8540 83
all 8541
imp 8542 83
= 8532 8538
imp 8544 83
all 8545
imp 8546 83
s 907
+ 8548 0
+ 298 54
= 8549 8550
imp 8551 83
all 8552
imp 8553 83
+ 8550 0
= 8555 8
imp 8556 83
all 8557
imp 8558 83
= 8549 8
imp 8560 83
all 8561
imp 8562 83
imp 8559 8563
imp 8554 8564
s 6165
+ 8566 0
= 8567 20
imp 8568 83
all 8569
imp 8570 83
= 8567 8
imp 8572 83
all 8573
imp 8574 83
imp 97 8575
imp 8571 8576
all 8577
+ 208 54
s 655
spec 114 8580 524
spec 8578 8579 8581
spec 8565 655 8582
+ 8580 1
= 8584 8579
spec 8545 1 524
+ 8531 1
= 8587 0
= 0 8538
= 8538 0
+ 3369 1491
+ 3368 1490
= 8592 4803
+ 3377 1499
= 8594 4811
+ 3383 1505
= 8596 4814
imp 8595 8597
imp 735 8598
+ 3393 1511
= 8600 8
+ 3397 1517
= 8602 778
imp 8601 8603
imp 735 8604
all 8605
+ 3407 1524
= 8607 8
+ 3411 1530
= 8609 382
imp 8608 8610
imp 783 8611
all 8612
all 8613
spec 6941 1490 6942
spec 8614 1 8615
spec 8606 4803 8616
spec 8599 0 8617
mp 735 8618 852
+ 3367 1150
= 8620 4802
+ 3376 1164
= 8622 4810
+ 3443 1559
= 8624 4868
imp 8623 8625
imp 735 8626
+ 3392 1181
= 8628 8
+ 3452 1567
= 8630 778
imp 8629 8631
imp 735 8632
all 8633
+ 3406 1199
= 8635 8
+ 3461 1576
= 8637 382
imp 8636 8638
imp 783 8639
all 8640
all 8641
spec 6981 1150 6982
spec 8642 1 8643
spec 8634 4802 8644
spec 8627 8 8645
mp 735 8646 852
+ 3489 1285
= 8648 4910
imp 6991 8649
imp 735 8650
+ 3498 1293
= 8652 778
imp 6998 8653
imp 735 8654
all 8655
+ 3507 1302
= 8657 382
imp 7005 8658
imp 783 8659
all 8660
all 8661
spec 7722 1149 7723
spec 8662 1 8663
spec 8656 4801 8664
spec 8651 20 8665
mp 735 8666 852
mp 6989 8667 7057
mp 8621 8647 8668
mp 8593 8619 8669
= 8538 7065
imp 1745 8671
imp 7063 8672
= 8550 11
imp 1745 8674
imp 7069 8675
all 8676
spec 7081 54 7082
spec 8677 3369 8678
spec 8673 1491 8679
mp 4753 8680 4794
mp 1722 8681 5566
subst 8590 8591 4804 8670 8682
refl 8579
law 8684
subst 8589 8579 4804 8683 8685
= 8580 4804
= 8531 5028
= 8587 5030
imp 2533 8689
imp 8688 8690
= 8548 8
+ 8548 1
= 8693 11
imp 2533 8694
imp 8692 8695
all 8696
= 8566 8
+ 8566 20
= 8699 11
imp 340 8700
imp 8698 8701
all 8702
all 8703
spec 459 8580 524
spec 8704 1 8705
spec 8697 4804 8706
spec 8691 2351 8707
= 8531 0
+ 54 655
+ 54 679
= 8711 0
= 655 3369
= 8711 1725
imp 4779 8714
imp 1724 8715
+ 54 907
= 8717 11
imp 5636 8718
imp 1729 8719
all 8720
spec 1739 655 1740
spec 8721 1491 8722
spec 8716 3369 8723
mp 1722 8724 1809
mp 8713 8725 4792
subst 8712 5056 4804 5193 8726
spec 461 655 524
subst 8709 8710 4804 8727 8728
mp 8687 8708 8729
mp 2529 8730 3153
subst 8588 8342 4804 8421 8731
subst 8588 4804 8579 8686 8732
mp 8585 8586 8733
intro 8734
mp 8547 8583 8735
= 8555 589
imp 8737 83
all 8738
imp 8739 83
imp 200 8740
imp 7315 8741
spec 7334 54 7352
spec 8742 101 8743
mp 4478 8744 524
mp 4474 8745 524
mp 8543 8736 8746
mp 8536 8537 8747
intro 8748
mp 5456 5464 8749
mp 576 5455 8750
mp 571 8751 5577
intro 8752
mp 4478 8753 7371
mp 563 524 8754
intro 8755
mp 5456 5464 8289
mp 576 5455 8757
mp 571 8758 5577
intro 8759
mp 590 8760 8479
mp 563 524 8761
intro 8762
mp 5456 8756 8763
intro 8764
dne 8765
mp 563 524 8766
intro 8767
mp 5456 5464 8494
mp 576 5455 8769
mp 5471 5472 8494
mp 571 8770 8771
mp 563 524 8772
intro 8773
mp 6836 8768 8774
intro 8775
dne 8776
mp 563 524 8777
intro 8778
mp 6353 8530 8779
intro 8780
dne 8781
intro 8782
mp 6352 8783 8519
intro 8784
mp 564 8522 8785
intro 8786
mp 567 583 8787
mp 551 524 8788
intro 8789
dne 8790
mp 3223 524 8791
intro 8792
gen 8793
mp 535 524 8794
intro 8795
dne 8796
intro 8797
mp 536 8798 5602
intro 8799
mp 530 8800 5610
intro 8801
mp 539 8802 6309
intro 8803
mp 546 8804 6319
intro 8805
mp 541 8806 6327
intro 8807
mp 540 8808 6337
intro 8809
mp 526 8810 6345
intro 8811
mp 522 6348 8812
intro 8813
intro 8814
imp 525 3141
+ 531 1
= 8817 1
imp 8818 83
all 8819
imp 8820 83
imp 8821 83
imp 515 8822
imp 8823 83
imp 515 8824
imp 8825 83
imp 8816 8826
imp 8827 83
imp 6331 83
imp 6835 245
= 318 659
imp 8831 83
all 8832
imp 8833 83
* 659 0
+ 8835 101
= 8836 1
imp 8837 83
all 8838
imp 8839 83
imp 8840 83
imp 8834 8841
imp 8842 83
imp 5629 8843
imp 8844 83
imp 8830 8845
imp 8846 83
imp 6835 171
+ 8835 8
= 8849 1
imp 8850 83
all 8851
imp 8852 83
imp 8853 83
imp 5622 8854
imp 8855 83
imp 5629 8856
imp 8857 83
imp 8848 8858
imp 8859 83
imp 8860 340
imp 8847 8861
= 659 1
imp 8863 246
= 149 1133
imp 8865 83
all 8866
imp 8867 83
* 1133 0
+ 8869 20
= 8870 1
imp 8871 83
all 8872
imp 8873 83
imp 8874 83
imp 8868 8875
imp 8876 83
imp 6361 8877
imp 8878 83
imp 8864 8879
imp 8880 83
imp 8863 171
= 10 1133
imp 8883 83
all 8884
imp 8885 83
+ 8869 8
= 8887 1
imp 8888 83
all 8889
imp 8890 83
imp 8891 83
imp 8886 8892
imp 8893 83
imp 6361 8894
imp 8895 83
imp 8882 8896
imp 8897 83
imp 8898 93
imp 8881 8899
all 8900
= 421 1
imp 8902 83
all 8903
imp 8904 83
imp 8905 83
imp 420 8906
imp 8907 83
imp 251 8908
imp 8909 83
imp 247 8910
imp 8911 83
imp 245 171
= 355 1
imp 8914 83
all 8915
imp 8916 83
imp 8917 83
imp 230 8918
imp 8919 83
imp 251 8920
imp 8921 83
imp 8913 8922
imp 8923 83
imp 8924 93
imp 8912 8925
all 8926
all 8927
spec 437 1 524
spec 8928 517 8929
spec 8901 8 8930
spec 8862 1 8931
mp 8829 8932 524
intro 3147
mp 8816 524 8934
mp 515 524 524
* 517 1
+ 8937 1
= 8938 1
spec 8819 1 524
* 511 1
+ 8941 1
= 8942 0
= 8942 2
= 8941 0
* 679 1
mul0 679
law 8947
* 0 1
= 8941 8949
+ 0 297
= 2222 8951
spec 18 116 524
spec 8952 54 8953
refl 8937
law 8955
subst 8950 517 679 8954 8956
subst 8945 8946 1 8948 8957
refl 8938
law 8959
subst 8944 8937 1 8958 8960
subst 8943 734 1 1828 8961
mp 8939 8940 8962
intro 8963
mp 8821 8936 8964
intro 8965
intro 8966
mp 8825 8935 8967
intro 8968
mp 8828 8933 8969
intro 8970
mp 516 8815 8971
intro 8972
imp 8860 171
spec 451 517 524
spec 8974 8 8975
mp 8829 8976 524
mp 246 8973 8977
intro 8978
imp 6313 83
imp 4474 248
= 117 54
imp 8982 83
all 8983
imp 8984 83
imp 8985 171
imp 8986 83
imp 8981 8987
imp 8988 83
imp 8989 629
= 28 297
imp 8991 83
all 8992
imp 8993 83
imp 8994 626
imp 6352 171
imp 8996 83
imp 8995 8997
imp 8998 83
imp 8999 4488
all 9000
spec 413 20 524
spec 9001 54 9002
spec 8990 0 9003
mp 8980 9004 524
mp 397 8979 9005
intro 9006
imp 8860 5461
imp 449 5461
all 9009
spec 400 1 524
spec 9010 517 9011
spec 9008 8 9012
mp 8829 9013 524
mp 498 9007 9014
intro 9015
intro 9016
intro 9017
intro 9018
intro 9019
gen 9020
gen 9021
gen 9022
gen 9023
gen 9024
intro 9025
imp 184 83
spec 293 0 524
spec 292 8 9028
mp 9027 9029 524
mp 166 524 9030
intro 9031
dne 9032
intro 9033
gen 9034
gen 9035
mp 510 9026 9036
intro 9037
mp 494 524 524
intro 9039
intro 9040
mp 501 524 9041
intro 9042
dne 9043
spec 91 8 524
mp 493 9044 9045
= 0 1814
spec 6 0 524
refl 5
law 9049
subst 9047 5 0 9048 9050
subst 93 5 8 9046 9051
intro 9052
gen 9053
gen 9054
mp 506 9038 9055
intro 9056
* 677 8
+ 9058 297
* 470 8
+ 9060 116
+ 9059 9061
= 9062 0
* 471 0
+ 9064 473
* 678 8
+ 9066 633
= 9067 0
+ 70 473
+ 137 633
+ 137 0
= 9070 9071
refl 9069
law 9073
subst 9072 473 8 524 9074
+ 64 633
= 9067 9076
refl 9065
law 9078
subst 9077 471 20 524 9079
subst 9068 9069 382 9075 9080
* 0 297
* 0 470
+ 101 116
+ 9083 9084
+ 9082 9085
= 0 9067
+ 9082 9083
+ 9088 9084
* 8 470
* 8 677
+ 9090 9091
+ 9092 0
+ 9091 0
+ 9090 9094
= 9093 9095
* 20 677
+ 9097 8
+ 9098 0
+ 9097 11
= 9099 9100
all 9101
spec 26 9082 524
spec 9102 9083 9103
spec 9096 9084 9104
+ 9088 473
+ 9092 633
= 9107 9093
spec 8952 101 8953
refl 9106
law 9110
subst 9108 473 9084 9109 9111
+ 0 633
= 9067 9113
= 9066 0
+ 297 470
* 9116 0
+ 470 677
* 9118 8
= 9119 0
+ 477 475
+ 9060 9058
= 9122 0
+ 9082 475
+ 9090 9058
+ 9090 0
= 9125 9126
* 677 0
* 0 677
= 9128 9129
spec 66 470 524
spec 9130 0 9131
refl 9124
law 9133
subst 9127 475 9083 9132 9134
+ 0 9058
= 9122 9136
= 475 9083
spec 66 297 524
spec 9138 0 9139
refl 9121
law 9141
subst 9137 477 9082 9140 9142
subst 9123 9124 9088 9135 9143
* 9118 0
+ 475 9128
= 9145 9146
* 3245 0
+ 9128 59
= 9148 9149
all 9150
spec 80 297 524
spec 9151 470 9152
spec 9147 0 9153
subst 9120 9121 9088 9144 9154
= 9066 64
+ 677 0
+ 0 677
= 9157 9158
spec 18 470 524
spec 9159 297 9160
refl 9064
law 9162
subst 9156 471 9116 9161 9163
subst 9115 9117 9088 9155 9164
subst 9114 9064 9088 9165 9079
subst 9068 9106 9089 9112 9166
subst 9068 9089 9086 9105 9167
subst 9087 9065 9086 9168 9079
+ 9083 116
+ 9082 101
+ 9170 9171
+ 9091 297
+ 9090 116
+ 9173 9174
= 9175 0
+ 9082 9084
+ 9083 9177
+ 9091 9126
= 9179 9095
* 20 785
+ 9181 11
+ 9181 0
+ 8 9183
= 9182 9184
all 9185
spec 37 9083 524
spec 9186 9082 9187
spec 9180 9084 9188
+ 116 9171
+ 9083 9190
+ 297 9174
+ 9091 9192
= 9193 9094
= 9192 0
+ 9082 473
+ 9090 633
= 9197 9126
refl 9196
law 9199
subst 9198 473 9084 9109 9200
+ 297 9126
+ 9090 2222
= 9202 9203
+ 470 11
+ 8 4444
= 9205 9206
all 9207
spec 37 116 524
spec 9208 9082 9209
spec 9204 101 9210
subst 9195 9196 9177 9201 9211
refl 9191
law 9213
subst 9194 9190 9177 9212 9214
+ 9173 0
+ 9091 2222
= 9216 9217
+ 9181 8
+ 9219 0
= 9220 9182
all 9221
spec 26 9083 524
spec 9222 116 9223
spec 9218 9171 9224
subst 9176 9191 9178 9215 9225
subst 9176 9178 9086 9189 9226
+ 9170 478
+ 9173 9061
= 9229 9216
+ 0 116
= 9061 9231
refl 478
law 9233
subst 9232 477 9082 9140 9234
refl 9228
law 9236
subst 9230 478 9171 9235 9237
+ 0 9061
= 9062 9239
= 9059 8951
refl 476
law 9242
subst 9241 475 9083 9132 9243
refl 479
law 9245
subst 9240 476 9170 9244 9246
subst 9063 9228 9172 9238 9247
subst 9063 9172 9086 9227 9248
subst 9063 9086 9065 9169 9249
subst 9063 9065 382 9081 9250
intro 9251
intro 9252
gen 9253
gen 9254
gen 9255
gen 9256
gen 9257
gen 9258
gen 9259
mp 489 9057 9260
intro 9261
+ 718 8
= 0 9263
= 9263 0
= 9263 16
refl 464
law 9267
subst 9266 463 1 1874 9268
subst 9265 5 0 9048 9269
subst 9264 464 0 9270 9268
subst 340 0 464 9271 524
intro 9272
gen 9273
gen 9274
gen 9275
mp 469 9262 9276
intro 9277
= 9 0
+ 0 54
spec 18 0 524
spec 17 54 9281
+ 8 54
= 0 9283
= 9283 0
s 2
s 1820
= 9287 173
add0 0
law 9289
refl 9286
law 9291
subst 9288 2 0 9290 9292
addS 0 1
law 9294
subst 9285 9286 173 9293 9295
refl 9280
law 9297
subst 9284 9280 173 9296 9298
subst 9279 9280 196 9282 9299
gen 9300
mp 462 9278 9301
intro 9302
= 473 0
+ 8 20
+ 20 101
= 9306 28
refl 9305
law 9308
subst 9307 20 0 524 9309
+ 0 101
= 473 9311
refl 453
law 9313
subst 9312 101 8 524 9314
subst 9304 9305 11 9310 9315
intro 9316
intro 9317
gen 9318
gen 9319
gen 9320
gen 9321
mp 460 9303 9322
intro 9323
imp 246 3141
+ 70 1
= 9326 1
imp 9327 83
all 9328
imp 9329 83
imp 9330 83
imp 278 9331
imp 9332 83
imp 278 9333
imp 9334 83
imp 9325 9335
imp 9336 83
imp 563 246
= 149 116
imp 9339 83
all 9340
imp 9341 83
* 116 0
+ 9343 20
= 9344 1
imp 9345 83
all 9346
imp 9347 83
imp 9348 83
imp 9342 9349
imp 9350 83
imp 4474 9351
imp 9352 83
imp 9338 9353
imp 9354 83
imp 563 171
+ 9343 8
= 9357 1
imp 9358 83
all 9359
imp 9360 83
imp 9361 83
imp 255 9362
imp 9363 83
imp 4474 9364
imp 9365 83
imp 9356 9366
imp 9367 83
imp 9368 93
imp 9355 9369
all 9370
spec 8928 8 8929
spec 9371 0 9372
spec 8926 1 9373
mp 449 9374 524
mp 9325 524 8934
mp 278 524 524
* 8 1
+ 9378 1
= 9379 1
spec 9328 1 524
* 20 1
+ 9382 1
= 9383 0
= 9383 2
mul0 8
law 9386
refl 9379
law 9388
subst 9385 9378 1 9387 9389
subst 9384 734 1 1828 9390
mp 9380 9381 9391
intro 9392
mp 9330 9377 9393
intro 9394
intro 9395
mp 9334 9376 9396
intro 9397
mp 9337 9375 9398
intro 9399
gen 9400
gen 9401
mp 452 9324 9402
intro 9403
imp 245 83
= 318 116
imp 9406 83
all 9407
imp 9408 83
imp 9409 423
imp 9410 83
= 9344 297
imp 9412 83
all 9413
imp 9414 83
imp 9415 83
imp 9342 9416
imp 9417 83
imp 322 9413
imp 9419 83
imp 551 83
imp 93 9421
= 296 297
imp 9423 83
all 9424
imp 9425 83
+ 333 101
= 9427 297
imp 9428 83
imp 9426 9429
imp 9430 83
= 3253 470
imp 9432 83
all 9433
imp 9434 83
* 297 20
+ 9436 116
= 9437 470
imp 9438 83
imp 9435 9439
imp 9440 83
= 10 470
imp 9442 83
all 9443
imp 9444 83
* 297 8
+ 9446 0
= 9447 470
imp 9448 83
imp 9445 9449
imp 9450 83
imp 1122 83
imp 40 9452
imp 9453 83
imp 9451 9454
imp 9441 9455
= 7322 677
imp 9457 83
all 9458
imp 9459 83
* 470 101
+ 9461 297
= 9462 677
imp 9463 83
imp 9460 9464
imp 9465 83
= 10 677
imp 9467 83
all 9468
imp 9469 83
+ 9060 0
= 9471 677
imp 9472 83
imp 9470 9473
imp 9474 83
imp 1128 83
imp 339 9476
imp 9477 83
imp 9475 9478
imp 9466 9479
all 9480
= 318 785
imp 9482 83
all 9483
imp 9484 83
* 677 116
+ 9486 20
= 9487 785
imp 9488 83
imp 9485 9489
imp 9490 83
= 10 785
imp 9492 83
all 9493
imp 9494 83
+ 9058 0
= 9496 785
imp 9497 83
imp 9495 9498
imp 9499 83
imp 3615 341
imp 9501 83
imp 9500 9502
imp 9491 9503
all 9504
all 9505
= 318 808
imp 9507 83
all 9508
imp 9509 83
* 785 101
+ 9511 20
= 9512 808
imp 9513 83
imp 9510 9514
imp 9515 83
= 10 808
imp 9517 83
all 9518
imp 9519 83
* 785 8
+ 9521 0
= 9522 808
imp 9523 83
imp 9520 9524
imp 9525 83
imp 9526 343
imp 9516 9527
all 9528
all 9529
all 9530
v n10
= 324 9532
imp 9533 83
imp 322 9534
imp 9535 83
= 334 9532
imp 9537 83
imp 332 9538
imp 9539 83
imp 9540 343
imp 9536 9541
all 9542
all 9543
all 9544
all 9545
spec 350 297 524
spec 9546 116 9547
spec 9531 8 9548
spec 9506 101 9549
spec 9481 0 9550
spec 9456 20 9551
mp 9431 9552 524
mp 9420 9553 524
mp 551 524 524
intro 9555
intro 9556
mp 9422 9554 9557
intro 9558
dne 9559
intro 9560
mp 322 524 524
mp 9412 9562 524
intro 9563
mp 9420 9561 9564
mp 551 524 9565
intro 9566
gen 9567
mp 9414 524 9568
intro 9569
dne 9570
intro 9571
mp 9415 524 524
intro 9573
intro 9574
mp 9417 524 9575
intro 9576
dne 9577
mp 9415 9572 9578
intro 9579
mp 9342 524 524
intro 9581
intro 9582
mp 9417 524 9583
intro 9584
dne 9585
mp 9342 9580 9586
intro 9587
= 8 116
imp 563 9589
imp 4474 9418
imp 9591 83
imp 9590 9592
mp 9591 524 524
intro 9594
intro 9595
mp 9593 524 9596
intro 9597
dne 9598
= 1 101
imp 9600 83
imp 2533 83
imp 9602 200
imp 91 9603
spec 190 1 524
spec 9604 101 9605
spec 91 101 524
mp 571 9606 9607
subst 171 1 101 524 3147
mp 563 524 9609
intro 9610
mp 9601 9608 9611
mp 4474 9599 9612
mp 9418 9588 9613
intro 9614
mp 9409 524 524
mp 422 9616 524
intro 9617
mp 9411 9615 9618
mp 40 524 9619
intro 9620
gen 9621
mp 424 524 9622
intro 9623
dne 9624
intro 9625
mp 425 524 524
intro 9627
intro 9628
mp 427 524 9629
intro 9630
dne 9631
mp 425 9626 9632
intro 9633
mp 420 524 524
intro 9635
intro 9636
mp 427 524 9637
intro 9638
dne 9639
mp 420 9634 9640
intro 9641
mp 429 524 524
intro 9643
intro 9644
mp 431 524 9645
intro 9646
dne 9647
= 1 20
imp 9649 83
spec 9604 20 9605
spec 91 20 524
mp 555 9651 9652
subst 171 1 20 524 3147
mp 245 524 9654
intro 9655
mp 9650 9653 9656
mp 251 9648 9657
mp 428 9642 9658
mp 93 524 9659
intro 9660
mp 353 524 524
intro 9662
intro 9663
mp 365 524 9664
intro 9665
dne 9666
mp 245 9667 524
refl 0
law 9669
subst 503 0 101 9668 9670
mp 416 524 524
intro 9672
intro 9673
mp 431 524 9674
intro 9675
dne 9676
mp 245 9677 524
subst 340 101 0 9671 9678
mp 93 524 9679
intro 9680
mp 9405 9661 9681
intro 9682
dne 9683
intro 9684
intro 9685
gen 9686
gen 9687
gen 9688
gen 9689
mp 438 9404 9690
intro 9691
imp 106 83
= 16 20
spec 395 8 524
= 9305 0
mp 406 524 524
intro 9697
intro 9698
mp 409 524 9699
intro 9700
dne 9701
= 117 8
imp 9703 83
all 9704
imp 9705 83
imp 9706 83
imp 9707 629
spec 186 20 524
spec 9708 8 9709
mp 9693 9710 524
mp 405 9702 9711
spec 17 8 9281
subst 9696 11 20 9712 9713
mp 9694 9695 9714
intro 9715
mp 397 524 9716
intro 9717
mp 407 524 524
intro 9719
intro 9720
mp 409 524 9721
intro 9722
dne 9723
mp 106 9724 524
subst 503 0 1 9725 9670
subst 629 1 0 9726 9652
mp 397 524 9727
intro 9728
mp 9693 9718 9729
intro 9730
dne 9731
intro 9732
gen 9733
gen 9734
gen 9735
mp 414 9692 9736
intro 9737
= 9071 116
imp 9739 83
imp 255 9740
imp 9741 83
imp 9742 83
all 9743
imp 9744 83
imp 251 9745
imp 9746 83
imp 8913 9747
imp 9748 83
imp 9749 83
all 9750
= 231 297
imp 9752 83
imp 230 9753
imp 9754 83
imp 9755 83
all 9756
imp 9757 83
imp 278 9758
imp 9759 83
imp 274 9760
imp 9761 83
imp 9762 83
all 9763
imp 9764 83
spec 286 20 524
spec 9765 8 9766
= 28 116
imp 9768 83
all 9769
imp 9770 83
+ 8 70
= 9772 101
spec 9769 70 524
+ 20 137
= 9775 0
= 136 297
imp 9777 83
imp 332 9778
imp 9779 83
imp 9780 83
all 9781
imp 9782 83
imp 4474 9783
imp 9784 83
imp 9338 9785
imp 9786 83
= 0 116
imp 563 9788
= 9357 297
imp 9790 83
all 9791
imp 9792 83
imp 9793 83
imp 255 9794
imp 9795 83
imp 4474 9796
imp 9797 83
imp 9789 9798
imp 9799 83
imp 9800 9739
imp 9787 9801
= 116 1
imp 9803 246
+ 9436 0
= 9805 470
imp 9806 83
imp 9445 9807
imp 9808 83
imp 9809 83
all 9810
imp 9811 83
imp 8443 9812
imp 9813 83
imp 9804 9814
imp 9815 83
= 0 297
imp 9803 9817
+ 477 8
= 9819 470
imp 9820 83
all 9821
imp 9822 83
imp 9823 83
imp 332 9824
imp 9825 83
imp 8443 9826
imp 9827 83
imp 9818 9828
imp 9829 83
imp 9830 335
imp 9816 9831
all 9832
= 257 677
imp 9834 83
imp 255 9835
imp 9836 83
imp 9837 83
all 9838
imp 9839 83
imp 251 9840
imp 9841 83
imp 247 9842
imp 9843 83
= 0 470
imp 245 9845
= 355 677
imp 9847 83
all 9848
imp 9849 83
imp 9850 83
imp 230 9851
imp 9852 83
imp 251 9853
imp 9854 83
imp 9846 9855
imp 9856 83
= 231 470
imp 9857 9858
imp 9844 9859
all 9860
all 9861
spec 378 101 524
spec 9862 20 9863
spec 9833 0 9864
spec 9802 8 9865
mp 9749 9866 524
mp 432 9867 524
* 0 20
+ 9869 8
+ 137 20
= 0 9871
= 9871 45
* 0 101
= 354 9874
spec 66 20 524
spec 9875 0 9876
refl 382
law 9878
subst 9873 70 9869 9877 9879
subst 9872 382 9870 9880 9879
+ 8 9869
= 28 45
spec 18 8 524
spec 9883 9869 9884
= 9775 28
refl 9772
law 9887
subst 9886 70 9869 9877 9888
subst 9776 9882 9870 9885 9889
subst 9776 9870 382 9881 9890
subst 9776 382 101 9868 9891
mp 9773 9774 9892
intro 9893
mp 9771 524 9894
intro 9895
gen 9896
mp 9751 9767 9897
intro 9898
dne 9899
intro 9900
gen 9901
gen 9902
gen 9903
mp 401 9738 9904
intro 9905
imp 563 245
+ 323 0
= 9908 297
imp 9909 83
imp 332 9910
imp 9911 83
imp 9912 83
all 9913
imp 9914 83
imp 4474 9915
imp 9916 83
imp 9907 9917
imp 9918 83
imp 9800 261
imp 9919 9920
imp 4474 9921
imp 9830 338
imp 9816 9923
imp 8443 9924
all 9925
imp 9858 83
imp 230 9927
imp 9928 83
imp 9857 9929
imp 9844 9930
imp 251 9931
all 9932
all 9933
spec 372 101 524
spec 9934 20 9935
spec 9926 8 9936
spec 9922 0 9937
mp 251 9938 9657
mp 268 9939 524
mp 366 9940 524
mp 232 524 524
intro 9942
intro 9943
mp 234 9941 9944
intro 9945
dne 9946
mp 232 524 9947
intro 9948
+ 256 8
= 9950 0
= 9950 16
= 256 0
= 256 9869
refl 69
law 9955
subst 9954 20 1 524 9956
subst 9953 723 1 2259 9957
refl 231
law 9959
subst 9952 69 1 9958 9960
subst 9951 5 0 9048 9961
subst 9951 0 101 9668 9962
mp 232 524 9963
intro 9964
mp 9405 9949 9965
intro 9966
dne 9967
intro 9968
intro 9969
gen 9970
gen 9971
gen 9972
gen 9973
mp 379 9906 9974
intro 9975
mp 265 524 524
intro 9977
intro 9978
mp 267 524 9979
intro 9980
dne 9981
mp 251 9982 524
= 9950 116
imp 9984 83
imp 9342 9985
imp 9986 83
* 297 116
+ 9988 0
= 9989 470
imp 9990 83
imp 9445 9991
imp 9992 83
= 8 20
imp 9994 83
imp 1730 9995
+ 323 8
= 9997 297
imp 9998 83
imp 3223 9999
imp 10000 83
+ 9988 20
= 10002 470
imp 10003 83
imp 3227 10004
imp 10005 83
imp 9451 9502
imp 10006 10007
* 470 297
+ 10009 101
= 10010 677
imp 10011 83
imp 3243 10012
imp 10013 83
imp 1730 83
imp 3621 10015
imp 10016 83
imp 9475 10017
imp 10014 10018
all 10019
* 677 470
+ 10021 20
= 10022 785
imp 10023 83
imp 9485 10024
imp 10025 83
imp 2182 341
imp 10027 83
imp 9500 10028
imp 10026 10029
all 10030
all 10031
spec 9531 101 9548
spec 10032 8 10033
spec 10020 0 10034
spec 10008 20 10035
mp 10001 10036 524
mp 9420 10037 524
mp 9994 524 524
intro 10039
intro 10040
mp 9996 10038 10041
intro 10042
dne 10043
subst 9993 8 20 10044 524
intro 10045
mp 9420 10046 9564
mp 328 524 10047
intro 10048
gen 10049
mp 9414 524 10050
intro 10051
dne 10052
intro 10053
mp 9415 10054 9578
intro 10055
mp 9342 10056 9586
intro 10057
mp 4474 9599 524
mp 9418 10058 10059
intro 10060
mp 258 524 524
intro 10062
intro 10063
mp 260 524 10064
intro 10065
dne 10066
mp 258 10061 10067
intro 10068
mp 255 524 524
intro 10070
intro 10071
mp 260 524 10072
intro 10073
dne 10074
mp 255 10069 10075
intro 10076
mp 261 10077 524
mp 9987 524 10078
intro 10079
gen 10080
mp 263 9983 10081
intro 10082
dne 10083
intro 10084
intro 10085
intro 10086
gen 10087
gen 10088
gen 10089
gen 10090
mp 373 9976 10091
intro 10092
= 297 173
imp 10094 83
all 10095
spec 201 116 524
= 196 208
imp 10098 83
all 10099
imp 10100 83
imp 624 200
imp 5481 10102
spec 5490 148 5491
spec 10103 116 10104
imp 91 206
spec 155 1 524
spec 10106 20 10107
mp 555 10108 9652
mp 10101 10105 10109
intro 9562
intro 10111
mp 327 524 10112
intro 10113
dne 10114
mp 322 10110 10115
mp 8443 10097 10116
= 116 20
imp 339 83
imp 10118 10119
imp 10120 83
= 296 9
imp 10122 83
all 10123
imp 10124 83
* 173 116
+ 10126 101
= 10127 470
imp 10128 83
imp 10125 10129
imp 10130 83
* 173 20
+ 10132 8
= 10133 470
imp 10134 83
imp 153 10135
imp 10136 83
= 102 297
imp 10138 83
all 10139
imp 10140 83
= 2222 101
imp 10142 83
all 10143
imp 10144 83
= 11 470
imp 10146 83
all 10147
imp 10148 83
imp 10149 1128
imp 8256 10150
spec 194 116 524
spec 10151 20 10152
= 318 148
imp 10154 83
all 10155
imp 10156 83
* 9 101
+ 10158 20
= 10159 677
+ 58 116
= 10161 677
imp 10162 629
imp 10160 10163
imp 10157 10164
= 296 208
imp 10166 83
all 10167
imp 10168 83
* 148 8
+ 10170 101
= 10171 785
* 148 0
+ 10173 297
= 10174 785
imp 10175 184
imp 10172 10176
imp 10169 10177
all 10178
= 3253 295
imp 10180 83
all 10181
imp 10182 83
* 208 8
+ 10184 116
= 10185 808
+ 213 20
= 10187 808
imp 10188 184
imp 10186 10189
imp 10183 10190
all 10191
all 10192
= 304 9532
= 307 9532
imp 10195 184
imp 10194 10196
imp 302 10197
all 10198
all 10199
all 10200
v n11
= 304 10202
= 307 10202
imp 10204 184
imp 10203 10205
imp 302 10206
all 10207
all 10208
all 10209
all 10210
spec 316 470 524
spec 10211 0 10212
spec 10201 8 10213
spec 10193 101 10214
spec 10179 20 10215
spec 10165 116 10216
mp 153 10217 524
mp 10134 10218 524
mp 10128 10219 524
mp 10145 10153 10220
= 3253 148
imp 10222 83
all 10223
imp 10224 83
* 9 297
+ 10226 116
= 10227 677
+ 58 20
= 10229 677
imp 10230 10149
imp 10228 10231
imp 10225 10232
= 7322 208
imp 10234 83
all 10235
imp 10236 83
+ 10170 297
= 10238 785
+ 10173 101
= 10240 785
imp 10241 184
imp 10239 10242
imp 10237 10243
all 10244
= 7336 295
imp 10246 83
all 10247
imp 10248 83
+ 10184 470
= 10250 808
imp 10251 10189
imp 10249 10252
all 10253
all 10254
spec 10201 101 10213
spec 10255 8 10256
spec 10245 116 10257
spec 10233 20 10258
mp 10125 10259 524
mp 10128 10260 524
mp 10134 10261 524
mp 10141 10221 10262
mp 10118 524 10263
+ 10126 8
= 10127 10265
= 9231 45
imp 10267 10118
= 8951 16
imp 10269 3621
all 10270
spec 49 101 524
spec 10271 8 10272
spec 10268 10126 10273
= 10227 0
= 10159 10229
refl 116
law 10277
subst 9817 116 20 10263 10278
refl 10133
law 10280
subst 10276 20 116 10279 10281
= 0 10159
subst 10283 10133 470 524 10281
subst 6806 10133 10265 10282 10284
subst 10275 470 10265 10285 524
mp 10266 10274 10286
mp 339 10264 10287
intro 10288
intro 10289
mp 10134 524 524
intro 10291
intro 10292
mp 10136 524 10293
intro 10294
dne 10295
mp 10134 10290 10296
intro 10297
mp 153 524 524
intro 10299
intro 10300
mp 10136 524 10301
intro 10302
dne 10303
mp 153 10298 10304
intro 10305
+ 9874 20
= 10307 677
imp 10308 83
imp 8514 10309
imp 10310 83
subst 10311 297 173 524 524
mp 10137 10306 10312
intro 10313
mp 10128 524 524
intro 10315
intro 10316
mp 10130 524 10317
intro 10318
dne 10319
mp 10128 10314 10320
intro 10321
mp 10125 524 524
intro 10323
intro 10324
mp 10130 524 10325
intro 10326
dne 10327
mp 10125 10322 10328
intro 10329
+ 9082 116
= 10331 677
imp 10332 83
imp 4483 10333
imp 10334 83
subst 10335 297 173 524 524
mp 10131 10330 10336
mp 10121 524 10337
intro 10338
gen 10339
mp 10096 10117 10340
intro 10341
dne 10342
intro 10343
intro 10344
gen 10345
gen 10346
gen 10347
gen 10348
gen 10349
gen 10350
mp 351 10093 10351
intro 10352
* 298 20
+ 10354 116
s 10355
+ 10356 0
= 10357 10355
imp 10358 83
all 10359
imp 10360 83
spec 161 304 524
* 298 8
+ 10363 101
+ 10364 0
= 10365 10355
imp 10366 83
all 10367
imp 10368 83
= 10357 10364
imp 10370 83
all 10371
imp 10372 83
* 7074 101
+ 10374 297
s 10375
+ 10376 0
* 7074 20
+ 10378 116
= 10377 10379
imp 10380 83
all 10381
imp 10382 83
+ 10379 0
= 10384 8
imp 10385 83
all 10386
imp 10387 83
= 10377 8
imp 10389 83
all 10390
imp 10391 83
imp 10388 10392
imp 10383 10393
* 7335 116
+ 10395 470
s 10396
+ 10397 0
= 10398 20
imp 10399 83
all 10400
imp 10401 83
= 10398 8
imp 10403 83
all 10404
imp 10405 83
imp 97 10406
imp 10402 10407
all 10408
s 304
spec 114 10410 524
spec 10409 307 10411
spec 10394 304 10412
+ 10354 298
+ 10414 0
= 10415 10364
imp 10416 83
all 10417
imp 10418 83
= 10357 10414
imp 10420 83
all 10421
imp 10422 83
+ 10374 7074
= 10377 10424
imp 10425 83
all 10426
imp 10427 83
+ 10424 0
= 10429 8
imp 10430 83
all 10431
imp 10432 83
imp 10433 10392
imp 10428 10434
+ 303 295
spec 10409 10436 10411
spec 10435 307 10437
+ 10354 295
+ 10439 0
= 10440 10414
imp 10441 83
all 10442
imp 10443 83
= 10357 10439
imp 10445 83
all 10446
imp 10447 83
+ 10374 298
= 10377 10449
imp 10450 83
all 10451
imp 10452 83
+ 10449 0
= 10454 8
imp 10455 83
all 10456
imp 10457 83
imp 10458 10392
imp 10453 10459
+ 303 208
spec 10409 10461 10411
spec 10460 10436 10462
= 10410 10461
= 10356 0
imp 10465 10392
spec 99 10410 524
spec 10466 10461 10467
= 0 10439
addS 303 101
law 10470
refl 10461
law 10472
subst 10469 10461 10410 10471 10473
mp 10464 10468 10474
mp 10448 10463 10475
+ 10354 0
= 10477 10354
imp 10478 83
all 10479
imp 10480 83
+ 10374 0
= 10482 10374
imp 10483 83
all 10484
imp 10485 83
+ 10374 8
= 10454 10487
imp 10488 83
all 10489
imp 10490 83
imp 4483 10491
imp 10486 10492
+ 10395 0
= 10494 10395
imp 10495 83
all 10496
imp 10497 83
+ 10395 20
+ 10499 0
+ 10395 8
= 10500 10501
imp 10502 83
all 10503
imp 10504 83
imp 97 10505
imp 10498 10506
all 10507
s 785
* 10509 297
+ 10510 0
= 10511 101
imp 10512 83
all 10513
imp 10514 83
+ 10510 20
+ 10516 0
= 10517 124
imp 10518 83
all 10519
imp 10520 83
imp 97 10521
imp 10515 10522
all 10523
all 10524
spec 133 303 524
spec 10525 303 10526
spec 10508 208 10527
spec 10493 295 10528
spec 86 303 524
mp 10481 10529 10530
mp 302 10531 524
mp 10444 10476 10532
mp 10423 10438 10533
+ 10363 0
= 10535 10364
imp 10536 83
all 10537
imp 10538 83
= 10415 10363
imp 10540 83
all 10541
imp 10542 83
= 10429 10378
imp 10544 83
all 10545
imp 10546 83
+ 10378 0
= 10548 8
imp 10549 83
all 10550
imp 10551 83
imp 10552 10433
imp 10547 10553
+ 10395 7335
+ 10555 0
= 10556 20
imp 10557 83
all 10558
imp 10559 83
= 10556 8
imp 10561 83
all 10562
imp 10563 83
imp 97 10564
imp 10560 10565
all 10566
spec 114 10436 524
spec 10567 306 10568
spec 10554 307 10569
* 298 148
+ 10571 0
= 10572 10363
imp 10573 83
all 10574
imp 10575 83
= 10415 10571
imp 10577 83
all 10578
imp 10579 83
* 7074 208
= 10429 10581
imp 10582 83
all 10583
imp 10584 83
+ 10581 0
= 10586 8
imp 10587 83
all 10588
imp 10589 83
imp 10590 10433
imp 10585 10591
* 295 9
spec 10567 10593 10568
spec 10592 306 10594
= 10436 10593
= 10414 0
imp 10597 10433
spec 99 10436 524
spec 10598 10593 10599
= 0 10571
mulS 295 8
law 10602
refl 10593
law 10604
subst 10601 10593 10436 10603 10605
mp 10596 10600 10606
mp 10580 10595 10607
= 3253 298
imp 10609 83
all 10610
imp 10611 83
= 7322 7074
imp 10613 83
all 10614
imp 10615 83
* 7074 8
= 10586 10617
imp 10618 83
all 10619
imp 10620 83
imp 8514 10621
imp 10616 10622
= 7336 7335
imp 10624 83
all 10625
imp 10626 83
* 7335 20
+ 10628 0
* 7335 8
= 10629 10630
imp 10631 83
all 10632
imp 10633 83
imp 97 10634
imp 10627 10635
all 10636
+ 10509 0
= 10638 101
imp 10639 83
all 10640
imp 10641 83
* 10509 20
+ 10643 0
= 10644 137
imp 10645 83
all 10646
imp 10647 83
imp 97 10648
imp 10642 10649
all 10650
all 10651
spec 146 295 524
spec 10652 295 10653
spec 10637 9 10654
spec 10623 0 10655
spec 86 295 524
mp 10612 10656 10657
mp 166 10658 524
mp 10576 10608 10659
mp 10543 10570 10660
= 307 307
spec 10537 20 524
refl 307
law 10664
mp 10662 10663 10665
intro 10666
mp 10539 10661 10667
mp 10419 10534 10668
mp 10373 10413 10669
= 307 304
= 10364 0
imp 10672 10388
spec 99 307 524
spec 10673 304 10674
= 0 10355
refl 304
law 10677
subst 10676 304 297 524 10678
subst 10672 297 304 10679 524
mp 10671 10675 10680
mp 10369 10670 10681
mp 10361 10362 10682
intro 10683
mp 166 10684 9030
intro 10685
dne 10686
intro 10687
intro 10688
intro 10689
gen 10690
gen 10691
gen 10692
gen 10693
gen 10694
gen 10695
mp 317 10353 10696
intro 10697
imp 503 83
spec 190 0 524
spec 189 8 10700
imp 110 83
imp 10702 397
spec 186 8 524
spec 10703 0 10704
mp 180 10705 524
mp 184 10701 10706
imp 340 110
spec 99 8 524
spec 10708 0 10709
subst 503 0 8 524 9670
mp 93 10710 10711
mp 97 524 10712
intro 10713
mp 10699 10707 10714
intro 10715
gen 10716
gen 10717
mp 294 10698 10718
intro 10719
= 231 116
imp 10721 83
imp 230 10722
imp 10723 83
imp 10724 83
all 10725
imp 10726 83
imp 10727 83
all 10728
imp 10729 83
imp 200 10730
spec 243 8 524
spec 10731 0 10732
spec 9604 0 9605
spec 91 0 524
mp 91 10734 10735
subst 171 1 0 524 3147
mp 171 524 10737
intro 10738
mp 9602 10736 10739
mp 200 10733 10740
imp 9751 83
imp 338 83
all 10743
imp 10744 83
imp 4474 10745
imp 10746 83
imp 9356 10747
imp 10748 83
imp 10749 83
all 10750
imp 10751 83
spec 10750 8 524
imp 261 9919
imp 338 9816
all 10755
imp 9929 9844
all 10757
all 10758
spec 272 101 524
spec 10759 20 10760
spec 10756 8 10761
spec 10754 0 10762
mp 235 10763 524
mp 268 10753 10764
intro 10765
mp 10752 524 10766
intro 10767
gen 10768
mp 237 524 10769
intro 10770
dne 10771
mp 10742 524 10772
intro 10773
gen 10774
mp 240 10741 10775
intro 10776
dne 10777
mp 285 524 10778
intro 10779
imp 171 3141
+ 9378 0
= 10782 20
imp 10783 83
imp 291 10784
imp 10785 83
imp 10786 83
all 10787
imp 10788 83
imp 200 10789
imp 10790 83
imp 10781 10791
imp 10792 83
spec 283 1 524
mp 10781 524 8934
imp 200 9602
spec 169 1 524
spec 10796 0 10797
mp 200 10798 524
subst 503 0 1 524 9670
mp 2533 10799 10800
intro 10801
dne 10802
intro 10803
mp 10790 10795 10804
intro 10805
mp 10793 10794 10806
intro 10807
mp 285 524 10808
intro 10809
mp 172 10780 10810
intro 10811
dne 10812
gen 10813
gen 10814
mp 287 10720 10815
intro 10816
spec 10796 20 10797
= 196 148
imp 10819 83
all 10820
imp 10821 83
imp 166 200
imp 10822 10823
spec 5490 173 5491
spec 10824 20 10825
spec 10106 0 10107
mp 91 10827 10735
mp 206 10826 10828
mp 230 524 524
intro 10830
intro 10831
mp 234 524 10832
intro 10833
dne 10834
mp 230 10829 10835
mp 251 10818 10836
refl 20
law 10838
subst 352 20 1 524 10839
mp 9649 10837 10840
intro 10841
dne 10842
intro 10843
mp 247 524 10844
spec 262 0 524
mp 235 10846 524
intro 10847
intro 10848
mp 265 10845 10849
intro 10850
intro 10851
gen 10852
gen 10853
gen 10854
gen 10855
mp 273 10817 10856
intro 10857
spec 201 0 524
mp 200 10859 524
imp 9745 83
all 10861
imp 10862 83
imp 9758 83
all 10864
imp 10865 83
refl 8
law 10867
subst 380 8 173 524 10868
= 10 148
imp 10870 83
all 10871
imp 10872 83
+ 10173 8
= 10874 116
imp 10875 83
all 10876
imp 10877 83
imp 10878 83
imp 10873 10879
imp 10880 83
imp 10881 83
all 10882
spec 225 0 524
spec 224 20 10884
= 10 295
imp 10886 83
all 10887
imp 10888 83
+ 10184 0
= 10890 297
imp 10891 83
imp 10889 10892
imp 10893 83
imp 10894 83
all 10895
imp 10896 83
imp 10897 83
all 10898
imp 10899 83
= 10 298
imp 10901 83
all 10902
imp 10903 83
+ 303 0
= 10905 470
imp 10906 83
imp 10904 10907
imp 10908 83
imp 10909 83
all 10910
imp 10911 83
imp 10912 83
all 10913
imp 10914 83
spec 10913 0 524
= 149 208
imp 10917 83
all 10918
imp 10919 83
imp 10920 10876
imp 10921 83
spec 10895 8 524
mp 10920 524 524
mp 10875 10924 524
intro 10925
mp 10922 10923 10926
intro 10927
mp 10897 10916 10928
intro 10929
mp 10915 524 10930
intro 10931
gen 10932
mp 10877 524 10933
intro 10934
dne 10935
intro 10936
mp 10878 524 524
intro 10938
intro 10939
mp 10880 524 10940
intro 10941
dne 10942
mp 10878 10937 10943
intro 10944
mp 10873 524 524
intro 10946
intro 10947
mp 10880 524 10948
intro 10949
dne 10950
mp 10873 10945 10951
intro 10952
mp 10881 10953 524
mp 10900 524 10954
intro 10955
gen 10956
mp 10883 10885 10957
intro 10958
dne 10959
subst 10866 173 8 10869 10960
mp 10863 524 10961
intro 10962
gen 10963
mp 176 10860 10964
intro 10965
dne 10966
intro 10967
gen 10968
gen 10969
mp 244 10858 10970
intro 10971
= 214 148
imp 10973 83
all 10974
imp 10975 83
imp 10976 83
imp 212 10977
imp 10978 83
imp 10979 83
all 10980
imp 10981 83
imp 224 10982
all 10983
= 10874 1
imp 10985 83
all 10986
imp 10987 83
imp 10988 83
imp 10873 10989
imp 10990 83
imp 10991 83
all 10992
imp 10993 83
ind 224
+ 58 1
= 10996 1
imp 10997 83
all 10998
imp 10999 83
imp 11000 83
imp 206 11001
imp 11002 83
spec 10992 1 524
spec 206 0 524
mp 206 524 11005
* 173 1
+ 11007 1
= 11008 1
spec 10998 1 524
* 9 1
+ 11011 1
= 11012 0
mul0 173
law 11014
add0 11007
law 11016
subst 11013 11007 1 11015 11017
mp 11009 11010 11018
intro 11019
mp 11000 11006 11020
intro 11021
mp 11003 11004 11022
intro 11023
mp 10994 10995 11024
+ 306 8
= 11026 208
imp 11027 83
all 11028
imp 11029 83
imp 11030 83
imp 10889 11031
imp 11032 83
imp 11033 83
all 11034
imp 11035 83
mp 218 524 524
intro 11037
intro 11038
mp 220 524 11039
intro 11040
dne 11041
* 298 0
+ 11043 8
= 11044 295
imp 11045 83
all 11046
imp 11047 83
imp 11048 83
imp 10904 11049
imp 11050 83
imp 11051 83
all 11052
imp 11053 83
= 9 208
imp 11055 83
s 148
+ 11057 0
= 11058 295
imp 11059 83
all 11060
imp 11061 83
+ 306 148
= 11063 208
imp 11064 83
all 11065
imp 11066 83
imp 11067 83
imp 11062 11068
imp 11069 83
spec 11052 9 524
= 149 295
imp 11072 83
all 11073
imp 11074 83
imp 1488 83
s 208
+ 11077 0
= 11078 8
imp 11079 83
all 11080
imp 11081 83
imp 11076 11082
imp 8514 11083
spec 190 9 524
spec 11084 208 11085
mp 11075 11086 524
mp 11056 11087 524
mp 11062 524 11088
+ 213 9
= 11090 148
spec 11065 0 524
+ 303 148
= 11093 0
s 214
+ 303 20
s 11096
= 11097 173
refl 11095
law 11099
subst 11098 214 20 524 11100
addS 213 8
law 11102
subst 11094 11095 148 11101 11103
mp 11091 11092 11104
intro 11105
mp 11067 11089 11106
intro 11107
mp 11070 11071 11108
intro 11109
mp 11054 524 11110
intro 11111
+ 306 1
= 11113 208
imp 11114 83
all 11115
imp 11116 83
imp 11117 83
imp 5481 11118
imp 11119 83
spec 11052 1 524
spec 206 101 524
mp 5481 524 11122
* 208 173
+ 11124 1
= 11125 148
spec 11115 173 524
+ 10593 1
= 11128 0
+ 213 208
= 10436 0
+ 64 0
+ 64 148
= 11132 11133
= 0 148
refl 9
law 11136
subst 11135 9 208 524 11137
subst 5496 208 9 11138 5498
+ 58 9
refl 11140
law 11141
subst 11134 9 208 11139 11142
subst 11131 11090 148 11104 11143
mulS 208 0
law 11145
add0 11124
law 11147
subst 11129 11124 11130 11146 11148
subst 11129 11130 148 11144 11149
mp 11126 11127 11150
intro 11151
mp 11117 11123 11152
intro 11153
mp 11120 11121 11154
intro 11155
mp 11054 524 11156
intro 11157
mp 11056 11112 11158
intro 11159
dne 11160
mp 11054 524 11161
intro 11162
gen 11163
mp 217 11042 11164
intro 11165
dne 11166
intro 11167
mp 212 524 524
intro 11169
intro 11170
mp 220 524 11171
intro 11172
dne 11173
mp 212 11168 11174
mp 11036 524 11175
intro 11176
gen 11177
mp 223 524 11178
intro 11179
dne 11180
intro 11181
gen 11182
mp 10984 11025 11183
gen 11184
mp 226 10972 11185
intro 11186
gen 10828
mp 207 11187 11188
intro 11189
spec 178 0 524
mp 172 11191 10802
intro 11192
gen 11193
mp 202 11190 11194
intro 11195
= 149 20
imp 11197 83
all 11198
imp 11199 83
spec 161 8 524
= 318 20
imp 11202 83
all 11203
imp 11204 83
imp 97 8514
imp 11205 11206
= 296 20
imp 11208 83
all 11209
imp 11210 83
imp 97 624
imp 11211 11212
all 11213
spec 114 9 524
spec 11214 0 11215
spec 11207 8 11216
imp 341 8514
imp 110 11218
spec 190 8 524
spec 11219 0 11220
mp 97 11221 524
mp 167 11222 524
mp 166 11217 11223
mp 184 11224 524
mp 11200 11201 11225
intro 11226
dne 11227
intro 11228
intro 11229
gen 11230
gen 11231
mp 195 11196 11232
intro 11233
mp 172 11191 524
= 296 101
imp 11236 83
all 11237
imp 11238 83
spec 11237 0 524
+ 295 8
= 11241 0
= 0 122
refl 124
law 11244
subst 11243 124 20 524 11245
subst 352 20 124 11246 10839
= 11241 117
+ 54 9311
+ 101 173
+ 116 9
= 0 11251
= 11251 0
+ 101 196
+ 116 589
= 11255 0
+ 54 102
+ 116 8
+ 54 11258
= 11259 196
= 117 9231
spec 18 101 524
spec 11261 0 11262
refl 11257
law 11264
subst 11260 102 9311 11263 11265
+ 116 196
+ 54 117
= 11267 11268
+ 297 11
+ 8 2222
= 11270 11271
all 11272
spec 37 101 524
spec 11273 54 11274
spec 11269 0 11275
subst 11256 11257 11249 11266 11276
= 11251 117
refl 11250
law 11279
subst 11278 173 196 9300 11280
subst 11253 11254 11249 11277 11281
subst 11252 11250 11249 11282 11280
+ 679 8
= 11284 0
+ 679 0
= 11286 11268
+ 589 0
+ 54 11
= 11288 11289
all 11290
spec 26 54 524
spec 11291 101 11292
spec 11287 0 11293
subst 11285 11257 11249 11266 11294
= 11241 16
spec 11261 54 11262
= 0 517
s 2298
s 2217
= 11300 173
refl 11299
law 11302
subst 11301 2298 101 2300 11303
addS 101 1
law 11305
subst 5195 11299 208 11304 11306
refl 4498
law 11308
subst 11298 4498 208 11307 11309
subst 4756 4498 655 11297 11310
refl 318
law 11312
subst 11296 208 655 11311 11313
subst 11242 8203 11249 11295 11314
subst 11242 11249 11250 11283 11315
subst 11248 173 8 10869 11316
subst 11242 124 20 11247 11317
mp 11202 11240 11318
intro 11319
mp 11239 524 11320
intro 11321
gen 11322
mp 176 11235 11323
intro 11324
dne 11325
mp 11205 524 11326
intro 11327
= 101 102
= 0 2298
refl 3643
law 11331
subst 11330 3643 20 3645 11332
subst 11329 1 0 10800 11333
subst 1730 28 8 524 11334
mp 40 524 11335
intro 11336
dne 11337
mp 11205 524 11338
intro 11339
mp 172 11328 11340
intro 11341
dne 11342
mp 11205 524 11343
intro 11344
gen 11345
mp 96 524 11346
intro 11347
dne 11348
intro 11349
intro 11350
gen 11351
gen 11352
mp 191 11234 11353
intro 11354
= 11 148
imp 11356 83
all 11357
imp 11358 83
imp 507 11359
all 11360
imp 186 11361
all 11362
imp 91 83
imp 11364 5461
all 11365
ind 186
mp 91 524 10735
intro 11368
dne 11369
intro 11370
gen 11371
mp 11366 11367 11372
= 28 208
imp 11374 83
all 11375
imp 11376 83
= 11 295
imp 11378 83
all 11379
imp 11380 83
spec 155 0 524
spec 154 20 11382
spec 9708 0 524
imp 9706 10125
spec 155 20 524
spec 11385 0 11386
mp 110 11387 524
subst 624 173 8 10869 11388
mp 11205 524 11389
intro 11390
mp 10702 11384 11391
mp 397 11383 11392
subst 11381 173 8 10869 11393
mp 11377 524 11394
intro 11395
gen 11396
mp 176 11235 11397
intro 11398
dne 11399
mp 11359 524 11400
intro 11401
= 11 208
imp 11403 83
all 11404
imp 11405 83
spec 91 9 524
subst 11406 1 0 10800 11407
mp 11359 524 11408
intro 11409
mp 172 11402 11410
intro 11411
dne 11412
intro 11413
gen 11414
intro 11415
gen 11416
mp 11363 11373 11417
mp 187 11355 11418
intro 11419
= 173 1
imp 11421 83
= 9 173
imp 11423 83
all 11424
imp 11425 83
imp 11422 11426
imp 178 11427
all 11428
imp 3141 83
= 1 173
imp 11431 83
all 11432
imp 11433 83
imp 11430 11434
ind 178
mp 3141 524 3147
intro 11437
dne 11438
intro 11439
mp 11435 11436 11440
= 173 173
spec 11424 0 524
refl 173
law 11444
mp 11442 11443 11445
intro 11446
intro 11447
intro 11448
gen 11449
mp 11429 11441 11450
mp 179 11420 11451
intro 11452
mp 166 11217 524
spec 99 0 524
spec 98 8 11455
subst 380 8 0 524 10868
mp 503 11456 11457
mp 184 11454 11458
mp 11200 11201 11459
intro 11460
intro 11461
gen 11462
gen 11463
mp 170 11453 11464
intro 11465
nz 0
law 11467
+ 8 173
= 11469 1820
+ 0 9
= 11471 2
= 9 1
imp 11472 11473
+ 0 148
= 11475 16
= 148 8
imp 11476 11477
all 11478
spec 49 173 524
spec 11479 1 11480
spec 11474 8 11481
+ 20 9
= 11483 0
+ 148 8
= 11485 0
= 0 3643
refl 1820
law 11488
subst 11487 1820 8 1822 11489
subst 11486 8 1820 11490 524
+ 54 16
= 0 11485
+ 634 8
= 11494 0
+ 54 21
= 11496 196
spec 9883 0 9884
refl 11289
law 11499
subst 11497 11 16 11498 11500
+ 54 28
= 8188 11502
spec 11291 8 11292
spec 11503 0 11504
subst 11495 11289 11492 11501 11505
= 11485 16
spec 9883 54 9884
+ 20 54
= 0 11509
= 11509 0
s 3643
= 11512 173
refl 9287
law 11514
subst 11513 1820 8 1822 11515
addS 8 1
law 11517
subst 11511 9287 9 11516 11518
refl 9283
law 11520
subst 11510 9283 9 11519 11521
subst 1488 9283 589 11508 11522
refl 10
law 11524
subst 11507 9 589 11523 11525
subst 11486 11288 11492 11506 11526
subst 11493 10 11492 11527 11525
+ 8 196
+ 20 589
= 11530 0
+ 20 196
= 11532 11502
+ 101 11
+ 8 102
= 11534 11535
all 11536
spec 37 8 524
spec 11537 54 11538
spec 11533 0 11539
subst 11531 11289 11492 11501 11540
= 11483 28
refl 11469
law 11543
subst 11542 173 196 9300 11544
subst 11484 11529 11492 11541 11545
subst 11484 11492 10 11528 11546
subst 11484 10 1820 11491 11547
mp 11470 11482 11548
mp 11421 11468 11549
mp 83 524 11550
intro 11551
gen 11552
mp 159 524 11553
intro 11554
dne 11555
intro 11556
gen 11557
mp 162 11466 11558
intro 11559
spec 10155 0 524
+ 208 8
= 11562 173
= 0 124
refl 28
law 11565
subst 11564 28 8 524 11566
subst 380 8 28 11567 10868
= 11562 0
+ 54 45
s 28
s 124
= 0 11572
= 11572 0
+ 45 54
+ 8 101
+ 11576 54
= 11577 0
+ 0 634
= 11529 11289
spec 37 0 524
spec 36 54 11581
spec 11580 20 11582
+ 0 11509
+ 8 4498
= 11585 11
= 102 9311
spec 18 20 524
spec 11587 54 11588
refl 11584
law 11590
subst 11586 11509 634 11589 11591
+ 11576 0
= 11593 11535
spec 26 0 524
spec 25 20 11595
spec 11594 54 11596
subst 11578 11584 11579 11592 11597
subst 11578 11579 11570 11583 11598
s 45
= 0 11577
+ 45 1
s 11602
+ 11576 1
s 11604
= 11605 173
add0 45
law 11607
refl 11603
law 11609
subst 11606 11602 45 11608 11610
addS 45 1
law 11612
subst 11578 11603 11600 11611 11613
refl 11575
law 11615
subst 11601 11575 11600 11614 11616
= 11572 173
spec 11587 0 11588
refl 11571
law 11620
subst 11618 28 45 11619 11621
subst 11574 11600 11575 11617 11622
subst 11574 11575 11570 11599 11623
subst 11573 11571 11570 11624 11621
+ 655 8
= 11626 0
+ 54 124
= 11628 196
refl 11502
law 11630
subst 11629 28 45 11619 11631
= 8203 11257
spec 11291 20 11292
spec 11633 0 11634
subst 11627 11502 11570 11632 11635
= 11562 16
= 0 4498
= 4498 0
= 11299 173
refl 11512
law 11641
subst 11640 3643 20 3645 11642
addS 20 1
law 11644
subst 11639 11512 148 11643 11645
refl 11509
law 11647
subst 11638 11509 148 11646 11648
subst 7064 11509 634 11589 11649
refl 149
law 11651
subst 11637 148 634 11650 11652
subst 11569 8188 11570 11636 11653
subst 11569 11570 11571 11625 11654
subst 11563 28 8 11568 11655
mp 150 11561 11656
intro 11657
mp 10157 524 11658
intro 11659
gen 11660
mp 96 524 11661
intro 11662
dne 11663
intro 11664
gen 11665
gen 11666
mp 156 11560 11667
intro 11668
* 297 101
+ 11670 0
= 11671 135
imp 11672 83
all 11673
imp 11674 83
* 470 116
+ 11676 0
= 11677 11670
imp 11678 83
all 11679
imp 11680 83
* 8 101
+ 11682 9343
+ 11670 11683
= 11684 135
spec 11679 11683 524
* 20 116
+ 11687 64
+ 11676 11688
= 11689 9874
= 0 4449
refl 5398
law 11692
subst 11691 5398 116 524 11693
subst 9817 116 5398 11694 10278
* 4449 8
+ 11687 11696
+ 11676 11697
* 4449 0
= 11698 11699
= 0 11258
refl 102
law 11702
subst 11701 102 20 524 11703
subst 352 20 102 11704 10839
= 11698 0
* 101 297
+ 11682 11707
+ 9082 11708
+ 64 11709
* 5398 102
* 4449 11258
= 0 11712
= 11712 0
+ 8 297
* 11715 9311
+ 20 470
+ 8 116
* 11717 11718
= 11719 0
+ 64 11682
+ 9082 11707
+ 11721 11722
* 8 20
+ 11724 11687
* 116 470
+ 9090 11726
+ 11725 11727
= 11728 0
+ 11682 11722
+ 64 11730
+ 11687 11727
+ 11724 11732
+ 11724 0
= 11733 11734
+ 11687 9126
+ 11687 0
+ 9090 11737
= 11736 11738
+ 11707 11
+ 11707 0
+ 8 11741
= 11740 11742
all 11743
spec 37 11682 524
spec 11744 9082 11745
spec 11739 11707 11746
refl 11731
law 11748
subst 11735 11730 11709 11747 11749
+ 11725 0
+ 11724 11737
= 11751 11752
* 20 101
+ 11754 8
+ 11755 0
+ 11754 11
= 11756 11757
all 11758
spec 26 64 524
spec 11759 11682 11760
spec 11753 11722 11761
subst 11729 11731 11710 11750 11762
* 8 9311
* 297 9311
+ 11764 11765
* 20 11718
* 470 11718
+ 11767 11768
= 11769 0
+ 11721 11765
+ 11725 11768
= 11772 11751
= 11768 0
+ 477 11670
+ 9060 11676
= 11776 0
+ 9082 11670
+ 9090 11676
= 11779 9126
spec 9138 101 9139
refl 11778
law 11782
subst 11780 11670 11707 11781 11783
+ 0 11676
= 11776 11785
refl 11775
law 11787
subst 11786 477 9082 9140 11788
subst 11777 11778 11722 11784 11789
* 470 11
+ 9060 475
= 11791 11792
* 677 11
+ 9058 9128
= 11794 11795
all 11796
spec 74 297 524
spec 11797 0 11798
spec 11793 101 11799
subst 11774 11775 11722 11790 11800
refl 11771
law 11802
subst 11773 11765 11722 11801 11803
+ 0 11768
= 11769 11805
= 11767 0
+ 59 11682
+ 69 11687
+ 0 11687
= 11809 11810
= 70 9869
spec 66 8 524
spec 11812 0 11813
refl 11808
law 11815
subst 11811 59 64 11814 11816
* 101 11
+ 137 354
= 11818 11819
all 11820
spec 74 8 524
spec 11821 0 11822
spec 72 101 11823
subst 11807 11808 11721 11817 11824
refl 11766
law 11826
subst 11806 11764 11721 11825 11827
subst 11770 11771 11723 11804 11828
* 11717 0
+ 70 475
= 11830 11831
* 124 0
+ 354 59
= 11833 11834
all 11835
spec 80 8 524
spec 11836 297 11837
spec 11832 9311 11838
subst 11720 11766 11723 11829 11839
subst 11720 11723 11710 11763 11840
* 11715 102
* 11717 11258
= 11843 11830
refl 11842
law 11845
subst 11844 102 9311 11263 11846
* 0 11258
= 11712 11848
+ 0 470
= 4444 11850
spec 18 297 524
spec 11851 8 11852
refl 11711
law 11854
subst 11849 5398 11715 11853 11855
subst 11714 11842 11716 11847 11856
subst 11714 11716 11710 11841 11857
subst 11713 11711 11710 11858 11855
+ 9082 11682
+ 64 11860
+ 11707 11861
+ 9090 11687
+ 11724 11863
+ 11726 11864
= 11865 0
+ 11707 11860
+ 64 11867
+ 11726 11863
+ 11724 11869
= 11870 11734
= 11869 0
+ 11707 11682
+ 9082 11873
+ 11726 11687
+ 9090 11875
= 11876 9126
+ 11726 0
+ 0 11726
= 11878 11879
spec 18 11707 524
spec 11880 11682 11881
refl 11874
law 11883
subst 11877 11873 11708 11882 11884
+ 11726 9126
+ 9090 11878
= 11886 11887
* 297 677
+ 11889 11
+ 11889 0
+ 8 11891
= 11890 11892
all 11893
spec 37 11707 524
spec 11894 9082 11895
spec 11888 11682 11896
subst 11872 11874 11709 11885 11897
refl 11868
law 11899
subst 11871 11867 11709 11898 11900
+ 11726 11734
+ 11724 11878
= 11902 11903
spec 11894 64 11895
spec 11904 11860 11905
subst 11866 11868 11710 11901 11906
* 5398 0
+ 11682 11908
+ 11707 11909
+ 11726 11697
= 11911 11878
= 11697 0
+ 64 9082
+ 11682 11914
+ 11724 9090
+ 11687 11916
= 11917 0
+ 11682 9082
+ 64 11919
+ 11687 9090
+ 11724 11921
= 11922 11734
= 11737 11810
spec 18 11682 524
spec 11924 9082 11925
refl 11920
law 11927
subst 11923 11919 11860 11926 11928
+ 11687 11734
= 11930 11752
spec 11744 64 11745
spec 11931 9082 11932
subst 11918 11920 11861 11929 11933
= 11697 11737
= 11696 0
* 11715 0
* 11717 8
= 11938 0
+ 59 477
+ 69 9060
= 11941 0
+ 64 477
+ 11724 9060
= 11944 11734
refl 11943
law 11946
subst 11945 477 9082 9140 11947
+ 0 9060
= 11941 11949
refl 11940
law 11951
subst 11950 59 64 11814 11952
subst 11942 11943 11914 11948 11953
spec 11832 0 11838
subst 11939 11940 11914 11954 11955
= 11696 64
refl 11908
law 11958
subst 11957 5398 11715 11853 11959
subst 11936 11937 11914 11956 11960
refl 11909
law 11962
subst 11935 11908 11914 11961 11963
subst 11913 11915 11861 11934 11964
refl 11910
law 11966
subst 11912 11909 11861 11965 11967
+ 0 11697
= 11698 11969
+ 11670 11909
refl 11971
law 11972
subst 11970 11670 11707 11781 11973
subst 11706 11910 11862 11968 11974
subst 11706 11862 11710 11907 11975
subst 11706 11710 11711 11859 11976
subst 11700 102 20 11705 11977
subst 11690 5398 116 11695 11978
mp 11685 11686 11979
intro 11980
mp 11681 524 11981
intro 11982
gen 11983
mp 105 524 11984
intro 11985
dne 11986
mp 11675 524 11987
intro 11988
gen 11989
mp 120 524 11990
intro 11991
dne 11992
intro 11993
intro 11994
gen 11995
gen 11996
gen 11997
gen 11998
mp 147 11669 11999
intro 12000
+ 297 101
+ 12002 0
= 12003 122
imp 12004 83
all 12005
imp 12006 83
+ 470 116
+ 12008 0
= 12009 12002
imp 12010 83
all 12011
imp 12012 83
+ 12002 11
= 12014 122
spec 12011 11 524
+ 12008 21
= 12017 9311
= 12017 4450
= 12017 0
+ 101 297
+ 8 12021
+ 0 12022
+ 5398 102
+ 4449 11258
= 0 12025
= 12025 0
+ 11715 9311
+ 11717 11718
= 12029 0
+ 0 12021
+ 8 12031
spec 11537 0 11538
spec 35 12021 12033
+ 297 9311
+ 8 12035
+ 470 11718
+ 20 12037
= 12038 28
= 12037 0
+ 0 12002
+ 8 12008
= 12042 11
spec 11851 101 11852
refl 12041
law 12045
subst 12043 12002 12021 12044 12046
+ 677 11
+ 8 9157
= 12048 12049
all 12050
spec 37 297 524
spec 12051 0 12052
spec 9207 101 12053
subst 12040 12041 12031 12047 12054
refl 12036
law 12056
subst 12039 12035 12031 12055 12057
+ 11717 0
+ 20 4444
= 12059 12060
+ 124 0
= 12062 11534
all 12063
spec 26 8 524
spec 12064 297 12065
spec 12061 9311 12066
subst 12030 12036 12032 12058 12067
subst 12030 12032 12023 12034 12068
+ 11715 102
+ 11717 11258
= 12071 12059
refl 12070
law 12073
subst 12072 102 9311 11263 12074
+ 0 11258
= 12025 12076
refl 12024
law 12078
subst 12077 5398 11715 11853 12079
subst 12027 12070 12028 12075 12080
subst 12027 12028 12023 12069 12081
subst 12026 12024 12023 12082 12079
+ 12021 16
+ 116 470
+ 12085 9305
= 12086 0
+ 0 11715
+ 101 12088
+ 8 11717
+ 116 12090
= 12091 0
+ 101 11715
+ 0 12093
+ 116 11717
+ 8 12095
= 12096 11
+ 116 28
+ 20 117
= 12098 12099
spec 11273 8 11274
spec 12100 297 12101
refl 12094
law 12103
subst 12097 12093 12022 12102 12104
+ 116 11
+ 8 117
= 12106 12107
spec 11273 0 11274
spec 12108 11715 12109
subst 12092 12094 12023 12105 12110
+ 297 16
+ 101 12112
+ 470 9305
+ 116 12114
= 12115 117
= 12114 0
+ 0 5398
+ 8 4449
= 12119 11
refl 12118
law 12121
subst 12120 5398 11715 11853 12122
spec 9207 8 12053
subst 12117 12118 12088 12123 12124
refl 12113
law 12126
subst 12116 12112 12088 12125 12127
+ 12085 0
+ 116 4444
= 12129 12130
+ 5398 0
= 12132 11270
all 12133
spec 26 101 524
spec 12134 297 12135
spec 12131 16 12136
subst 12087 12113 12089 12128 12137
subst 12087 12089 12023 12111 12138
+ 12021 11
+ 12085 21
= 12141 12129
refl 12140
law 12143
subst 12142 11 16 11498 12144
+ 0 21
= 12017 12146
refl 12014
law 12148
subst 12147 12002 12021 12044 12149
subst 12020 12140 12084 12145 12150
subst 12020 12084 12023 12139 12151
subst 12020 12023 12024 12083 12152
subst 12019 102 20 11705 12153
subst 12018 5398 116 11695 12154
mp 12015 12016 12155
intro 12156
mp 12013 524 12157
intro 12158
gen 12159
mp 105 524 12160
intro 12161
dne 12162
mp 12007 524 12163
intro 12164
gen 12165
mp 120 524 12166
intro 12167
dne 12168
intro 12169
intro 12170
gen 12171
gen 12172
gen 12173
gen 12174
mp 134 12001 12175
intro 12176
= 117 20
imp 12178 83
all 12179
imp 12180 83
= 12106 20
spec 10143 11 524
+ 297 21
= 12184 0
= 12184 16
= 0 3622
refl 11258
law 12188
subst 12187 11258 101 524 12189
refl 101
law 12191
subst 9788 101 11258 12190 12192
+ 0 11718
+ 11258 0
+ 3622 8
= 0 12196
= 12196 0
+ 11718 0
+ 20 297
+ 12200 8
= 12201 0
+ 8 9231
spec 35 116 12033
+ 20 5398
= 12205 28
spec 8952 0 8953
refl 12107
law 12208
subst 12206 117 9231 12207 12209
+ 12200 0
+ 20 2222
= 12211 12212
spec 12064 116 12065
spec 12213 0 12214
subst 12202 12107 12203 12210 12215
subst 12202 12203 12194 12204 12216
= 12196 16
spec 8952 8 8953
refl 12195
law 12220
subst 12218 11258 11718 12219 12221
subst 12198 12199 12194 12217 12222
subst 12197 12195 12194 12223 12221
+ 116 16
+ 297 9305
= 12226 0
+ 8 3622
= 12228 11
refl 12076
law 12230
subst 12229 11258 11718 12219 12231
spec 9208 0 9209
spec 11272 8 12233
subst 12227 12076 12194 12232 12234
= 12184 2222
refl 12106
law 12237
subst 12236 11 16 11498 12238
subst 12185 12225 12194 12235 12239
subst 12185 12194 12195 12224 12240
subst 12186 11258 101 12193 12241
subst 12185 102 20 11705 12242
mp 12182 12183 12243
intro 12244
mp 10145 524 12245
intro 12246
gen 12247
mp 105 524 12248
intro 12249
dne 12250
mp 12181 524 12251
intro 12252
gen 12253
mp 105 524 12254
intro 12255
dne 12256
intro 12257
intro 12258
gen 12259
gen 12260
gen 12261
mp 115 12177 12262
intro 12263
= 1820 0
spec 95 1 524
= 3643 0
subst 12267 8 0 524 1822
mp 12265 12266 12268
intro 12269
intro 12270
gen 12271
gen 12272
mp 100 12264 12273
intro 12274
spec 89 0 524
mp 6 12276 9048
intro 12277
gen 12278
mp 92 12275 12279
intro 12280
spec 84 1 524
mp 3 12282 9290
intro 12283
gen 12284
mp 87 12281 12285
intro 12286
* 453 8
= 12288 0
* 0 21
* 8 453
= 12291 0
+ 9869 64
+ 11682 11724
= 12294 0
+ 70 64
+ 137 11724
= 12297 9071
spec 66 0 524
spec 65 8 12299
refl 12296
law 12301
subst 12298 64 59 12300 12302
+ 0 11724
= 12294 12304
spec 65 20 12299
refl 12293
law 12307
subst 12305 9869 70 12306 12308
subst 12295 12296 77 12303 12309
* 8 102
+ 11682 59
= 12311 12312
spec 74 0 524
spec 73 20 12314
spec 12313 8 12315
subst 12292 12293 77 12310 12316
* 453 0
* 0 453
= 12318 12319
spec 66 21 524
spec 12320 0 12321
subst 12289 12290 77 12317 12322
gen 12323
gen 12324
gen 12325
mp 81 12287 12326
intro 12327
* 20 11469
* 20 173
+ 69 12330
= 12329 12331
imp 72 12332
all 12333
* 8 2
+ 59 9378
= 12335 12336
ind 72
* 20 1820
= 12339 0
= 69 0
+ 59 1
+ 69 1
= 12343 231
= 0 9382
refl 9378
law 12346
subst 12345 9378 1 9387 12347
refl 12342
law 12349
subst 12344 1 9378 12348 12350
= 0 12343
add0 59
law 12353
subst 12352 12342 59 12354 12350
subst 12341 12342 12336 12351 12355
= 12339 70
refl 12335
law 12358
subst 12357 2 0 9290 12359
subst 12340 59 12336 12356 12360
mp 12337 12338 12361
* 101 11483
= 12363 0
* 20 12
s 21
* 101 12366
= 12367 0
+ 68 20
* 101 21
+ 12370 101
= 12371 0
+ 71 20
+ 256 137
+ 12374 101
= 12375 0
+ 70 20
+ 69 12377
+ 137 101
+ 256 12379
= 12380 257
* 101 9
= 0 12382
mulS 20 0
law 12384
refl 12330
law 12386
subst 12383 12330 12377 12385 12387
refl 12378
law 12389
subst 12381 12377 12330 12388 12390
+ 12374 0
+ 256 9071
= 12392 12393
+ 9997 0
+ 323 11
= 12395 12396
all 12397
spec 26 69 524
spec 12398 70 12399
spec 12394 20 12400
subst 12376 12378 12331 12391 12401
= 12371 9311
refl 12369
law 12404
subst 12403 68 71 524 12405
subst 12372 12373 12331 12402 12406
mulS 20 11
law 12408
subst 12368 12369 12331 12407 12409
= 12363 354
addS 8 0
law 12412
refl 12329
law 12414
subst 12411 11469 12 12413 12415
subst 12364 12365 12331 12410 12416
intro 12417
gen 12418
mp 12334 12362 12419
gen 12420
gen 12421
mp 75 12328 12422
intro 12423
* 8 173
* 173 8
= 12425 12426
imp 65 12427
all 12428
= 8949 51
ind 65
= 9378 0
= 0 723
refl 51
law 12434
subst 12433 51 1 1896 12435
mul0 0
law 12437
subst 12432 1 51 12436 12438
mp 12430 12431 12439
* 20 9
= 12441 0
+ 59 8
+ 69 20
= 12444 0
+ 64 8
* 9 20
= 0 12447
spec 62 0 524
spec 61 8 12449
refl 12426
law 12451
subst 12448 12426 12446 12450 12452
= 12444 45
refl 12443
law 12455
subst 12454 59 64 524 12456
subst 12445 12446 12426 12453 12457
mulS 8 0
law 12459
subst 12442 12443 12426 12458 12460
intro 12461
gen 12462
mp 12429 12440 12463
gen 12464
mp 67 12424 12465
intro 12466
* 9 173
+ 12425 173
= 12468 12469
imp 61 12470
all 12471
+ 8949 1
= 11007 12473
ind 61
= 11011 0
= 0 9379
add0 8949
law 12478
refl 12473
law 12480
subst 12477 12473 8949 12479 12481
= 0 9378
refl 8949
law 12484
subst 12483 8949 1 12438 12485
subst 2533 8949 12473 12482 12486
subst 12476 1 12473 12487 11015
mp 12474 12475 12488
* 148 9
= 12490 0
+ 10170 148
= 12492 0
+ 60 9
+ 69 8
+ 12495 148
= 12496 0
+ 60 8
s 12498
+ 12495 20
s 12500
= 12501 0
+ 12443 0
s 12503
+ 12444 8
s 12505
= 12506 0
+ 12443 173
+ 12444 9
= 12509 11471
= 0 12441
refl 12425
law 12512
subst 12511 12425 12443 12460 12513
refl 12508
law 12515
subst 12510 12443 12425 12514 12516
= 0 12509
addS 12443 0
law 12519
subst 12518 12508 12504 12520 12516
subst 12507 12508 12469 12517 12521
= 12501 173
+ 12495 0
+ 231 8
= 12524 12525
+ 9950 0
+ 257 8
= 12527 12528
all 12529
spec 32 59 524
spec 12530 0 12531
spec 12526 8 12532
refl 12499
law 12534
subst 12523 12498 12503 12533 12535
subst 12502 12504 12469 12522 12536
addS 60 8
law 12538
subst 12497 12499 12469 12537 12539
= 12492 11475
subst 12541 58 60 524 11142
subst 12493 12494 12469 12540 12542
mulS 9 0
law 12544
subst 12491 11140 12469 12543 12545
intro 12546
gen 12547
mp 12472 12489 12548
gen 12549
mp 63 12467 12550
intro 12551
* 54 173
= 12553 173
imp 56 12554
all 12555
* 54 1
= 12557 1
ind 56
mul0 54
law 12560
mp 12558 12559 12561
* 54 9
= 12563 0
+ 705 54
= 12565 0
s 5850
+ 705 1
s 12568
= 12569 0
s 55
s 705
= 12572 173
refl 12571
law 12574
subst 12573 55 0 524 12575
= 12569 173
add0 55
law 12578
refl 12567
law 12580
subst 12577 5850 55 12579 12581
subst 12570 12571 173 12576 12582
addS 55 1
law 12584
subst 12566 12567 173 12583 12585
mulS 54 0
law 12587
subst 12564 5852 173 12586 12588
intro 12589
gen 12590
mp 12556 12562 12591
mp 57 12552 12592
intro 12593
* 1 173
= 12595 1
imp 52 12596
all 12597
* 1 1
= 12599 1
ind 52
mul0 1
law 12602
mp 12600 12601 12603
* 1 9
= 12605 0
+ 723 1
= 12607 0
add0 51
law 12609
subst 12608 51 1 524 12610
mulS 1 0
law 12612
subst 12606 1081 1 12611 12613
intro 12614
gen 12615
mp 12598 12604 12616
mp 53 12594 12617
intro 12618
= 102 28
imp 12620 551
= 117 11
imp 12622 3615
all 12623
spec 43 20 524
spec 12624 8 12625
spec 12621 0 12626
= 124 0
= 11576 0
subst 12629 16 11 9713 524
subst 12628 45 11 12630 11619
mp 39 12627 12631
intro 12632
gen 12633
gen 12634
gen 12635
mp 50 12619 12636
intro 12637
+ 20 173
= 12639 11469
imp 12640 40
imp 41 12641
all 12642
= 1820 2
imp 12644 93
ind 41
subst 12267 2 0 9290 524
subst 340 1820 0 12647 11490
intro 12648
mp 12645 12646 12649
= 11571 12
inj 28 11
law 12652
+ 101 9
= 12654 0
subst 12655 11469 12 12413 524
= 0 12654
addS 20 0
law 12658
refl 12639
law 12660
subst 12657 12639 11571 12659 12661
subst 11574 12639 12 12656 12662
mp 12651 12653 12663
mp 39 524 12664
intro 12665
intro 12666
gen 12667
mp 12643 12650 12668
gen 12669
gen 12670
mp 44 12638 12671
intro 12672
+ 101 21
= 12674 0
+ 453 8
= 12676 0
+ 9305 0
+ 9306 0
+ 20 102
= 12679 12680
spec 12064 20 12065
spec 12681 0 12682
= 12676 16
spec 11587 8 11588
refl 22
law 12686
subst 12684 21 9305 12685 12687
subst 12677 12678 34 12683 12688
= 0 12676
+ 453 0
+ 101 28
= 12691 12692
= 12195 12106
all 12694
spec 26 20 524
spec 12695 8 12696
spec 12693 0 12697
subst 12690 22 23 12698 12687
subst 12675 22 34 12689 12699
gen 12700
gen 12701
gen 12702
mp 38 12673 12703
intro 12704
+ 20 16
+ 124 20
= 0 12707
spec 12695 0 12696
spec 12063 8 12709
refl 29
law 12711
subst 12708 29 12706 12710 12712
= 12674 102
refl 23
law 12715
subst 12714 11 16 11498 12716
subst 12675 12706 29 12713 12717
subst 12677 23 29 12718 12698
gen 12719
gen 12720
gen 12721
mp 33 12705 12722
intro 12723
+ 21 173
+ 20 11469
= 12725 12726
imp 24 12727
all 12728
+ 11 1
+ 8 2
= 12730 12731
ind 24
+ 21 1
= 12734 0
= 21 28
= 0 1820
refl 2
law 12738
subst 12737 2 0 9290 12739
refl 11
law 12741
subst 12736 0 2 12740 12742
add0 11
law 12744
subst 12735 11 12731 12743 12745
mp 12732 12733 12746
+ 453 9
= 12748 0
s 22
s 12676
= 12751 0
s 23
s 12674
= 12754 0
+ 20 12
+ 101 12366
= 12757 102
= 0 11483
subst 12759 11469 12 12413 11544
refl 12756
law 12761
subst 12758 12 11469 12760 12762
= 0 12757
addS 20 11
law 12765
subst 12764 12756 12753 12766 12762
subst 12755 12756 12726 12763 12767
= 12751 173
refl 12750
law 12770
subst 12769 22 23 524 12771
subst 12752 12753 12726 12768 12772
addS 21 0
law 12774
subst 12749 12750 12726 12773 12775
intro 12776
gen 12777
mp 12729 12747 12778
gen 12779
gen 12780
mp 27 12724 12781
intro 12782
+ 173 8
= 11469 12784
imp 17 12785
all 12786
= 2 5
ind 17
subst 12265 0 5 9051 9290
mp 12788 12789 12790
= 12366 0
s 16
+ 9 20
= 0 12794
spec 14 0 524
spec 13 8 12796
refl 12784
law 12798
subst 12795 12784 12793 12797 12799
= 12366 173
refl 12
law 12802
subst 12801 11 16 524 12803
subst 12792 12793 12784 12800 12804
subst 11484 12 12784 12805 12413
intro 12806
gen 12807
mp 12787 12791 12808
gen 12809
mp 19 12783 12810
intro 12811
+ 9 173
s 11469
= 12813 12814
imp 13 12815
all 12816
+ 173 1
= 12818 9286
ind 13
+ 9 1
= 12821 0
subst 11423 0 2 12740 11445
add0 173
law 12824
subst 12822 173 9286 12823 12825
mp 12819 12820 12826
+ 148 9
= 12828 0
s 10
s 11485
= 12831 0
s 12
s 12366
= 12834 173
refl 12833
law 12836
subst 12835 12 11469 12760 12837
= 12831 173
refl 12830
law 12840
subst 12839 10 12 524 12841
subst 12832 12833 12814 12838 12842
addS 9 0
law 12844
subst 12829 12830 12814 12843 12845
intro 12846
gen 12847
mp 12817 12827 12848
gen 12849
mp 15 12812 12850
intro 12851
+ 1 173
= 12853 173
imp 6 12854
all 12855
ind 6
mp 735 12857 1828
+ 1 9
= 12859 0
s 5
s 1814
= 12862 173
refl 12861
law 12864
subst 12863 5 0 524 12865
addS 1 0
law 12867
subst 12860 12861 173 12866 12868
intro 12869
gen 12870
mp 12856 12858 12871
mp 7 12852 12872
intro 12873
gen 9290
mp 4 12874 12875"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((n0 + (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((n0 + (Nat.succ 0)) * n5) + n3) = 0) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → (((Nat.succ 0) + n4) = n2)) → ((((∀ n5 : Nat, (((n2 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (n0 + (Nat.succ 0))) → False)) → False) → (((n2 = n3) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (n1 + (Nat.succ 0))) → False)) → False)) → ((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (n1 + (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False)) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((n0 + (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (n0 + (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (n0 + (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((n0 + (Nat.succ 0)) * n5) + n3) = 0))))) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → (((Nat.succ 0) + n4) = n2)) ∧ ((∃ n5 : Nat, ((n2 + n5) = (Nat.succ 0))) → (n4 = 0))) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (n0 + (Nat.succ 0)))) → (((n2 = n3) → False) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) → (∃ n5 : Nat, (((Nat.succ n2) + n5) = (n1 + (Nat.succ 0))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (n1 + (Nat.succ 0)))) → (∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)))))))))))))) :=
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
