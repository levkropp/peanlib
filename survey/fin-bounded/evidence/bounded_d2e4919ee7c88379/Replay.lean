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
  peanis_table% "v n1
s 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
= 2 2
imp 10 6
imp 9 11
imp 12 6
imp 13 6
all 14
imp 15 6
z
s 17
+ 18 2
= 19 0
imp 20 6
all 21
imp 22 6
imp 16 23
all 24"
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
= 5 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 0
= 28 8
imp 89 83
all 90
imp 91 83
imp 88 92
all 93
all 94
v n3
+ 96 0
= 97 20
imp 98 83
all 99
imp 100 83
= 97 8
imp 102 83
all 103
imp 104 83
imp 92 105
imp 101 106
all 107
all 108
all 109
v n4
+ 111 0
= 112 96
imp 113 83
all 114
imp 115 83
+ 111 20
+ 117 0
+ 96 8
= 118 119
imp 120 83
all 121
imp 122 83
imp 92 123
imp 116 124
all 125
all 126
all 127
all 128
s 20
+ 130 0
= 131 9
imp 132 83
all 133
imp 134 83
imp 92 135
all 136
all 137
= 10 8
imp 139 83
all 140
imp 141 83
imp 142 83
all 143
= 0 1
imp 145 83
s 0
= 8 147
imp 148 83
all 149
imp 150 83
imp 146 151
all 152
imp 92 83
= 11 20
imp 155 83
all 156
imp 157 83
imp 154 158
all 159
all 160
imp 88 83
= 131 8
imp 163 83
all 164
imp 165 83
imp 162 166
imp 92 167
all 168
all 169
= 10 20
imp 171 83
all 172
imp 173 83
imp 154 174
all 175
all 176
= 96 8
= 20 0
+ 96 20
= 180 11
imp 179 181
imp 178 182
all 183
all 184
all 185
all 186
+ 54 0
= 147 188
all 189
* 1 20
+ 191 0
= 8 192
imp 88 193
all 194
all 195
all 196
v n6
v n5
+ 198 199
= 200 20
+ 111 96
= 202 8
* 198 0
+ 204 111
* 199 0
+ 206 96
+ 205 207
+ 70 8
= 208 209
imp 203 210
imp 201 211
all 212
all 213
all 214
all 215
all 216
all 217
all 218
= 0 0
imp 220 83
imp 174 221
imp 222 83
imp 223 83
all 224
hyp
= 188 20
imp 227 83
all 228
imp 229 83
= 28 1
imp 231 83
all 232
imp 233 83
imp 234 83
imp 105 83
= 10 96
imp 237 83
all 238
imp 239 83
imp 236 240
spec 176 8 226
spec 241 1 242
+ 20 1
s 244
+ 245 0
= 246 244
imp 247 83
all 248
imp 249 83
+ 8 1
spec 143 251 226
+ 9 20
+ 253 0
= 254 244
imp 255 83
all 256
imp 257 83
= 246 253
imp 259 83
all 260
imp 261 83
+ 96 1
s 263
+ 264 0
+ 130 96
= 265 266
imp 267 83
all 268
imp 269 83
+ 266 0
= 271 8
imp 272 83
all 273
imp 274 83
= 265 8
imp 276 83
all 277
imp 278 83
imp 275 279
imp 270 280
+ 111 1
s 282
+ 283 0
= 284 20
imp 285 83
all 286
imp 287 83
= 284 8
imp 289 83
all 290
imp 291 83
imp 92 292
imp 288 293
all 294
+ 147 8
s 251
spec 109 297 226
spec 295 296 298
spec 281 251 299
+ 297 0
= 301 296
spec 260 0 226
+ 245 8
= 304 0
* 54 8
+ 306 54
+ 55 307
= 0 253
= 253 0
* 1 8
+ 311 54
+ 55 312
+ 306 1
+ 51 314
+ 313 315
+ 312 314
= 317 307
+ 54 1
= 319 54
+ 191 54
* 54 20
+ 322 1
+ 321 323
+ 322 54
= 324 325
+ 55 321
+ 51 323
+ 327 328
+ 55 325
= 329 330
imp 326 331
imp 320 332
* 1 96
+ 334 54
* 54 96
+ 336 1
+ 335 337
= 338 8
+ 55 335
+ 51 337
+ 340 341
+ 55 8
= 342 343
imp 339 344
imp 320 345
all 346
= 319 20
* 1 111
+ 349 54
* 54 111
+ 351 1
+ 350 352
= 353 8
+ 55 350
+ 51 352
+ 355 356
= 357 209
imp 354 358
imp 348 359
all 360
all 361
* 1 199
+ 363 54
+ 364 96
= 365 8
+ 55 364
+ 51 96
+ 367 368
= 369 209
imp 366 370
imp 348 371
all 372
all 373
all 374
+ 55 111
+ 376 368
= 377 209
imp 203 378
imp 348 379
all 380
all 381
all 382
all 383
+ 54 199
= 385 20
+ 376 207
= 387 209
imp 203 388
imp 386 389
all 390
all 391
all 392
all 393
all 394
spec 218 54 226
spec 395 1 396
spec 384 312 397
spec 375 314 398
spec 362 54 399
spec 347 307 400
spec 333 0 401
spec 3 54 226
mp 320 402 403
+ 1 54
= 405 54
+ 51 54
+ 55 1
+ 407 408
+ 55 54
= 409 410
imp 320 411
imp 406 412
= 319 8
= 409 343
imp 414 415
imp 406 416
all 417
= 405 20
= 409 209
imp 414 420
imp 419 421
all 422
all 423
+ 54 96
= 425 8
+ 55 96
+ 407 427
= 428 209
imp 426 429
imp 419 430
all 431
all 432
all 433
+ 51 111
+ 435 427
= 436 209
imp 203 437
imp 419 438
all 439
all 440
all 441
all 442
+ 1 199
= 444 20
+ 435 207
= 446 209
imp 203 447
imp 445 448
all 449
all 450
all 451
all 452
all 453
spec 218 1 226
spec 454 54 455
spec 443 54 456
spec 434 1 457
spec 424 54 458
spec 418 54 459
spec 413 8 460
spec 6 54 226
mp 406 461 462
mp 320 463 403
mp 318 404 464
= 8 315
= 147 313
+ 306 321
= 9 468
+ 468 0
= 253 470
imp 179 471
imp 469 472
= 130 8
= 96 0
= 266 11
imp 475 476
imp 474 477
all 478
s 96
= 480 8
+ 480 20
= 482 11
imp 179 483
imp 481 484
all 485
all 486
spec 186 147 226
spec 487 8 488
spec 479 313 489
spec 473 315 490
= 9 0
+ 54 8
= 493 0
+ 51 312
+ 311 1
+ 55 496
+ 495 497
+ 312 496
= 499 312
+ 191 1
+ 321 501
= 502 321
+ 51 321
+ 55 501
+ 504 505
= 506 327
imp 503 507
imp 406 508
+ 334 1
+ 335 510
= 511 8
+ 51 335
+ 55 510
+ 513 514
= 515 343
imp 512 516
imp 406 517
all 518
+ 349 1
+ 350 520
= 521 8
+ 51 350
+ 55 520
+ 523 524
= 525 209
imp 522 526
imp 419 527
all 528
all 529
+ 51 364
+ 531 427
= 532 209
imp 366 533
imp 419 534
all 535
all 536
all 537
spec 443 312 456
spec 538 496 539
spec 530 54 540
spec 519 312 541
spec 509 0 542
mp 406 543 462
+ 1 1
= 545 1
+ 51 1
+ 407 547
= 548 407
imp 320 549
imp 546 550
+ 51 8
= 548 552
imp 414 553
imp 546 554
all 555
= 545 20
= 548 209
imp 414 558
imp 557 559
all 560
all 561
+ 407 368
= 563 209
imp 426 564
imp 557 565
all 566
all 567
all 568
+ 435 368
= 570 209
imp 203 571
imp 557 572
all 573
all 574
all 575
all 576
spec 454 1 455
spec 577 54 578
spec 569 1 579
spec 562 1 580
spec 556 54 581
spec 551 8 582
spec 3 1 226
mp 546 583 584
mp 320 585 403
mp 500 544 586
= 0 497
= 54 495
+ 311 321
= 54 590
+ 590 0
= 493 592
imp 88 593
imp 591 594
= 54 8
+ 54 20
= 597 11
imp 179 598
imp 596 599
all 600
all 601
spec 186 54 226
spec 602 0 603
spec 601 495 604
spec 595 497 605
= 54 312
= 54 0
+ 311 0
= 54 609
imp 608 610
spec 196 0 226
spec 195 54 612
spec 611 312 613
= 54 54
= 54 192
imp 608 616
+ 334 0
= 8 618
imp 88 619
all 620
spec 196 8 226
spec 621 54 622
spec 617 54 623
refl 54
law 625
mp 615 624 626
mp 607 614 627
mp 589 606 628
+ 306 501
= 0 630
= 630 0
add0 0
law 633
+ 0 496
+ 8 501
= 636 11
= 501 0
add0 1
law 639
= 501 2
spec 52 8 226
refl 496
law 643
subst 641 311 1 642 644
subst 638 545 1 640 645
refl 635
law 647
subst 637 496 1 646 648
+ 0 501
= 630 650
spec 56 0 226
refl 497
law 653
subst 651 55 0 652 654
subst 632 635 2 649 655
subst 632 2 0 634 656
subst 631 497 0 657 654
mp 588 629 658
subst 494 498 313 587 659
spec 189 0 226
subst 492 188 313 660 661
mp 467 491 662
+ 311 323
= 0 664
= 664 0
+ 1 8
spec 6 8 226
+ 1 314
+ 1 323
= 670 5
= 323 0
add0 8
law 673
= 323 2
spec 56 8 226
refl 314
law 677
subst 675 306 8 676 678
subst 672 251 8 674 679
refl 669
law 681
subst 671 314 8 680 682
+ 0 323
= 664 684
spec 52 0 226
refl 315
law 687
subst 685 51 1 686 688
subst 666 669 667 683 689
subst 666 667 8 668 690
subst 665 315 8 691 688
mp 466 663 692
subst 310 316 308 465 693
refl 296
law 695
subst 309 296 308 694 696
+ 51 307
+ 698 497
+ 307 496
= 700 307
+ 325 501
= 702 325
+ 51 325
+ 704 505
= 705 330
imp 703 706
imp 406 707
+ 336 54
+ 709 510
= 710 8
+ 51 709
+ 712 514
= 713 343
imp 711 714
imp 406 715
all 716
+ 351 54
+ 718 520
= 719 8
+ 51 718
+ 721 524
= 722 209
imp 720 723
imp 419 724
all 725
all 726
* 54 199
+ 728 54
+ 729 96
= 730 8
+ 51 729
+ 732 427
= 733 209
imp 731 734
imp 419 735
all 736
all 737
all 738
spec 443 307 456
spec 739 496 740
spec 727 54 741
spec 717 307 742
spec 708 0 743
mp 406 744 462
+ 410 547
= 746 410
imp 320 747
imp 320 748
= 746 343
imp 414 750
imp 320 751
all 752
= 746 209
imp 414 754
imp 348 755
all 756
all 757
+ 410 368
= 759 209
imp 426 760
imp 348 761
all 762
all 763
all 764
spec 384 54 397
spec 765 1 766
spec 758 54 767
spec 753 54 768
spec 749 8 769
mp 320 770 403
mp 320 771 403
mp 701 745 772
= 297 698
+ 311 325
= 245 775
+ 775 0
= 304 777
imp 88 778
imp 776 779
= 264 8
+ 264 20
= 782 11
imp 179 783
imp 781 784
all 785
= 283 8
+ 283 20
= 788 11
imp 179 789
imp 787 790
all 791
all 792
spec 186 297 226
spec 793 0 794
spec 786 698 795
spec 780 497 796
= 245 0
+ 54 251
+ 54 244
= 800 0
+ 495 315
+ 504 328
= 803 704
imp 326 804
imp 546 805
+ 513 341
= 807 552
imp 339 808
imp 546 809
all 810
+ 523 356
= 812 209
imp 354 813
imp 557 814
all 815
all 816
+ 531 368
= 818 209
imp 366 819
imp 557 820
all 821
all 822
all 823
spec 577 312 578
spec 824 314 825
spec 817 1 826
spec 811 307 827
spec 806 0 828
mp 546 829 584
mp 318 830 464
= 251 315
= 244 0
= 800 592
imp 833 834
imp 591 835
= 263 0
+ 54 263
= 838 11
imp 837 839
imp 596 840
all 841
spec 602 251 603
spec 842 495 843
spec 836 315 844
mp 589 845 628
+ 51 496
+ 315 847
+ 314 496
= 849 314
+ 323 501
= 851 323
+ 51 501
+ 328 853
= 854 328
imp 852 855
imp 546 856
+ 337 510
= 858 8
+ 51 510
+ 341 860
= 861 552
imp 859 862
imp 546 863
all 864
+ 352 520
= 866 8
+ 51 520
+ 356 868
= 869 209
imp 867 870
imp 557 871
all 872
all 873
+ 728 1
+ 875 96
= 876 8
+ 51 875
+ 878 368
= 879 209
imp 877 880
imp 557 881
all 882
all 883
all 884
spec 577 314 578
spec 885 496 886
spec 874 1 887
spec 865 314 888
spec 857 0 889
mp 546 890 584
+ 408 547
= 892 408
imp 546 893
imp 320 894
= 545 8
= 892 343
imp 896 897
imp 320 898
all 899
= 892 209
imp 896 901
imp 348 902
all 903
all 904
+ 1 96
= 906 8
+ 408 368
= 908 209
imp 907 909
imp 348 910
all 911
all 912
all 913
spec 384 1 397
spec 914 1 915
spec 905 54 916
spec 900 1 917
spec 895 8 918
mp 320 919 403
mp 546 920 584
mp 850 891 921
= 1 847
= 20 664
= 1 0
+ 664 0
= 244 926
imp 925 927
imp 924 928
= 263 11
imp 925 930
imp 178 931
all 932
= 111 8
= 117 11
imp 179 935
imp 934 936
all 937
all 938
spec 186 8 226
spec 939 1 940
spec 933 315 941
spec 929 847 942
mp 466 943 692
= 1 496
= 1 609
imp 925 946
spec 195 1 612
spec 947 496 948
= 1 1
= 1 192
imp 925 951
spec 621 1 622
spec 952 1 953
refl 1
law 955
mp 950 954 956
mp 945 949 957
mp 923 944 958
subst 833 848 315 922 959
mp 832 846 960
subst 801 802 698 831 961
spec 189 251 226
subst 798 799 698 962 963
mp 774 797 964
mp 588 965 658
subst 305 699 308 773 966
subst 305 308 296 697 967
mp 302 303 968
intro 969
mp 262 300 970
= 131 96
imp 972 83
all 973
imp 974 83
= 271 119
imp 976 83
all 977
imp 978 83
imp 105 979
imp 975 980
+ 480 0
= 982 111
imp 983 83
all 984
imp 985 83
+ 482 0
+ 111 8
= 987 988
imp 989 83
all 990
imp 991 83
imp 92 992
imp 986 993
all 994
s 111
+ 996 0
= 997 96
imp 998 83
all 999
imp 1000 83
+ 996 20
+ 1002 0
= 1003 119
imp 1004 83
all 1005
imp 1006 83
imp 92 1007
imp 1001 1008
all 1009
all 1010
spec 128 147 226
spec 1011 8 1012
spec 995 8 1013
spec 981 1 1014
mp 174 1015 226
mp 234 1016 226
mp 258 971 1017
mp 250 252 1018
intro 1019
mp 235 243 1020
intro 1021
mp 220 226 226
intro 1023
intro 1024
mp 222 226 1025
intro 1026
dne 1027
mp 220 1022 1028
intro 1029
mp 174 226 226
intro 1031
intro 1032
mp 222 226 1033
intro 1034
dne 1035
mp 174 1030 1036
mp 230 226 1037
intro 1038
gen 1039
mp 225 226 1040
intro 1041
dne 1042
intro 1043
gen 1044
intro 1045
v n7
* 1047 8
+ 1048 199
* 198 8
+ 1050 111
+ 1049 1051
= 1052 0
* 200 0
+ 1054 202
+ 1047 198
* 1056 8
+ 199 111
+ 1057 1058
= 1059 0
+ 70 202
* 96 8
+ 1062 1058
+ 1062 0
= 1063 1064
refl 1061
law 1066
subst 1065 202 8 226 1067
+ 64 1058
= 1059 1069
refl 1055
law 1071
subst 1070 200 20 226 1072
subst 1060 1061 209 1068 1073
* 0 199
* 0 198
+ 96 111
+ 1076 1077
+ 1075 1078
= 0 1059
+ 1075 1076
+ 1081 1077
* 8 198
* 8 1047
+ 1083 1084
+ 1085 0
+ 1084 0
+ 1083 1087
= 1086 1088
* 20 1047
+ 1090 8
+ 1091 0
+ 1090 11
= 1092 1093
all 1094
spec 26 1075 226
spec 1095 1076 1096
spec 1089 1077 1097
+ 1081 202
+ 1085 1058
= 1100 1086
+ 199 0
+ 0 199
= 1102 1103
spec 18 111 226
spec 1104 96 1105
refl 1099
law 1107
subst 1101 202 1077 1106 1108
+ 0 1058
= 1059 1110
= 1057 0
+ 199 198
* 1113 0
+ 198 1047
* 1115 8
= 1116 0
+ 206 204
+ 1050 1048
= 1119 0
+ 1075 204
+ 1083 1048
+ 1083 0
= 1122 1123
* 1047 0
* 0 1047
= 1125 1126
spec 66 198 226
spec 1127 0 1128
refl 1121
law 1130
subst 1124 204 1076 1129 1131
+ 0 1048
= 1119 1133
= 204 1076
spec 66 199 226
spec 1135 0 1136
refl 1118
law 1138
subst 1134 206 1075 1137 1139
subst 1120 1121 1081 1132 1140
* 1115 0
+ 204 1125
= 1142 1143
+ 1047 8
* 1145 0
+ 1125 59
= 1146 1147
all 1148
spec 80 199 226
spec 1149 198 1150
spec 1144 0 1151
subst 1117 1118 1081 1141 1152
= 1057 64
+ 1047 0
+ 0 1047
= 1155 1156
spec 18 198 226
spec 1157 199 1158
refl 1054
law 1160
subst 1154 200 1113 1159 1161
subst 1112 1114 1081 1153 1162
subst 1111 1054 1081 1163 1072
subst 1060 1099 1082 1109 1164
subst 1060 1082 1079 1098 1165
subst 1080 1055 1079 1166 1072
+ 1076 111
+ 1075 96
+ 1168 1169
+ 1084 199
+ 1083 111
+ 1171 1172
= 1173 0
+ 1075 1077
+ 1076 1175
+ 1084 1123
= 1177 1088
v n8
* 20 1179
+ 1180 11
+ 1180 0
+ 8 1182
= 1181 1183
all 1184
spec 37 1076 226
spec 1185 1075 1186
spec 1178 1077 1187
+ 111 1169
+ 1076 1189
+ 199 1172
+ 1084 1191
= 1192 1087
= 1191 0
+ 1075 202
+ 1083 1058
= 1196 1123
refl 1195
law 1198
subst 1197 202 1077 1106 1199
+ 199 1123
+ 1083 1102
= 1201 1202
+ 198 11
+ 198 0
+ 8 1205
= 1204 1206
all 1207
spec 37 111 226
spec 1208 1075 1209
spec 1203 96 1210
subst 1194 1195 1175 1200 1211
refl 1190
law 1213
subst 1193 1189 1175 1212 1214
+ 1171 0
+ 1084 1102
= 1216 1217
+ 1180 8
+ 1219 0
= 1220 1181
all 1221
spec 26 1076 226
spec 1222 111 1223
spec 1218 1169 1224
subst 1174 1190 1176 1215 1225
subst 1174 1176 1079 1188 1226
+ 1168 207
+ 1171 1051
= 1229 1216
+ 0 111
= 1051 1231
refl 207
law 1233
subst 1232 206 1075 1137 1234
refl 1228
law 1236
subst 1230 207 1169 1235 1237
+ 0 1051
= 1052 1239
= 1049 1103
refl 205
law 1242
subst 1241 204 1076 1129 1243
refl 208
law 1245
subst 1240 205 1168 1244 1246
subst 1053 1228 1170 1238 1247
subst 1053 1170 1079 1227 1248
subst 1053 1079 1055 1167 1249
subst 1053 1055 209 1074 1250
intro 1251
intro 1252
gen 1253
gen 1254
gen 1255
gen 1256
gen 1257
gen 1258
gen 1259
mp 219 1046 1260
intro 1261
+ 334 8
= 0 1263
= 1263 0
spec 6 0 226
= 1263 16
spec 52 20 226
refl 192
law 1269
subst 1267 191 1 1268 1270
subst 1265 5 0 1266 1271
subst 1264 192 0 1272 1270
subst 179 0 192 1273 226
intro 1274
gen 1275
gen 1276
gen 1277
mp 197 1262 1278
intro 1279
+ 0 54
spec 18 0 226
spec 17 54 1282
+ 8 54
= 0 1284
= 1284 0
s 2
= 297 147
refl 1287
law 1289
subst 1288 2 0 634 1290
addS 0 1
law 1292
subst 1286 1287 147 1291 1293
refl 1281
law 1295
subst 1285 1281 147 1294 1296
subst 492 1281 188 1283 1297
gen 1298
mp 190 1280 1299
intro 1300
= 202 0
+ 8 20
+ 20 96
= 1304 28
refl 1303
law 1306
subst 1305 20 0 226 1307
+ 0 96
= 202 1309
refl 180
law 1311
subst 1310 96 8 226 1312
subst 1302 1303 11 1308 1313
intro 1314
intro 1315
gen 1316
gen 1317
gen 1318
gen 1319
mp 187 1301 1320
intro 1321
= 0 8
imp 1323 83
spec 169 0 226
spec 168 8 1325
= 11 96
imp 1327 83
all 1328
imp 1329 83
imp 236 1330
spec 160 8 226
spec 1331 0 1332
mp 154 1333 226
mp 158 1326 1334
imp 179 105
spec 94 8 226
spec 1336 0 1337
refl 0
law 1339
subst 1323 0 8 226 1340
mp 88 1338 1341
mp 92 226 1342
intro 1343
mp 1324 1335 1344
intro 1345
gen 1346
gen 1347
mp 177 1322 1348
intro 1349
= 982 20
imp 1351 83
all 1352
imp 1353 83
spec 152 0 226
mp 146 1355 226
spec 999 0 226
+ 996 8
= 1358 0
= 0 96
= 0 117
refl 119
law 1362
subst 1361 119 20 226 1363
refl 20
law 1365
subst 1360 20 119 1364 1366
= 1358 112
= 0 20
refl 8
law 1370
subst 1369 8 147 226 1371
+ 54 1309
+ 96 147
+ 111 9
= 0 1375
= 1375 0
+ 96 188
+ 111 493
= 1379 0
+ 54 97
+ 54 988
= 1382 188
= 112 1231
spec 18 96 226
spec 1384 0 1385
refl 1381
law 1387
subst 1383 97 1309 1386 1388
+ 111 188
+ 54 112
= 1390 1391
+ 199 11
+ 8 1102
= 1393 1394
all 1395
spec 37 96 226
spec 1396 54 1397
spec 1392 0 1398
subst 1380 1381 1373 1389 1399
= 1375 112
refl 1374
law 1402
subst 1401 147 188 1298 1403
subst 1377 1378 1373 1400 1404
subst 1376 1374 1373 1405 1403
+ 425 0
+ 54 111
+ 1408 8
= 1409 0
+ 1408 0
= 1411 1391
+ 493 0
+ 54 11
= 1413 1414
all 1415
spec 26 54 226
spec 1416 96 1417
spec 1412 0 1418
subst 1410 1381 1373 1389 1419
= 1358 16
= 996 0
+ 96 54
spec 1384 54 1385
+ 111 54
= 0 1425
= 1425 0
= 283 147
add0 96
law 1429
refl 264
law 1431
subst 1428 263 96 1430 1432
addS 96 1
law 1434
subst 1427 264 480 1433 1435
refl 1423
law 1437
subst 1426 1423 480 1436 1438
subst 1422 1423 425 1424 1439
refl 982
law 1441
subst 1421 480 425 1440 1442
subst 1359 1407 1373 1420 1443
subst 1359 1373 1374 1406 1444
subst 1368 147 8 1372 1445
subst 1359 119 20 1367 1446
mp 1351 1357 1447
intro 1448
mp 1001 226 1449
intro 1450
gen 1451
mp 150 1356 1452
intro 1453
dne 1454
mp 1354 226 1455
intro 1456
= 96 97
subst 1323 0 1 226 1340
= 0 263
add0 20
law 1461
refl 244
law 1463
subst 1460 244 20 1462 1464
subst 1458 1 0 1459 1465
subst 475 28 8 226 1466
mp 40 226 1467
intro 1468
dne 1469
mp 1354 226 1470
intro 1471
mp 146 1457 1472
intro 1473
dne 1474
mp 1354 226 1475
intro 1476
gen 1477
mp 91 226 1478
intro 1479
dne 1480
intro 1481
intro 1482
gen 1483
gen 1484
mp 170 1350 1485
intro 1486
imp 166 83
= 11 130
imp 1489 83
all 1490
imp 1491 83
imp 1488 1492
all 1493
imp 160 1494
all 1495
imp 86 83
= 11 1
imp 1498 83
all 1499
imp 1500 83
imp 1497 1501
all 1502
ind 160
spec 86 0 226
mp 86 226 1505
intro 1506
dne 1507
intro 1508
gen 1509
mp 1503 1504 1510
= 28 480
imp 1512 83
all 1513
imp 1514 83
= 11 996
imp 1516 83
all 1517
imp 1518 83
spec 137 0 226
spec 136 20 1520
= 112 8
imp 1522 83
all 1523
imp 1524 83
imp 1525 83
= 11 111
imp 1527 83
all 1528
imp 1529 83
imp 1526 1530
spec 1531 0 226
= 997 8
imp 1533 83
all 1534
imp 1535 83
= 997 9
imp 1537 83
all 1538
imp 1539 83
imp 1525 1540
spec 137 20 226
spec 1541 0 1542
mp 105 1543 226
subst 1536 147 8 1372 1544
mp 1354 226 1545
intro 1546
mp 236 1532 1547
mp 1330 1521 1548
subst 1519 147 8 1372 1549
mp 1515 226 1550
intro 1551
gen 1552
mp 150 1356 1553
intro 1554
dne 1555
mp 1492 226 1556
intro 1557
= 11 480
imp 1559 83
all 1560
imp 1561 83
spec 86 9 226
subst 1562 1 0 1459 1563
mp 1492 226 1564
intro 1565
mp 146 1558 1566
intro 1567
dne 1568
intro 1569
gen 1570
intro 1571
gen 1572
mp 1496 1511 1573
mp 161 1487 1574
intro 1575
= 147 1
imp 1577 83
= 9 147
imp 1579 83
all 1580
imp 1581 83
imp 1578 1582
imp 152 1583
all 1584
imp 950 83
= 1 147
imp 1587 83
all 1588
imp 1589 83
imp 1586 1590
ind 152
mp 950 226 956
intro 1593
dne 1594
intro 1595
mp 1591 1592 1596
= 147 147
spec 1580 0 226
refl 147
law 1600
mp 1598 1599 1601
intro 1602
intro 1603
intro 1604
gen 1605
mp 1585 1597 1606
mp 153 1576 1607
intro 1608
nz 0
law 1610
+ 8 147
= 1612 251
+ 0 9
= 1614 2
= 9 1
imp 1615 1616
+ 0 130
= 1618 16
imp 1619 474
all 1620
spec 49 147 226
spec 1621 1 1622
spec 1617 8 1623
+ 20 9
= 1625 0
+ 130 8
= 1627 0
= 0 244
refl 251
law 1630
subst 1629 251 8 674 1631
subst 1628 8 251 1632 226
+ 54 16
= 0 1627
+ 597 8
= 1636 0
+ 54 21
= 1638 188
= 28 45
spec 18 8 226
spec 1640 0 1641
refl 1414
law 1643
subst 1639 11 16 1642 1644
+ 597 0
+ 54 28
= 1646 1647
spec 1416 8 1417
spec 1648 0 1649
subst 1637 1414 1634 1645 1650
= 1627 16
= 130 0
spec 1640 54 1641
+ 20 54
= 0 1655
= 1655 0
= 245 147
refl 297
law 1659
subst 1658 251 8 674 1660
addS 8 1
law 1662
subst 1657 297 9 1661 1663
refl 1284
law 1665
subst 1656 1284 9 1664 1666
subst 1653 1284 493 1654 1667
refl 10
law 1669
subst 1652 9 493 1668 1670
subst 1628 1413 1634 1651 1671
subst 1635 10 1634 1672 1670
+ 8 188
+ 20 493
= 1675 0
+ 20 188
= 1677 1647
+ 96 11
+ 8 97
= 1679 1680
all 1681
spec 37 8 226
spec 1682 54 1683
spec 1678 0 1684
subst 1676 1414 1634 1645 1685
= 1625 28
refl 1612
law 1688
subst 1687 147 188 1298 1689
subst 1626 1674 1634 1686 1690
subst 1626 1634 10 1673 1691
subst 1626 10 251 1633 1692
mp 1613 1624 1693
mp 1577 1611 1694
mp 83 226 1695
intro 1696
gen 1697
mp 141 226 1698
intro 1699
dne 1700
intro 1701
gen 1702
mp 144 1609 1703
intro 1704
= 982 130
imp 1706 83
all 1707
imp 1708 83
spec 1707 0 226
+ 480 8
= 1711 147
= 0 119
refl 28
law 1714
subst 1713 28 8 226 1715
subst 1369 8 28 1716 1371
= 1711 0
+ 54 45
s 28
s 119
= 0 1721
= 1721 0
+ 45 54
+ 8 96
+ 1725 54
= 1726 0
+ 0 597
= 1674 1414
spec 37 0 226
spec 36 54 1730
spec 1729 20 1731
+ 0 1655
+ 8 1423
= 1734 11
= 97 1309
spec 18 20 226
spec 1736 54 1737
refl 1733
law 1739
subst 1735 1655 597 1738 1740
+ 1725 0
= 1742 1680
spec 26 0 226
spec 25 20 1744
spec 1743 54 1745
subst 1727 1733 1728 1741 1746
subst 1727 1728 1719 1732 1747
s 45
= 0 1726
+ 45 1
s 1751
+ 1725 1
s 1753
= 1754 147
add0 45
law 1756
refl 1752
law 1758
subst 1755 1751 45 1757 1759
addS 45 1
law 1761
subst 1727 1752 1749 1760 1762
refl 1724
law 1764
subst 1750 1724 1749 1763 1765
= 1721 147
spec 1736 0 1737
refl 1720
law 1769
subst 1767 28 45 1768 1770
subst 1723 1749 1724 1766 1771
subst 1723 1724 1719 1748 1772
subst 1722 1720 1719 1773 1770
+ 425 8
= 1775 0
+ 54 119
= 1777 188
refl 1647
law 1779
subst 1778 28 45 1768 1780
= 1407 1381
spec 1416 20 1417
spec 1782 0 1783
subst 1776 1647 1719 1781 1784
= 1711 16
= 480 0
= 0 1423
= 1423 0
= 264 147
refl 245
law 1791
subst 1790 244 20 1462 1792
addS 20 1
law 1794
subst 1789 245 130 1793 1795
refl 1655
law 1797
subst 1788 1655 130 1796 1798
subst 1787 1655 597 1738 1799
refl 131
law 1801
subst 1786 130 597 1800 1802
subst 1718 1646 1719 1785 1803
subst 1718 1719 1720 1774 1804
subst 1712 28 8 1717 1805
mp 132 1710 1806
intro 1807
mp 1709 226 1808
intro 1809
gen 1810
mp 91 226 1811
intro 1812
dne 1813
intro 1814
gen 1815
gen 1816
mp 138 1705 1817
intro 1818
+ 199 96
+ 1820 0
= 1821 117
imp 1822 83
all 1823
imp 1824 83
+ 198 111
+ 1826 0
= 1827 1820
imp 1828 83
all 1829
imp 1830 83
+ 1820 11
= 1832 117
spec 1829 11 226
+ 1826 21
= 1835 1309
+ 199 8
= 0 199
+ 198 20
= 0 1839
refl 1837
law 1841
subst 1840 1837 111 226 1842
refl 111
law 1844
subst 1838 111 1837 1843 1845
+ 1839 0
= 1835 1847
= 0 988
refl 97
law 1850
subst 1849 97 20 226 1851
subst 1360 20 97 1852 1366
= 1835 0
+ 96 199
+ 8 1855
+ 0 1856
+ 1837 97
+ 1839 988
= 0 1859
= 1859 0
+ 8 199
+ 1862 1309
+ 20 198
+ 8 111
+ 1864 1865
= 1866 0
+ 0 1855
+ 8 1868
spec 1682 0 1683
spec 35 1855 1870
+ 199 1309
+ 8 1872
+ 198 1865
+ 20 1874
= 1875 28
= 1874 0
+ 0 1820
+ 8 1826
= 1879 11
+ 0 198
= 1205 1881
spec 18 199 226
spec 1882 96 1883
refl 1878
law 1885
subst 1880 1820 1855 1884 1886
+ 1047 11
+ 8 1155
= 1888 1889
all 1890
spec 37 199 226
spec 1891 0 1892
spec 1207 96 1893
subst 1877 1878 1868 1887 1894
refl 1873
law 1896
subst 1876 1872 1868 1895 1897
+ 1864 0
+ 20 1205
= 1899 1900
+ 119 0
= 1902 1679
all 1903
spec 26 8 226
spec 1904 199 1905
spec 1901 1309 1906
subst 1867 1873 1869 1898 1907
subst 1867 1869 1857 1871 1908
+ 1862 97
+ 1864 988
= 1911 1899
refl 1910
law 1913
subst 1912 97 1309 1386 1914
+ 0 988
= 1859 1916
spec 1882 8 1883
refl 1858
law 1919
subst 1917 1837 1862 1918 1920
subst 1861 1910 1863 1915 1921
subst 1861 1863 1857 1909 1922
subst 1860 1858 1857 1923 1920
+ 1855 16
+ 111 198
+ 1926 1303
= 1927 0
+ 0 1862
+ 96 1929
+ 8 1864
+ 111 1931
= 1932 0
+ 96 1862
+ 0 1934
+ 111 1864
+ 8 1936
= 1937 11
+ 111 28
+ 20 112
= 1939 1940
spec 1396 8 1397
spec 1941 199 1942
refl 1935
law 1944
subst 1938 1934 1856 1943 1945
+ 111 11
+ 8 112
= 1947 1948
spec 1396 0 1397
spec 1949 1862 1950
subst 1933 1935 1857 1946 1951
+ 199 16
+ 96 1953
+ 198 1303
+ 111 1955
= 1956 112
= 1955 0
+ 0 1837
+ 8 1839
= 1960 11
refl 1959
law 1962
subst 1961 1837 1862 1918 1963
spec 1207 8 1893
subst 1958 1959 1929 1964 1965
refl 1954
law 1967
subst 1957 1953 1929 1966 1968
+ 1926 0
+ 111 1205
= 1970 1971
+ 1837 0
= 1973 1393
all 1974
spec 26 96 226
spec 1975 199 1976
spec 1972 16 1977
subst 1928 1954 1930 1969 1978
subst 1928 1930 1857 1952 1979
+ 1855 11
+ 1926 21
= 1982 1970
refl 1981
law 1984
subst 1983 11 16 1642 1985
+ 0 21
= 1835 1987
refl 1832
law 1989
subst 1988 1820 1855 1884 1990
subst 1854 1981 1925 1986 1991
subst 1854 1925 1857 1980 1992
subst 1854 1857 1858 1924 1993
subst 1848 97 20 1853 1994
subst 1836 1837 111 1846 1995
mp 1833 1834 1996
intro 1997
mp 1831 226 1998
intro 1999
gen 2000
mp 100 226 2001
intro 2002
dne 2003
mp 1825 226 2004
intro 2005
gen 2006
mp 115 226 2007
intro 2008
dne 2009
intro 2010
intro 2011
gen 2012
gen 2013
gen 2014
gen 2015
mp 129 1819 2016
intro 2017
= 112 20
imp 2019 83
all 2020
imp 2021 83
= 1102 96
imp 2023 83
all 2024
imp 2025 83
= 1947 20
spec 2024 11 226
+ 199 21
= 2029 0
= 2029 16
= 0 111
+ 199 20
= 0 2033
refl 988
law 2035
subst 2034 988 96 226 2036
refl 96
law 2038
subst 2032 96 988 2037 2039
+ 0 1865
+ 988 0
+ 2033 8
= 0 2043
= 2043 0
+ 1865 0
+ 20 199
+ 2047 8
= 2048 0
+ 8 1231
spec 35 111 1870
+ 20 1837
= 2052 28
spec 1104 0 1105
refl 1948
law 2055
subst 2053 112 1231 2054 2056
+ 2047 0
+ 20 1102
= 2058 2059
spec 1904 111 1905
spec 2060 0 2061
subst 2049 1948 2050 2057 2062
subst 2049 2050 2041 2051 2063
= 2043 16
spec 1104 8 1105
refl 2042
law 2067
subst 2065 988 1865 2066 2068
subst 2045 2046 2041 2064 2069
subst 2044 2042 2041 2070 2068
+ 111 16
+ 199 1303
= 2073 0
+ 8 2033
= 2075 11
refl 1916
law 2077
subst 2076 988 1865 2066 2078
spec 1208 0 1209
spec 1395 8 2080
subst 2074 1916 2041 2079 2081
= 2029 1102
refl 1947
law 2084
subst 2083 11 16 1642 2085
subst 2030 2072 2041 2082 2086
subst 2030 2041 2042 2071 2087
subst 2031 988 96 2040 2088
subst 2030 97 20 1853 2089
mp 2027 2028 2090
intro 2091
mp 2026 226 2092
intro 2093
gen 2094
mp 100 226 2095
intro 2096
dne 2097
mp 2022 226 2098
intro 2099
gen 2100
mp 100 226 2101
intro 2102
dne 2103
intro 2104
intro 2105
gen 2106
gen 2107
gen 2108
mp 110 2018 2109
intro 2110
= 251 0
spec 90 1 226
subst 833 8 0 226 674
mp 2112 2113 2114
intro 2115
intro 2116
gen 2117
gen 2118
mp 95 2111 2119
intro 2120
spec 84 0 226
mp 6 2122 1266
intro 2123
gen 2124
mp 87 2121 2125
intro 2126
* 180 8
= 2128 0
* 0 21
* 8 180
= 2131 0
* 0 20
+ 2133 64
* 8 96
* 8 20
+ 2135 2136
= 2137 0
+ 70 64
+ 1062 2136
= 2140 1064
spec 66 0 226
spec 65 8 2142
refl 2139
law 2144
subst 2141 64 59 2143 2145
+ 0 2136
= 2137 2147
spec 65 20 2142
refl 2134
law 2150
subst 2148 2133 70 2149 2151
subst 2138 2139 77 2146 2152
* 8 97
+ 2135 59
= 2154 2155
spec 74 0 226
spec 73 20 2157
spec 2156 8 2158
subst 2132 2134 77 2153 2159
* 180 0
* 0 180
= 2161 2162
spec 66 21 226
spec 2163 0 2164
subst 2129 2130 77 2160 2165
gen 2166
gen 2167
gen 2168
mp 81 2127 2169
intro 2170
* 20 1612
* 20 147
+ 69 2173
= 2172 2174
imp 72 2175
all 2176
* 8 2
* 8 1
+ 59 2179
= 2178 2180
ind 72
* 20 251
= 2183 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2187 2188
* 20 1
= 0 2190
mul0 8
law 2192
refl 2179
law 2194
subst 2191 2179 1 2193 2195
refl 2186
law 2197
subst 2189 1 2179 2196 2198
= 0 2187
add0 59
law 2201
subst 2200 2186 59 2202 2198
subst 2185 2186 2180 2199 2203
= 2183 70
refl 2178
law 2206
subst 2205 2 0 634 2207
subst 2184 59 2180 2204 2208
mp 2181 2182 2209
* 96 1625
= 2211 0
* 20 12
s 21
* 96 2214
= 2215 0
+ 68 20
* 96 21
+ 2218 96
= 2219 0
+ 71 20
* 96 20
+ 2222 1062
+ 2223 96
= 2224 0
+ 70 20
+ 69 2226
+ 1062 96
+ 2222 2228
+ 2222 0
= 2229 2230
* 96 9
= 0 2232
mulS 20 0
law 2234
refl 2173
law 2236
subst 2233 2173 2226 2235 2237
refl 2227
law 2239
subst 2231 2226 2173 2238 2240
+ 2223 0
+ 2222 1064
= 2242 2243
* 111 96
+ 2245 8
+ 2246 0
+ 2245 11
= 2247 2248
all 2249
spec 26 69 226
spec 2250 70 2251
spec 2244 20 2252
subst 2225 2227 2174 2241 2253
= 2219 1309
refl 2217
law 2256
subst 2255 68 71 226 2257
subst 2220 2221 2174 2254 2258
mulS 20 11
law 2260
subst 2216 2217 2174 2259 2261
* 96 0
= 2211 2263
addS 8 0
law 2265
refl 2172
law 2267
subst 2264 1612 12 2266 2268
subst 2212 2213 2174 2262 2269
intro 2270
gen 2271
mp 2177 2210 2272
gen 2273
gen 2274
mp 75 2171 2275
intro 2276
* 8 147
* 147 8
= 2278 2279
imp 65 2280
all 2281
* 0 1
= 2283 51
ind 65
= 2179 0
= 0 311
refl 51
law 2288
subst 2287 51 1 686 2289
mul0 0
law 2291
subst 2286 1 51 2290 2292
mp 2284 2285 2293
* 20 9
= 2295 0
+ 59 8
+ 69 20
= 2298 0
+ 64 8
* 9 20
= 0 2301
spec 62 0 226
spec 61 8 2303
refl 2279
law 2305
subst 2302 2279 2300 2304 2306
= 2298 45
refl 2297
law 2309
subst 2308 59 64 226 2310
subst 2299 2300 2279 2307 2311
mulS 8 0
law 2313
subst 2296 2297 2279 2312 2314
intro 2315
gen 2316
mp 2282 2294 2317
gen 2318
mp 67 2277 2319
intro 2320
* 9 147
+ 2278 147
= 2322 2323
imp 61 2324
all 2325
* 147 1
+ 2283 1
= 2327 2328
ind 61
* 9 1
= 2331 0
+ 2179 1
= 0 2333
add0 2283
law 2335
refl 2328
law 2337
subst 2334 2328 2283 2336 2338
= 0 2179
refl 2283
law 2341
subst 2340 2283 1 2292 2342
subst 925 2283 2328 2339 2343
mul0 147
law 2345
subst 2332 1 2328 2344 2346
mp 2329 2330 2347
* 130 9
= 2349 0
+ 58 9
* 130 8
+ 2352 130
= 2353 0
+ 60 9
+ 69 8
+ 2356 130
= 2357 0
+ 60 8
s 2359
+ 2356 20
s 2361
= 2362 0
+ 2297 0
s 2364
+ 2298 8
s 2366
= 2367 0
+ 2297 147
+ 2298 9
= 2370 1614
= 0 2295
refl 2278
law 2373
subst 2372 2278 2297 2314 2374
refl 2369
law 2376
subst 2371 2297 2278 2375 2377
= 0 2370
addS 2297 0
law 2380
subst 2379 2369 2365 2381 2377
subst 2368 2369 2323 2378 2382
= 2362 147
+ 2356 0
+ 2188 8
= 2385 2386
+ 2222 8
+ 2388 0
+ 2230 8
= 2389 2390
all 2391
spec 32 59 226
spec 2392 0 2393
spec 2387 8 2394
refl 2360
law 2396
subst 2384 2359 2364 2395 2397
subst 2363 2365 2323 2383 2398
addS 60 8
law 2400
subst 2358 2360 2323 2399 2401
= 2353 1618
refl 2351
law 2404
subst 2403 58 60 226 2405
subst 2354 2355 2323 2402 2406
mulS 9 0
law 2408
subst 2350 2351 2323 2407 2409
intro 2410
gen 2411
mp 2326 2348 2412
gen 2413
mp 63 2321 2414
intro 2415
* 54 147
= 2417 147
imp 56 2418
all 2419
* 54 1
= 2421 1
ind 56
mul0 54
law 2424
mp 2422 2423 2425
* 54 9
= 2427 0
= 307 0
s 408
s 314
= 2431 0
s 55
s 306
= 2434 147
refl 2433
law 2436
subst 2435 55 0 226 2437
= 2431 147
add0 55
law 2440
refl 2430
law 2442
subst 2439 408 55 2441 2443
subst 2432 2433 147 2438 2444
addS 55 1
law 2446
subst 2429 2430 147 2445 2447
mulS 54 0
law 2449
subst 2428 410 147 2448 2450
intro 2451
gen 2452
mp 2420 2426 2453
mp 57 2416 2454
intro 2455
* 1 147
= 2457 1
imp 52 2458
all 2459
* 1 1
= 2461 1
ind 52
mul0 1
law 2464
mp 2462 2463 2465
* 1 9
= 2467 0
= 496 0
add0 51
law 2470
subst 2469 51 1 226 2471
mulS 1 0
law 2473
subst 2468 547 1 2472 2474
intro 2475
gen 2476
mp 2460 2466 2477
mp 53 2456 2478
intro 2479
= 97 28
= 96 20
imp 2481 2482
= 112 11
imp 2484 934
all 2485
spec 43 20 226
spec 2486 8 2487
spec 2483 0 2488
= 119 0
= 1725 0
spec 17 8 1282
subst 2491 16 11 2492 226
subst 2490 45 11 2493 1768
mp 39 2489 2494
intro 2495
gen 2496
gen 2497
gen 2498
mp 50 2480 2499
intro 2500
+ 20 147
= 2502 1612
imp 2503 40
imp 41 2504
all 2505
= 251 2
imp 2507 88
ind 41
subst 833 2 0 634 226
subst 179 251 0 2510 1632
intro 2511
mp 2508 2509 2512
= 1720 12
inj 28 11
law 2515
+ 96 9
= 2517 0
subst 2518 1612 12 2266 226
= 0 2517
addS 20 0
law 2521
refl 2502
law 2523
subst 2520 2502 1720 2522 2524
subst 1723 2502 12 2519 2525
mp 2514 2516 2526
mp 39 226 2527
intro 2528
intro 2529
gen 2530
mp 2506 2513 2531
gen 2532
gen 2533
mp 44 2501 2534
intro 2535
+ 96 21
= 2537 0
+ 180 8
= 2539 0
+ 1303 0
+ 1304 0
+ 20 97
= 2542 2543
spec 1904 20 1905
spec 2544 0 2545
= 2539 16
spec 1736 8 1737
refl 22
law 2549
subst 2547 21 1303 2548 2550
subst 2540 2541 34 2546 2551
= 0 2539
+ 180 0
+ 96 28
= 2554 2555
= 2042 1947
all 2557
spec 26 20 226
spec 2558 8 2559
spec 2556 0 2560
subst 2553 22 23 2561 2550
subst 2538 22 34 2552 2562
gen 2563
gen 2564
gen 2565
mp 38 2536 2566
intro 2567
+ 20 16
+ 119 20
= 0 2570
spec 2558 0 2559
spec 1903 8 2572
refl 29
law 2574
subst 2571 29 2569 2573 2575
= 2537 97
refl 23
law 2578
subst 2577 11 16 1642 2579
subst 2538 2569 29 2576 2580
subst 2540 23 29 2581 2561
gen 2582
gen 2583
gen 2584
mp 33 2568 2585
intro 2586
+ 21 147
+ 20 1612
= 2588 2589
imp 24 2590
all 2591
+ 11 1
+ 8 2
= 2593 2594
ind 24
+ 21 1
= 2597 0
= 21 28
= 0 251
refl 2
law 2601
subst 2600 2 0 634 2602
refl 11
law 2604
subst 2599 0 2 2603 2605
add0 11
law 2607
subst 2598 11 2594 2606 2608
mp 2595 2596 2609
+ 180 9
= 2611 0
s 22
s 2539
= 2614 0
s 23
s 2537
= 2617 0
+ 20 12
+ 96 2214
= 2620 97
= 0 1625
subst 2622 1612 12 2266 1689
refl 2619
law 2624
subst 2621 12 1612 2623 2625
= 0 2620
addS 20 11
law 2628
subst 2627 2619 2616 2629 2625
subst 2618 2619 2589 2626 2630
= 2614 147
refl 2613
law 2633
subst 2632 22 23 226 2634
subst 2615 2616 2589 2631 2635
addS 21 0
law 2637
subst 2612 2613 2589 2636 2638
intro 2639
gen 2640
mp 2592 2610 2641
gen 2642
gen 2643
mp 27 2587 2644
intro 2645
= 1612 296
imp 17 2647
all 2648
= 2 5
ind 17
= 0 667
refl 5
law 2653
subst 2652 5 0 1266 2654
subst 2112 0 5 2655 634
mp 2650 2651 2656
= 2214 0
s 16
spec 14 0 226
spec 13 8 2660
subst 309 296 2659 2661 696
= 2214 147
refl 12
law 2664
subst 2663 11 16 226 2665
subst 2658 2659 296 2662 2666
subst 1626 12 296 2667 2266
intro 2668
gen 2669
mp 2649 2657 2670
gen 2671
mp 19 2646 2672
intro 2673
+ 9 147
s 1612
= 2675 2676
imp 13 2677
all 2678
+ 147 1
= 2680 1287
ind 13
+ 9 1
= 2683 0
subst 1579 0 2 2603 1601
add0 147
law 2686
subst 2684 147 1287 2685 2687
mp 2681 2682 2688
+ 130 9
= 2690 0
s 10
s 1627
= 2693 0
s 12
s 2214
= 2696 147
refl 2695
law 2698
subst 2697 12 1612 2623 2699
= 2693 147
refl 2692
law 2702
subst 2701 10 12 226 2703
subst 2694 2695 2676 2700 2704
addS 9 0
law 2706
subst 2691 2692 2676 2705 2707
intro 2708
gen 2709
mp 2679 2689 2710
gen 2711
mp 15 2674 2712
intro 2713
+ 1 147
= 2715 147
imp 6 2716
all 2717
ind 6
mp 546 2719 640
+ 1 9
= 2721 0
s 5
s 667
= 2724 147
refl 2723
law 2726
subst 2725 5 0 226 2727
addS 1 0
law 2729
subst 2722 2723 147 2728 2730
intro 2731
gen 2732
mp 2718 2720 2733
mp 7 2714 2734
intro 2735
gen 634
mp 4 2736 2737"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 6 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((n1 = n1) → False)) → False) → False)) → False) → ((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) ∧ (n1 = n1))) → (∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)))) :=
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
