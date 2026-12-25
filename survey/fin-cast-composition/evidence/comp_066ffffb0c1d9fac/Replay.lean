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
  peanis_table% "v n6
s 0
v n4
+ 1 2
v n7
= 3 4
v n5
s 6
v n3
+ 7 8
s 4
= 9 10
v n0
+ 10 12
= 13 0
bot
imp 14 15
all 16
imp 17 15
v n2
z
s 20
+ 19 21
= 22 6
imp 18 23
+ 0 12
= 25 4
imp 26 15
all 27
imp 28 15
= 19 6
imp 29 30
imp 31 15
imp 24 32
imp 33 15
s 19
v n1
+ 35 36
= 37 4
+ 7 12
= 39 2
imp 40 15
all 41
imp 42 15
+ 12 21
= 44 8
imp 43 45
+ 2 12
= 47 6
imp 48 15
all 49
imp 50 15
= 12 8
imp 51 52
imp 53 15
imp 46 54
imp 55 15
= 36 12
imp 56 57
imp 38 58
imp 34 59
imp 11 60
imp 5 61
all 62
all 63
all 64
all 65
all 66
all 67
all 68
all 69"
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
imp 158 88
imp 92 171
all 172
all 173
= 10 20
imp 175 83
all 176
imp 177 83
imp 154 178
all 179
all 180
imp 166 83
imp 182 158
all 183
all 184
= 96 8
= 20 0
+ 96 20
= 188 11
imp 187 189
imp 186 190
all 191
all 192
all 193
all 194
+ 54 0
= 147 196
all 197
* 1 20
+ 199 0
= 8 200
imp 88 201
all 202
all 203
all 204
v n6
v n5
+ 206 207
= 208 20
+ 111 96
= 210 8
* 206 0
+ 212 111
* 207 0
+ 214 96
+ 213 215
+ 70 8
= 216 217
imp 211 218
imp 209 219
all 220
all 221
all 222
all 223
all 224
all 225
all 226
v n7
s 228
+ 229 0
= 230 206
imp 231 83
all 232
imp 233 83
+ 20 54
= 235 207
imp 234 236
+ 206 0
= 238 228
imp 239 83
all 240
imp 241 83
= 20 207
imp 242 243
s 207
+ 245 0
= 246 111
imp 247 83
all 248
imp 249 83
+ 0 54
= 251 96
imp 250 252
= 112 207
imp 254 83
all 255
imp 256 83
= 0 96
imp 257 258
imp 234 83
hyp
+ 130 8
= 262 228
+ 245 96
= 264 229
s 206
+ 266 111
v n8
s 268
= 267 269
s 96
+ 271 20
= 272 268
= 96 206
= 251 111
imp 275 187
imp 274 276
imp 273 277
imp 270 278
+ 229 207
v n9
s 281
= 280 282
s 111
+ 284 8
= 285 281
= 111 228
= 251 207
imp 288 88
imp 287 289
imp 286 290
imp 283 291
all 292
+ 269 206
v n10
s 295
= 294 296
= 262 295
= 20 268
= 251 206
imp 300 88
imp 299 301
imp 298 302
imp 297 303
all 304
all 305
+ 282 96
v n11
s 308
= 307 309
= 262 308
= 20 281
imp 252 88
imp 312 313
imp 311 314
imp 310 315
all 316
all 317
all 318
+ 284 96
v n12
s 321
= 320 322
= 262 321
= 20 111
imp 325 313
imp 324 326
imp 323 327
all 328
all 329
all 330
all 331
= 320 245
= 262 207
imp 334 326
imp 333 335
all 336
all 337
all 338
all 339
all 340
= 11 96
imp 342 83
all 343
imp 344 83
imp 345 187
imp 105 346
spec 173 8 261
spec 347 0 348
imp 178 83
spec 184 0 261
spec 183 8 351
+ 245 111
+ 353 206
+ 354 96
+ 8 54
+ 355 356
+ 357 20
s 358
+ 359 0
= 360 358
imp 361 83
all 362
imp 363 83
+ 320 207
+ 365 20
+ 366 251
+ 367 8
spec 143 368 261
+ 266 272
+ 370 207
+ 371 111
+ 372 9
+ 373 0
= 374 358
imp 375 83
all 376
imp 377 83
= 360 373
imp 379 83
all 380
imp 381 83
+ 266 207
+ 383 228
+ 384 111
+ 385 235
+ 386 96
s 387
+ 388 0
+ 229 320
+ 390 206
+ 391 207
+ 392 130
= 389 393
imp 394 83
all 395
imp 396 83
+ 393 0
= 398 8
imp 399 83
all 400
imp 401 83
= 389 8
imp 403 83
all 404
imp 405 83
imp 402 406
imp 397 407
+ 229 206
+ 409 268
+ 410 207
+ 96 54
+ 411 412
+ 413 111
s 414
+ 415 0
= 416 20
imp 417 83
all 418
imp 419 83
= 416 8
imp 421 83
all 422
imp 423 83
imp 92 424
imp 420 425
all 426
+ 245 262
+ 428 111
+ 429 96
+ 430 147
s 368
spec 109 432 261
spec 427 431 433
spec 408 368 434
+ 432 1
= 436 431
spec 380 1 261
+ 359 1
= 439 0
* 54 8
* 54 20
* 54 96
* 54 111
* 54 207
s 54
s 446
+ 445 447
+ 444 448
+ 443 449
+ 442 450
+ 441 451
+ 55 452
= 0 373
= 373 0
+ 445 446
+ 444 456
+ 443 457
+ 442 458
+ 441 459
+ 51 460
* 1 8
* 1 96
* 1 111
* 1 207
+ 465 54
+ 464 466
+ 463 467
+ 199 468
+ 462 469
+ 55 470
+ 461 471
+ 460 470
= 473 452
+ 1 54
= 475 54
* 54 206
+ 477 446
+ 445 478
+ 444 479
+ 443 480
+ 442 481
* 1 206
+ 483 54
+ 465 484
+ 464 485
+ 463 486
+ 199 487
+ 482 488
+ 477 447
+ 445 490
+ 444 491
+ 443 492
+ 442 493
= 489 494
+ 51 482
+ 55 488
+ 496 497
+ 55 494
= 498 499
imp 495 500
imp 476 501
* 54 228
+ 503 446
+ 477 504
+ 445 505
+ 444 506
+ 443 507
* 1 228
+ 509 54
+ 483 510
+ 465 511
+ 464 512
+ 463 513
+ 508 514
= 515 8
+ 51 508
+ 55 514
+ 517 518
+ 55 8
= 519 520
imp 516 521
imp 476 522
all 523
= 475 20
* 54 268
+ 526 446
+ 503 527
+ 477 528
+ 445 529
+ 444 530
* 1 268
+ 532 54
+ 509 533
+ 483 534
+ 465 535
+ 464 536
+ 531 537
= 538 8
+ 51 531
+ 55 537
+ 540 541
= 542 217
imp 539 543
imp 525 544
all 545
all 546
* 54 281
+ 548 446
+ 526 549
+ 503 550
+ 477 551
+ 445 552
+ 553 96
= 554 8
+ 51 553
+ 55 96
+ 556 557
= 558 217
imp 555 559
imp 525 560
all 561
all 562
all 563
+ 51 111
+ 565 557
= 566 217
imp 211 567
imp 525 568
all 569
all 570
all 571
all 572
+ 1 207
= 574 20
+ 565 215
= 576 217
imp 211 577
imp 575 578
all 579
all 580
all 581
all 582
all 583
spec 226 1 261
spec 584 54 585
spec 573 460 586
spec 564 470 587
spec 547 54 588
spec 524 452 589
spec 502 0 590
spec 6 54 261
mp 476 591 592
+ 459 469
= 594 451
+ 54 1
= 596 54
+ 481 487
= 598 493
+ 55 481
+ 51 487
+ 600 601
+ 55 493
= 602 603
imp 599 604
imp 597 605
+ 507 513
= 607 8
+ 55 507
+ 51 513
+ 609 610
= 611 520
imp 608 612
imp 597 613
all 614
= 596 20
+ 530 536
= 617 8
+ 55 530
+ 51 536
+ 619 620
= 621 217
imp 618 622
imp 616 623
all 624
all 625
+ 552 96
= 627 8
+ 55 552
+ 51 96
+ 629 630
= 631 217
imp 628 632
imp 616 633
all 634
all 635
all 636
+ 55 111
+ 638 630
= 639 217
imp 211 640
imp 616 641
all 642
all 643
all 644
all 645
+ 54 207
= 647 20
+ 638 215
= 649 217
imp 211 650
imp 648 651
all 652
all 653
all 654
all 655
all 656
spec 226 54 261
spec 657 1 658
spec 646 459 659
spec 637 469 660
spec 626 54 661
spec 615 451 662
spec 606 8 663
spec 3 54 261
mp 597 664 665
+ 458 468
= 667 450
+ 480 486
= 669 492
+ 55 480
+ 51 486
+ 671 672
+ 55 492
= 673 674
imp 670 675
imp 597 676
+ 506 512
= 678 8
+ 55 506
+ 51 512
+ 680 681
= 682 520
imp 679 683
imp 597 684
all 685
+ 529 535
= 687 8
+ 55 529
+ 51 535
+ 689 690
= 691 217
imp 688 692
imp 616 693
all 694
all 695
+ 551 96
= 697 8
+ 55 551
+ 699 630
= 700 217
imp 698 701
imp 616 702
all 703
all 704
all 705
spec 646 458 659
spec 706 468 707
spec 696 54 708
spec 686 450 709
spec 677 20 710
mp 597 711 665
+ 457 467
= 713 449
+ 479 485
= 715 491
+ 55 479
+ 51 485
+ 717 718
+ 55 491
= 719 720
imp 716 721
imp 597 722
+ 505 511
= 724 8
+ 55 505
+ 51 511
+ 726 727
= 728 520
imp 725 729
imp 597 730
all 731
+ 528 534
= 733 8
+ 55 528
+ 51 534
+ 735 736
= 737 217
imp 734 738
imp 616 739
all 740
all 741
+ 550 96
= 743 8
+ 55 550
+ 745 630
= 746 217
imp 744 747
imp 616 748
all 749
all 750
all 751
spec 646 457 659
spec 752 467 753
spec 742 54 754
spec 732 449 755
spec 723 96 756
mp 597 757 665
+ 456 466
= 759 448
+ 478 484
= 761 490
+ 55 478
+ 51 484
+ 763 764
+ 55 490
= 765 766
imp 762 767
imp 597 768
+ 504 510
= 770 8
+ 55 504
+ 51 510
+ 772 773
= 774 520
imp 771 775
imp 597 776
all 777
+ 527 533
= 779 8
+ 55 527
+ 51 533
+ 781 782
= 783 217
imp 780 784
imp 616 785
all 786
all 787
+ 549 96
= 789 8
+ 55 549
+ 791 630
= 792 217
imp 790 793
imp 616 794
all 795
all 796
all 797
spec 646 456 659
spec 798 466 799
spec 788 54 800
spec 778 448 801
spec 769 111 802
mp 597 803 665
+ 446 54
= 805 447
+ 55 446
+ 51 54
+ 807 808
+ 55 447
= 809 810
imp 806 811
imp 597 812
= 805 8
= 809 520
imp 814 815
imp 597 816
all 817
= 809 217
imp 814 819
imp 616 820
all 821
all 822
+ 446 96
= 824 8
+ 807 630
= 826 217
imp 825 827
imp 616 828
all 829
all 830
all 831
spec 646 446 659
spec 832 54 833
spec 823 54 834
spec 818 447 835
spec 813 207 836
mp 597 837 665
= 805 0
+ 446 1
s 840
= 841 147
spec 3 446 261
refl 841
law 844
subst 842 840 446 843 845
addS 446 1
law 847
subst 839 841 447 846 848
mp 806 838 849
mp 760 804 850
mp 714 758 851
mp 668 712 852
mp 595 666 853
mp 474 593 854
= 147 471
= 430 461
+ 462 482
= 372 858
= 9 0
+ 858 0
= 373 861
imp 860 862
imp 859 863
= 392 8
= 130 0
= 393 11
imp 866 867
imp 865 868
all 869
+ 269 353
+ 871 228
+ 872 206
= 873 8
+ 873 20
= 875 11
imp 187 876
imp 874 877
all 878
all 879
spec 194 430 261
spec 880 147 881
spec 870 461 882
spec 864 471 883
= 372 0
+ 463 457
+ 442 886
+ 441 887
+ 51 888
+ 465 1
+ 464 890
+ 443 891
+ 199 892
+ 462 893
+ 51 894
+ 889 895
+ 888 894
= 897 460
+ 1 1
= 899 1
+ 464 479
+ 443 901
+ 442 902
+ 483 1
+ 465 904
+ 444 905
+ 463 906
+ 199 907
+ 903 908
= 909 482
+ 51 903
+ 51 908
+ 911 912
= 913 496
imp 910 914
imp 900 915
+ 465 505
+ 444 917
+ 443 918
+ 509 1
+ 483 920
+ 445 921
+ 464 922
+ 463 923
+ 919 924
= 925 8
+ 51 919
+ 51 924
+ 927 928
+ 51 8
= 929 930
imp 926 931
imp 900 932
all 933
= 899 20
+ 483 528
+ 445 936
+ 444 937
+ 532 1
+ 509 939
+ 477 940
+ 465 941
+ 464 942
+ 938 943
= 944 8
+ 51 938
+ 51 943
+ 946 947
= 948 217
imp 945 949
imp 935 950
all 951
all 952
+ 509 550
+ 477 954
+ 445 955
+ 956 96
= 957 8
+ 51 956
+ 959 630
= 960 217
imp 958 961
imp 935 962
all 963
all 964
all 965
+ 565 630
= 967 217
imp 211 968
imp 935 969
all 970
all 971
all 972
all 973
spec 584 1 585
spec 974 888 975
spec 966 894 976
spec 953 1 977
spec 934 460 978
spec 916 0 979
spec 3 1 261
mp 900 980 981
+ 887 893
= 983 459
+ 902 907
= 985 481
+ 55 902
+ 51 907
+ 987 988
= 989 600
imp 986 990
imp 597 991
+ 918 923
= 993 8
+ 55 918
+ 51 923
+ 995 996
= 997 520
imp 994 998
imp 597 999
all 1000
+ 937 942
= 1002 8
+ 55 937
+ 51 942
+ 1004 1005
= 1006 217
imp 1003 1007
imp 616 1008
all 1009
all 1010
+ 955 96
= 1012 8
+ 55 955
+ 1014 630
= 1015 217
imp 1013 1016
imp 616 1017
all 1018
all 1019
all 1020
spec 646 887 659
spec 1021 893 1022
spec 1011 54 1023
spec 1001 459 1024
spec 992 8 1025
mp 597 1026 665
+ 886 892
= 1028 458
+ 901 906
= 1030 480
+ 55 901
+ 51 906
+ 1032 1033
= 1034 671
imp 1031 1035
imp 597 1036
+ 917 922
= 1038 8
+ 55 917
+ 51 922
+ 1040 1041
= 1042 520
imp 1039 1043
imp 597 1044
all 1045
+ 936 941
= 1047 8
+ 55 936
+ 51 941
+ 1049 1050
= 1051 217
imp 1048 1052
imp 616 1053
all 1054
all 1055
+ 954 96
= 1057 8
+ 55 954
+ 1059 630
= 1060 217
imp 1058 1061
imp 616 1062
all 1063
all 1064
all 1065
spec 646 886 659
spec 1066 892 1067
spec 1056 54 1068
spec 1046 458 1069
spec 1037 20 1070
mp 597 1071 665
+ 457 891
= 1073 457
+ 479 905
= 1075 479
+ 51 479
+ 55 905
+ 1077 1078
= 1079 717
imp 1076 1080
imp 476 1081
+ 505 921
= 1083 8
+ 51 505
+ 55 921
+ 1085 1086
= 1087 520
imp 1084 1088
imp 476 1089
all 1090
+ 528 940
= 1092 8
+ 51 528
+ 55 940
+ 1094 1095
= 1096 217
imp 1093 1097
imp 525 1098
all 1099
all 1100
+ 51 550
+ 1102 557
= 1103 217
imp 744 1104
imp 525 1105
all 1106
all 1107
all 1108
spec 573 457 586
spec 1109 891 1110
spec 1101 54 1111
spec 1091 457 1112
spec 1082 96 1113
mp 476 1114 592
+ 456 890
= 1116 456
+ 478 904
= 1118 478
+ 51 904
+ 763 1120
= 1121 763
imp 1119 1122
imp 597 1123
+ 504 920
= 1125 8
+ 51 920
+ 772 1127
= 1128 520
imp 1126 1129
imp 597 1130
all 1131
+ 527 939
= 1133 8
+ 51 939
+ 781 1135
= 1136 217
imp 1134 1137
imp 616 1138
all 1139
all 1140
spec 798 890 799
spec 1141 54 1142
spec 1132 456 1143
spec 1124 111 1144
mp 597 1145 665
= 840 446
+ 51 1
+ 807 1148
= 1149 807
imp 1147 1150
imp 597 1151
= 840 8
= 1149 520
imp 1153 1154
imp 597 1155
all 1156
= 1149 217
imp 1153 1158
imp 616 1159
all 1160
all 1161
spec 832 1 833
spec 1162 54 1163
spec 1157 446 1164
spec 1152 207 1165
mp 597 1166 665
mp 1147 1167 843
mp 1117 1146 1168
mp 1074 1115 1169
mp 1029 1072 1170
mp 984 1027 1171
mp 898 982 1172
= 96 895
= 429 889
+ 462 903
= 371 1176
= 111 0
+ 1176 0
= 372 1179
imp 1178 1180
imp 1177 1181
= 391 8
= 207 0
= 392 11
imp 1184 1185
imp 1183 1186
all 1187
= 872 8
+ 872 20
= 1190 11
imp 187 1191
imp 1189 1192
all 1193
all 1194
spec 194 429 261
spec 1195 96 1196
spec 1188 889 1197
spec 1182 895 1198
= 371 0
+ 464 456
+ 463 1201
+ 442 1202
+ 441 1203
+ 51 1204
+ 444 890
+ 463 1206
+ 199 1207
+ 462 1208
+ 51 1209
+ 1205 1210
+ 1204 1209
= 1212 888
+ 465 478
+ 464 1214
+ 443 1215
+ 442 1216
+ 445 904
+ 464 1218
+ 463 1219
+ 199 1220
+ 1217 1221
= 1222 903
+ 51 1217
+ 51 1221
+ 1224 1225
= 1226 911
imp 1223 1227
imp 900 1228
+ 483 504
+ 465 1230
+ 444 1231
+ 443 1232
+ 477 920
+ 465 1234
+ 464 1235
+ 463 1236
+ 1233 1237
= 1238 8
+ 51 1233
+ 51 1237
+ 1240 1241
= 1242 930
imp 1239 1243
imp 900 1244
all 1245
+ 509 527
+ 483 1247
+ 445 1248
+ 444 1249
+ 503 939
+ 483 1251
+ 465 1252
+ 464 1253
+ 1250 1254
= 1255 8
+ 51 1250
+ 51 1254
+ 1257 1258
= 1259 217
imp 1256 1260
imp 935 1261
all 1262
all 1263
+ 532 549
+ 509 1265
+ 477 1266
+ 445 1267
+ 1268 96
= 1269 8
+ 51 1268
+ 1271 630
= 1272 217
imp 1270 1273
imp 935 1274
all 1275
all 1276
all 1277
spec 974 1204 975
spec 1278 1209 1279
spec 1264 1 1280
spec 1246 888 1281
spec 1229 0 1282
mp 900 1283 981
+ 1203 1208
= 1285 887
+ 1216 1220
= 1287 902
+ 55 1216
+ 51 1220
+ 1289 1290
= 1291 987
imp 1288 1292
imp 597 1293
+ 1232 1236
= 1295 8
+ 55 1232
+ 51 1236
+ 1297 1298
= 1299 520
imp 1296 1300
imp 597 1301
all 1302
+ 1249 1253
= 1304 8
+ 55 1249
+ 51 1253
+ 1306 1307
= 1308 217
imp 1305 1309
imp 616 1310
all 1311
all 1312
+ 1267 96
= 1314 8
+ 55 1267
+ 1316 630
= 1317 217
imp 1315 1318
imp 616 1319
all 1320
all 1321
all 1322
spec 646 1203 659
spec 1323 1208 1324
spec 1313 54 1325
spec 1303 887 1326
spec 1294 8 1327
mp 597 1328 665
+ 1202 1207
= 1330 886
+ 1215 1219
= 1332 901
+ 55 1215
+ 51 1219
+ 1334 1335
= 1336 1032
imp 1333 1337
imp 597 1338
+ 1231 1235
= 1340 8
+ 55 1231
+ 51 1235
+ 1342 1343
= 1344 520
imp 1341 1345
imp 597 1346
all 1347
+ 1248 1252
= 1349 8
+ 55 1248
+ 51 1252
+ 1351 1352
= 1353 217
imp 1350 1354
imp 616 1355
all 1356
all 1357
+ 1266 96
= 1359 8
+ 55 1266
+ 1361 630
= 1362 217
imp 1360 1363
imp 616 1364
all 1365
all 1366
all 1367
spec 646 1202 659
spec 1368 1207 1369
spec 1358 54 1370
spec 1348 886 1371
spec 1339 20 1372
mp 597 1373 665
+ 1201 1206
= 1375 457
+ 1214 1218
= 1377 479
+ 51 1214
+ 51 1218
+ 1379 1380
= 1381 1077
imp 1378 1382
imp 900 1383
+ 1230 1234
= 1385 8
+ 51 1230
+ 51 1234
+ 1387 1388
= 1389 930
imp 1386 1390
imp 900 1391
all 1392
+ 1247 1251
= 1394 8
+ 51 1247
+ 51 1251
+ 1396 1397
= 1398 217
imp 1395 1399
imp 935 1400
all 1401
all 1402
+ 1265 96
= 1404 8
+ 51 1265
+ 1406 630
= 1407 217
imp 1405 1408
imp 935 1409
all 1410
all 1411
all 1412
spec 974 1201 975
spec 1413 1206 1414
spec 1403 1 1415
spec 1393 457 1416
spec 1384 96 1417
mp 900 1418 981
+ 51 478
+ 55 904
+ 1420 1421
= 1422 763
imp 1119 1423
imp 476 1424
+ 51 504
+ 55 920
+ 1426 1427
= 1428 520
imp 1126 1429
imp 476 1430
all 1431
+ 51 527
+ 55 939
+ 1433 1434
= 1435 217
imp 1134 1436
imp 525 1437
all 1438
all 1439
+ 51 549
+ 1441 557
= 1442 217
imp 790 1443
imp 525 1444
all 1445
all 1446
all 1447
spec 573 456 586
spec 1448 890 1449
spec 1440 54 1450
spec 1432 456 1451
spec 1425 111 1452
mp 476 1453 592
mp 1117 1454 1168
mp 1376 1419 1455
mp 1331 1374 1456
mp 1286 1329 1457
mp 1213 1284 1458
= 111 1210
= 428 1205
+ 462 1217
= 370 1462
+ 1462 0
= 371 1464
imp 1184 1465
imp 1463 1466
= 390 8
= 206 0
= 391 11
imp 1469 1470
imp 1468 1471
all 1472
= 871 8
+ 871 20
= 1475 11
imp 187 1476
imp 1474 1477
all 1478
all 1479
spec 194 428 261
spec 1480 111 1481
spec 1473 1205 1482
spec 1467 1210 1483
= 370 0
+ 445 54
+ 464 1486
+ 463 1487
+ 199 1488
+ 462 1489
+ 51 1490
+ 442 468
+ 441 1492
+ 51 1493
+ 1491 1494
+ 1490 1493
= 1496 1204
+ 477 54
+ 465 1498
+ 464 1499
+ 463 1500
+ 199 1501
+ 443 486
+ 442 1503
+ 1502 1504
= 1505 1217
+ 51 1502
+ 51 1504
+ 1507 1508
= 1509 1224
imp 1506 1510
imp 900 1511
+ 503 54
+ 483 1513
+ 465 1514
+ 464 1515
+ 463 1516
+ 444 512
+ 443 1518
+ 1517 1519
= 1520 8
+ 51 1517
+ 51 1519
+ 1522 1523
= 1524 930
imp 1521 1525
imp 900 1526
all 1527
+ 526 54
+ 509 1529
+ 483 1530
+ 465 1531
+ 464 1532
+ 445 535
+ 444 1534
+ 1533 1535
= 1536 8
+ 51 1533
+ 51 1535
+ 1538 1539
= 1540 217
imp 1537 1541
imp 935 1542
all 1543
all 1544
+ 548 54
+ 532 1546
+ 509 1547
+ 483 1548
+ 465 1549
+ 1550 96
= 1551 8
+ 51 1550
+ 1553 630
= 1554 217
imp 1552 1555
imp 935 1556
all 1557
all 1558
all 1559
spec 974 1490 975
spec 1560 1493 1561
spec 1545 1 1562
spec 1528 1204 1563
spec 1512 0 1564
mp 900 1565 981
+ 1489 1492
= 1567 1203
+ 1501 1503
= 1569 1216
+ 51 1501
+ 55 1503
+ 1571 1572
= 1573 1289
imp 1570 1574
imp 476 1575
+ 1516 1518
= 1577 8
+ 51 1516
+ 55 1518
+ 1579 1580
= 1581 520
imp 1578 1582
imp 476 1583
all 1584
+ 1532 1534
= 1586 8
+ 51 1532
+ 55 1534
+ 1588 1589
= 1590 217
imp 1587 1591
imp 525 1592
all 1593
all 1594
+ 1549 96
= 1596 8
+ 51 1549
+ 1598 557
= 1599 217
imp 1597 1600
imp 525 1601
all 1602
all 1603
all 1604
spec 573 1489 586
spec 1605 1492 1606
spec 1595 54 1607
spec 1585 1203 1608
spec 1576 8 1609
mp 476 1610 592
+ 1488 468
= 1612 1202
+ 1500 486
= 1614 1215
+ 51 1500
+ 55 486
+ 1616 1617
= 1618 1334
imp 1615 1619
imp 476 1620
+ 1515 512
= 1622 8
+ 51 1515
+ 55 512
+ 1624 1625
= 1626 520
imp 1623 1627
imp 476 1628
all 1629
+ 1531 535
= 1631 8
+ 51 1531
+ 55 535
+ 1633 1634
= 1635 217
imp 1632 1636
imp 525 1637
all 1638
all 1639
+ 1548 96
= 1641 8
+ 51 1548
+ 1643 557
= 1644 217
imp 1642 1645
imp 525 1646
all 1647
all 1648
all 1649
spec 573 1488 586
spec 1650 468 1651
spec 1640 54 1652
spec 1630 1202 1653
spec 1621 20 1654
mp 476 1655 592
+ 1487 467
= 1657 1201
+ 1499 485
= 1659 1214
+ 51 1499
+ 1661 718
= 1662 1379
imp 1660 1663
imp 900 1664
+ 1514 511
= 1666 8
+ 51 1514
+ 1668 727
= 1669 930
imp 1667 1670
imp 900 1671
all 1672
+ 1530 534
= 1674 8
+ 51 1530
+ 1676 736
= 1677 217
imp 1675 1678
imp 935 1679
all 1680
all 1681
+ 1547 96
= 1683 8
+ 51 1547
+ 1685 630
= 1686 217
imp 1684 1687
imp 935 1688
all 1689
all 1690
all 1691
spec 974 1487 975
spec 1692 467 1693
spec 1682 1 1694
spec 1673 1201 1695
spec 1665 96 1696
mp 900 1697 981
+ 1486 466
= 1699 456
+ 1498 484
= 1701 478
+ 51 1498
+ 1703 764
= 1704 1420
imp 1702 1705
imp 900 1706
+ 1513 510
= 1708 8
+ 51 1513
+ 1710 773
= 1711 930
imp 1709 1712
imp 900 1713
all 1714
+ 1529 533
= 1716 8
+ 51 1529
+ 1718 782
= 1719 217
imp 1717 1720
imp 935 1721
all 1722
all 1723
+ 1546 96
= 1725 8
+ 51 1546
+ 1727 630
= 1728 217
imp 1726 1729
imp 935 1730
all 1731
all 1732
all 1733
spec 974 1486 975
spec 1734 466 1735
spec 1724 1 1736
spec 1715 456 1737
spec 1707 111 1738
mp 900 1739 981
+ 54 54
= 1741 446
+ 55 54
+ 1743 808
= 1744 807
imp 1742 1745
imp 597 1746
= 1741 8
= 1744 520
imp 1748 1749
imp 597 1750
all 1751
= 1744 217
imp 1748 1753
imp 616 1754
all 1755
all 1756
+ 54 96
= 1758 8
+ 1743 630
= 1760 217
imp 1759 1761
imp 616 1762
all 1763
all 1764
all 1765
spec 646 54 659
spec 1766 54 1767
spec 1757 54 1768
spec 1752 446 1769
spec 1747 207 1770
mp 597 1771 665
= 1741 0
s 596
= 1774 147
refl 1774
law 1776
subst 1775 596 54 665 1777
addS 54 1
law 1779
subst 1773 1774 446 1778 1780
mp 1742 1772 1781
mp 1700 1740 1782
mp 1658 1698 1783
mp 1613 1656 1784
mp 1568 1611 1785
mp 1497 1566 1786
= 262 1494
= 245 1491
+ 462 1502
= 266 1790
= 272 0
+ 1790 0
= 370 1793
imp 1792 1794
imp 1791 1795
= 229 8
= 320 0
= 390 11
imp 1798 1799
imp 1797 1800
all 1801
= 269 8
+ 269 20
= 1804 11
imp 187 1805
imp 1803 1806
all 1807
all 1808
spec 194 245 261
spec 1809 262 1810
spec 1802 1491 1811
spec 1796 1494 1812
= 266 0
+ 54 206
= 1815 0
+ 51 470
+ 445 1
+ 464 1818
+ 463 1819
+ 199 1820
+ 462 1821
+ 51 1822
+ 1817 1823
+ 470 1822
= 1825 1490
+ 477 1
+ 465 1827
+ 464 1828
+ 463 1829
+ 199 1830
+ 488 1831
= 1832 1502
+ 51 488
+ 51 1831
+ 1834 1835
= 1836 1507
imp 1833 1837
imp 900 1838
+ 503 1
+ 483 1840
+ 465 1841
+ 464 1842
+ 463 1843
+ 514 1844
= 1845 8
+ 51 514
+ 51 1844
+ 1847 1848
= 1849 930
imp 1846 1850
imp 900 1851
all 1852
+ 526 1
+ 509 1854
+ 483 1855
+ 465 1856
+ 464 1857
+ 537 1858
= 1859 8
+ 51 537
+ 51 1858
+ 1861 1862
= 1863 217
imp 1860 1864
imp 935 1865
all 1866
all 1867
* 1 281
+ 1869 54
+ 532 1870
+ 509 1871
+ 483 1872
+ 465 1873
+ 1874 96
= 1875 8
+ 51 1874
+ 1877 630
= 1878 217
imp 1876 1879
imp 935 1880
all 1881
all 1882
all 1883
spec 974 470 975
spec 1884 1822 1885
spec 1868 1 1886
spec 1853 1490 1887
spec 1839 0 1888
mp 900 1889 981
+ 469 1821
= 1891 1489
+ 487 1830
= 1893 1501
+ 51 1830
+ 601 1895
= 1896 1571
imp 1894 1897
imp 900 1898
+ 513 1843
= 1900 8
+ 51 1843
+ 610 1902
= 1903 930
imp 1901 1904
imp 900 1905
all 1906
+ 536 1857
= 1908 8
+ 51 1857
+ 620 1910
= 1911 217
imp 1909 1912
imp 935 1913
all 1914
all 1915
+ 1873 96
= 1917 8
+ 51 1873
+ 1919 630
= 1920 217
imp 1918 1921
imp 935 1922
all 1923
all 1924
all 1925
spec 974 469 975
spec 1926 1821 1927
spec 1916 1 1928
spec 1907 1489 1929
spec 1899 8 1930
mp 900 1931 981
+ 468 1820
= 1933 1488
+ 486 1829
= 1935 1500
+ 51 1829
+ 672 1937
= 1938 1616
imp 1936 1939
imp 900 1940
+ 512 1842
= 1942 8
+ 51 1842
+ 681 1944
= 1945 930
imp 1943 1946
imp 900 1947
all 1948
+ 535 1856
= 1950 8
+ 51 1856
+ 690 1952
= 1953 217
imp 1951 1954
imp 935 1955
all 1956
all 1957
+ 1872 96
= 1959 8
+ 51 1872
+ 1961 630
= 1962 217
imp 1960 1963
imp 935 1964
all 1965
all 1966
all 1967
spec 974 468 975
spec 1968 1820 1969
spec 1958 1 1970
spec 1949 1488 1971
spec 1941 20 1972
mp 900 1973 981
+ 467 1819
= 1975 1487
+ 485 1828
= 1977 1499
+ 51 1828
+ 718 1979
= 1980 1661
imp 1978 1981
imp 900 1982
+ 511 1841
= 1984 8
+ 51 1841
+ 727 1986
= 1987 930
imp 1985 1988
imp 900 1989
all 1990
+ 534 1855
= 1992 8
+ 51 1855
+ 736 1994
= 1995 217
imp 1993 1996
imp 935 1997
all 1998
all 1999
+ 1871 96
= 2001 8
+ 51 1871
+ 2003 630
= 2004 217
imp 2002 2005
imp 935 2006
all 2007
all 2008
all 2009
spec 974 467 975
spec 2010 1819 2011
spec 2000 1 2012
spec 1991 1487 2013
spec 1983 96 2014
mp 900 2015 981
+ 466 1818
= 2017 1486
+ 484 1827
= 2019 1498
+ 51 1827
+ 764 2021
= 2022 1703
imp 2020 2023
imp 900 2024
+ 510 1840
= 2026 8
+ 51 1840
+ 773 2028
= 2029 930
imp 2027 2030
imp 900 2031
all 2032
+ 533 1854
= 2034 8
+ 51 1854
+ 782 2036
= 2037 217
imp 2035 2038
imp 935 2039
all 2040
all 2041
+ 1870 96
= 2043 8
+ 51 1870
+ 2045 630
= 2046 217
imp 2044 2047
imp 935 2048
all 2049
all 2050
all 2051
spec 974 466 975
spec 2052 1818 2053
spec 2042 1 2054
spec 2033 1486 2055
spec 2025 111 2056
mp 900 2057 981
+ 55 1
+ 808 2059
= 2060 1743
imp 597 2061
imp 476 2062
= 596 8
= 2060 520
imp 2064 2065
imp 476 2066
all 2067
= 2060 217
imp 2064 2069
imp 525 2070
all 2071
all 2072
+ 808 557
= 2074 217
imp 1759 2075
imp 525 2076
all 2077
all 2078
all 2079
spec 573 54 586
spec 2080 1 2081
spec 2073 54 2082
spec 2068 54 2083
spec 2063 207 2084
mp 476 2085 592
mp 597 2086 665
mp 2018 2058 2087
mp 1976 2016 2088
mp 1934 1974 2089
mp 1892 1932 2090
mp 1826 1890 2091
= 207 1823
= 54 1817
+ 462 488
= 54 2095
+ 2095 0
= 1815 2097
imp 1469 2098
imp 2096 2099
= 54 8
= 228 0
+ 54 228
= 2103 11
imp 2102 2104
imp 2101 2105
all 2106
+ 54 20
= 2108 11
imp 187 2109
imp 2101 2110
all 2111
all 2112
spec 194 54 261
spec 2113 207 2114
spec 2107 1817 2115
spec 2100 1823 2116
= 54 470
= 54 0
+ 462 0
= 54 2120
imp 2119 2121
spec 204 0 261
spec 203 54 2123
spec 2122 470 2124
= 54 469
= 54 200
imp 2119 2127
+ 463 0
= 8 2129
imp 88 2130
all 2131
spec 204 8 261
spec 2132 54 2133
spec 2128 469 2134
= 54 468
= 54 2129
imp 2119 2137
+ 464 0
= 8 2139
imp 88 2140
all 2141
spec 204 20 261
spec 2142 54 2143
spec 2138 468 2144
= 54 467
= 54 2139
imp 2119 2147
+ 465 0
= 8 2149
imp 88 2150
all 2151
spec 204 96 261
spec 2152 54 2153
spec 2148 467 2154
= 54 466
= 54 2149
imp 2119 2157
+ 483 0
= 8 2159
imp 88 2160
all 2161
spec 204 111 261
spec 2162 54 2163
spec 2158 466 2164
= 54 54
= 54 2159
imp 2119 2167
+ 509 0
= 8 2169
imp 88 2170
all 2171
spec 204 207 261
spec 2172 54 2173
spec 2168 54 2174
refl 54
law 2176
mp 2166 2175 2177
mp 2156 2165 2178
mp 2146 2155 2179
mp 2136 2145 2180
mp 2126 2135 2181
mp 2118 2125 2182
mp 2094 2117 2183
+ 462 1831
= 0 2185
= 2185 0
spec 6 207 261
+ 1 1822
+ 1 1831
= 2190 5
= 1831 0
+ 1 1821
+ 1 1830
= 2194 5
= 1830 0
+ 1 1820
+ 1 1829
= 2198 5
= 1829 0
+ 1 1819
+ 1 1828
= 2202 5
= 1828 0
+ 1 1818
+ 1 1827
= 2206 5
= 1827 0
+ 207 1
add0 207
law 2210
= 1827 2
spec 56 207 261
refl 1818
law 2214
subst 2212 445 207 2213 2215
subst 2208 2209 207 2211 2216
refl 2205
law 2218
subst 2207 1818 207 2217 2219
+ 0 1827
= 1828 2221
spec 52 111 261
refl 1819
law 2224
subst 2222 464 1 2223 2225
subst 2204 2205 574 2220 2226
subst 2204 574 207 2188 2227
refl 2201
law 2229
subst 2203 1819 207 2228 2230
+ 0 1828
= 1829 2232
spec 52 96 261
refl 1820
law 2235
subst 2233 463 1 2234 2236
subst 2200 2201 574 2231 2237
subst 2200 574 207 2188 2238
refl 2197
law 2240
subst 2199 1820 207 2239 2241
+ 0 1829
= 1830 2243
spec 52 20 261
refl 1821
law 2246
subst 2244 199 1 2245 2247
subst 2196 2197 574 2242 2248
subst 2196 574 207 2188 2249
refl 2193
law 2251
subst 2195 1821 207 2250 2252
+ 0 1830
= 1831 2254
spec 52 8 261
refl 1822
law 2257
subst 2255 462 1 2256 2258
subst 2192 2193 574 2253 2259
subst 2192 574 207 2188 2260
refl 2189
law 2262
subst 2191 1822 207 2261 2263
+ 0 1831
= 2185 2265
spec 52 0 261
refl 1823
law 2268
subst 2266 51 1 2267 2269
subst 2187 2189 574 2264 2270
subst 2187 574 207 2188 2271
subst 2186 1823 207 2272 2269
mp 2093 2184 2273
subst 1816 1824 1491 2092 2274
spec 197 207 261
subst 1814 647 1491 2275 2276
mp 1789 1813 2277
+ 462 1492
+ 51 2279
+ 463 891
+ 199 2281
+ 441 2282
+ 51 2283
+ 2280 2284
+ 2279 2283
= 2286 1493
+ 199 1503
+ 464 905
+ 463 2289
+ 442 2290
+ 2288 2291
= 2292 1504
+ 51 2288
+ 51 2291
+ 2294 2295
= 2296 1508
imp 2293 2297
imp 900 2298
+ 463 1518
+ 465 921
+ 464 2301
+ 443 2302
+ 2300 2303
= 2304 8
+ 51 2300
+ 51 2303
+ 2306 2307
= 2308 930
imp 2305 2309
imp 900 2310
all 2311
+ 464 1534
+ 483 940
+ 465 2314
+ 444 2315
+ 2313 2316
= 2317 8
+ 51 2313
+ 51 2316
+ 2319 2320
= 2321 217
imp 2318 2322
imp 935 2323
all 2324
all 2325
+ 477 1872
+ 465 2327
+ 2328 96
= 2329 8
+ 51 2328
+ 2331 630
= 2332 217
imp 2330 2333
imp 935 2334
all 2335
all 2336
all 2337
spec 974 2279 975
spec 2338 2283 2339
spec 2326 1 2340
spec 2312 1493 2341
spec 2299 0 2342
mp 900 2343 981
+ 1492 2282
= 2345 1492
+ 1503 2290
= 2347 1503
+ 51 1503
+ 55 2290
+ 2349 2350
= 2351 1572
imp 2348 2352
imp 476 2353
+ 1518 2302
= 2355 8
+ 51 1518
+ 55 2302
+ 2357 2358
= 2359 520
imp 2356 2360
imp 476 2361
all 2362
+ 1534 2315
= 2364 8
+ 51 1534
+ 55 2315
+ 2366 2367
= 2368 217
imp 2365 2369
imp 525 2370
all 2371
all 2372
+ 2327 96
= 2374 8
+ 51 2327
+ 2376 557
= 2377 217
imp 2375 2378
imp 525 2379
all 2380
all 2381
all 2382
spec 573 1492 586
spec 2383 2282 2384
spec 2373 54 2385
spec 2363 1492 2386
spec 2354 8 2387
mp 476 2388 592
+ 468 2281
= 2390 468
+ 486 2289
= 2392 486
+ 51 2289
+ 1617 2394
= 2395 1617
imp 2393 2396
imp 597 2397
+ 512 2301
= 2399 8
+ 51 2301
+ 1625 2401
= 2402 520
imp 2400 2403
imp 597 2404
all 2405
+ 535 2314
= 2407 8
+ 51 2314
+ 1634 2409
= 2410 217
imp 2408 2411
imp 616 2412
all 2413
all 2414
+ 55 1872
+ 2416 630
= 2417 217
imp 1960 2418
imp 616 2419
all 2420
all 2421
all 2422
spec 646 468 659
spec 2423 2281 2424
spec 2415 54 2425
spec 2406 468 2426
spec 2398 20 2427
mp 597 2428 665
+ 467 891
= 2430 467
+ 485 905
= 2432 485
+ 51 905
+ 718 2434
= 2435 718
imp 2433 2436
imp 900 2437
+ 511 921
= 2439 8
+ 51 921
+ 727 2441
= 2442 930
imp 2440 2443
imp 900 2444
all 2445
+ 534 940
= 2447 8
+ 51 940
+ 736 2449
= 2450 217
imp 2448 2451
imp 935 2452
all 2453
all 2454
spec 2010 891 2011
spec 2455 1 2456
spec 2446 467 2457
spec 2438 96 2458
mp 900 2459 981
+ 466 890
= 2461 466
+ 484 904
= 2463 484
+ 764 1120
= 2465 764
imp 2464 2466
imp 900 2467
+ 510 920
= 2469 8
+ 773 1127
= 2471 930
imp 2470 2472
imp 900 2473
all 2474
+ 533 939
= 2476 8
+ 782 1135
= 2478 217
imp 2477 2479
imp 935 2480
all 2481
all 2482
spec 2052 890 2053
spec 2483 1 2484
spec 2475 466 2485
spec 2468 111 2486
mp 900 2487 981
+ 808 1148
= 2489 808
imp 597 2490
imp 900 2491
= 2489 930
imp 2064 2493
imp 900 2494
all 2495
= 2489 217
imp 2064 2497
imp 935 2498
all 2499
all 2500
+ 808 630
= 2502 217
imp 1759 2503
imp 935 2504
all 2505
all 2506
all 2507
spec 974 54 975
spec 2508 1 2509
spec 2501 1 2510
spec 2496 54 2511
spec 2492 207 2512
mp 900 2513 981
mp 597 2514 665
mp 2462 2488 2515
mp 2431 2460 2516
mp 2391 2429 2517
mp 2346 2389 2518
mp 2287 2344 2519
= 8 2284
= 130 2280
+ 462 2288
= 271 2523
+ 2523 0
= 272 2525
imp 187 2526
imp 2524 2527
= 284 8
= 96 0
= 320 11
imp 2530 2531
imp 2529 2532
all 2533
= 245 8
+ 245 20
= 2536 11
imp 187 2537
imp 2535 2538
all 2539
all 2540
spec 194 130 261
spec 2541 8 2542
spec 2534 2280 2543
spec 2528 2284 2544
= 271 0
= 1758 0
+ 442 2281
+ 462 2548
+ 51 2549
+ 1817 2550
+ 470 2549
= 2552 2279
+ 443 2289
+ 199 2554
+ 488 2555
= 2556 2288
+ 51 2555
+ 1834 2558
= 2559 2294
imp 2557 2560
imp 900 2561
+ 444 2301
+ 463 2563
+ 514 2564
= 2565 8
+ 51 2564
+ 1847 2567
= 2568 930
imp 2566 2569
imp 900 2570
all 2571
+ 445 2314
+ 464 2573
+ 537 2574
= 2575 8
+ 51 2574
+ 1861 2577
= 2578 217
imp 2576 2579
imp 935 2580
all 2581
all 2582
spec 1884 2549 1885
spec 2583 1 2584
spec 2572 2279 2585
spec 2562 0 2586
mp 900 2587 981
+ 469 2548
= 2589 1492
+ 487 2554
= 2591 1503
+ 51 2554
+ 601 2593
= 2594 2349
imp 2592 2595
imp 900 2596
+ 513 2563
= 2598 8
+ 51 2563
+ 610 2600
= 2601 930
imp 2599 2602
imp 900 2603
all 2604
+ 536 2573
= 2606 8
+ 51 2573
+ 620 2608
= 2609 217
imp 2607 2610
imp 935 2611
all 2612
all 2613
spec 1926 2548 1927
spec 2614 1 2615
spec 2605 1492 2616
spec 2597 8 2617
mp 900 2618 981
+ 55 2289
+ 672 2620
= 2621 1617
imp 2393 2622
imp 476 2623
+ 55 2301
+ 681 2625
= 2626 520
imp 2400 2627
imp 476 2628
all 2629
+ 55 2314
+ 690 2631
= 2632 217
imp 2408 2633
imp 525 2634
all 2635
all 2636
+ 1961 557
= 2638 217
imp 1960 2639
imp 525 2640
all 2641
all 2642
all 2643
spec 573 468 586
spec 2644 2281 2645
spec 2637 54 2646
spec 2630 468 2647
spec 2624 20 2648
mp 476 2649 592
mp 2391 2650 2517
mp 2590 2619 2651
mp 2553 2588 2652
= 20 2550
= 1758 2097
imp 2530 2655
imp 2096 2656
+ 54 111
= 2658 11
imp 1178 2659
imp 2101 2660
all 2661
spec 2113 20 2114
spec 2662 1817 2663
spec 2657 2550 2664
mp 2094 2665 2183
+ 462 2555
= 0 2667
= 2667 0
+ 1 20
spec 6 20 261
+ 1 2549
+ 1 2555
= 2673 5
= 2555 0
+ 1 2548
+ 1 2554
= 2677 5
= 2554 0
+ 20 1
add0 20
law 2681
+ 20 2281
+ 96 2289
= 2684 97
= 2289 0
add0 1
law 2687
+ 1 891
+ 1 905
= 2690 5
= 905 0
+ 1 890
+ 1 904
= 2694 5
= 904 0
= 904 2
spec 52 207 261
refl 890
law 2699
subst 2697 465 1 2698 2700
subst 2696 899 1 2688 2701
refl 2693
law 2703
subst 2695 890 1 2702 2704
+ 0 904
= 905 2706
refl 891
law 2708
subst 2707 464 1 2223 2709
subst 2692 2693 899 2705 2710
subst 2692 899 1 2688 2711
refl 2689
law 2713
subst 2691 891 1 2712 2714
+ 0 905
= 2289 2716
refl 2281
law 2718
subst 2717 463 1 2234 2719
subst 2686 2689 899 2715 2720
subst 2686 899 1 2688 2721
refl 2683
law 2723
subst 2685 2281 1 2722 2724
+ 0 2289
= 2554 2726
spec 56 20 261
refl 2548
law 2729
subst 2727 442 20 2728 2730
subst 2679 2683 2680 2725 2731
subst 2679 2680 20 2682 2732
refl 2676
law 2734
subst 2678 2548 20 2733 2735
+ 0 2554
= 2555 2737
refl 2549
law 2739
subst 2738 462 1 2256 2740
subst 2675 2676 2670 2736 2741
subst 2675 2670 20 2671 2742
refl 2672
law 2744
subst 2674 2549 20 2743 2745
+ 0 2555
= 2667 2747
refl 2550
law 2749
subst 2748 51 1 2267 2750
subst 2669 2672 2670 2746 2751
subst 2669 2670 20 2671 2752
subst 2668 2550 20 2753 2750
mp 2654 2666 2754
subst 2547 2551 2280 2653 2755
spec 197 20 261
subst 2546 2108 2280 2756 2757
mp 2522 2545 2758
+ 462 2291
= 0 2760
= 2760 0
+ 1 8
spec 6 8 261
+ 1 2283
+ 1 2291
= 2766 5
= 2291 0
+ 8 1
add0 8
law 2770
+ 8 2282
+ 20 2290
= 2773 28
= 2290 0
+ 1 2281
+ 1 2289
= 2777 5
refl 2776
law 2779
subst 2778 2281 1 2722 2780
= 2290 2726
refl 2282
law 2783
subst 2782 199 1 2245 2784
subst 2775 2776 899 2781 2785
subst 2775 899 1 2688 2786
refl 2772
law 2788
subst 2774 2282 1 2787 2789
+ 0 2290
= 2291 2791
spec 56 8 261
refl 2283
law 2794
subst 2792 441 8 2793 2795
subst 2768 2772 2769 2790 2796
subst 2768 2769 8 2771 2797
refl 2765
law 2799
subst 2767 2283 8 2798 2800
+ 0 2291
= 2760 2802
refl 2284
law 2804
subst 2803 51 1 2267 2805
subst 2762 2765 2763 2801 2806
subst 2762 2763 8 2764 2807
subst 2761 2284 8 2808 2805
mp 2521 2759 2809
subst 1792 2285 1494 2520 2810
mp 1788 2278 2811
subst 1485 1495 1205 1787 2812
mp 1461 1484 2813
+ 462 1221
= 0 2815
= 2815 0
+ 1 111
spec 6 111 261
+ 1 1209
+ 1 1221
= 2821 5
= 1221 0
+ 1 1208
+ 1 1220
= 2825 5
= 1220 0
+ 1 1207
+ 1 1219
= 2829 5
= 1219 0
+ 1 1206
+ 1 1218
= 2833 5
= 1218 0
+ 111 1
add0 111
law 2837
+ 111 890
+ 207 904
+ 207 0
= 2840 2841
refl 2839
law 2843
subst 2842 890 1 2702 2844
= 1218 2706
spec 56 111 261
refl 1206
law 2848
subst 2846 444 111 2847 2849
subst 2835 2839 2836 2845 2850
subst 2835 2836 111 2838 2851
refl 2832
law 2853
subst 2834 1206 111 2852 2854
+ 0 1218
= 1219 2856
refl 1207
law 2858
subst 2857 463 1 2234 2859
subst 2831 2832 2818 2855 2860
subst 2831 2818 111 2819 2861
refl 2828
law 2863
subst 2830 1207 111 2862 2864
+ 0 1219
= 1220 2866
refl 1208
law 2868
subst 2867 199 1 2245 2869
subst 2827 2828 2818 2865 2870
subst 2827 2818 111 2819 2871
refl 2824
law 2873
subst 2826 1208 111 2872 2874
+ 0 1220
= 1221 2876
refl 1209
law 2878
subst 2877 462 1 2256 2879
subst 2823 2824 2818 2875 2880
subst 2823 2818 111 2819 2881
refl 2820
law 2883
subst 2822 1209 111 2882 2884
+ 0 1221
= 2815 2886
refl 1210
law 2888
subst 2887 51 1 2267 2889
subst 2817 2820 2818 2885 2890
subst 2817 2818 111 2819 2891
subst 2816 1210 111 2892 2889
mp 1460 2814 2893
subst 1200 1211 889 1459 2894
mp 1175 1199 2895
+ 462 908
= 0 2897
= 2897 0
+ 1 96
spec 6 96 261
+ 1 894
+ 1 908
= 2903 5
= 908 0
+ 1 893
+ 1 907
= 2907 5
= 907 0
+ 1 892
+ 1 906
= 2911 5
= 906 0
+ 96 1
add0 96
law 2915
+ 96 891
+ 111 905
= 2918 112
refl 2917
law 2920
subst 2919 891 1 2712 2921
= 906 2716
spec 56 96 261
refl 892
law 2925
subst 2923 443 96 2924 2926
subst 2913 2917 2914 2922 2927
subst 2913 2914 96 2916 2928
refl 2910
law 2930
subst 2912 892 96 2929 2931
+ 0 906
= 907 2933
refl 893
law 2935
subst 2934 199 1 2245 2936
subst 2909 2910 2900 2932 2937
subst 2909 2900 96 2901 2938
refl 2906
law 2940
subst 2908 893 96 2939 2941
+ 0 907
= 908 2943
refl 894
law 2945
subst 2944 462 1 2256 2946
subst 2905 2906 2900 2942 2947
subst 2905 2900 96 2901 2948
refl 2902
law 2950
subst 2904 894 96 2949 2951
+ 0 908
= 2897 2953
refl 895
law 2955
subst 2954 51 1 2267 2956
subst 2899 2902 2900 2952 2957
subst 2899 2900 96 2901 2958
subst 2898 895 96 2959 2956
mp 1174 2896 2960
subst 885 896 461 1173 2961
mp 857 884 2962
+ 54 8
= 2964 0
+ 462 2282
+ 55 2966
+ 1817 2967
+ 470 2966
= 2969 470
+ 199 2290
+ 488 2971
= 2972 488
+ 55 2971
+ 1834 2974
= 2975 497
imp 2973 2976
imp 476 2977
+ 463 2302
+ 514 2979
= 2980 8
+ 55 2979
+ 1847 2982
= 2983 520
imp 2981 2984
imp 476 2985
all 2986
+ 464 2315
+ 537 2988
= 2989 8
+ 55 2988
+ 1861 2991
= 2992 217
imp 2990 2993
imp 525 2994
all 2995
all 2996
+ 1877 557
= 2998 217
imp 1876 2999
imp 525 3000
all 3001
all 3002
all 3003
spec 573 470 586
spec 3004 2966 3005
spec 2997 54 3006
spec 2987 470 3007
spec 2978 0 3008
mp 476 3009 592
+ 469 2282
= 3011 469
+ 487 2290
= 3013 487
+ 51 2290
+ 601 3015
= 3016 601
imp 3014 3017
imp 900 3018
+ 513 2302
= 3020 8
+ 51 2302
+ 610 3022
= 3023 930
imp 3021 3024
imp 900 3025
all 3026
+ 536 2315
= 3028 8
+ 51 2315
+ 620 3030
= 3031 217
imp 3029 3032
imp 935 3033
all 3034
all 3035
spec 1926 2282 1927
spec 3036 1 3037
spec 3027 469 3038
spec 3019 8 3039
mp 900 3040 981
+ 672 2394
= 3042 672
imp 2393 3043
imp 900 3044
+ 681 2401
= 3046 930
imp 2400 3047
imp 900 3048
all 3049
+ 690 2409
= 3051 217
imp 2408 3052
imp 935 3053
all 3054
all 3055
spec 1968 2281 1969
spec 3056 1 3057
spec 3050 468 3058
spec 3045 20 3059
mp 900 3060 981
mp 2391 3061 2517
mp 3012 3041 3062
mp 2970 3010 3063
= 0 2967
= 2964 2097
imp 88 3066
imp 2096 3067
spec 2113 0 2114
spec 2112 1817 3069
spec 3068 2967 3070
mp 2094 3071 2183
+ 441 2971
= 0 3073
= 3073 0
add0 0
law 3076
+ 0 2966
+ 8 2971
= 3079 11
= 2971 0
+ 1 2282
+ 1 2290
= 3083 5
refl 3082
law 3085
subst 3084 2282 1 2787 3086
= 2971 2791
refl 2966
law 3089
subst 3088 462 1 2256 3090
subst 3081 3082 899 3087 3091
subst 3081 899 1 2688 3092
refl 3078
law 3094
subst 3080 2966 1 3093 3095
+ 0 2971
= 3073 3097
spec 56 0 261
refl 2967
law 3100
subst 3098 55 0 3099 3101
subst 3075 3078 2 3096 3102
subst 3075 2 0 3077 3103
subst 3074 2967 0 3104 3101
mp 3065 3072 3105
subst 2965 2968 471 3064 3106
spec 197 0 261
subst 860 196 471 3107 3108
mp 856 2963 3109
subst 455 472 453 855 3110
refl 431
law 3112
subst 454 431 453 3111 3113
+ 51 2966
+ 453 3115
+ 452 2966
= 3117 452
+ 494 2971
= 3119 494
+ 51 2971
+ 499 3121
= 3122 499
imp 3120 3123
imp 597 3124
+ 503 447
+ 477 3126
+ 445 3127
+ 444 3128
+ 443 3129
+ 3130 2979
= 3131 8
+ 55 3130
+ 51 2979
+ 3133 3134
= 3135 520
imp 3132 3136
imp 597 3137
all 3138
+ 526 447
+ 503 3140
+ 477 3141
+ 445 3142
+ 444 3143
+ 3144 2988
= 3145 8
+ 55 3144
+ 51 2988
+ 3147 3148
= 3149 217
imp 3146 3150
imp 616 3151
all 3152
all 3153
+ 548 447
+ 526 3155
+ 503 3156
+ 477 3157
+ 445 3158
+ 3159 96
= 3160 8
+ 55 3159
+ 3162 630
= 3163 217
imp 3161 3164
imp 616 3165
all 3166
all 3167
all 3168
spec 646 452 659
spec 3169 2966 3170
spec 3154 54 3171
spec 3139 452 3172
spec 3125 0 3173
mp 597 3174 665
+ 451 2282
= 3176 451
+ 493 2290
= 3178 493
+ 603 3015
= 3180 603
imp 3179 3181
imp 597 3182
+ 3129 2302
= 3184 8
+ 55 3129
+ 3186 3022
= 3187 520
imp 3185 3188
imp 597 3189
all 3190
+ 3143 2315
= 3192 8
+ 55 3143
+ 3194 3030
= 3195 217
imp 3193 3196
imp 616 3197
all 3198
all 3199
+ 3158 96
= 3201 8
+ 55 3158
+ 3203 630
= 3204 217
imp 3202 3205
imp 616 3206
all 3207
all 3208
all 3209
spec 646 451 659
spec 3210 2282 3211
spec 3200 54 3212
spec 3191 451 3213
spec 3183 8 3214
mp 597 3215 665
+ 450 2281
= 3217 450
+ 492 2289
= 3219 492
+ 674 2394
= 3221 674
imp 3220 3222
imp 597 3223
+ 3128 2301
= 3225 8
+ 55 3128
+ 3227 2401
= 3228 520
imp 3226 3229
imp 597 3230
all 3231
+ 3142 2314
= 3233 8
+ 55 3142
+ 3235 2409
= 3236 217
imp 3234 3237
imp 616 3238
all 3239
all 3240
+ 3157 96
= 3242 8
+ 55 3157
+ 3244 630
= 3245 217
imp 3243 3246
imp 616 3247
all 3248
all 3249
all 3250
spec 646 450 659
spec 3251 2281 3252
spec 3241 54 3253
spec 3232 450 3254
spec 3224 20 3255
mp 597 3256 665
+ 449 891
= 3258 449
+ 491 905
= 3260 491
+ 720 2434
= 3262 720
imp 3261 3263
imp 597 3264
+ 3127 921
= 3266 8
+ 55 3127
+ 3268 2441
= 3269 520
imp 3267 3270
imp 597 3271
all 3272
+ 3141 940
= 3274 8
+ 55 3141
+ 3276 2449
= 3277 217
imp 3275 3278
imp 616 3279
all 3280
all 3281
+ 3156 96
= 3283 8
+ 55 3156
+ 3285 630
= 3286 217
imp 3284 3287
imp 616 3288
all 3289
all 3290
all 3291
spec 646 449 659
spec 3292 891 3293
spec 3282 54 3294
spec 3273 449 3295
spec 3265 96 3296
mp 597 3297 665
+ 448 890
= 3299 448
+ 490 904
= 3301 490
+ 766 1120
= 3303 766
imp 3302 3304
imp 597 3305
+ 3126 920
= 3307 8
+ 55 3126
+ 3309 1127
= 3310 520
imp 3308 3311
imp 597 3312
all 3313
+ 3140 939
= 3315 8
+ 55 3140
+ 3317 1135
= 3318 217
imp 3316 3319
imp 616 3320
all 3321
all 3322
+ 3155 96
= 3324 8
+ 55 3155
+ 3326 630
= 3327 217
imp 3325 3328
imp 616 3329
all 3330
all 3331
all 3332
spec 646 448 659
spec 3333 890 3334
spec 3323 54 3335
spec 3314 448 3336
spec 3306 111 3337
mp 597 3338 665
+ 447 1
= 3340 447
+ 810 1148
= 3342 810
imp 3341 3343
imp 597 3344
= 3340 8
= 3342 520
imp 3346 3347
imp 597 3348
all 3349
= 3342 217
imp 3346 3351
imp 616 3352
all 3353
all 3354
+ 447 96
= 3356 8
+ 810 630
= 3358 217
imp 3357 3359
imp 616 3360
all 3361
all 3362
all 3363
spec 646 447 659
spec 3364 1 3365
spec 3355 54 3366
spec 3350 447 3367
spec 3345 207 3368
mp 597 3369 665
spec 3 447 261
mp 3341 3370 3371
mp 3300 3339 3372
mp 3259 3298 3373
mp 3218 3257 3374
mp 3177 3216 3375
mp 3118 3175 3376
= 1 3115
= 432 453
+ 441 494
= 359 3380
= 1 0
+ 3380 0
= 439 3383
imp 3382 3384
imp 3381 3385
= 388 8
+ 388 1
= 3388 11
imp 3382 3389
imp 3387 3390
all 3391
= 415 8
+ 415 20
= 3394 11
imp 187 3395
imp 3393 3396
all 3397
all 3398
spec 194 432 261
spec 3399 1 3400
spec 3392 453 3401
spec 3386 3115 3402
= 359 0
+ 54 368
+ 54 358
= 3406 0
+ 55 460
+ 1817 3408
+ 470 460
= 3410 452
+ 488 482
= 3412 494
+ 55 482
+ 1834 3414
= 3415 499
imp 3413 3416
imp 476 3417
+ 514 508
= 3419 8
+ 55 508
+ 1847 3421
= 3422 520
imp 3420 3423
imp 476 3424
all 3425
+ 537 531
= 3427 8
+ 55 531
+ 1861 3429
= 3430 217
imp 3428 3431
imp 525 3432
all 3433
all 3434
spec 3004 460 3005
spec 3435 54 3436
spec 3426 452 3437
spec 3418 0 3438
mp 476 3439 592
+ 469 459
= 3441 451
+ 487 481
= 3443 493
+ 601 600
= 3445 603
imp 3444 3446
imp 476 3447
+ 513 507
= 3449 8
+ 610 609
= 3451 520
imp 3450 3452
imp 476 3453
all 3454
+ 536 530
= 3456 8
+ 620 619
= 3458 217
imp 3457 3459
imp 525 3460
all 3461
all 3462
+ 1919 557
= 3464 217
imp 1918 3465
imp 525 3466
all 3467
all 3468
all 3469
spec 573 469 586
spec 3470 459 3471
spec 3463 54 3472
spec 3455 451 3473
spec 3448 8 3474
mp 476 3475 592
+ 468 458
= 3477 450
+ 486 480
= 3479 492
+ 672 671
= 3481 674
imp 3480 3482
imp 476 3483
+ 512 506
= 3485 8
+ 681 680
= 3487 520
imp 3486 3488
imp 476 3489
all 3490
+ 535 529
= 3492 8
+ 690 689
= 3494 217
imp 3493 3495
imp 525 3496
all 3497
all 3498
spec 2644 458 2645
spec 3499 54 3500
spec 3491 450 3501
spec 3484 20 3502
mp 476 3503 592
+ 467 457
= 3505 449
+ 485 479
= 3507 491
+ 718 717
= 3509 720
imp 3508 3510
imp 476 3511
+ 511 505
= 3513 8
+ 727 726
= 3515 520
imp 3514 3516
imp 476 3517
all 3518
+ 534 528
= 3520 8
+ 736 735
= 3522 217
imp 3521 3523
imp 525 3524
all 3525
all 3526
+ 2003 557
= 3528 217
imp 2002 3529
imp 525 3530
all 3531
all 3532
all 3533
spec 573 467 586
spec 3534 457 3535
spec 3527 54 3536
spec 3519 449 3537
spec 3512 96 3538
mp 476 3539 592
+ 466 456
= 3541 448
+ 484 478
= 3543 490
+ 764 763
= 3545 766
imp 3544 3546
imp 476 3547
+ 510 504
= 3549 8
+ 773 772
= 3551 520
imp 3550 3552
imp 476 3553
all 3554
+ 533 527
= 3556 8
+ 782 781
= 3558 217
imp 3557 3559
imp 525 3560
all 3561
all 3562
+ 2045 557
= 3564 217
imp 2044 3565
imp 525 3566
all 3567
all 3568
all 3569
spec 573 466 586
spec 3570 456 3571
spec 3563 54 3572
spec 3555 448 3573
spec 3548 111 3574
mp 476 3575 592
+ 54 446
= 3577 447
+ 808 807
= 3579 810
imp 3578 3580
imp 476 3581
= 3577 8
= 3579 520
imp 3583 3584
imp 476 3585
all 3586
= 3579 217
imp 3583 3588
imp 525 3589
all 3590
all 3591
spec 2080 446 2081
spec 3592 54 3593
spec 3587 447 3594
spec 3582 207 3595
mp 476 3596 592
= 3577 0
= 196 251
spec 18 54 261
spec 3599 446 3600
subst 3598 805 447 849 3601
mp 3578 3597 3602
mp 3542 3576 3603
mp 3506 3540 3604
mp 3478 3504 3605
mp 3442 3476 3606
mp 3411 3440 3607
= 368 3408
= 358 0
= 3406 2097
imp 3610 3611
imp 2096 3612
= 387 0
+ 54 387
= 3615 11
imp 3614 3616
imp 2101 3617
all 3618
spec 2113 368 2114
spec 3619 1817 3620
spec 3613 3408 3621
mp 2094 3622 2183
+ 462 459
+ 55 3624
+ 3625 2284
+ 3624 2283
= 3627 460
+ 199 481
+ 3629 2291
= 3630 482
+ 55 3629
+ 3632 2295
= 3633 3414
imp 3631 3634
imp 597 3635
+ 463 507
+ 3637 2303
= 3638 8
+ 55 3637
+ 3640 2307
= 3641 520
imp 3639 3642
imp 597 3643
all 3644
+ 464 530
+ 3646 2316
= 3647 8
+ 55 3646
+ 3649 2320
= 3650 217
imp 3648 3651
imp 616 3652
all 3653
all 3654
+ 465 552
+ 3656 96
= 3657 8
+ 55 3656
+ 3659 630
= 3660 217
imp 3658 3661
imp 616 3662
all 3663
all 3664
all 3665
spec 646 3624 659
spec 3666 2283 3667
spec 3655 54 3668
spec 3645 460 3669
spec 3636 0 3670
mp 597 3671 665
+ 459 2282
= 3673 459
+ 481 2290
= 3675 481
+ 51 481
+ 3677 2350
= 3678 600
imp 3676 3679
imp 476 3680
+ 507 2302
= 3682 8
+ 51 507
+ 3684 2358
= 3685 520
imp 3683 3686
imp 476 3687
all 3688
+ 530 2315
= 3690 8
+ 51 530
+ 3692 2367
= 3693 217
imp 3691 3694
imp 525 3695
all 3696
all 3697
+ 51 552
+ 3699 557
= 3700 217
imp 628 3701
imp 525 3702
all 3703
all 3704
all 3705
spec 573 459 586
spec 3706 2282 3707
spec 3698 54 3708
spec 3689 459 3709
spec 3681 8 3710
mp 476 3711 592
+ 458 2281
= 3713 458
+ 480 2289
= 3715 480
+ 671 2394
= 3717 671
imp 3716 3718
imp 597 3719
+ 506 2301
= 3721 8
+ 680 2401
= 3723 520
imp 3722 3724
imp 597 3725
all 3726
+ 529 2314
= 3728 8
+ 689 2409
= 3730 217
imp 3729 3731
imp 616 3732
all 3733
all 3734
spec 706 2281 707
spec 3735 54 3736
spec 3727 458 3737
spec 3720 20 3738
mp 597 3739 665
+ 717 2434
= 3741 717
imp 1076 3742
imp 597 3743
+ 726 2441
= 3745 520
imp 1084 3746
imp 597 3747
all 3748
+ 735 2449
= 3750 217
imp 1093 3751
imp 616 3752
all 3753
all 3754
spec 752 891 753
spec 3755 54 3756
spec 3749 457 3757
spec 3744 96 3758
mp 597 3759 665
mp 1074 3760 1169
mp 3714 3740 3761
mp 3674 3712 3762
mp 3628 3672 3763
= 367 3625
+ 441 3629
= 357 3766
+ 3766 0
= 358 3768
imp 187 3769
imp 3767 3770
= 386 8
= 387 11
imp 2530 3773
imp 3772 3774
all 3775
= 413 8
+ 413 20
= 3778 11
imp 187 3779
imp 3777 3780
all 3781
all 3782
spec 194 367 261
spec 3783 8 3784
spec 3776 3625 3785
spec 3771 2284 3786
= 357 0
+ 444 1486
+ 443 3789
+ 442 3790
+ 462 3791
+ 51 3792
+ 3793 471
+ 3792 470
= 3795 3624
+ 445 1498
+ 444 3797
+ 443 3798
+ 199 3799
+ 3800 488
= 3801 3629
+ 51 3800
+ 3803 497
= 3804 3632
imp 3802 3805
imp 476 3806
+ 477 1513
+ 445 3808
+ 444 3809
+ 463 3810
+ 3811 514
= 3812 8
+ 51 3811
+ 3814 518
= 3815 520
imp 3813 3816
imp 476 3817
all 3818
+ 503 1529
+ 477 3820
+ 445 3821
+ 464 3822
+ 3823 537
= 3824 8
+ 51 3823
+ 3826 541
= 3827 217
imp 3825 3828
imp 525 3829
all 3830
all 3831
+ 526 1546
+ 503 3833
+ 477 3834
+ 465 3835
+ 3836 96
= 3837 8
+ 51 3836
+ 3839 557
= 3840 217
imp 3838 3841
imp 525 3842
all 3843
all 3844
all 3845
spec 573 3792 586
spec 3846 470 3847
spec 3832 54 3848
spec 3819 3624 3849
spec 3807 0 3850
mp 476 3851 592
+ 3791 469
= 3853 459
+ 3799 487
= 3855 481
+ 51 3799
+ 3857 601
= 3858 3677
imp 3856 3859
imp 900 3860
+ 3810 513
= 3862 8
+ 51 3810
+ 3864 610
= 3865 930
imp 3863 3866
imp 900 3867
all 3868
+ 3822 536
= 3870 8
+ 51 3822
+ 3872 620
= 3873 217
imp 3871 3874
imp 935 3875
all 3876
all 3877
+ 3835 96
= 3879 8
+ 51 3835
+ 3881 630
= 3882 217
imp 3880 3883
imp 935 3884
all 3885
all 3886
all 3887
spec 974 3791 975
spec 3888 469 3889
spec 3878 1 3890
spec 3869 459 3891
spec 3861 8 3892
mp 900 3893 981
+ 3790 468
= 3895 458
+ 3798 486
= 3897 480
+ 55 3798
+ 3899 672
= 3900 671
imp 3898 3901
imp 597 3902
+ 3809 512
= 3904 8
+ 55 3809
+ 3906 681
= 3907 520
imp 3905 3908
imp 597 3909
all 3910
+ 3821 535
= 3912 8
+ 55 3821
+ 3914 690
= 3915 217
imp 3913 3916
imp 616 3917
all 3918
all 3919
+ 3834 96
= 3921 8
+ 55 3834
+ 3923 630
= 3924 217
imp 3922 3925
imp 616 3926
all 3927
all 3928
all 3929
spec 646 3790 659
spec 3930 468 3931
spec 3920 54 3932
spec 3911 458 3933
spec 3903 20 3934
mp 597 3935 665
+ 3789 467
= 3937 457
+ 3797 485
= 3939 479
+ 55 3797
+ 3941 718
= 3942 717
imp 3940 3943
imp 597 3944
+ 3808 511
= 3946 8
+ 55 3808
+ 3948 727
= 3949 520
imp 3947 3950
imp 597 3951
all 3952
+ 3820 534
= 3954 8
+ 55 3820
+ 3956 736
= 3957 217
imp 3955 3958
imp 616 3959
all 3960
all 3961
+ 3833 96
= 3963 8
+ 55 3833
+ 3965 630
= 3966 217
imp 3964 3967
imp 616 3968
all 3969
all 3970
all 3971
spec 646 3789 659
spec 3972 467 3973
spec 3962 54 3974
spec 3953 457 3975
spec 3945 96 3976
mp 597 3977 665
+ 55 1498
+ 3979 764
= 3980 763
imp 1702 3981
imp 597 3982
+ 55 1513
+ 3984 773
= 3985 520
imp 1709 3986
imp 597 3987
all 3988
+ 55 1529
+ 3990 782
= 3991 217
imp 1717 3992
imp 616 3993
all 3994
all 3995
+ 55 1546
+ 3997 630
= 3998 217
imp 1726 3999
imp 616 4000
all 4001
all 4002
all 4003
spec 646 1486 659
spec 4004 466 4005
spec 3996 54 4006
spec 3989 456 4007
spec 3983 111 4008
mp 597 4009 665
mp 1700 4010 1782
mp 3938 3978 4011
mp 3896 3936 4012
mp 3854 3894 4013
mp 3796 3852 4014
= 251 471
= 366 3793
+ 462 3800
= 355 4018
= 356 0
+ 4018 0
= 357 4021
imp 4020 4022
imp 4019 4023
= 385 8
= 235 0
= 386 11
imp 4026 4027
imp 4025 4028
all 4029
= 411 8
+ 411 20
= 4032 11
imp 187 4033
imp 4031 4034
all 4035
all 4036
spec 194 366 261
spec 4037 251 4038
spec 4030 3793 4039
spec 4024 471 4040
= 355 0
+ 199 3790
+ 462 4043
+ 51 4044
+ 4045 2550
+ 4044 2549
= 4047 3792
+ 463 3798
+ 199 4049
+ 4050 2555
= 4051 3800
+ 51 4050
+ 4053 2558
= 4054 3803
imp 4052 4055
imp 900 4056
+ 464 3809
+ 463 4058
+ 4059 2564
= 4060 8
+ 51 4059
+ 4062 2567
= 4063 930
imp 4061 4064
imp 900 4065
all 4066
+ 465 3821
+ 464 4068
+ 4069 2574
= 4070 8
+ 51 4069
+ 4072 2577
= 4073 217
imp 4071 4074
imp 935 4075
all 4076
all 4077
+ 483 3834
+ 465 4079
+ 4080 96
= 4081 8
+ 51 4080
+ 4083 630
= 4084 217
imp 4082 4085
imp 935 4086
all 4087
all 4088
all 4089
spec 974 4044 975
spec 4090 2549 4091
spec 4078 1 4092
spec 4067 3792 4093
spec 4057 0 4094
mp 900 4095 981
+ 4043 2548
= 4097 3791
+ 4049 2554
= 4099 3799
+ 51 4049
+ 4101 2593
= 4102 3857
imp 4100 4103
imp 900 4104
+ 4058 2563
= 4106 8
+ 51 4058
+ 4108 2600
= 4109 930
imp 4107 4110
imp 900 4111
all 4112
+ 4068 2573
= 4114 8
+ 51 4068
+ 4116 2608
= 4117 217
imp 4115 4118
imp 935 4119
all 4120
all 4121
+ 4079 96
= 4123 8
+ 51 4079
+ 4125 630
= 4126 217
imp 4124 4127
imp 935 4128
all 4129
all 4130
all 4131
spec 974 4043 975
spec 4132 2548 4133
spec 4122 1 4134
spec 4113 3791 4135
spec 4105 8 4136
mp 900 4137 981
+ 3790 2281
= 4139 3790
+ 3798 2289
= 4141 3798
+ 51 3798
+ 4143 2620
= 4144 3899
imp 4142 4145
imp 476 4146
+ 3809 2301
= 4148 8
+ 51 3809
+ 4150 2625
= 4151 520
imp 4149 4152
imp 476 4153
all 4154
+ 3821 2314
= 4156 8
+ 51 3821
+ 4158 2631
= 4159 217
imp 4157 4160
imp 525 4161
all 4162
all 4163
+ 51 3834
+ 4165 557
= 4166 217
imp 3922 4167
imp 525 4168
all 4169
all 4170
all 4171
spec 573 3790 586
spec 4172 2281 4173
spec 4164 54 4174
spec 4155 3790 4175
spec 4147 20 4176
mp 476 4177 592
+ 3789 891
= 4179 3789
+ 3797 905
= 4181 3797
+ 3941 2434
= 4183 3941
imp 4182 4184
imp 597 4185
+ 3808 921
= 4187 8
+ 3948 2441
= 4189 520
imp 4188 4190
imp 597 4191
all 4192
+ 3820 940
= 4194 8
+ 3956 2449
= 4196 217
imp 4195 4197
imp 616 4198
all 4199
all 4200
spec 3972 891 3973
spec 4201 54 4202
spec 4193 3789 4203
spec 4186 96 4204
mp 597 4205 665
+ 1486 890
= 4207 1486
+ 1498 904
= 4209 1498
+ 3979 1120
= 4211 3979
imp 4210 4212
imp 597 4213
+ 1513 920
= 4215 8
+ 3984 1127
= 4217 520
imp 4216 4218
imp 597 4219
all 4220
+ 1529 939
= 4222 8
+ 3990 1135
= 4224 217
imp 4223 4225
imp 616 4226
all 4227
all 4228
spec 4004 890 4005
spec 4229 54 4230
spec 4221 1486 4231
spec 4214 111 4232
mp 597 4233 665
+ 1743 1148
= 4235 1743
imp 597 4236
imp 597 4237
= 4235 520
imp 2064 4239
imp 597 4240
all 4241
= 4235 217
imp 2064 4243
imp 616 4244
all 4245
all 4246
spec 1766 1 1767
spec 4247 54 4248
spec 4242 54 4249
spec 4238 207 4250
mp 597 4251 665
mp 597 4252 665
mp 4208 4234 4253
mp 4180 4206 4254
mp 4140 4178 4255
mp 4098 4138 4256
mp 4048 4096 4257
= 365 4045
+ 462 4050
= 354 4260
+ 4260 0
= 355 4262
imp 2530 4263
imp 4261 4264
= 384 8
= 385 11
imp 1178 4267
imp 4266 4268
all 4269
= 410 8
+ 410 20
= 4272 11
imp 187 4273
imp 4271 4274
all 4275
all 4276
spec 194 365 261
spec 4277 20 4278
spec 4270 4045 4279
spec 4265 2550 4280
= 354 0
+ 444 466
+ 443 4283
+ 199 4284
+ 462 4285
+ 51 4286
+ 4287 1823
+ 4286 1822
= 4289 4044
+ 445 484
+ 444 4291
+ 463 4292
+ 199 4293
+ 4294 1831
= 4295 4050
+ 51 4294
+ 4297 1835
= 4298 4053
imp 4296 4299
imp 900 4300
+ 477 510
+ 445 4302
+ 464 4303
+ 463 4304
+ 4305 1844
= 4306 8
+ 51 4305
+ 4308 1848
= 4309 930
imp 4307 4310
imp 900 4311
all 4312
+ 503 533
+ 477 4314
+ 465 4315
+ 464 4316
+ 4317 1858
= 4318 8
+ 51 4317
+ 4320 1862
= 4321 217
imp 4319 4322
imp 935 4323
all 4324
all 4325
+ 526 1870
+ 503 4327
+ 483 4328
+ 465 4329
+ 4330 96
= 4331 8
+ 51 4330
+ 4333 630
= 4334 217
imp 4332 4335
imp 935 4336
all 4337
all 4338
all 4339
spec 974 4286 975
spec 4340 1822 4341
spec 4326 1 4342
spec 4313 4044 4343
spec 4301 0 4344
mp 900 4345 981
+ 4285 1821
= 4347 4043
+ 4293 1830
= 4349 4049
+ 51 4293
+ 4351 1895
= 4352 4101
imp 4350 4353
imp 900 4354
+ 4304 1843
= 4356 8
+ 51 4304
+ 4358 1902
= 4359 930
imp 4357 4360
imp 900 4361
all 4362
+ 4316 1857
= 4364 8
+ 51 4316
+ 4366 1910
= 4367 217
imp 4365 4368
imp 935 4369
all 4370
all 4371
+ 4329 96
= 4373 8
+ 51 4329
+ 4375 630
= 4376 217
imp 4374 4377
imp 935 4378
all 4379
all 4380
all 4381
spec 974 4285 975
spec 4382 1821 4383
spec 4372 1 4384
spec 4363 4043 4385
spec 4355 8 4386
mp 900 4387 981
+ 4284 1820
= 4389 3790
+ 4292 1829
= 4391 3798
+ 51 4292
+ 4393 1937
= 4394 4143
imp 4392 4395
imp 900 4396
+ 4303 1842
= 4398 8
+ 51 4303
+ 4400 1944
= 4401 930
imp 4399 4402
imp 900 4403
all 4404
+ 4315 1856
= 4406 8
+ 51 4315
+ 4408 1952
= 4409 217
imp 4407 4410
imp 935 4411
all 4412
all 4413
+ 4328 96
= 4415 8
+ 51 4328
+ 4417 630
= 4418 217
imp 4416 4419
imp 935 4420
all 4421
all 4422
all 4423
spec 974 4284 975
spec 4424 1820 4425
spec 4414 1 4426
spec 4405 3790 4427
spec 4397 20 4428
mp 900 4429 981
+ 4283 1819
= 4431 3789
+ 4291 1828
= 4433 3797
+ 55 4291
+ 4435 1979
= 4436 3941
imp 4434 4437
imp 597 4438
+ 4302 1841
= 4440 8
+ 55 4302
+ 4442 1986
= 4443 520
imp 4441 4444
imp 597 4445
all 4446
+ 4314 1855
= 4448 8
+ 55 4314
+ 4450 1994
= 4451 217
imp 4449 4452
imp 616 4453
all 4454
all 4455
+ 4327 96
= 4457 8
+ 55 4327
+ 4459 630
= 4460 217
imp 4458 4461
imp 616 4462
all 4463
all 4464
all 4465
spec 646 4283 659
spec 4466 1819 4467
spec 4456 54 4468
spec 4447 3789 4469
spec 4439 96 4470
mp 597 4471 665
+ 55 484
+ 4473 2021
= 4474 3979
imp 2020 4475
imp 597 4476
+ 55 510
+ 4478 2028
= 4479 520
imp 2027 4480
imp 597 4481
all 4482
+ 55 533
+ 4484 2036
= 4485 217
imp 2035 4486
imp 616 4487
all 4488
all 4489
+ 55 1870
+ 4491 630
= 4492 217
imp 2044 4493
imp 616 4494
all 4495
all 4496
all 4497
spec 646 466 659
spec 4498 1818 4499
spec 4490 54 4500
spec 4483 1486 4501
spec 4477 111 4502
mp 597 4503 665
mp 2018 4504 2087
mp 4432 4472 4505
mp 4390 4430 4506
mp 4348 4388 4507
mp 4290 4346 4508
= 320 4287
+ 462 4294
= 353 4511
+ 4511 0
= 354 4513
imp 1469 4514
imp 4512 4515
= 383 8
= 384 11
imp 2102 4518
imp 4517 4519
all 4520
= 409 8
+ 409 20
= 4523 11
imp 187 4524
imp 4522 4525
all 4526
all 4527
spec 194 320 261
spec 4528 207 4529
spec 4521 4287 4530
spec 4516 1823 4531
= 353 0
+ 463 4283
+ 199 4534
+ 462 4535
+ 51 4536
+ 4537 895
+ 4536 894
= 4539 4286
+ 464 4291
+ 463 4541
+ 199 4542
+ 4543 908
= 4544 4294
+ 51 4543
+ 4546 912
= 4547 4297
imp 4545 4548
imp 900 4549
+ 465 4302
+ 464 4551
+ 463 4552
+ 4553 924
= 4554 8
+ 51 4553
+ 4556 928
= 4557 930
imp 4555 4558
imp 900 4559
all 4560
+ 483 4314
+ 465 4562
+ 464 4563
+ 4564 943
= 4565 8
+ 51 4564
+ 4567 947
= 4568 217
imp 4566 4569
imp 935 4570
all 4571
all 4572
+ 509 4327
+ 483 4574
+ 465 4575
+ 4576 96
= 4577 8
+ 51 4576
+ 4579 630
= 4580 217
imp 4578 4581
imp 935 4582
all 4583
all 4584
all 4585
spec 974 4536 975
spec 4586 894 4587
spec 4573 1 4588
spec 4561 4286 4589
spec 4550 0 4590
mp 900 4591 981
+ 4535 893
= 4593 4285
+ 4542 907
= 4595 4293
+ 51 4542
+ 4597 988
= 4598 4351
imp 4596 4599
imp 900 4600
+ 4552 923
= 4602 8
+ 51 4552
+ 4604 996
= 4605 930
imp 4603 4606
imp 900 4607
all 4608
+ 4563 942
= 4610 8
+ 51 4563
+ 4612 1005
= 4613 217
imp 4611 4614
imp 935 4615
all 4616
all 4617
+ 4575 96
= 4619 8
+ 51 4575
+ 4621 630
= 4622 217
imp 4620 4623
imp 935 4624
all 4625
all 4626
all 4627
spec 974 4535 975
spec 4628 893 4629
spec 4618 1 4630
spec 4609 4285 4631
spec 4601 8 4632
mp 900 4633 981
+ 4534 892
= 4635 4284
+ 4541 906
= 4637 4292
+ 51 4541
+ 4639 1033
= 4640 4393
imp 4638 4641
imp 900 4642
+ 4551 922
= 4644 8
+ 51 4551
+ 4646 1041
= 4647 930
imp 4645 4648
imp 900 4649
all 4650
+ 4562 941
= 4652 8
+ 51 4562
+ 4654 1050
= 4655 217
imp 4653 4656
imp 935 4657
all 4658
all 4659
+ 4574 96
= 4661 8
+ 51 4574
+ 4663 630
= 4664 217
imp 4662 4665
imp 935 4666
all 4667
all 4668
all 4669
spec 974 4534 975
spec 4670 892 4671
spec 4660 1 4672
spec 4651 4284 4673
spec 4643 20 4674
mp 900 4675 981
+ 4283 891
= 4677 4283
+ 4291 905
= 4679 4291
+ 51 4291
+ 4681 1078
= 4682 4435
imp 4680 4683
imp 476 4684
+ 4302 921
= 4686 8
+ 51 4302
+ 4688 1086
= 4689 520
imp 4687 4690
imp 476 4691
all 4692
+ 4314 940
= 4694 8
+ 51 4314
+ 4696 1095
= 4697 217
imp 4695 4698
imp 525 4699
all 4700
all 4701
+ 51 4327
+ 4703 557
= 4704 217
imp 4458 4705
imp 525 4706
all 4707
all 4708
all 4709
spec 573 4283 586
spec 4710 891 4711
spec 4702 54 4712
spec 4693 4283 4713
spec 4685 96 4714
mp 476 4715 592
+ 4473 1120
= 4717 4473
imp 2464 4718
imp 597 4719
+ 4478 1127
= 4721 520
imp 2470 4722
imp 597 4723
all 4724
+ 4484 1135
= 4726 217
imp 2477 4727
imp 616 4728
all 4729
all 4730
spec 4498 890 4499
spec 4731 54 4732
spec 4725 466 4733
spec 4720 111 4734
mp 597 4735 665
mp 2462 4736 2515
mp 4678 4716 4737
mp 4636 4676 4738
mp 4594 4634 4739
mp 4540 4592 4740
= 284 4537
+ 462 4543
= 245 4743
+ 4743 0
= 353 4745
imp 1178 4746
imp 4744 4747
= 266 8
= 383 11
imp 1184 4750
imp 4749 4751
all 4752
+ 229 20
= 4754 11
imp 187 4755
imp 1797 4756
all 4757
all 4758
spec 194 284 261
spec 4759 96 4760
spec 4753 4537 4761
spec 4748 895 4762
= 245 0
= 647 0
+ 1817 1210
+ 470 1209
= 4767 4536
+ 488 1221
= 4769 4543
+ 1834 1225
= 4771 4546
imp 4770 4772
imp 900 4773
+ 514 1237
= 4775 8
+ 1847 1241
= 4777 930
imp 4776 4778
imp 900 4779
all 4780
+ 537 1254
= 4782 8
+ 1861 1258
= 4784 217
imp 4783 4785
imp 935 4786
all 4787
all 4788
spec 1884 1209 1885
spec 4789 1 4790
spec 4781 4536 4791
spec 4774 0 4792
mp 900 4793 981
+ 469 1208
= 4795 4535
+ 487 1220
= 4797 4542
+ 601 1290
= 4799 4597
imp 4798 4800
imp 900 4801
+ 513 1236
= 4803 8
+ 610 1298
= 4805 930
imp 4804 4806
imp 900 4807
all 4808
+ 536 1253
= 4810 8
+ 620 1307
= 4812 217
imp 4811 4813
imp 935 4814
all 4815
all 4816
spec 1926 1208 1927
spec 4817 1 4818
spec 4809 4535 4819
spec 4802 8 4820
mp 900 4821 981
+ 468 1207
= 4823 4534
+ 486 1219
= 4825 4541
+ 672 1335
= 4827 4639
imp 4826 4828
imp 900 4829
+ 512 1235
= 4831 8
+ 681 1343
= 4833 930
imp 4832 4834
imp 900 4835
all 4836
+ 535 1252
= 4838 8
+ 690 1352
= 4840 217
imp 4839 4841
imp 935 4842
all 4843
all 4844
spec 1968 1207 1969
spec 4845 1 4846
spec 4837 4534 4847
spec 4830 20 4848
mp 900 4849 981
+ 467 1206
= 4851 4283
+ 485 1218
= 4853 4291
+ 718 1380
= 4855 4681
imp 4854 4856
imp 900 4857
+ 511 1234
= 4859 8
+ 727 1388
= 4861 930
imp 4860 4862
imp 900 4863
all 4864
+ 534 1251
= 4866 8
+ 736 1397
= 4868 217
imp 4867 4869
imp 935 4870
all 4871
all 4872
spec 2010 1206 2011
spec 4873 1 4874
spec 4865 4283 4875
spec 4858 96 4876
mp 900 4877 981
+ 764 1421
= 4879 4473
imp 2464 4880
imp 476 4881
+ 773 1427
= 4883 520
imp 2470 4884
imp 476 4885
all 4886
+ 782 1434
= 4888 217
imp 2477 4889
imp 525 4890
all 4891
all 4892
spec 3570 890 3571
spec 4893 54 4894
spec 4887 466 4895
spec 4882 111 4896
mp 476 4897 592
mp 2462 4898 2515
mp 4852 4878 4899
mp 4824 4850 4900
mp 4796 4822 4901
mp 4768 4794 4902
= 647 2097
imp 1184 4904
imp 2096 4905
= 1815 11
imp 1469 4907
imp 2101 4908
all 4909
spec 2113 111 2114
spec 4910 1817 4911
spec 4906 1210 4912
mp 2094 4913 2183
mp 1460 4914 2893
subst 4765 4766 4537 4903 4915
spec 197 111 261
subst 4764 2658 4537 4916 4917
mp 4742 4763 4918
mp 1174 4919 2960
subst 4533 4538 4287 4741 4920
mp 4510 4532 4921
mp 2093 4922 2273
subst 4282 4288 4045 4509 4923
mp 4259 4281 4924
mp 2654 4925 2754
subst 4042 4046 3793 4258 4926
mp 4017 4041 4927
+ 2967 1817
+ 2966 470
= 4930 470
+ 2971 488
= 4932 488
+ 2974 1834
= 4934 497
imp 4933 4935
imp 597 4936
+ 2979 514
= 4938 8
+ 2982 1847
= 4940 520
imp 4939 4941
imp 597 4942
all 4943
+ 2988 537
= 4945 8
+ 2991 1861
= 4947 217
imp 4946 4948
imp 616 4949
all 4950
all 4951
+ 1869 1
+ 532 4953
+ 509 4954
+ 483 4955
+ 465 4956
+ 4957 96
= 4958 8
+ 55 4957
+ 4960 630
= 4961 217
imp 4959 4962
imp 616 4963
all 4964
all 4965
all 4966
spec 646 2966 659
spec 4967 470 4968
spec 4952 54 4969
spec 4944 470 4970
spec 4937 0 4971
mp 597 4972 665
+ 2282 469
= 4974 469
+ 2290 487
= 4976 487
+ 3015 601
= 4978 601
imp 4977 4979
imp 900 4980
+ 2302 513
= 4982 8
+ 3022 610
= 4984 930
imp 4983 4985
imp 900 4986
all 4987
+ 2315 536
= 4989 8
+ 3030 620
= 4991 217
imp 4990 4992
imp 935 4993
all 4994
all 4995
+ 4956 96
= 4997 8
+ 51 4956
+ 4999 630
= 5000 217
imp 4998 5001
imp 935 5002
all 5003
all 5004
all 5005
spec 974 2282 975
spec 5006 469 5007
spec 4996 1 5008
spec 4988 469 5009
spec 4981 8 5010
mp 900 5011 981
+ 2281 468
= 5013 468
+ 2289 486
= 5015 486
+ 2394 672
= 5017 672
imp 5016 5018
imp 900 5019
+ 2301 512
= 5021 8
+ 2401 681
= 5023 930
imp 5022 5024
imp 900 5025
all 5026
+ 2314 535
= 5028 8
+ 2409 690
= 5030 217
imp 5029 5031
imp 935 5032
all 5033
all 5034
+ 4955 96
= 5036 8
+ 51 4955
+ 5038 630
= 5039 217
imp 5037 5040
imp 935 5041
all 5042
all 5043
all 5044
spec 974 2281 975
spec 5045 468 5046
spec 5035 1 5047
spec 5027 468 5048
spec 5020 20 5049
mp 900 5050 981
+ 891 467
= 5052 467
+ 905 485
= 5054 485
+ 2434 718
= 5056 718
imp 5055 5057
imp 900 5058
+ 921 511
= 5060 8
+ 2441 727
= 5062 930
imp 5061 5063
imp 900 5064
all 5065
+ 940 534
= 5067 8
+ 2449 736
= 5069 217
imp 5068 5070
imp 935 5071
all 5072
all 5073
+ 4954 96
= 5075 8
+ 51 4954
+ 5077 630
= 5078 217
imp 5076 5079
imp 935 5080
all 5081
all 5082
all 5083
spec 974 891 975
spec 5084 467 5085
spec 5074 1 5086
spec 5066 467 5087
spec 5059 96 5088
mp 900 5089 981
+ 890 466
= 5091 466
+ 904 484
= 5093 484
+ 1120 764
= 5095 764
imp 5094 5096
imp 900 5097
+ 920 510
= 5099 8
+ 1127 773
= 5101 930
imp 5100 5102
imp 900 5103
all 5104
+ 939 533
= 5106 8
+ 1135 782
= 5108 217
imp 5107 5109
imp 935 5110
all 5111
all 5112
+ 4953 96
= 5114 8
+ 51 4953
+ 5116 630
= 5117 217
imp 5115 5118
imp 935 5119
all 5120
all 5121
all 5122
spec 974 890 975
spec 5123 466 5124
spec 5113 1 5125
spec 5105 466 5126
spec 5098 111 5127
mp 900 5128 981
+ 1148 808
= 5130 808
imp 476 5131
imp 900 5132
= 475 8
= 5130 930
imp 5134 5135
imp 900 5136
all 5137
= 5130 217
imp 5134 5139
imp 935 5140
all 5141
all 5142
= 2900 8
+ 1148 630
= 5145 217
imp 5144 5146
imp 935 5147
all 5148
all 5149
all 5150
spec 974 1 975
spec 5151 54 5152
spec 5143 1 5153
spec 5138 54 5154
spec 5133 207 5155
mp 900 5156 981
mp 476 5157 592
mp 5092 5129 5158
mp 5053 5090 5159
mp 5014 5051 5160
mp 4975 5012 5161
mp 4931 4973 5162
= 8 3073
+ 3073 0
= 356 5165
imp 2119 5166
imp 5164 5167
= 235 11
imp 2119 5169
imp 40 5170
all 5171
spec 194 0 261
spec 193 54 5173
spec 5172 2967 5174
spec 5168 1817 5175
mp 3065 5176 3105
mp 2094 5177 2183
subst 4020 4929 471 5163 5178
mp 4016 4928 5179
subst 3788 3794 3625 4015 5180
mp 3765 3787 5181
mp 2521 5182 2809
subst 3610 3626 3408 3764 5183
mp 3609 3623 5184
subst 3407 3409 453 3608 5185
spec 197 368 261
subst 3404 3405 453 5186 5187
mp 3379 3403 5188
= 1 2966
= 1 2120
imp 3382 5191
spec 203 1 2123
spec 5192 2966 5193
= 1 2282
= 1 200
imp 3382 5196
spec 2132 1 2133
spec 5197 2282 5198
= 1 2281
= 1 2129
imp 3382 5201
spec 2142 1 2143
spec 5202 2281 5203
= 1 891
= 1 2139
imp 3382 5206
spec 2152 1 2153
spec 5207 891 5208
= 1 890
= 1 2149
imp 3382 5211
spec 2162 1 2163
spec 5212 890 5213
= 1 1
= 1 2159
imp 3382 5216
spec 2172 1 2173
spec 5217 1 5218
refl 1
law 5220
mp 5215 5219 5221
mp 5210 5214 5222
mp 5205 5209 5223
mp 5200 5204 5224
mp 5195 5199 5225
mp 5190 5194 5226
mp 3378 5189 5227
subst 440 3116 453 3377 5228
subst 440 453 431 3114 5229
mp 437 438 5230
intro 5231
mp 382 435 5232
+ 372 0
= 5234 357
imp 5235 83
all 5236
imp 5237 83
+ 392 0
= 5239 386
imp 5240 83
all 5241
imp 5242 83
+ 386 8
= 398 5244
imp 5245 83
all 5246
imp 5247 83
imp 166 5248
imp 5243 5249
+ 873 0
= 5251 413
imp 5252 83
all 5253
imp 5254 83
+ 875 0
+ 413 8
= 5256 5257
imp 5258 83
all 5259
imp 5260 83
imp 92 5261
imp 5255 5262
all 5263
+ 282 383
+ 5265 268
+ 5266 228
+ 5267 0
= 5268 96
imp 5269 83
all 5270
imp 5271 83
+ 5267 20
+ 5273 0
= 5274 119
imp 5275 83
all 5276
imp 5277 83
imp 92 5278
imp 5272 5279
all 5280
all 5281
spec 128 430 261
spec 5282 367 5283
spec 5264 147 5284
spec 5250 8 5285
= 112 356
imp 5287 83
all 5288
imp 5289 83
+ 371 0
= 5291 355
imp 5292 83
all 5293
imp 5294 83
+ 391 0
= 5296 385
imp 5297 83
all 5298
imp 5299 83
= 2841 8
imp 5301 83
all 5302
imp 5303 83
+ 385 8
= 5239 5305
imp 5306 83
all 5307
imp 5308 83
imp 5304 5309
imp 5300 5310
+ 872 0
= 5312 411
imp 5313 83
all 5314
imp 5315 83
+ 1190 0
+ 411 8
= 5317 5318
imp 5319 83
all 5320
imp 5321 83
imp 92 5322
imp 5316 5323
all 5324
+ 5266 0
= 5326 96
imp 5327 83
all 5328
imp 5329 83
+ 5266 20
+ 5331 0
= 5332 119
imp 5333 83
all 5334
imp 5335 83
imp 92 5336
imp 5330 5337
all 5338
all 5339
spec 128 429 261
spec 5340 366 5341
spec 5325 96 5342
spec 5311 251 5343
= 2841 96
imp 5345 83
all 5346
imp 5347 83
+ 370 0
= 5349 354
imp 5350 83
all 5351
imp 5352 83
+ 390 0
= 5354 384
imp 5355 83
all 5356
imp 5357 83
= 238 8
imp 5359 83
all 5360
imp 5361 83
+ 384 8
= 5296 5363
imp 5364 83
all 5365
imp 5366 83
imp 5362 5367
imp 5358 5368
+ 871 0
= 5370 410
imp 5371 83
all 5372
imp 5373 83
+ 1475 0
+ 410 8
= 5375 5376
imp 5377 83
all 5378
imp 5379 83
imp 92 5380
imp 5374 5381
all 5382
+ 5265 0
= 5384 96
imp 5385 83
all 5386
imp 5387 83
+ 5265 20
+ 5389 0
= 5390 119
imp 5391 83
all 5392
imp 5393 83
imp 92 5394
imp 5388 5395
all 5396
all 5397
spec 128 428 261
spec 5398 365 5399
spec 5383 111 5400
spec 5369 20 5401
+ 272 0
= 5403 206
imp 5404 83
all 5405
imp 5406 83
+ 266 0
= 5408 353
imp 5409 83
all 5410
imp 5411 83
= 230 383
imp 5413 83
all 5414
imp 5415 83
+ 320 0
= 5417 8
imp 5418 83
all 5419
imp 5420 83
+ 383 8
= 5354 5422
imp 5423 83
all 5424
imp 5425 83
imp 5421 5426
imp 5416 5427
+ 269 0
= 5429 409
imp 5430 83
all 5431
imp 5432 83
+ 1804 0
+ 409 8
= 5434 5435
imp 5436 83
all 5437
imp 5438 83
imp 92 5439
imp 5433 5440
all 5441
+ 282 0
= 5443 96
imp 5444 83
all 5445
imp 5446 83
+ 282 20
+ 5448 0
= 5449 119
imp 5450 83
all 5451
imp 5452 83
imp 92 5453
imp 5447 5454
all 5455
all 5456
spec 128 245 261
spec 5457 320 5458
spec 5442 262 5459
spec 5428 207 5460
= 245 320
= 230 8
imp 5463 83
all 5464
imp 5465 83
imp 1814 5466
spec 94 245 261
spec 5467 320 5468
= 0 353
refl 320
law 5471
subst 5470 320 245 261 5472
mp 5462 5469 5473
mp 5412 5461 5474
imp 1792 5421
spec 94 262 261
spec 5476 207 5477
mp 334 5478 261
mp 5407 5475 5479
mp 5353 5402 5480
= 111 20
imp 1184 5362
spec 94 111 261
spec 5483 20 5484
refl 20
law 5486
subst 258 20 111 261 5487
mp 5482 5485 5488
mp 5348 5481 5489
mp 5295 5344 5490
= 96 251
imp 1178 5304
spec 94 96 261
spec 5493 251 5494
= 0 356
refl 251
law 5497
subst 5496 251 96 261 5498
mp 5492 5495 5499
mp 5290 5491 5500
mp 5238 5286 5501
mp 178 5502 261
mp 378 5233 5503
mp 364 369 5504
intro 5505
mp 350 352 5506
mp 92 349 5507
+ 271 0
= 5509 8
imp 5510 83
all 5511
imp 5512 83
imp 5513 83
imp 5514 345
spec 184 8 261
spec 5515 0 5516
+ 372 8
s 5518
+ 5519 0
= 5520 5518
imp 5521 83
all 5522
imp 5523 83
+ 430 0
spec 143 5525 261
+ 357 130
+ 5527 0
= 5528 5518
imp 5529 83
all 5530
imp 5531 83
= 5520 5527
imp 5533 83
all 5534
imp 5535 83
+ 392 20
s 5537
+ 5538 0
+ 386 271
= 5539 5540
imp 5541 83
all 5542
imp 5543 83
+ 5540 0
= 5545 8
imp 5546 83
all 5547
imp 5548 83
= 5539 8
imp 5550 83
all 5551
imp 5552 83
imp 5549 5553
imp 5544 5554
+ 873 96
s 5556
+ 5557 0
= 5558 20
imp 5559 83
all 5560
imp 5561 83
= 5558 8
imp 5563 83
all 5564
imp 5565 83
imp 92 5566
imp 5562 5567
all 5568
+ 367 9
s 5525
spec 109 5571 261
spec 5569 5570 5572
spec 5555 5525 5573
+ 5571 1
= 5575 5570
spec 5534 1 261
+ 5519 1
= 5578 0
= 0 5527
= 5527 0
+ 441 469
+ 51 5582
+ 3625 5583
+ 3624 5582
= 5585 452
+ 442 487
+ 3629 5587
= 5588 494
+ 51 5587
+ 3632 5590
= 5591 499
imp 5589 5592
imp 597 5593
+ 443 513
+ 3637 5595
= 5596 8
+ 51 5595
+ 3640 5598
= 5599 520
imp 5597 5600
imp 597 5601
all 5602
+ 444 536
+ 3646 5604
= 5605 8
+ 51 5604
+ 3649 5607
= 5608 217
imp 5606 5609
imp 616 5610
all 5611
all 5612
spec 3666 5582 3667
spec 5613 54 5614
spec 5603 452 5615
spec 5594 0 5616
mp 597 5617 665
+ 55 487
+ 3677 5619
= 5620 603
imp 599 5621
imp 476 5622
+ 55 513
+ 3684 5624
= 5625 520
imp 608 5626
imp 476 5627
all 5628
+ 55 536
+ 3692 5630
= 5631 217
imp 618 5632
imp 525 5633
all 5634
all 5635
spec 3706 469 3707
spec 5636 54 5637
spec 5629 451 5638
spec 5623 8 5639
mp 476 5640 592
mp 595 5641 853
mp 5586 5618 5642
= 9 5583
= 5527 3768
imp 866 5645
imp 3767 5646
= 5540 11
imp 2546 5648
imp 3772 5649
all 5650
spec 3783 9 3784
spec 5651 3625 5652
spec 5647 5583 5653
mp 3765 5654 5181
= 2108 0
+ 1817 2284
+ 470 2283
= 5658 5582
+ 488 2291
= 5660 5587
+ 1834 2295
= 5662 5590
imp 5661 5663
imp 900 5664
+ 514 2303
= 5666 8
+ 1847 2307
= 5668 930
imp 5667 5669
imp 900 5670
all 5671
+ 537 2316
= 5673 8
+ 1861 2320
= 5675 217
imp 5674 5676
imp 935 5677
all 5678
all 5679
spec 1884 2283 1885
spec 5680 1 5681
spec 5672 5582 5682
spec 5665 0 5683
mp 900 5684 981
+ 601 2350
= 5686 5619
imp 3014 5687
imp 476 5688
+ 610 2358
= 5690 520
imp 3021 5691
imp 476 5692
all 5693
+ 620 2367
= 5695 217
imp 3029 5696
imp 525 5697
all 5698
all 5699
spec 3470 2282 3471
spec 5700 54 5701
spec 5694 469 5702
spec 5689 8 5703
mp 476 5704 592
mp 3012 5705 3062
mp 5659 5685 5706
= 2108 2097
imp 187 5708
imp 2096 5709
= 1758 11
imp 2530 5711
imp 2101 5712
all 5713
spec 2113 8 2114
spec 5714 1817 5715
spec 5710 2284 5716
mp 2094 5717 2183
mp 2521 5718 2809
subst 5656 5657 5583 5707 5719
spec 197 8 261
subst 866 2964 5583 5720 5721
mp 5644 5655 5722
subst 5581 5584 453 5643 5723
refl 5570
law 5725
subst 5580 5570 453 5724 5726
= 5571 453
= 5519 3380
= 5578 3383
imp 3382 5730
imp 5729 5731
= 5538 8
+ 5538 1
= 5734 11
imp 3382 5735
imp 5733 5736
all 5737
= 5557 8
+ 5557 20
= 5740 11
imp 187 5741
imp 5739 5742
all 5743
all 5744
spec 194 5571 261
spec 5745 1 5746
spec 5738 453 5747
spec 5732 3115 5748
= 5519 0
+ 54 5525
+ 54 5518
= 5752 0
= 5525 3408
= 5518 0
= 5752 2097
imp 5755 5756
imp 2096 5757
= 5537 0
+ 54 5537
= 5760 11
imp 5759 5761
imp 2101 5762
all 5763
spec 2113 5525 2114
spec 5764 1817 5765
spec 5758 3408 5766
mp 2094 5767 2183
+ 461 2967
+ 460 2966
= 5770 460
+ 482 2971
= 5772 482
+ 496 2974
= 5774 3414
imp 5773 5775
imp 476 5776
+ 508 2979
= 5778 8
+ 517 2982
= 5780 520
imp 5779 5781
imp 476 5782
all 5783
+ 531 2988
= 5785 8
+ 540 2991
= 5787 217
imp 5786 5788
imp 525 5789
all 5790
all 5791
spec 564 2966 587
spec 5792 54 5793
spec 5784 460 5794
spec 5777 0 5795
mp 476 5796 592
+ 600 3015
= 5798 600
imp 3676 5799
imp 597 5800
+ 609 3022
= 5802 520
imp 3683 5803
imp 597 5804
all 5805
+ 619 3030
= 5807 217
imp 3691 5808
imp 616 5809
all 5810
all 5811
spec 637 2282 660
spec 5812 54 5813
spec 5806 459 5814
spec 5801 8 5815
mp 597 5816 665
mp 3674 5817 3762
mp 5771 5797 5818
= 5518 861
imp 88 5820
imp 859 5821
= 5537 11
imp 187 5823
imp 865 5824
all 5825
spec 880 0 881
spec 5826 461 5827
spec 5822 2967 5828
mp 857 5829 2962
mp 3065 5830 3105
subst 5755 5769 3408 5819 5831
mp 5754 5768 5832
subst 5753 3409 453 3608 5833
spec 197 5525 261
subst 5750 5751 453 5834 5835
mp 5728 5749 5836
mp 3378 5837 5227
subst 5579 3116 453 3377 5838
subst 5579 453 5570 5727 5839
mp 5576 5577 5840
intro 5841
mp 5536 5574 5842
+ 357 0
= 5844 372
imp 5845 83
all 5846
imp 5847 83
+ 386 0
= 5849 392
imp 5850 83
all 5851
imp 5852 83
+ 392 8
= 5545 5854
imp 5855 83
all 5856
imp 5857 83
imp 5513 5858
imp 5853 5859
+ 413 0
= 5861 873
imp 5862 83
all 5863
imp 5864 83
+ 3778 0
+ 873 8
= 5866 5867
imp 5868 83
all 5869
imp 5870 83
imp 92 5871
imp 5865 5872
all 5873
+ 269 228
+ 5875 281
+ 5876 206
+ 111 54
+ 5877 5878
+ 5879 0
= 5880 96
imp 5881 83
all 5882
imp 5883 83
+ 5879 20
+ 5885 0
= 5886 119
imp 5887 83
all 5888
imp 5889 83
imp 92 5890
imp 5884 5891
all 5892
all 5893
spec 128 367 261
spec 5894 430 5895
spec 5874 9 5896
spec 5860 0 5897
+ 356 0
= 5899 111
imp 5900 83
all 5901
imp 5902 83
+ 355 0
= 5904 371
imp 5905 83
all 5906
imp 5907 83
+ 385 0
= 5909 391
imp 5910 83
all 5911
imp 5912 83
+ 235 0
= 5914 8
imp 5915 83
all 5916
imp 5917 83
+ 391 8
= 5849 5919
imp 5920 83
all 5921
imp 5922 83
imp 5918 5923
imp 5913 5924
+ 411 0
= 5926 872
imp 5927 83
all 5928
imp 5929 83
+ 4032 0
+ 872 8
= 5931 5932
imp 5933 83
all 5934
imp 5935 83
imp 92 5936
imp 5930 5937
all 5938
+ 5877 0
= 5940 96
imp 5941 83
all 5942
imp 5943 83
+ 5877 20
+ 5945 0
= 5946 119
imp 5947 83
all 5948
imp 5949 83
imp 92 5950
imp 5944 5951
all 5952
all 5953
spec 128 366 261
spec 5954 429 5955
spec 5939 251 5956
spec 5925 96 5957
= 97 207
imp 5959 83
all 5960
imp 5961 83
+ 354 0
= 5963 370
imp 5964 83
all 5965
imp 5966 83
+ 384 0
= 5968 390
imp 5969 83
all 5970
imp 5971 83
= 112 8
imp 5973 83
all 5974
imp 5975 83
+ 390 8
= 5909 5977
imp 5978 83
all 5979
imp 5980 83
imp 5976 5981
imp 5972 5982
+ 410 0
= 5984 871
imp 5985 83
all 5986
imp 5987 83
+ 4272 0
+ 871 8
= 5989 5990
imp 5991 83
all 5992
imp 5993 83
imp 92 5994
imp 5988 5995
all 5996
+ 5876 0
= 5998 96
imp 5999 83
all 6000
imp 6001 83
+ 5876 20
+ 6003 0
= 6004 119
imp 6005 83
all 6006
imp 6007 83
imp 92 6008
imp 6002 6009
all 6010
all 6011
spec 128 365 261
spec 6012 428 6013
spec 5997 20 6014
spec 5983 111 6015
= 238 272
imp 6017 83
all 6018
imp 6019 83
+ 353 0
= 6021 266
imp 6022 83
all 6023
imp 6024 83
+ 383 0
= 6026 229
imp 6027 83
all 6028
imp 6029 83
+ 228 0
= 6031 8
imp 6032 83
all 6033
imp 6034 83
+ 229 8
= 5968 6036
imp 6037 83
all 6038
imp 6039 83
imp 6035 6040
imp 6030 6041
+ 409 0
= 6043 269
imp 6044 83
all 6045
imp 6046 83
+ 4523 0
+ 269 8
= 6048 6049
imp 6050 83
all 6051
imp 6052 83
imp 92 6053
imp 6047 6054
all 6055
+ 5875 0
= 6057 96
imp 6058 83
all 6059
imp 6060 83
+ 5875 20
+ 6062 0
= 6063 119
imp 6064 83
all 6065
imp 6066 83
imp 92 6067
imp 6061 6068
all 6069
all 6070
spec 128 320 261
spec 6071 245 6072
spec 6056 207 6073
spec 6042 262 6074
= 6026 8
imp 6076 83
all 6077
imp 6078 83
imp 4533 6079
spec 94 320 261
spec 6080 245 6081
mp 333 6082 261
mp 6025 6075 6083
= 207 262
imp 1469 6035
spec 94 207 261
spec 6086 262 6087
= 0 272
refl 262
law 6090
subst 6089 262 207 261 6091
mp 6085 6088 6092
mp 6020 6084 6093
mp 5967 6016 6094
imp 2530 5976
spec 94 20 261
spec 6096 111 6097
mp 325 6098 261
mp 5962 6095 6099
mp 5908 5958 6100
imp 4020 5918
spec 94 251 261
spec 6102 96 6103
mp 252 6104 261
mp 5903 6101 6105
mp 5848 5898 6106
mp 166 6107 261
mp 5532 5843 6108
mp 5524 5526 6109
intro 6110
mp 182 5517 6111
mp 158 5508 6112
intro 6113
intro 6114
intro 6115
intro 6116
gen 6117
gen 6118
gen 6119
gen 6120
gen 6121
gen 6122
spec 341 228 6123
spec 332 207 6124
spec 319 96 6125
spec 306 20 6126
spec 293 8 6127
spec 279 0 6128
mp 265 6129 261
mp 263 6130 261
mp 243 6131 261
mp 252 6132 261
intro 6133
= 267 228
= 280 268
= 5408 269
= 6031 268
imp 6138 83
all 6139
imp 6140 83
= 5408 8
imp 6142 83
all 6143
imp 6144 83
imp 6141 6145
imp 6137 6146
imp 6136 6147
= 6049 281
= 230 282
+ 268 0
= 6151 281
imp 6152 83
all 6153
imp 6154 83
imp 6155 166
imp 6150 6156
imp 6149 6157
all 6158
+ 282 8
= 6160 295
= 131 296
= 97 295
imp 6163 83
all 6164
imp 6165 83
imp 6166 166
imp 6162 6167
imp 6161 6168
all 6169
all 6170
+ 271 8
= 6172 308
= 131 309
= 97 111
imp 6175 83
all 6176
imp 6177 83
imp 6178 166
imp 6174 6179
imp 6173 6180
all 6181
all 6182
all 6183
= 6172 111
= 131 284
imp 6186 6179
imp 6185 6187
all 6188
all 6189
all 6190
all 6191
imp 158 83
spec 180 0 261
spec 179 8 6194
+ 207 6172
+ 6196 111
+ 6197 20
s 6198
+ 6199 0
= 6200 6198
imp 6201 83
all 6202
imp 6203 83
+ 111 131
+ 6205 96
+ 6206 8
spec 143 6207 261
+ 284 20
+ 6209 245
+ 6210 96
+ 6211 8
+ 6212 0
= 6213 6198
imp 6214 83
all 6215
imp 6216 83
= 6200 6212
imp 6218 83
all 6219
imp 6220 83
+ 206 6209
+ 6222 207
+ 6223 96
s 6224
+ 6225 0
+ 264 266
+ 6227 111
+ 6228 20
= 6226 6229
imp 6230 83
all 6231
imp 6232 83
+ 6229 0
= 6234 8
imp 6235 83
all 6236
imp 6237 83
= 6226 8
imp 6239 83
all 6240
imp 6241 83
imp 6238 6242
imp 6233 6243
+ 228 264
+ 6245 206
+ 6246 111
s 6247
+ 6248 0
= 6249 20
imp 6250 83
all 6251
imp 6252 83
= 6249 8
imp 6254 83
all 6255
imp 6256 83
imp 92 6257
imp 6253 6258
all 6259
+ 6172 284
+ 6261 20
+ 6262 0
s 6207
spec 109 6264 261
spec 6260 6263 6265
spec 6244 6207 6266
+ 6264 1
= 6268 6263
spec 6219 1 261
+ 6199 1
= 6271 0
+ 444 446
+ 443 6273
+ 442 6274
+ 441 6275
+ 55 6276
= 0 6212
= 6212 0
+ 51 6276
+ 464 1
+ 463 6281
+ 199 6282
+ 462 6283
+ 55 6284
+ 6280 6285
+ 6276 6284
= 6287 6276
+ 51 459
+ 55 2282
+ 6289 6290
+ 55 459
= 6291 6292
imp 3674 6293
imp 476 6294
= 3675 8
= 3678 520
imp 6296 6297
imp 476 6298
all 6299
= 3685 217
imp 3683 6301
imp 525 6302
all 6303
all 6304
+ 530 96
= 6306 8
+ 3692 557
= 6308 217
imp 6307 6309
imp 525 6310
all 6311
all 6312
all 6313
spec 573 6276 586
spec 6314 6284 6315
spec 6305 54 6316
spec 6300 6276 6317
spec 6295 0 6318
mp 476 6319 592
+ 6275 6283
= 6321 6275
+ 55 458
+ 51 2281
+ 6323 6324
= 6325 6323
imp 3714 6326
imp 597 6327
= 3715 8
= 3717 520
imp 6329 6330
imp 597 6331
all 6332
= 3723 217
imp 3722 6334
imp 616 6335
all 6336
all 6337
+ 529 96
= 6339 8
+ 689 630
= 6341 217
imp 6340 6342
imp 616 6343
all 6344
all 6345
all 6346
spec 646 6275 659
spec 6347 6283 6348
spec 6338 54 6349
spec 6333 6275 6350
spec 6328 8 6351
mp 597 6352 665
+ 6274 6282
= 6354 6274
+ 55 457
+ 51 891
+ 6356 6357
= 6358 6356
imp 1074 6359
imp 597 6360
= 1075 8
= 3741 520
imp 6362 6363
imp 597 6364
all 6365
= 3745 217
imp 1084 6367
imp 616 6368
all 6369
all 6370
+ 528 96
= 6372 8
+ 735 630
= 6374 217
imp 6373 6375
imp 616 6376
all 6377
all 6378
all 6379
spec 646 6274 659
spec 6380 6282 6381
spec 6371 54 6382
spec 6366 6274 6383
spec 6361 20 6384
mp 597 6385 665
+ 6273 6281
= 6387 6273
+ 55 456
+ 51 890
+ 6389 6390
= 6391 6389
imp 1117 6392
imp 597 6393
= 1118 8
= 1121 520
imp 6395 6396
imp 597 6397
all 6398
= 1128 217
imp 1126 6400
imp 616 6401
all 6402
all 6403
+ 527 96
= 6405 8
+ 781 630
= 6407 217
imp 6406 6408
imp 616 6409
all 6410
all 6411
all 6412
spec 646 6273 659
spec 6413 6281 6414
spec 6404 54 6415
spec 6399 6273 6416
spec 6394 96 6417
mp 597 6418 665
spec 1152 111 1165
mp 597 6420 665
mp 1147 6421 843
mp 6388 6419 6422
mp 6355 6386 6423
mp 6322 6353 6424
mp 6288 6320 6425
= 0 6285
= 6262 6280
= 6211 3624
+ 3624 0
= 6212 6430
imp 88 6431
imp 6429 6432
= 6228 8
= 6229 11
imp 187 6435
imp 6434 6436
all 6437
+ 267 229
+ 6439 207
= 6440 8
+ 6440 20
= 6442 11
imp 187 6443
imp 6441 6444
all 6445
all 6446
spec 194 6262 261
spec 6447 0 6448
spec 6438 6280 6449
spec 6433 6285 6450
= 6211 0
+ 199 6274
+ 441 6453
+ 51 6454
+ 442 6282
+ 462 6456
+ 51 6457
+ 6455 6458
+ 6454 6457
= 6460 6276
+ 51 887
+ 51 893
+ 6462 6463
= 6464 6289
imp 984 6465
imp 900 6466
= 985 8
+ 51 902
+ 6469 988
= 6470 930
imp 6468 6471
imp 900 6472
all 6473
+ 51 918
+ 6475 996
= 6476 217
imp 994 6477
imp 935 6478
all 6479
all 6480
+ 937 96
= 6482 8
+ 51 937
+ 6484 630
= 6485 217
imp 6483 6486
imp 935 6487
all 6488
all 6489
all 6490
spec 974 6454 975
spec 6491 6457 6492
spec 6481 1 6493
spec 6474 6276 6494
spec 6467 0 6495
mp 900 6496 981
+ 6453 6456
= 6498 6275
+ 55 886
+ 51 892
+ 6500 6501
= 6502 6323
imp 1029 6503
imp 597 6504
= 1030 8
= 1034 520
imp 6506 6507
imp 597 6508
all 6509
= 1042 217
imp 1039 6511
imp 616 6512
all 6513
all 6514
+ 936 96
= 6516 8
+ 1049 630
= 6518 217
imp 6517 6519
imp 616 6520
all 6521
all 6522
all 6523
spec 646 6453 659
spec 6524 6456 6525
spec 6515 54 6526
spec 6510 6275 6527
spec 6505 8 6528
mp 597 6529 665
+ 51 457
+ 55 891
+ 6531 6532
= 6533 6356
imp 1074 6534
imp 476 6535
= 1079 520
imp 6362 6537
imp 476 6538
all 6539
= 1087 217
imp 1084 6541
imp 525 6542
all 6543
all 6544
+ 1094 557
= 6546 217
imp 6373 6547
imp 525 6548
all 6549
all 6550
all 6551
spec 573 6274 586
spec 6552 6282 6553
spec 6545 54 6554
spec 6540 6274 6555
spec 6536 20 6556
mp 476 6557 592
mp 6355 6558 6423
mp 6499 6530 6559
mp 6461 6497 6560
= 20 6458
= 6261 6455
+ 462 887
= 6210 6564
+ 6564 0
= 6211 6566
imp 2530 6567
imp 6565 6568
= 6227 8
= 6228 11
imp 1178 6571
imp 6570 6572
all 6573
= 6439 8
+ 6439 20
= 6576 11
imp 187 6577
imp 6575 6578
all 6579
all 6580
spec 194 6261 261
spec 6581 20 6582
spec 6574 6455 6583
spec 6569 6458 6584
= 6210 0
+ 464 54
+ 443 6587
+ 199 6588
+ 441 6589
+ 51 6590
+ 444 54
+ 463 6592
+ 199 6593
+ 462 6594
+ 51 6595
+ 6591 6596
+ 6590 6595
= 6598 6454
+ 442 4534
+ 6600 1489
= 6601 887
+ 51 6600
+ 51 1489
+ 6603 6604
= 6605 6462
imp 6602 6606
imp 900 6607
+ 443 4541
+ 6609 1501
= 6610 8
+ 51 6609
+ 6612 1571
= 6613 930
imp 6611 6614
imp 900 6615
all 6616
+ 444 4551
+ 6618 1516
= 6619 8
+ 51 6618
+ 6621 1579
= 6622 217
imp 6620 6623
imp 935 6624
all 6625
all 6626
+ 445 4562
+ 6628 96
= 6629 8
+ 51 6628
+ 6631 630
= 6632 217
imp 6630 6633
imp 935 6634
all 6635
all 6636
all 6637
spec 974 6590 975
spec 6638 6595 6639
spec 6627 1 6640
spec 6617 6454 6641
spec 6608 0 6642
mp 900 6643 981
+ 6589 6594
= 6645 6453
+ 4534 1488
= 6647 886
+ 55 4534
+ 51 1488
+ 6649 6650
= 6651 6500
imp 6648 6652
imp 597 6653
+ 4541 1500
= 6655 8
+ 55 4541
+ 6657 1616
= 6658 520
imp 6656 6659
imp 597 6660
all 6661
+ 4551 1515
= 6663 8
+ 55 4551
+ 6665 1624
= 6666 217
imp 6664 6667
imp 616 6668
all 6669
all 6670
+ 4562 96
= 6672 8
+ 55 4562
+ 6674 630
= 6675 217
imp 6673 6676
imp 616 6677
all 6678
all 6679
all 6680
spec 646 6589 659
spec 6681 6594 6682
spec 6671 54 6683
spec 6662 6453 6684
spec 6654 8 6685
mp 597 6686 665
+ 6588 6593
= 6688 6274
+ 4283 1487
= 6690 457
+ 51 4283
+ 51 1487
+ 6692 6693
= 6694 6531
imp 6691 6695
imp 900 6696
+ 4291 1499
= 6698 8
+ 4681 1661
= 6700 930
imp 6699 6701
imp 900 6702
all 6703
+ 4302 1514
= 6705 8
+ 4688 1668
= 6707 217
imp 6706 6708
imp 935 6709
all 6710
all 6711
+ 4314 96
= 6713 8
+ 4696 630
= 6715 217
imp 6714 6716
imp 935 6717
all 6718
all 6719
all 6720
spec 974 6588 975
spec 6721 6593 6722
spec 6712 1 6723
spec 6704 6274 6724
spec 6697 20 6725
mp 900 6726 981
+ 6587 6592
= 6728 6273
+ 466 1486
= 6730 456
+ 55 466
+ 51 1486
+ 6732 6733
= 6734 6389
imp 6731 6735
imp 597 6736
+ 484 1498
= 6738 8
+ 4473 1703
= 6740 520
imp 6739 6741
imp 597 6742
all 6743
+ 510 1513
= 6745 8
+ 4478 1710
= 6747 217
imp 6746 6748
imp 616 6749
all 6750
all 6751
+ 533 96
= 6753 8
+ 4484 630
= 6755 217
imp 6754 6756
imp 616 6757
all 6758
all 6759
all 6760
spec 646 6587 659
spec 6761 6592 6762
spec 6752 54 6763
spec 6744 6273 6764
spec 6737 96 6765
mp 597 6766 665
+ 808 1743
= 6768 807
imp 1742 6769
imp 476 6770
= 6768 520
imp 1748 6772
imp 476 6773
all 6774
= 6768 217
imp 1748 6776
imp 525 6777
all 6778
all 6779
spec 2080 54 2081
spec 6780 54 6781
spec 6775 446 6782
spec 6771 111 6783
mp 476 6784 592
mp 1742 6785 1781
mp 6729 6767 6786
mp 6689 6727 6787
mp 6646 6687 6788
mp 6599 6644 6789
= 284 6596
= 6172 6591
+ 462 6600
= 6209 6793
+ 6793 0
= 6210 6795
imp 4764 6796
imp 6794 6797
= 264 8
= 6227 11
imp 1814 6800
imp 6799 6801
all 6802
= 267 8
+ 267 20
= 6805 11
imp 187 6806
imp 6804 6807
all 6808
all 6809
spec 194 6172 261
spec 6810 284 6811
spec 6803 6591 6812
spec 6798 6596 6813
= 6209 0
+ 462 6589
+ 51 6816
+ 441 6283
+ 51 6818
+ 6817 6819
+ 6816 6818
= 6821 6590
+ 4535 2548
= 6823 6600
+ 51 4535
+ 51 2548
+ 6825 6826
= 6827 6603
imp 6824 6828
imp 900 6829
+ 4542 2554
= 6831 8
+ 4597 2593
= 6833 930
imp 6832 6834
imp 900 6835
all 6836
+ 4552 2563
= 6838 8
+ 4604 2600
= 6840 217
imp 6839 6841
imp 935 6842
all 6843
all 6844
+ 4563 96
= 6846 8
+ 4612 630
= 6848 217
imp 6847 6849
imp 935 6850
all 6851
all 6852
all 6853
spec 974 6816 975
spec 6854 6818 6855
spec 6845 1 6856
spec 6837 6590 6857
spec 6830 0 6858
mp 900 6859 981
+ 6589 6283
= 6861 6589
+ 4534 2281
= 6863 4534
+ 51 4534
+ 55 2281
+ 6865 6866
= 6867 6649
imp 6864 6868
imp 476 6869
+ 4541 2289
= 6871 8
+ 4639 2620
= 6873 520
imp 6872 6874
imp 476 6875
all 6876
+ 4551 2301
= 6878 8
+ 4646 2625
= 6880 217
imp 6879 6881
imp 525 6882
all 6883
all 6884
+ 4654 557
= 6886 217
imp 6673 6887
imp 525 6888
all 6889
all 6890
all 6891
spec 573 6589 586
spec 6892 6283 6893
spec 6885 54 6894
spec 6877 6589 6895
spec 6870 8 6896
mp 476 6897 592
+ 6588 6282
= 6899 6588
+ 6692 6357
= 6901 6692
imp 4678 6902
imp 900 6903
= 4679 8
+ 4681 2434
= 6906 930
imp 6905 6907
imp 900 6908
all 6909
+ 4688 2441
= 6911 217
imp 4687 6912
imp 935 6913
all 6914
all 6915
spec 6721 6282 6722
spec 6916 1 6917
spec 6910 6588 6918
spec 6904 20 6919
mp 900 6920 981
+ 6587 6281
= 6922 6587
+ 6732 6390
= 6924 6732
imp 2462 6925
imp 597 6926
= 2463 8
= 4717 520
imp 6928 6929
imp 597 6930
all 6931
= 4721 217
imp 2470 6933
imp 616 6934
all 6935
all 6936
spec 6761 6281 6762
spec 6937 54 6938
spec 6932 6587 6939
spec 6927 96 6940
mp 597 6941 665
spec 2492 111 2512
mp 900 6943 981
mp 597 6944 665
mp 6923 6942 6945
mp 6900 6921 6946
mp 6862 6898 6947
mp 6822 6860 6948
= 8 6819
= 271 6817
= 284 4536
+ 4536 0
= 6209 6953
imp 187 6954
imp 6952 6955
= 264 11
imp 2530 6957
imp 2535 6958
all 6959
+ 266 20
= 6961 11
imp 187 6962
imp 4749 6963
all 6964
all 6965
spec 194 271 261
spec 6966 8 6967
spec 6960 6817 6968
spec 6956 6819 6969
= 284 0
= 2658 0
+ 463 6587
+ 199 6973
+ 462 6974
+ 51 6975
+ 443 6281
+ 199 6977
+ 462 6978
+ 51 6979
+ 6976 6980
+ 6975 6979
= 6982 6816
+ 51 469
+ 51 1208
+ 6984 6985
= 6986 6825
imp 4796 6987
imp 900 6988
= 4797 8
= 4799 930
imp 6990 6991
imp 900 6992
all 6993
= 4805 217
imp 4804 6995
imp 935 6996
all 6997
all 6998
+ 536 96
= 7000 8
+ 620 630
= 7002 217
imp 7001 7003
imp 935 7004
all 7005
all 7006
all 7007
spec 974 6975 975
spec 7008 6979 7009
spec 6999 1 7010
spec 6994 6816 7011
spec 6989 0 7012
mp 900 7013 981
+ 6974 6978
= 7015 6589
+ 51 468
+ 51 1207
+ 7017 7018
= 7019 6865
imp 4824 7020
imp 900 7021
= 4825 8
= 4827 930
imp 7023 7024
imp 900 7025
all 7026
= 4833 217
imp 4832 7028
imp 935 7029
all 7030
all 7031
+ 535 96
= 7033 8
+ 690 630
= 7035 217
imp 7034 7036
imp 935 7037
all 7038
all 7039
all 7040
spec 974 6974 975
spec 7041 6978 7042
spec 7032 1 7043
spec 7027 6589 7044
spec 7022 8 7045
mp 900 7046 981
+ 6973 6977
= 7048 6588
+ 51 467
+ 51 1206
+ 7050 7051
= 7052 6692
imp 4852 7053
imp 900 7054
= 4853 8
= 4855 930
imp 7056 7057
imp 900 7058
all 7059
= 4861 217
imp 4860 7061
imp 935 7062
all 7063
all 7064
+ 534 96
= 7066 8
+ 736 630
= 7068 217
imp 7067 7069
imp 935 7070
all 7071
all 7072
all 7073
spec 974 6973 975
spec 7074 6977 7075
spec 7065 1 7076
spec 7060 6588 7077
spec 7055 20 7078
mp 900 7079 981
+ 51 466
+ 55 890
+ 7081 7082
= 7083 6732
imp 2462 7084
imp 476 7085
= 4879 520
imp 6928 7087
imp 476 7088
all 7089
= 4883 217
imp 2470 7091
imp 525 7092
all 7093
all 7094
+ 782 557
= 7096 217
imp 6754 7097
imp 525 7098
all 7099
all 7100
all 7101
spec 573 6587 586
spec 7102 6281 7103
spec 7095 54 7104
spec 7090 6587 7105
spec 7086 96 7106
mp 476 7107 592
mp 6923 7108 6945
mp 7049 7080 7109
mp 7016 7047 7110
mp 6983 7014 7111
= 96 6980
= 54 6976
+ 470 0
= 2658 7115
imp 1178 7116
imp 2118 7117
= 647 11
imp 1184 7119
imp 2101 7120
all 7121
spec 2113 96 2114
spec 7122 6976 7123
spec 7118 6980 7124
= 54 6975
spec 2122 6975 2124
= 54 6974
spec 2128 6974 2134
= 54 6973
spec 2138 6973 2144
= 54 6587
spec 2148 6587 2154
spec 2158 54 2164
mp 2166 7134 2177
mp 7132 7133 7135
mp 7130 7131 7136
mp 7128 7129 7137
mp 7126 7127 7138
mp 7114 7125 7139
= 0 1209
= 1209 0
+ 1 6979
= 2824 5
= 1208 0
+ 1 6978
= 2828 5
= 1207 0
+ 1 6977
= 2832 5
= 1206 0
+ 96 6281
= 2839 112
= 890 0
= 890 2
refl 6281
law 7156
subst 7155 464 1 2223 7157
subst 7154 899 1 2688 7158
refl 7152
law 7160
subst 7153 6281 1 7159 7161
+ 0 890
= 1206 7163
refl 6977
law 7165
subst 7164 443 96 2924 7166
subst 7151 7152 2914 7162 7167
subst 7151 2914 96 2916 7168
refl 7149
law 7170
subst 7150 6977 96 7169 7171
+ 0 1206
= 1207 7173
refl 6978
law 7175
subst 7174 199 1 2245 7176
subst 7148 7149 2900 7172 7177
subst 7148 2900 96 2901 7178
refl 7146
law 7180
subst 7147 6978 96 7179 7181
+ 0 1207
= 1208 7183
refl 6979
law 7185
subst 7184 462 1 2256 7186
subst 7145 7146 2900 7182 7187
subst 7145 2900 96 2901 7188
refl 7143
law 7190
subst 7144 6979 96 7189 7191
+ 0 1208
= 1209 7193
refl 6980
law 7195
subst 7194 51 1 2267 7196
subst 7142 7143 2900 7192 7197
subst 7142 2900 96 2901 7198
subst 7141 6980 96 7199 7196
mp 7113 7140 7200
subst 6972 6981 6817 7112 7201
spec 197 96 261
subst 6971 1758 6817 7202 7203
mp 6951 6970 7204
= 0 2549
= 2549 0
+ 1 6818
= 2676 5
= 2548 0
+ 8 6283
= 2683 28
= 2281 0
+ 1 6282
= 2689 5
= 891 0
+ 1 6281
= 2693 5
refl 7217
law 7219
subst 7218 6281 1 7159 7220
= 891 7163
refl 6282
law 7223
subst 7222 463 1 2234 7224
subst 7216 7217 899 7221 7225
subst 7216 899 1 2688 7226
refl 7214
law 7228
subst 7215 6282 1 7227 7229
+ 0 891
= 2281 7231
refl 6283
law 7233
subst 7232 199 1 2245 7234
subst 7213 7214 899 7230 7235
subst 7213 899 1 2688 7236
refl 7211
law 7238
subst 7212 6283 1 7237 7239
+ 0 2281
= 2548 7241
refl 6818
law 7243
subst 7242 441 8 2793 7244
subst 7210 7211 2769 7240 7245
subst 7210 2769 8 2771 7246
refl 7208
law 7248
subst 7209 6818 8 7247 7249
+ 0 2548
= 2549 7251
refl 6819
law 7253
subst 7252 51 1 2267 7254
subst 7207 7208 2763 7250 7255
subst 7207 2763 8 2764 7256
subst 7206 6819 8 7257 7254
mp 6950 7205 7258
subst 6815 6820 6591 6949 7259
mp 6792 6814 7260
+ 444 1
+ 463 7262
+ 199 7263
+ 462 7264
+ 51 7265
+ 6976 7266
+ 6975 7265
= 7268 6595
+ 51 1821
+ 6984 7270
= 7271 6604
imp 1892 7272
imp 900 7273
= 1893 8
= 1896 930
imp 7275 7276
imp 900 7277
all 7278
= 1903 217
imp 1901 7280
imp 935 7281
all 7282
all 7283
spec 7008 7265 7009
spec 7284 1 7285
spec 7279 6595 7286
spec 7274 0 7287
mp 900 7288 981
+ 6974 7264
= 7290 6594
+ 51 1820
+ 7017 7292
= 7293 6650
imp 1934 7294
imp 900 7295
= 1935 8
= 1938 930
imp 7297 7298
imp 900 7299
all 7300
= 1945 217
imp 1943 7302
imp 935 7303
all 7304
all 7305
spec 7041 7264 7042
spec 7306 1 7307
spec 7301 6594 7308
spec 7296 8 7309
mp 900 7310 981
+ 6973 7263
= 7312 6593
+ 51 1819
+ 7050 7314
= 7315 6693
imp 1976 7316
imp 900 7317
= 1977 8
= 1980 930
imp 7319 7320
imp 900 7321
all 7322
= 1987 217
imp 1985 7324
imp 935 7325
all 7326
all 7327
spec 7074 7263 7075
spec 7328 1 7329
spec 7323 6593 7330
spec 7318 20 7331
mp 900 7332 981
+ 6587 7262
= 7334 6592
+ 51 1818
+ 7081 7336
= 7337 6733
imp 2018 7338
imp 900 7339
= 2019 8
= 2022 930
imp 7341 7342
imp 900 7343
all 7344
= 2029 217
imp 2027 7346
imp 935 7347
all 7348
all 7349
+ 782 630
= 7351 217
imp 6754 7352
imp 935 7353
all 7354
all 7355
all 7356
spec 974 6587 975
spec 7357 7262 7358
spec 7350 1 7359
spec 7345 6592 7360
spec 7340 96 7361
mp 900 7362 981
spec 2063 111 2084
mp 476 7364 592
mp 597 7365 665
mp 7335 7363 7366
mp 7313 7333 7367
mp 7291 7311 7368
mp 7269 7289 7369
= 111 7266
= 647 7115
imp 1184 7372
imp 2118 7373
spec 4910 6976 4911
spec 7374 7266 7375
mp 7114 7376 7139
= 0 1822
= 1822 0
+ 1 7265
= 2193 5
= 1821 0
+ 1 7264
= 2197 5
= 1820 0
+ 1 7263
= 2201 5
= 1819 0
+ 1 7262
= 2205 5
= 1818 0
= 1818 2
refl 7262
law 7393
subst 7392 444 111 2847 7394
subst 7391 2836 111 2838 7395
refl 7389
law 7397
subst 7390 7262 111 7396 7398
+ 0 1818
= 1819 7400
refl 7263
law 7402
subst 7401 463 1 2234 7403
subst 7388 7389 2818 7399 7404
subst 7388 2818 111 2819 7405
refl 7386
law 7407
subst 7387 7263 111 7406 7408
+ 0 1819
= 1820 7410
refl 7264
law 7412
subst 7411 199 1 2245 7413
subst 7385 7386 2818 7409 7414
subst 7385 2818 111 2819 7415
refl 7383
law 7417
subst 7384 7264 111 7416 7418
+ 0 1820
= 1821 7420
refl 7265
law 7422
subst 7421 462 1 2256 7423
subst 7382 7383 2818 7419 7424
subst 7382 2818 111 2819 7425
refl 7380
law 7427
subst 7381 7265 111 7426 7428
+ 0 1821
= 1822 7430
refl 7266
law 7432
subst 7431 51 1 2267 7433
subst 7379 7380 2818 7429 7434
subst 7379 2818 111 2819 7435
subst 7378 7266 111 7436 7433
mp 7371 7377 7437
subst 4765 7267 6596 7370 7438
subst 4764 2658 6596 7439 4917
mp 6791 7261 7440
subst 6586 6597 6455 6790 7441
mp 6563 6585 7442
= 0 894
= 894 0
+ 1 6457
= 2906 5
= 893 0
+ 1 6456
= 2910 5
= 892 0
+ 20 6282
= 2917 97
refl 7452
law 7454
subst 7453 6282 1 7227 7455
= 892 7231
refl 6456
law 7458
subst 7457 442 20 2728 7459
subst 7451 7452 2680 7456 7460
subst 7451 2680 20 2682 7461
refl 7449
law 7463
subst 7450 6456 20 7462 7464
+ 0 892
= 893 7466
refl 6457
law 7468
subst 7467 462 1 2256 7469
subst 7448 7449 2670 7465 7470
subst 7448 2670 20 2671 7471
refl 7446
law 7473
subst 7447 6457 20 7472 7474
+ 0 893
= 894 7476
refl 6458
law 7478
subst 7477 51 1 2267 7479
subst 7445 7446 2670 7475 7480
subst 7445 2670 20 2671 7481
subst 7444 6458 20 7482 7479
mp 6562 7443 7483
subst 6452 6459 6280 6561 7484
mp 6428 6451 7485
= 0 2283
= 2283 0
+ 0 6284
= 2772 11
= 2282 0
+ 1 6283
= 2776 5
refl 7492
law 7494
subst 7493 6283 1 7237 7495
= 2282 7241
refl 6284
law 7498
subst 7497 462 1 2256 7499
subst 7491 7492 899 7496 7500
subst 7491 899 1 2688 7501
refl 7489
law 7503
subst 7490 6284 1 7502 7504
+ 0 2282
= 2283 7506
refl 6285
law 7508
subst 7507 55 0 3099 7509
subst 7488 7489 2 7505 7510
subst 7488 2 0 3077 7511
subst 7487 6285 0 7512 7509
mp 6427 7486 7513
subst 6279 6286 6277 6426 7514
refl 6263
law 7516
subst 6278 6263 6277 7515 7517
+ 51 6284
+ 6277 7519
+ 51 2282
+ 6292 7521
= 7522 6292
imp 3674 7523
imp 597 7524
= 5798 520
imp 6296 7526
imp 597 7527
all 7528
= 5802 217
imp 3683 7530
imp 616 7531
all 7532
all 7533
+ 619 630
= 7535 217
imp 6307 7536
imp 616 7537
all 7538
all 7539
all 7540
spec 646 6276 659
spec 7541 6284 7542
spec 7534 54 7543
spec 7529 6276 7544
spec 7525 0 7545
mp 597 7546 665
mp 6288 7547 6425
= 1 7519
= 6264 6277
= 6199 460
+ 460 0
= 6271 7552
imp 3382 7553
imp 7551 7554
= 6225 8
+ 6225 1
= 7557 11
imp 3382 7558
imp 7556 7559
all 7560
= 6248 8
+ 6248 20
= 7563 11
imp 187 7564
imp 7562 7565
all 7566
all 7567
spec 194 6264 261
spec 7568 1 7569
spec 7561 6277 7570
spec 7555 7519 7571
= 6199 0
+ 54 6207
+ 54 6198
= 7575 0
+ 443 6592
+ 442 7577
+ 441 7578
+ 55 7579
+ 6976 7580
+ 6975 7579
= 7582 6276
+ 469 3791
= 7584 459
+ 55 3791
+ 6984 7586
= 7587 6292
imp 7585 7588
imp 476 7589
+ 487 3799
= 7591 8
+ 55 3799
+ 601 7593
= 7594 520
imp 7592 7595
imp 476 7596
all 7597
+ 513 3810
= 7599 8
+ 55 3810
+ 610 7601
= 7602 217
imp 7600 7603
imp 525 7604
all 7605
all 7606
+ 620 557
= 7608 217
imp 7001 7609
imp 525 7610
all 7611
all 7612
all 7613
spec 573 6975 586
spec 7614 7579 7615
spec 7607 54 7616
spec 7598 6276 7617
spec 7590 0 7618
mp 476 7619 592
+ 6974 7578
= 7621 6275
+ 468 3790
= 7623 458
+ 55 3790
+ 7017 7625
= 7626 6323
imp 7624 7627
imp 476 7628
+ 486 3798
= 7630 8
+ 672 3899
= 7632 520
imp 7631 7633
imp 476 7634
all 7635
+ 512 3809
= 7637 8
+ 681 3906
= 7639 217
imp 7638 7640
imp 525 7641
all 7642
all 7643
+ 690 557
= 7645 217
imp 7034 7646
imp 525 7647
all 7648
all 7649
all 7650
spec 573 6974 586
spec 7651 7578 7652
spec 7644 54 7653
spec 7636 6275 7654
spec 7629 8 7655
mp 476 7656 592
+ 6973 7577
= 7658 6274
+ 467 3789
= 7660 457
+ 55 3789
+ 7050 7662
= 7663 6356
imp 7661 7664
imp 476 7665
+ 485 3797
= 7667 8
+ 718 3941
= 7669 520
imp 7668 7670
imp 476 7671
all 7672
+ 511 3808
= 7674 8
+ 727 3948
= 7676 217
imp 7675 7677
imp 525 7678
all 7679
all 7680
+ 736 557
= 7682 217
imp 7067 7683
imp 525 7684
all 7685
all 7686
all 7687
spec 573 6973 586
spec 7688 7577 7689
spec 7681 54 7690
spec 7673 6274 7691
spec 7666 20 7692
mp 476 7693 592
+ 55 1486
+ 7081 7695
= 7696 6389
imp 6731 7697
imp 476 7698
+ 764 3979
= 7700 520
imp 6739 7701
imp 476 7702
all 7703
+ 773 3984
= 7705 217
imp 6746 7706
imp 525 7707
all 7708
all 7709
spec 7102 6592 7103
spec 7710 54 7711
spec 7704 6273 7712
spec 7699 96 7713
mp 476 7714 592
mp 6729 7715 6786
mp 7659 7694 7716
mp 7622 7657 7717
mp 7583 7620 7718
= 6207 7580
= 6198 0
= 7575 7115
imp 7721 7722
imp 2118 7723
= 6224 0
+ 54 6224
= 7726 11
imp 7725 7727
imp 2101 7728
all 7729
spec 2113 6207 2114
spec 7730 6976 7731
spec 7724 7580 7732
mp 7114 7733 7139
+ 462 7578
+ 55 7735
+ 7736 6819
+ 7735 6818
= 7738 7579
+ 55 4043
+ 7740 6826
= 7741 7586
imp 4098 7742
imp 597 7743
= 4099 8
+ 55 4049
+ 7746 2593
= 7747 520
imp 7745 7748
imp 597 7749
all 7750
+ 55 4058
+ 7752 2600
= 7753 217
imp 4107 7754
imp 616 7755
all 7756
all 7757
+ 4068 96
= 7759 8
+ 55 4068
+ 7761 630
= 7762 217
imp 7760 7763
imp 616 7764
all 7765
all 7766
all 7767
spec 646 7735 659
spec 7768 6818 7769
spec 7758 54 7770
spec 7751 7579 7771
spec 7744 0 7772
mp 597 7773 665
+ 7578 6283
= 7775 7578
+ 51 3790
+ 7777 6866
= 7778 7625
imp 4140 7779
imp 476 7780
= 4141 8
= 4144 520
imp 7782 7783
imp 476 7784
all 7785
= 4151 217
imp 4149 7787
imp 525 7788
all 7789
all 7790
+ 3821 96
= 7792 8
+ 4158 557
= 7794 217
imp 7793 7795
imp 525 7796
all 7797
all 7798
all 7799
spec 573 7578 586
spec 7800 6283 7801
spec 7791 54 7802
spec 7786 7578 7803
spec 7781 8 7804
mp 476 7805 592
+ 7577 6282
= 7807 7577
+ 7662 6357
= 7809 7662
imp 4180 7810
imp 597 7811
= 4181 8
= 4183 520
imp 7813 7814
imp 597 7815
all 7816
= 4189 217
imp 4188 7818
imp 616 7819
all 7820
all 7821
+ 3820 96
= 7823 8
+ 3956 630
= 7825 217
imp 7824 7826
imp 616 7827
all 7828
all 7829
all 7830
spec 646 7577 659
spec 7831 6282 7832
spec 7822 54 7833
spec 7817 7577 7834
spec 7812 20 7835
mp 597 7836 665
+ 6592 6281
= 7838 6592
+ 7695 6390
= 7840 7695
imp 4208 7841
imp 597 7842
= 4209 8
= 4211 520
imp 7844 7845
imp 597 7846
all 7847
= 4217 217
imp 4216 7849
imp 616 7850
all 7851
all 7852
+ 1529 96
= 7854 8
+ 3990 630
= 7856 217
imp 7855 7857
imp 616 7858
all 7859
all 7860
all 7861
spec 646 6592 659
spec 7862 6281 7863
spec 7853 54 7864
spec 7848 6592 7865
spec 7843 96 7866
mp 597 7867 665
spec 4238 111 4250
mp 597 7869 665
mp 597 7870 665
mp 7839 7868 7871
mp 7808 7837 7872
mp 7776 7806 7873
mp 7739 7774 7874
= 6206 7736
+ 441 4043
= 6197 7877
+ 7877 0
= 6198 7879
imp 187 7880
imp 7878 7881
= 6223 8
= 6224 11
imp 2530 7884
imp 7883 7885
all 7886
= 6246 8
+ 6246 20
= 7889 11
imp 187 7890
imp 7888 7891
all 7892
all 7893
spec 194 6206 261
spec 7894 8 7895
spec 7887 7736 7896
spec 7882 6819 7897
= 6197 0
+ 442 6593
+ 462 7900
+ 55 7901
+ 7902 6980
+ 7901 6979
= 7904 7735
+ 443 1487
+ 199 7906
+ 7907 1208
= 7908 4043
+ 55 7907
+ 7910 6985
= 7911 7740
imp 7909 7912
imp 597 7913
+ 444 1499
+ 463 7915
+ 7916 1220
= 7917 8
+ 55 7916
+ 7919 1290
= 7920 520
imp 7918 7921
imp 597 7922
all 7923
+ 445 1514
+ 464 7925
+ 7926 1236
= 7927 8
+ 55 7926
+ 7929 1298
= 7930 217
imp 7928 7931
imp 616 7932
all 7933
all 7934
+ 477 1530
+ 465 7936
+ 7937 96
= 7938 8
+ 55 7937
+ 7940 630
= 7941 217
imp 7939 7942
imp 616 7943
all 7944
all 7945
all 7946
spec 646 7901 659
spec 7947 6979 7948
spec 7935 54 7949
spec 7924 7735 7950
spec 7914 0 7951
mp 597 7952 665
+ 7900 6978
= 7954 7578
+ 7906 1207
= 7956 3790
+ 51 7906
+ 7958 7018
= 7959 7777
imp 7957 7960
imp 900 7961
+ 7915 1219
= 7963 8
+ 51 7915
+ 7965 1335
= 7966 930
imp 7964 7967
imp 900 7968
all 7969
+ 7925 1235
= 7971 8
+ 51 7925
+ 7973 1343
= 7974 217
imp 7972 7975
imp 935 7976
all 7977
all 7978
+ 7936 96
= 7980 8
+ 51 7936
+ 7982 630
= 7983 217
imp 7981 7984
imp 935 7985
all 7986
all 7987
all 7988
spec 974 7900 975
spec 7989 6978 7990
spec 7979 1 7991
spec 7970 7578 7992
spec 7962 8 7993
mp 900 7994 981
+ 6593 6977
= 7996 7577
+ 1487 1206
= 7998 3789
+ 55 1487
+ 8000 7051
= 8001 7662
imp 7999 8002
imp 597 8003
+ 1499 1218
= 8005 8
+ 55 1499
+ 8007 1380
= 8008 520
imp 8006 8009
imp 597 8010
all 8011
+ 1514 1234
= 8013 8
+ 55 1514
+ 8015 1388
= 8016 217
imp 8014 8017
imp 616 8018
all 8019
all 8020
+ 1530 96
= 8022 8
+ 55 1530
+ 8024 630
= 8025 217
imp 8023 8026
imp 616 8027
all 8028
all 8029
all 8030
spec 646 6593 659
spec 8031 6977 8032
spec 8021 54 8033
spec 8012 7577 8034
spec 8004 20 8035
mp 597 8036 665
+ 6733 7082
= 8038 7695
imp 4208 8039
imp 476 8040
+ 1703 1421
= 8042 520
imp 7844 8043
imp 476 8044
all 8045
+ 1710 1427
= 8047 217
imp 4216 8048
imp 525 8049
all 8050
all 8051
+ 1718 557
= 8053 217
imp 7855 8054
imp 525 8055
all 8056
all 8057
all 8058
spec 573 6592 586
spec 8059 6281 8060
spec 8052 54 8061
spec 8046 6592 8062
spec 8041 96 8063
mp 476 8064 592
mp 7839 8065 7871
mp 7997 8037 8066
mp 7955 7995 8067
mp 7905 7953 8068
= 6205 7902
+ 441 7907
= 6196 8071
+ 8071 0
= 6197 8073
imp 1178 8074
imp 8072 8075
= 6222 8
= 6223 11
imp 1184 8078
imp 8077 8079
all 8080
= 6245 8
+ 6245 20
= 8083 11
imp 187 8084
imp 8082 8085
all 8086
all 8087
spec 194 6205 261
spec 8088 96 8089
spec 8081 7902 8090
spec 8076 6980 8091
= 6196 0
+ 442 6973
+ 462 8094
+ 55 8095
+ 7266 8096
+ 7265 8095
= 8098 7901
+ 443 467
+ 199 8100
+ 1821 8101
= 8102 7907
+ 55 8101
+ 7270 8104
= 8105 7910
imp 8103 8106
imp 476 8107
+ 444 485
+ 463 8109
+ 1830 8110
= 8111 8
+ 55 8110
+ 1895 8113
= 8114 520
imp 8112 8115
imp 476 8116
all 8117
+ 445 511
+ 464 8119
+ 1843 8120
= 8121 8
+ 55 8120
+ 1902 8123
= 8124 217
imp 8122 8125
imp 525 8126
all 8127
all 8128
+ 1857 96
= 8130 8
+ 1910 557
= 8132 217
imp 8131 8133
imp 525 8134
all 8135
all 8136
all 8137
spec 573 7265 586
spec 8138 8095 8139
spec 8129 54 8140
spec 8118 7901 8141
spec 8108 0 8142
mp 476 8143 592
+ 7264 8094
= 8145 7900
+ 1820 8100
= 8147 7906
+ 51 8100
+ 7292 8149
= 8150 7958
imp 8148 8151
imp 900 8152
+ 1829 8109
= 8154 8
+ 51 8109
+ 1937 8156
= 8157 930
imp 8155 8158
imp 900 8159
all 8160
+ 1842 8119
= 8162 8
+ 51 8119
+ 1944 8164
= 8165 217
imp 8163 8166
imp 935 8167
all 8168
all 8169
+ 1856 96
= 8171 8
+ 1952 630
= 8173 217
imp 8172 8174
imp 935 8175
all 8176
all 8177
all 8178
spec 974 7264 975
spec 8179 8094 8180
spec 8170 1 8181
spec 8161 7900 8182
spec 8153 8 8183
mp 900 8184 981
+ 7263 6973
= 8186 6593
+ 1819 467
= 8188 1487
+ 55 467
+ 7314 8190
= 8191 8000
imp 8189 8192
imp 476 8193
+ 1828 485
= 8195 8
+ 55 485
+ 1979 8197
= 8198 520
imp 8196 8199
imp 476 8200
all 8201
+ 1841 511
= 8203 8
+ 55 511
+ 1986 8205
= 8206 217
imp 8204 8207
imp 525 8208
all 8209
all 8210
+ 1855 96
= 8212 8
+ 1994 557
= 8214 217
imp 8213 8215
imp 525 8216
all 8217
all 8218
all 8219
spec 573 7263 586
spec 8220 6973 8221
spec 8211 54 8222
spec 8202 6593 8223
spec 8194 20 8224
mp 476 8225 592
+ 7262 6587
= 8227 6592
+ 1818 466
= 8229 1486
+ 7336 7081
= 8231 6733
imp 8230 8232
imp 900 8233
+ 1827 484
= 8235 8
+ 2021 764
= 8237 930
imp 8236 8238
imp 900 8239
all 8240
+ 1840 510
= 8242 8
+ 2028 773
= 8244 217
imp 8243 8245
imp 935 8246
all 8247
all 8248
+ 1854 96
= 8250 8
+ 2036 630
= 8252 217
imp 8251 8253
imp 935 8254
all 8255
all 8256
all 8257
spec 974 7262 975
spec 8258 6587 8259
spec 8249 1 8260
spec 8241 6592 8261
spec 8234 96 8262
mp 900 8263 981
+ 2059 808
= 8265 1743
imp 476 8266
imp 597 8267
= 8265 520
imp 5134 8269
imp 597 8270
all 8271
= 8265 217
imp 5134 8273
imp 616 8274
all 8275
all 8276
+ 2059 630
= 8278 217
imp 5144 8279
imp 616 8280
all 8281
all 8282
all 8283
spec 646 1 659
spec 8284 54 8285
spec 8277 54 8286
spec 8272 54 8287
spec 8268 111 8288
mp 597 8289 665
mp 476 8290 592
mp 8228 8264 8291
mp 8187 8226 8292
mp 8146 8185 8293
mp 8099 8144 8294
= 131 8096
= 207 1822
= 6172 0
+ 1822 0
= 6196 8299
imp 8298 8300
imp 8297 8301
= 206 8
= 6222 11
imp 6815 8304
imp 8303 8305
all 8306
= 228 8
+ 228 20
= 8309 11
imp 187 8310
imp 8308 8311
all 8312
all 8313
spec 194 111 261
spec 8314 131 8315
spec 8307 7266 8316
spec 8302 8096 8317
mp 7371 8318 7437
+ 51 8095
+ 8320 6285
+ 8095 6284
= 8322 8095
+ 8101 2282
= 8324 8101
+ 51 8101
+ 8326 6290
= 8327 8104
imp 8325 8328
imp 476 8329
+ 8110 2290
= 8331 8
+ 51 8110
+ 8333 2350
= 8334 520
imp 8332 8335
imp 476 8336
all 8337
+ 8120 2302
= 8339 8
+ 51 8120
+ 8341 2358
= 8342 217
imp 8340 8343
imp 525 8344
all 8345
all 8346
+ 477 534
+ 465 8348
+ 8349 96
= 8350 8
+ 51 8349
+ 8352 557
= 8353 217
imp 8351 8354
imp 525 8355
all 8356
all 8357
all 8358
spec 573 8095 586
spec 8359 6284 8360
spec 8347 54 8361
spec 8338 8095 8362
spec 8330 0 8363
mp 476 8364 592
+ 8094 6283
= 8366 8094
+ 8100 2281
= 8368 8100
+ 8149 6324
= 8370 8149
imp 8369 8371
imp 900 8372
+ 8109 2289
= 8374 8
+ 8156 2394
= 8376 930
imp 8375 8377
imp 900 8378
all 8379
+ 8119 2301
= 8381 8
+ 8164 2401
= 8383 217
imp 8382 8384
imp 935 8385
all 8386
all 8387
+ 8348 96
= 8389 8
+ 51 8348
+ 8391 630
= 8392 217
imp 8390 8393
imp 935 8394
all 8395
all 8396
all 8397
spec 974 8094 975
spec 8398 6283 8399
spec 8388 1 8400
spec 8380 8094 8401
spec 8373 8 8402
mp 900 8403 981
+ 6973 6282
= 8405 6973
+ 8190 6357
= 8407 8190
imp 2431 8408
imp 597 8409
= 2432 8
+ 8197 2434
= 8412 520
imp 8411 8413
imp 597 8414
all 8415
+ 8205 2441
= 8417 217
imp 2440 8418
imp 616 8419
all 8420
all 8421
+ 55 534
+ 8423 630
= 8424 217
imp 7067 8425
imp 616 8426
all 8427
all 8428
all 8429
spec 646 6973 659
spec 8430 6282 8431
spec 8422 54 8432
spec 8416 6973 8433
spec 8410 20 8434
mp 597 8435 665
+ 7081 6390
= 8437 7081
imp 2462 8438
imp 900 8439
= 2465 930
imp 6928 8441
imp 900 8442
all 8443
= 2471 217
imp 2470 8445
imp 935 8446
all 8447
all 8448
spec 7357 6281 7358
spec 8449 1 8450
spec 8444 6587 8451
spec 8440 96 8452
mp 900 8453 981
mp 6923 8454 6945
mp 8406 8436 8455
mp 8367 8404 8456
mp 8323 8365 8457
= 130 8320
+ 462 8101
= 271 8460
+ 8460 0
= 6172 8462
imp 88 8463
imp 8461 8464
= 6209 11
imp 187 8466
imp 2529 8467
all 8468
spec 2541 0 2542
spec 8469 8320 8470
spec 8465 6285 8471
+ 6976 6458
+ 6975 6457
= 8474 8095
+ 469 893
= 8476 8101
+ 6984 6463
= 8478 8326
imp 8477 8479
imp 900 8480
+ 487 907
= 8482 8
+ 601 988
= 8484 930
imp 8483 8485
imp 900 8486
all 8487
+ 513 923
= 8489 8
+ 610 996
= 8491 217
imp 8490 8492
imp 935 8493
all 8494
all 8495
spec 7008 6457 7009
spec 8496 1 8497
spec 8488 8095 8498
spec 8481 0 8499
mp 900 8500 981
+ 6974 6456
= 8502 8094
+ 468 892
= 8504 8100
+ 7017 6501
= 8506 8149
imp 8505 8507
imp 900 8508
+ 486 906
= 8510 8
+ 672 1033
= 8512 930
imp 8511 8513
imp 900 8514
all 8515
+ 512 922
= 8517 8
+ 681 1041
= 8519 217
imp 8518 8520
imp 935 8521
all 8522
all 8523
spec 7041 6456 7042
spec 8524 1 8525
spec 8516 8094 8526
spec 8509 8 8527
mp 900 8528 981
+ 7050 6532
= 8530 8190
imp 2431 8531
imp 476 8532
+ 718 1078
= 8534 520
imp 8411 8535
imp 476 8536
all 8537
+ 727 1086
= 8539 217
imp 2440 8540
imp 525 8541
all 8542
all 8543
spec 7688 6282 7689
spec 8544 54 8545
spec 8538 6973 8546
spec 8533 20 8547
mp 476 8548 592
mp 8406 8549 8455
mp 8503 8529 8550
mp 8475 8501 8551
= 1758 7115
imp 2530 8553
imp 2118 8554
spec 2662 6976 2663
spec 8555 6458 8556
mp 7114 8557 7139
mp 6562 8558 7483
subst 2547 8473 8320 8552 8559
subst 2546 2108 8320 8560 2757
mp 8459 8472 8561
mp 6427 8562 7513
subst 8298 8321 8096 8458 8563
mp 8296 8319 8564
subst 8093 8097 7902 8295 8565
mp 8070 8092 8566
mp 7113 8567 7200
subst 7899 7903 7736 8069 8568
mp 7876 7898 8569
mp 6950 8570 7258
subst 7721 7737 7580 7875 8571
mp 7720 7734 8572
subst 7576 7581 6277 7719 8573
spec 197 6207 261
subst 7573 7574 6277 8574 8575
mp 7550 7572 8576
= 1 6284
spec 5192 6284 5193
= 1 6283
spec 5197 6283 5198
= 1 6282
spec 5202 6282 5203
= 1 6281
spec 5207 6281 5208
spec 5212 1 5213
mp 5215 8586 5221
mp 8584 8585 8587
mp 8582 8583 8588
mp 8580 8581 8589
mp 8578 8579 8590
mp 7549 8577 8591
subst 6272 7520 6277 7548 8592
subst 6272 6277 6263 7518 8593
mp 6269 6270 8594
intro 8595
mp 6221 6267 8596
+ 6211 0
= 8598 6197
imp 8599 83
all 8600
imp 8601 83
+ 6228 0
= 8603 6223
imp 8604 83
all 8605
imp 8606 83
+ 6223 8
= 6234 8608
imp 8609 83
all 8610
imp 8611 83
imp 92 8612
imp 8607 8613
+ 6440 0
= 8615 6246
imp 8616 83
all 8617
imp 8618 83
+ 6442 0
+ 6246 8
= 8620 8621
imp 8622 83
all 8623
imp 8624 83
imp 92 8625
imp 8619 8626
all 8627
+ 280 269
+ 8629 206
+ 8630 0
= 8631 96
imp 8632 83
all 8633
imp 8634 83
+ 8630 20
+ 8636 0
= 8637 119
imp 8638 83
all 8639
imp 8640 83
imp 92 8641
imp 8635 8642
all 8643
all 8644
spec 128 6262 261
spec 8645 6206 8646
spec 8628 0 8647
spec 8614 8 8648
+ 6210 0
= 8650 6196
imp 8651 83
all 8652
imp 8653 83
+ 6227 0
= 8655 6222
imp 8656 83
all 8657
imp 8658 83
+ 6222 8
= 8603 8660
imp 8661 83
all 8662
imp 8663 83
imp 5976 8664
imp 8659 8665
+ 6439 0
= 8667 6245
imp 8668 83
all 8669
imp 8670 83
+ 6576 0
+ 6245 8
= 8672 8673
imp 8674 83
all 8675
imp 8676 83
imp 92 8677
imp 8671 8678
all 8679
+ 8629 0
= 8681 96
imp 8682 83
all 8683
imp 8684 83
+ 8629 20
+ 8686 0
= 8687 119
imp 8688 83
all 8689
imp 8690 83
imp 92 8691
imp 8685 8692
all 8693
all 8694
spec 128 6261 261
spec 8695 6205 8696
spec 8680 20 8697
spec 8666 96 8698
= 246 6172
imp 8700 83
all 8701
imp 8702 83
+ 6209 0
= 8704 207
imp 8705 83
all 8706
imp 8707 83
+ 264 0
= 8709 206
imp 8710 83
all 8711
imp 8712 83
+ 206 8
= 8655 8714
imp 8715 83
all 8716
imp 8717 83
imp 6145 8718
imp 8713 8719
+ 267 0
= 8721 228
imp 8722 83
all 8723
imp 8724 83
+ 6805 0
+ 228 8
= 8726 8727
imp 8728 83
all 8729
imp 8730 83
imp 92 8731
imp 8725 8732
all 8733
+ 280 0
= 8735 96
imp 8736 83
all 8737
imp 8738 83
+ 280 20
+ 8740 0
= 8741 119
imp 8742 83
all 8743
imp 8744 83
imp 92 8745
imp 8739 8746
all 8747
all 8748
spec 128 6172 261
spec 8749 111 8750
spec 8734 284 8751
spec 8720 131 8752
= 8709 8
imp 8754 83
all 8755
imp 8756 83
imp 6815 8757
spec 94 6172 261
spec 8758 111 8759
mp 6185 8760 261
mp 8708 8753 8761
= 284 131
imp 4764 6145
spec 94 284 261
spec 8764 131 8765
= 0 6172
refl 131
law 8768
subst 8767 131 284 261 8769
mp 8763 8766 8770
mp 8703 8762 8771
mp 8654 8699 8772
mp 6178 8773 261
mp 8602 8649 8774
mp 158 8775 261
mp 6217 8597 8776
mp 6204 6208 8777
intro 8778
mp 6193 6195 8779
intro 8780
intro 8781
intro 8782
gen 8783
gen 8784
gen 8785
gen 8786
gen 8787
spec 6192 228 8788
spec 6184 206 8789
spec 6171 207 8790
spec 6159 111 8791
spec 6148 96 8792
mp 6135 8793 261
mp 265 8794 261
mp 242 8795 261
mp 250 261 8796
mp 252 6134 8797
intro 8798
mp 242 261 261
mp 243 8799 8800
intro 8801
= 5429 8
imp 8803 83
all 8804
imp 8805 83
imp 8806 83
= 11 268
imp 8808 83
all 8809
imp 8810 83
imp 8807 8811
spec 184 206 261
spec 8812 207 8813
mp 260 8814 261
mp 242 8802 8815
mp 88 261 8816
intro 8817
= 412 206
= 0 111
imp 8820 187
imp 8819 8821
imp 273 8822
imp 270 8823
= 5878 228
= 0 207
imp 8826 88
imp 8825 8827
imp 286 8828
imp 283 8829
all 8830
= 235 268
= 0 206
imp 8833 88
imp 8832 8834
imp 298 8835
imp 297 8836
all 8837
all 8838
= 235 281
imp 258 88
imp 8840 8841
imp 311 8842
imp 310 8843
all 8844
all 8845
all 8846
= 235 111
imp 8848 8841
imp 324 8849
imp 323 8850
all 8851
all 8852
all 8853
all 8854
imp 334 8849
imp 333 8856
all 8857
all 8858
all 8859
all 8860
all 8861
+ 354 412
+ 8863 8
+ 8864 20
s 8865
+ 8866 0
= 8867 8865
imp 8868 83
all 8869
imp 8870 83
+ 365 235
+ 8872 0
+ 8873 8
spec 143 8874 261
= 374 8865
imp 8876 83
all 8877
imp 8878 83
= 8867 373
imp 8880 83
all 8881
imp 8882 83
+ 384 5878
+ 8884 20
+ 8885 96
s 8886
+ 8887 0
= 8888 393
imp 8889 83
all 8890
imp 8891 83
= 8888 8
imp 8893 83
all 8894
imp 8895 83
imp 402 8896
imp 8892 8897
+ 207 54
+ 410 8899
+ 8900 96
+ 8901 111
s 8902
+ 8903 0
= 8904 20
imp 8905 83
all 8906
imp 8907 83
= 8904 8
imp 8909 83
all 8910
imp 8911 83
imp 92 8912
imp 8908 8913
all 8914
s 8874
spec 109 8916 261
spec 8915 431 8917
spec 8898 8874 8918
+ 8916 1
= 8920 431
spec 8881 1 261
+ 8866 1
= 8923 0
= 8916 453
= 8866 3380
= 8923 3383
imp 3382 8927
imp 8926 8928
= 8887 8
+ 8887 1
= 8931 11
imp 3382 8932
imp 8930 8933
all 8934
= 8903 8
+ 8903 20
= 8937 11
imp 187 8938
imp 8936 8939
all 8940
all 8941
spec 194 8916 261
spec 8942 1 8943
spec 8935 453 8944
spec 8929 3115 8945
= 8866 0
+ 54 8874
+ 54 8865
= 8949 0
= 8874 3408
= 8865 0
= 8949 2097
imp 8952 8953
imp 2096 8954
= 8886 0
+ 54 8886
= 8957 11
imp 8956 8958
imp 2101 8959
all 8960
spec 2113 8874 2114
spec 8961 1817 8962
spec 8955 3408 8963
mp 2094 8964 2183
= 8873 3625
= 8864 3766
= 8865 3768
imp 187 8968
imp 8967 8969
= 8885 8
= 8886 11
imp 2530 8972
imp 8971 8973
all 8974
= 8901 8
+ 8901 20
= 8977 11
imp 187 8978
imp 8976 8979
all 8980
all 8981
spec 194 8873 261
spec 8982 8 8983
spec 8975 3625 8984
spec 8970 2284 8985
= 8864 0
+ 51 3624
+ 8988 2967
+ 3624 2966
= 8990 3624
+ 3629 2971
= 8992 3629
+ 51 3629
+ 8994 2974
= 8995 3632
imp 8993 8996
imp 476 8997
+ 3637 2979
= 8999 8
+ 51 3637
+ 9001 2982
= 9002 520
imp 9000 9003
imp 476 9004
all 9005
+ 3646 2988
= 9007 8
+ 51 3646
+ 9009 2991
= 9010 217
imp 9008 9011
imp 525 9012
all 9013
all 9014
+ 51 3656
+ 9016 557
= 9017 217
imp 3658 9018
imp 525 9019
all 9020
all 9021
all 9022
spec 573 3624 586
spec 9023 2966 9024
spec 9015 54 9025
spec 9006 3624 9026
spec 8998 0 9027
mp 476 9028 592
+ 3677 3015
= 9030 3677
imp 3676 9031
imp 900 9032
+ 3684 3022
= 9034 930
imp 3683 9035
imp 900 9036
all 9037
+ 3692 3030
= 9039 217
imp 3691 9040
imp 935 9041
all 9042
all 9043
+ 3699 630
= 9045 217
imp 628 9046
imp 935 9047
all 9048
all 9049
all 9050
spec 974 459 975
spec 9051 2282 9052
spec 9044 1 9053
spec 9038 459 9054
spec 9033 8 9055
mp 900 9056 981
mp 3674 9057 3762
mp 8991 9029 9058
= 8872 8988
+ 462 3629
= 8863 9061
+ 9061 0
= 8864 9063
imp 88 9064
imp 9062 9065
= 8884 8
= 8885 11
imp 187 9068
imp 9067 9069
all 9070
= 8900 8
+ 8900 20
= 9073 11
imp 187 9074
imp 9072 9075
all 9076
all 9077
spec 194 8872 261
spec 9078 0 9079
spec 9071 8988 9080
spec 9066 2967 9081
= 8863 0
+ 4045 2280
+ 4044 2279
= 9085 3624
+ 4050 2288
= 9087 3629
+ 4053 2294
= 9089 8994
imp 9088 9090
imp 900 9091
+ 4059 2300
= 9093 8
+ 4062 2306
= 9095 930
imp 9094 9096
imp 900 9097
all 9098
+ 4069 2313
= 9100 8
+ 4072 2319
= 9102 217
imp 9101 9103
imp 935 9104
all 9105
all 9106
spec 4090 2279 4091
spec 9107 1 9108
spec 9099 3624 9109
spec 9092 0 9110
mp 900 9111 981
+ 4043 1492
= 9113 459
+ 4049 1503
= 9115 481
+ 4101 2349
= 9117 3677
imp 9116 9118
imp 900 9119
+ 4058 1518
= 9121 8
+ 4108 2357
= 9123 930
imp 9122 9124
imp 900 9125
all 9126
+ 4068 1534
= 9128 8
+ 4116 2366
= 9130 217
imp 9129 9131
imp 935 9132
all 9133
all 9134
spec 4132 1492 4133
spec 9135 1 9136
spec 9127 459 9137
spec 9120 8 9138
mp 900 9139 981
+ 4143 1617
= 9141 671
imp 3898 9142
imp 476 9143
+ 4150 1625
= 9145 520
imp 3905 9146
imp 476 9147
all 9148
+ 4158 1634
= 9150 217
imp 3913 9151
imp 525 9152
all 9153
all 9154
spec 4172 468 4173
spec 9155 54 9156
spec 9149 458 9157
spec 9144 20 9158
mp 476 9159 592
mp 3896 9160 4012
mp 9114 9140 9161
mp 9086 9112 9162
= 235 2280
= 412 0
= 8863 4262
imp 9165 9166
imp 4261 9167
= 5878 0
= 8884 11
imp 9169 9170
imp 4266 9171
all 9172
spec 4277 235 4278
spec 9173 4045 9174
spec 9168 2280 9175
mp 4259 9176 4924
+ 2550 1817
+ 2549 470
= 9179 2279
+ 2555 488
= 9181 2288
+ 2558 1834
= 9183 2294
imp 9182 9184
imp 900 9185
+ 2564 514
= 9187 8
+ 2567 1847
= 9189 930
imp 9188 9190
imp 900 9191
all 9192
+ 2574 537
= 9194 8
+ 2577 1861
= 9196 217
imp 9195 9197
imp 935 9198
all 9199
all 9200
+ 477 4955
+ 465 9202
+ 9203 96
= 9204 8
+ 51 9203
+ 9206 630
= 9207 217
imp 9205 9208
imp 935 9209
all 9210
all 9211
all 9212
spec 974 2549 975
spec 9213 470 9214
spec 9201 1 9215
spec 9193 2279 9216
spec 9186 0 9217
mp 900 9218 981
+ 2548 469
= 9220 1492
+ 2554 487
= 9222 1503
+ 2593 601
= 9224 2349
imp 9223 9225
imp 900 9226
+ 2563 513
= 9228 8
+ 2600 610
= 9230 930
imp 9229 9231
imp 900 9232
all 9233
+ 2573 536
= 9235 8
+ 2608 620
= 9237 217
imp 9236 9238
imp 935 9239
all 9240
all 9241
+ 9202 96
= 9243 8
+ 51 9202
+ 9245 630
= 9246 217
imp 9244 9247
imp 935 9248
all 9249
all 9250
all 9251
spec 974 2548 975
spec 9252 469 9253
spec 9242 1 9254
spec 9234 1492 9255
spec 9227 8 9256
mp 900 9257 981
+ 2620 672
= 9259 1617
imp 5016 9260
imp 597 9261
+ 2625 681
= 9263 520
imp 5022 9264
imp 597 9265
all 9266
+ 2631 690
= 9268 217
imp 5029 9269
imp 616 9270
all 9271
all 9272
+ 55 4955
+ 9274 630
= 9275 217
imp 5037 9276
imp 616 9277
all 9278
all 9279
all 9280
spec 646 2281 659
spec 9281 468 9282
spec 9273 54 9283
spec 9267 468 9284
spec 9262 20 9285
mp 597 9286 665
mp 5014 9287 5160
mp 9221 9258 9288
mp 9180 9219 9289
= 96 2667
+ 2667 0
= 412 9292
imp 2119 9293
imp 9291 9294
= 111 8
= 5878 11
imp 2119 9297
imp 9296 9298
all 9299
= 207 8
+ 207 20
= 9302 11
imp 187 9303
imp 9301 9304
all 9305
all 9306
spec 194 20 261
spec 9307 54 9308
spec 9300 2550 9309
spec 9295 1817 9310
mp 2654 9311 2754
mp 2094 9312 2183
subst 9165 9178 2280 9290 9313
mp 9164 9177 9314
subst 9083 9084 8988 9163 9315
mp 9060 9082 9316
mp 3065 9317 3105
subst 8987 8989 3625 9059 9318
mp 8966 8986 9319
mp 2521 9320 2809
subst 8952 3626 3408 3764 9321
mp 8951 8965 9322
subst 8950 3409 453 3608 9323
spec 197 8874 261
subst 8947 8948 453 9324 9325
mp 8925 8946 9326
mp 3378 9327 5227
subst 8924 3116 453 3377 9328
subst 8924 453 431 3114 9329
mp 8921 8922 9330
intro 9331
mp 8883 8919 9332
= 5234 8864
imp 9334 83
all 9335
imp 9336 83
= 5239 8885
imp 9338 83
all 9339
imp 9340 83
+ 8885 8
= 398 9342
imp 9343 83
all 9344
imp 9345 83
imp 166 9346
imp 9341 9347
= 5251 8901
imp 9349 83
all 9350
imp 9351 83
+ 8901 8
= 5256 9353
imp 9354 83
all 9355
imp 9356 83
imp 92 9357
imp 9352 9358
all 9359
spec 5282 8873 5283
spec 9360 147 9361
spec 9348 8 9362
= 5291 8863
imp 9364 83
all 9365
imp 9366 83
= 5296 8884
imp 9368 83
all 9369
imp 9370 83
+ 8884 8
= 5239 9372
imp 9373 83
all 9374
imp 9375 83
imp 5304 9376
imp 9371 9377
= 5312 8900
imp 9379 83
all 9380
imp 9381 83
+ 8900 8
= 5317 9383
imp 9384 83
all 9385
imp 9386 83
imp 92 9387
imp 9382 9388
all 9389
spec 5340 8872 5341
spec 9390 96 9391
spec 9378 0 9392
= 2841 412
imp 9394 83
all 9395
imp 9396 83
spec 5369 235 5401
mp 5353 9398 5480
= 111 235
spec 5483 235 5484
= 0 412
refl 235
law 9403
subst 9402 235 111 261 9404
mp 9400 9401 9405
mp 9397 9399 9406
mp 9367 9393 9407
spec 5493 0 5494
= 0 8
refl 0
law 9411
subst 9410 0 96 261 9412
mp 2530 9409 9413
mp 5976 9408 9414
mp 9337 9363 9415
mp 178 9416 261
mp 8879 9333 9417
mp 8871 8875 9418
intro 9419
mp 350 352 9420
mp 92 349 9421
+ 8864 130
+ 9423 0
= 9424 5518
imp 9425 83
all 9426
imp 9427 83
= 5520 9423
imp 9429 83
all 9430
imp 9431 83
+ 8885 271
= 5539 9433
imp 9434 83
all 9435
imp 9436 83
+ 9433 0
= 9438 8
imp 9439 83
all 9440
imp 9441 83
imp 9442 5553
imp 9437 9443
+ 8873 9
spec 5569 9445 5572
spec 9444 5525 9446
= 5575 9445
spec 9430 1 261
= 0 9423
= 9423 0
= 9423 3768
imp 866 9452
imp 8967 9453
= 9433 11
imp 2546 9455
imp 8971 9456
all 9457
spec 8982 9 8983
spec 9458 3625 9459
spec 9454 5583 9460
mp 8966 9461 9319
mp 5644 9462 5722
subst 9451 5584 453 5643 9463
refl 9445
law 9465
subst 9450 9445 453 9464 9466
subst 5579 453 9445 9467 5839
mp 9448 9449 9468
intro 9469
mp 9432 9447 9470
+ 8864 0
= 9472 372
imp 9473 83
all 9474
imp 9475 83
+ 8885 0
= 9477 392
imp 9478 83
all 9479
imp 9480 83
= 9438 5854
imp 9482 83
all 9483
imp 9484 83
imp 5513 9485
imp 9481 9486
+ 8901 0
= 9488 873
imp 9489 83
all 9490
imp 9491 83
+ 8977 0
= 9493 5867
imp 9494 83
all 9495
imp 9496 83
imp 92 9497
imp 9492 9498
all 9499
+ 206 54
+ 5876 9501
+ 9502 111
+ 9503 0
= 9504 96
imp 9505 83
all 9506
imp 9507 83
+ 9503 20
+ 9509 0
= 9510 119
imp 9511 83
all 9512
imp 9513 83
imp 92 9514
imp 9508 9515
all 9516
all 9517
spec 128 8873 261
spec 9518 430 9519
spec 9500 9 9520
spec 9487 0 9521
= 11 111
imp 9523 83
all 9524
imp 9525 83
+ 8863 0
= 9527 371
imp 9528 83
all 9529
imp 9530 83
+ 8884 0
= 9532 391
imp 9533 83
all 9534
imp 9535 83
= 9477 5919
imp 9537 83
all 9538
imp 9539 83
imp 92 9540
imp 9536 9541
+ 8900 0
= 9543 872
imp 9544 83
all 9545
imp 9546 83
+ 9073 0
= 9548 5932
imp 9549 83
all 9550
imp 9551 83
imp 92 9552
imp 9547 9553
all 9554
+ 9502 0
= 9556 96
imp 9557 83
all 9558
imp 9559 83
+ 9502 20
+ 9561 0
= 9562 119
imp 9563 83
all 9564
imp 9565 83
imp 92 9566
imp 9560 9567
all 9568
all 9569
spec 128 8872 261
spec 9570 429 9571
spec 9555 0 9572
spec 9542 96 9573
+ 412 0
= 9575 207
imp 9576 83
all 9577
imp 9578 83
+ 5878 0
= 9580 8
imp 9581 83
all 9582
imp 9583 83
= 9532 5977
imp 9585 83
all 9586
imp 9587 83
imp 9584 9588
imp 5972 9589
spec 5997 235 6014
spec 9590 111 9591
mp 5967 9592 6094
imp 9165 9584
spec 94 235 261
spec 9594 111 9595
mp 8848 9596 261
mp 9579 9593 9597
mp 9531 9574 9598
spec 94 0 261
spec 93 96 9600
mp 258 9601 261
mp 9526 9599 9602
mp 9476 9522 9603
mp 166 9604 261
mp 9428 9471 9605
mp 5524 5526 9606
intro 9607
mp 182 5517 9608
mp 158 9422 9609
intro 9610
intro 9611
intro 9612
intro 9613
gen 9614
gen 9615
gen 9616
gen 9617
gen 9618
gen 9619
spec 8862 228 9620
spec 8855 207 9621
spec 8847 96 9622
spec 8839 20 9623
spec 8831 8 9624
spec 8824 0 9625
mp 265 9626 261
mp 263 9627 261
mp 236 9628 261
mp 258 9629 261
intro 9630
= 5429 228
imp 9632 83
all 9633
imp 9634 83
= 11 206
imp 9636 83
all 9637
imp 9638 83
imp 9635 9639
imp 6137 9640
imp 6136 9641
= 5443 268
imp 9643 83
all 9644
imp 9645 83
imp 9646 158
imp 6150 9647
imp 6149 9648
all 9649
+ 296 0
= 9651 96
imp 9652 83
all 9653
imp 9654 83
imp 9655 158
imp 6162 9656
imp 6161 9657
all 9658
all 9659
+ 284 0
= 9661 96
imp 9662 83
all 9663
imp 9664 83
imp 9665 158
imp 6174 9666
imp 6173 9667
all 9668
all 9669
all 9670
imp 6186 9666
imp 6185 9672
all 9673
all 9674
all 9675
all 9676
s 6212
+ 9678 0
= 9679 6212
imp 9680 83
all 9681
imp 9682 83
spec 143 6263 261
+ 6196 284
+ 9685 130
+ 9686 0
= 9687 6212
imp 9688 83
all 9689
imp 9690 83
= 9679 9686
imp 9692 83
all 9693
imp 9694 83
s 6229
+ 9696 0
+ 6222 245
+ 9698 271
= 9697 9699
imp 9700 83
all 9701
imp 9702 83
+ 9699 0
= 9704 8
imp 9705 83
all 9706
imp 9707 83
= 9697 8
imp 9709 83
all 9710
imp 9711 83
imp 9708 9712
imp 9703 9713
+ 6440 96
s 9715
+ 9716 0
= 9717 20
imp 9718 83
all 9719
imp 9720 83
= 9717 8
imp 9722 83
all 9723
imp 9724 83
imp 92 9725
imp 9721 9726
all 9727
+ 6205 271
+ 9729 9
s 6263
spec 109 9731 261
spec 9728 9730 9732
spec 9714 6263 9733
+ 9731 1
= 9735 9730
spec 9693 1 261
+ 9678 1
= 9738 0
+ 444 447
+ 443 9740
+ 442 9741
+ 441 9742
+ 55 9743
= 0 9686
= 9686 0
+ 462 6275
+ 55 9747
+ 441 6974
+ 51 9749
+ 9748 9750
+ 9747 9749
= 9752 9743
+ 199 458
+ 9754 1492
= 9755 451
+ 55 9754
+ 51 1492
+ 9757 9758
+ 55 451
= 9759 9760
imp 9756 9761
imp 597 9762
+ 463 480
+ 9764 1503
= 9765 8
+ 55 9764
+ 9767 2349
= 9768 520
imp 9766 9769
imp 597 9770
all 9771
+ 464 506
+ 9773 1518
= 9774 8
+ 55 9773
+ 9776 2357
= 9777 217
imp 9775 9778
imp 616 9779
all 9780
all 9781
+ 465 529
+ 9783 96
= 9784 8
+ 55 9783
+ 9786 630
= 9787 217
imp 9785 9788
imp 616 9789
all 9790
all 9791
all 9792
spec 646 9747 659
spec 9793 9749 9794
spec 9782 54 9795
spec 9772 9743 9796
spec 9763 0 9797
mp 597 9798 665
+ 6275 6974
= 9800 9742
+ 51 458
+ 55 468
+ 9802 9803
+ 55 450
= 9804 9805
imp 668 9806
imp 476 9807
= 669 8
+ 51 480
+ 9810 1617
= 9811 520
imp 9809 9812
imp 476 9813
all 9814
+ 51 506
+ 9816 1625
= 9817 217
imp 679 9818
imp 525 9819
all 9820
all 9821
+ 51 529
+ 9823 557
= 9824 217
imp 6340 9825
imp 525 9826
all 9827
all 9828
all 9829
spec 573 6275 586
spec 9830 6974 9831
spec 9822 54 9832
spec 9815 9742 9833
spec 9808 8 9834
mp 476 9835 592
+ 6274 6973
= 9837 9741
+ 6356 7050
+ 55 449
= 9839 9840
imp 714 9841
imp 597 9842
= 715 8
= 719 520
imp 9844 9845
imp 597 9846
all 9847
= 728 217
imp 725 9849
imp 616 9850
all 9851
all 9852
spec 6380 6973 6381
spec 9853 54 9854
spec 9848 9741 9855
spec 9843 20 9856
mp 597 9857 665
+ 6273 6587
= 9859 9740
+ 6389 7081
+ 55 448
= 9861 9862
imp 760 9863
imp 597 9864
= 761 8
= 765 520
imp 9866 9867
imp 597 9868
all 9869
= 774 217
imp 771 9871
imp 616 9872
all 9873
all 9874
spec 6413 6587 6414
spec 9875 54 9876
spec 9870 9740 9877
spec 9865 96 9878
mp 597 9879 665
spec 813 111 836
mp 597 9881 665
mp 806 9882 849
mp 9860 9880 9883
mp 9838 9858 9884
mp 9801 9836 9885
mp 9753 9799 9886
= 9 9750
= 9729 9748
+ 441 9754
= 9685 9890
+ 9890 0
= 9686 9892
imp 866 9893
imp 9891 9894
= 9698 8
= 9699 11
imp 2546 9897
imp 9896 9898
all 9899
+ 6245 266
= 9901 8
+ 9901 20
= 9903 11
imp 187 9904
imp 9902 9905
all 9906
all 9907
spec 194 9729 261
spec 9908 9 9909
spec 9900 9748 9910
spec 9895 9750 9911
= 9685 0
+ 7902 6817
+ 7901 6816
= 9915 9747
+ 7907 4535
= 9917 9754
+ 7910 6825
= 9919 9757
imp 9918 9920
imp 597 9921
+ 7916 4542
= 9923 8
+ 7919 4597
= 9925 520
imp 9924 9926
imp 597 9927
all 9928
+ 7926 4552
= 9930 8
+ 7929 4604
= 9932 217
imp 9931 9933
imp 616 9934
all 9935
all 9936
spec 7947 6816 7948
spec 9937 54 9938
spec 9929 9747 9939
spec 9922 0 9940
mp 597 9941 665
+ 7900 6589
= 9943 6275
+ 7906 4534
= 9945 458
+ 7958 6865
= 9947 9802
imp 9946 9948
imp 900 9949
+ 7915 4541
= 9951 8
+ 7965 4639
= 9953 930
imp 9952 9954
imp 900 9955
all 9956
+ 7925 4551
= 9958 8
+ 7973 4646
= 9960 217
imp 9959 9961
imp 935 9962
all 9963
all 9964
spec 7989 6589 7990
spec 9965 1 9966
spec 9957 6275 9967
spec 9950 8 9968
mp 900 9969 981
+ 6593 6588
= 9971 6274
+ 1487 4283
= 9973 457
+ 8000 6692
= 9975 6356
imp 9974 9976
imp 597 9977
+ 1499 4291
= 9979 8
+ 8007 4681
= 9981 520
imp 9980 9982
imp 597 9983
all 9984
+ 1514 4302
= 9986 8
+ 8015 4688
= 9988 217
imp 9987 9989
imp 616 9990
all 9991
all 9992
spec 8031 6588 8032
spec 9993 54 9994
spec 9985 6274 9995
spec 9978 20 9996
mp 597 9997 665
+ 6592 6587
= 9999 6273
+ 6733 6732
= 10001 6389
imp 1700 10002
imp 476 10003
= 1701 8
+ 1703 4473
= 10006 520
imp 10005 10007
imp 476 10008
all 10009
+ 1710 4478
= 10011 217
imp 1709 10012
imp 525 10013
all 10014
all 10015
spec 8059 6587 8060
spec 10016 54 10017
spec 10010 6273 10018
spec 10004 96 10019
mp 476 10020 592
spec 1747 111 1770
mp 597 10022 665
mp 1742 10023 1781
mp 10000 10021 10024
mp 9972 9998 10025
mp 9944 9970 10026
mp 9916 9942 10027
= 9685 8073
imp 6971 10029
imp 8072 10030
= 9698 11
imp 4764 10032
imp 8077 10033
all 10034
spec 8088 271 8089
spec 10035 7902 10036
spec 10031 6817 10037
mp 8070 10038 8566
mp 6951 10039 7204
subst 9913 9914 9748 10028 10040
mp 9889 9912 10041
+ 6976 6819
+ 6975 6818
= 10044 9749
+ 6984 6826
= 10046 9758
imp 2590 10047
imp 900 10048
= 2591 8
= 2594 930
imp 10050 10051
imp 900 10052
all 10053
= 2601 217
imp 2599 10055
imp 935 10056
all 10057
all 10058
spec 7008 6818 7009
spec 10059 1 10060
spec 10054 9749 10061
spec 10049 0 10062
mp 900 10063 981
+ 6974 6283
= 10065 6974
+ 7017 6866
= 10067 9803
imp 2391 10068
imp 476 10069
= 2392 8
= 2621 520
imp 10071 10072
imp 476 10073
all 10074
= 2626 217
imp 2400 10076
imp 525 10077
all 10078
all 10079
spec 7651 6283 7652
spec 10080 54 10081
spec 10075 6974 10082
spec 10070 8 10083
mp 476 10084 592
+ 7050 6357
= 10086 7050
imp 2431 10087
imp 900 10088
= 2435 930
imp 8411 10090
imp 900 10091
all 10092
= 2442 217
imp 2440 10094
imp 935 10095
all 10096
all 10097
spec 7074 6282 7075
spec 10098 1 10099
spec 10093 6973 10100
spec 10089 20 10101
mp 900 10102 981
mp 8406 10103 8455
mp 10066 10085 10104
mp 10045 10064 10105
= 2108 7115
imp 187 10107
imp 2118 10108
spec 5714 6976 5715
spec 10109 6819 10110
mp 7114 10111 7139
mp 6950 10112 7258
subst 5656 10043 9750 10106 10113
subst 866 2964 9750 10114 5721
mp 9888 10042 10115
subst 9746 9751 9744 9887 10116
refl 9730
law 10118
subst 9745 9730 9744 10117 10119
+ 9744 7519
+ 9743 6284
= 10122 9743
+ 9760 7521
= 10124 9760
imp 3177 10125
imp 597 10126
= 3178 8
= 3180 520
imp 10128 10129
imp 597 10130
all 10131
= 3187 217
imp 3185 10133
imp 616 10134
all 10135
all 10136
+ 3143 96
= 10138 8
+ 3194 630
= 10140 217
imp 10139 10141
imp 616 10142
all 10143
all 10144
all 10145
spec 646 9743 659
spec 10146 6284 10147
spec 10137 54 10148
spec 10132 9743 10149
spec 10127 0 10150
mp 597 10151 665
+ 9742 6283
= 10153 9742
+ 9805 6324
= 10155 9805
imp 3218 10156
imp 597 10157
= 3219 8
= 3221 520
imp 10159 10160
imp 597 10161
all 10162
= 3228 217
imp 3226 10164
imp 616 10165
all 10166
all 10167
+ 3142 96
= 10169 8
+ 3235 630
= 10171 217
imp 10170 10172
imp 616 10173
all 10174
all 10175
all 10176
spec 646 9742 659
spec 10177 6283 10178
spec 10168 54 10179
spec 10163 9742 10180
spec 10158 8 10181
mp 597 10182 665
+ 9741 6282
= 10184 9741
+ 9840 6357
= 10186 9840
imp 3259 10187
imp 597 10188
= 3260 8
= 3262 520
imp 10190 10191
imp 597 10192
all 10193
= 3269 217
imp 3267 10195
imp 616 10196
all 10197
all 10198
+ 3141 96
= 10200 8
+ 3276 630
= 10202 217
imp 10201 10203
imp 616 10204
all 10205
all 10206
all 10207
spec 646 9741 659
spec 10208 6282 10209
spec 10199 54 10210
spec 10194 9741 10211
spec 10189 20 10212
mp 597 10213 665
+ 9740 6281
= 10215 9740
+ 9862 6390
= 10217 9862
imp 3300 10218
imp 597 10219
= 3301 8
= 3303 520
imp 10221 10222
imp 597 10223
all 10224
= 3310 217
imp 3308 10226
imp 616 10227
all 10228
all 10229
+ 3140 96
= 10231 8
+ 3317 630
= 10233 217
imp 10232 10234
imp 616 10235
all 10236
all 10237
all 10238
spec 646 9740 659
spec 10239 6281 10240
spec 10230 54 10241
spec 10225 9740 10242
spec 10220 96 10243
mp 597 10244 665
spec 3345 111 3368
mp 597 10246 665
mp 3341 10247 3371
mp 10216 10245 10248
mp 10185 10214 10249
mp 10154 10183 10250
mp 10123 10152 10251
= 9731 9744
= 9678 452
+ 452 0
= 9738 10255
imp 3382 10256
imp 10254 10257
= 9696 8
+ 9696 1
= 10260 11
imp 3382 10261
imp 10259 10262
all 10263
= 9716 8
+ 9716 20
= 10266 11
imp 187 10267
imp 10265 10268
all 10269
all 10270
spec 194 9731 261
spec 10271 1 10272
spec 10264 9744 10273
spec 10258 7519 10274
= 9678 0
+ 54 6263
+ 54 6212
= 10278 0
+ 6976 6277
+ 6975 6276
= 10281 9743
+ 6984 6292
= 10283 9760
imp 3442 10284
imp 476 10285
= 3443 8
= 3445 520
imp 10287 10288
imp 476 10289
all 10290
= 3451 217
imp 3450 10292
imp 525 10293
all 10294
all 10295
spec 7614 6276 7615
spec 10296 54 10297
spec 10291 9743 10298
spec 10286 0 10299
mp 476 10300 592
+ 6974 6275
= 10302 9742
+ 7017 6323
= 10304 9805
imp 3478 10305
imp 476 10306
= 3479 8
= 3481 520
imp 10308 10309
imp 476 10310
all 10311
= 3487 217
imp 3486 10313
imp 525 10314
all 10315
all 10316
spec 7651 6275 7652
spec 10317 54 10318
spec 10312 9742 10319
spec 10307 8 10320
mp 476 10321 592
+ 6973 6274
= 10323 9741
+ 7050 6356
= 10325 9840
imp 3506 10326
imp 476 10327
= 3507 8
= 3509 520
imp 10329 10330
imp 476 10331
all 10332
= 3515 217
imp 3514 10334
imp 525 10335
all 10336
all 10337
spec 7688 6274 7689
spec 10338 54 10339
spec 10333 9741 10340
spec 10328 20 10341
mp 476 10342 592
+ 6587 6273
= 10344 9740
+ 7081 6389
= 10346 9862
imp 3542 10347
imp 476 10348
= 3543 8
= 3545 520
imp 10350 10351
imp 476 10352
all 10353
= 3551 217
imp 3550 10355
imp 525 10356
all 10357
all 10358
spec 7102 6273 7103
spec 10359 54 10360
spec 10354 9740 10361
spec 10349 96 10362
mp 476 10363 592
spec 3582 111 3595
mp 476 10365 592
mp 3578 10366 3602
mp 10345 10364 10367
mp 10324 10343 10368
mp 10303 10322 10369
mp 10282 10301 10370
= 6263 6277
= 10278 7115
imp 6279 10373
imp 2118 10374
= 6229 0
+ 54 6229
= 10377 11
imp 10376 10378
imp 2101 10379
all 10380
spec 2113 6263 2114
spec 10381 6976 10382
spec 10375 6277 10383
mp 7114 10384 7139
mp 10372 10385 7515
subst 10279 10280 9744 10371 10386
spec 197 6263 261
subst 10276 10277 9744 10387 10388
mp 10253 10275 10389
mp 7549 10390 8591
subst 9739 10121 9744 10252 10391
subst 9739 9744 9730 10120 10392
mp 9736 9737 10393
intro 10394
mp 9695 9734 10395
+ 9685 0
= 10397 6211
imp 10398 83
all 10399
imp 10400 83
+ 9698 0
= 10402 6228
imp 10403 83
all 10404
imp 10405 83
+ 6228 8
= 9704 10407
imp 10408 83
all 10409
imp 10410 83
imp 5513 10411
imp 10406 10412
+ 9901 0
= 10414 6440
imp 10415 83
all 10416
imp 10417 83
+ 9903 0
+ 6440 8
= 10419 10420
imp 10421 83
all 10422
imp 10423 83
imp 92 10424
imp 10418 10425
all 10426
+ 268 267
+ 10428 229
+ 10429 0
= 10430 96
imp 10431 83
all 10432
imp 10433 83
+ 10429 20
+ 10435 0
= 10436 119
imp 10437 83
all 10438
imp 10439 83
imp 92 10440
imp 10434 10441
all 10442
all 10443
spec 128 9729 261
spec 10444 6262 10445
spec 10427 9 10446
spec 10413 0 10447
+ 6196 0
= 10449 6210
imp 10450 83
all 10451
imp 10452 83
+ 6222 0
= 10454 6227
imp 10455 83
all 10456
imp 10457 83
= 246 8
imp 10459 83
all 10460
imp 10461 83
+ 6227 8
= 10402 10463
imp 10464 83
all 10465
imp 10466 83
imp 10462 10467
imp 10458 10468
+ 6245 0
= 10470 6439
imp 10471 83
all 10472
imp 10473 83
+ 8083 0
+ 6439 8
= 10475 10476
imp 10477 83
all 10478
imp 10479 83
imp 92 10480
imp 10474 10481
all 10482
+ 10428 0
= 10484 96
imp 10485 83
all 10486
imp 10487 83
+ 10428 20
+ 10489 0
= 10490 119
imp 10491 83
all 10492
imp 10493 83
imp 92 10494
imp 10488 10495
all 10496
all 10497
spec 128 6205 261
spec 10498 6261 10499
spec 10483 271 10500
spec 10469 20 10501
+ 6172 0
= 10503 245
imp 10504 83
all 10505
imp 10506 83
= 2841 6209
imp 10508 83
all 10509
imp 10510 83
= 238 264
imp 10512 83
all 10513
imp 10514 83
= 8704 8
imp 10516 83
all 10517
imp 10518 83
+ 264 8
= 10454 10520
imp 10521 83
all 10522
imp 10523 83
imp 10519 10524
imp 10515 10525
= 6031 267
imp 10527 83
all 10528
imp 10529 83
+ 8309 0
+ 267 8
= 10531 10532
imp 10533 83
all 10534
imp 10535 83
imp 92 10536
imp 10530 10537
all 10538
= 6151 96
imp 10540 83
all 10541
imp 10542 83
+ 268 20
+ 10544 0
= 10545 119
imp 10546 83
all 10547
imp 10548 83
imp 92 10549
imp 10543 10550
all 10551
all 10552
spec 128 111 261
spec 10553 6172 10554
spec 10539 131 10555
spec 10526 284 10556
= 111 6172
spec 5483 6172 5484
= 0 6209
refl 6172
law 10561
subst 10560 6172 111 261 10562
mp 10558 10559 10563
mp 10511 10557 10564
imp 8298 10519
spec 94 131 261
spec 10566 284 10567
mp 6186 10568 261
mp 10507 10565 10569
mp 10453 10502 10570
mp 9665 10571 261
mp 10401 10448 10572
mp 166 10573 261
mp 9691 10396 10574
mp 9683 9684 10575
intro 10576
mp 182 5517 10577
intro 10578
intro 10579
intro 10580
gen 10581
gen 10582
gen 10583
gen 10584
gen 10585
spec 9677 228 10586
spec 9671 206 10587
spec 9660 207 10588
spec 9650 111 10589
spec 9642 96 10590
mp 6135 10591 261
mp 265 10592 261
mp 234 10593 261
mp 257 261 10594
mp 258 9631 10595
intro 10596
mp 234 261 261
mp 236 10597 10598
mp 88 261 10599
intro 10600
mp 260 8818 10601
intro 10602
dne 10603
intro 10604
imp 259 83
imp 253 10606
mp 259 261 261
intro 10608
intro 10609
mp 10607 261 10610
intro 10611
dne 10612
mp 259 10605 10613
intro 10614
mp 253 261 261
intro 10616
intro 10617
mp 10607 261 10618
intro 10619
dne 10620
mp 253 10615 10621
intro 10622
imp 244 83
imp 237 10624
mp 244 261 261
intro 10626
intro 10627
mp 10625 261 10628
intro 10629
dne 10630
mp 244 10623 10631
intro 10632
mp 237 261 261
intro 10634
intro 10635
mp 10625 261 10636
intro 10637
dne 10638
mp 237 10633 10639
intro 10640
intro 10641
intro 10642
intro 10643
intro 10644
gen 10645
gen 10646
gen 10647
gen 10648
gen 10649
gen 10650
gen 10651
gen 10652
intro 10653
* 228 8
+ 10655 207
* 206 8
+ 10657 111
+ 10656 10658
= 10659 0
* 208 0
+ 10661 210
+ 228 206
* 10663 8
+ 207 111
+ 10664 10665
= 10666 0
+ 70 210
* 96 8
+ 10669 10665
+ 10669 0
= 10670 10671
refl 10668
law 10673
subst 10672 210 8 261 10674
+ 64 10665
= 10666 10676
refl 10662
law 10678
subst 10677 208 20 261 10679
subst 10667 10668 217 10675 10680
* 0 207
* 0 206
+ 96 111
+ 10683 10684
+ 10682 10685
= 0 10666
+ 10682 10683
+ 10688 10684
* 8 206
* 8 228
+ 10690 10691
+ 10692 0
+ 10691 0
+ 10690 10694
= 10693 10695
* 20 228
+ 10697 8
+ 10698 0
+ 10697 11
= 10699 10700
all 10701
spec 26 10682 261
spec 10702 10683 10703
spec 10696 10684 10704
+ 10688 210
+ 10692 10665
= 10707 10693
+ 0 207
= 2841 10709
spec 18 111 261
spec 10710 96 10711
refl 10706
law 10713
subst 10708 210 10684 10712 10714
+ 0 10665
= 10666 10716
= 10664 0
+ 207 206
* 10719 0
+ 206 228
* 10721 8
= 10722 0
+ 214 212
+ 10657 10655
= 10725 0
+ 10682 212
+ 10690 10655
+ 10690 0
= 10728 10729
* 228 0
* 0 228
= 10731 10732
spec 66 206 261
spec 10733 0 10734
refl 10727
law 10736
subst 10730 212 10683 10735 10737
+ 0 10655
= 10725 10739
= 212 10683
spec 66 207 261
spec 10741 0 10742
refl 10724
law 10744
subst 10740 214 10682 10743 10745
subst 10726 10727 10688 10738 10746
* 10721 0
+ 212 10731
= 10748 10749
* 8727 0
+ 10731 59
= 10751 10752
all 10753
spec 80 207 261
spec 10754 206 10755
spec 10750 0 10756
subst 10723 10724 10688 10747 10757
= 10664 64
+ 0 228
= 6031 10760
spec 18 206 261
spec 10761 207 10762
refl 10661
law 10764
subst 10759 208 10719 10763 10765
subst 10718 10720 10688 10758 10766
subst 10717 10661 10688 10767 10679
subst 10667 10706 10689 10715 10768
subst 10667 10689 10686 10705 10769
subst 10687 10662 10686 10770 10679
+ 10683 111
+ 10682 96
+ 10772 10773
+ 10691 207
+ 10690 111
+ 10775 10776
= 10777 0
+ 10682 10684
+ 10683 10779
+ 10691 10729
= 10781 10695
* 20 268
+ 10783 11
+ 10783 0
+ 8 10785
= 10784 10786
all 10787
spec 37 10683 261
spec 10788 10682 10789
spec 10782 10684 10790
+ 111 10773
+ 10683 10792
+ 207 10776
+ 10691 10794
= 10795 10694
= 10794 0
+ 10682 210
+ 10690 10665
= 10799 10729
refl 10798
law 10801
subst 10800 210 10684 10712 10802
+ 207 10729
+ 10690 2841
= 10804 10805
+ 206 11
+ 8 238
= 10807 10808
all 10809
spec 37 111 261
spec 10810 10682 10811
spec 10806 96 10812
subst 10797 10798 10779 10803 10813
refl 10793
law 10815
subst 10796 10792 10779 10814 10816
+ 10775 0
+ 10691 2841
= 10818 10819
+ 10783 8
+ 10821 0
= 10822 10784
all 10823
spec 26 10683 261
spec 10824 111 10825
spec 10820 10773 10826
subst 10778 10793 10780 10817 10827
subst 10778 10780 10686 10791 10828
+ 10772 215
+ 10775 10658
= 10831 10818
+ 0 111
= 10658 10833
refl 215
law 10835
subst 10834 214 10682 10743 10836
refl 10830
law 10838
subst 10832 215 10773 10837 10839
+ 0 10658
= 10659 10841
= 10656 10709
refl 213
law 10844
subst 10843 212 10683 10735 10845
refl 216
law 10847
subst 10842 213 10772 10846 10848
subst 10660 10830 10774 10840 10849
subst 10660 10774 10686 10829 10850
subst 10660 10686 10662 10771 10851
subst 10660 10662 217 10681 10852
intro 10853
intro 10854
gen 10855
gen 10856
gen 10857
gen 10858
gen 10859
gen 10860
gen 10861
mp 227 10654 10862
intro 10863
+ 463 8
= 0 10865
= 10865 0
spec 6 0 261
= 10865 16
refl 200
law 10870
subst 10869 199 1 2245 10871
subst 10867 5 0 10868 10872
subst 10866 200 0 10873 10871
subst 187 0 200 10874 261
intro 10875
gen 10876
gen 10877
gen 10878
mp 205 10864 10879
intro 10880
spec 18 0 261
spec 17 54 10882
s 2
s 2769
= 10885 147
refl 10884
law 10887
subst 10886 2 0 3077 10888
addS 0 1
law 10890
subst 4020 10884 147 10889 10891
subst 5496 251 147 10892 5498
subst 860 251 196 10883 10893
gen 10894
mp 198 10881 10895
intro 10896
= 210 0
+ 8 20
+ 20 96
= 10900 28
refl 10899
law 10902
subst 10901 20 0 261 10903
+ 0 96
= 210 10905
refl 188
law 10907
subst 10906 96 8 261 10908
subst 10898 10899 11 10904 10909
intro 10910
intro 10911
gen 10912
gen 10913
gen 10914
gen 10915
mp 195 10897 10916
intro 10917
mp 6193 6195 261
mp 166 261 10919
intro 10920
dne 10921
intro 10922
gen 10923
gen 10924
mp 185 10918 10925
intro 10926
imp 9410 83
spec 169 0 261
spec 168 8 10929
imp 105 83
imp 10931 345
spec 160 8 261
spec 10932 0 10933
mp 154 10934 261
mp 158 10930 10935
imp 187 105
spec 94 8 261
spec 10937 0 10938
subst 9410 0 8 261 9412
mp 88 10939 10940
mp 92 261 10941
intro 10942
mp 10928 10936 10943
intro 10944
gen 10945
gen 10946
mp 181 10927 10947
intro 10948
= 131 20
imp 10950 83
all 10951
imp 10952 83
spec 143 8 261
= 5509 20
imp 10955 83
all 10956
imp 10957 83
imp 92 5513
imp 10958 10959
= 9661 20
imp 10961 83
all 10962
imp 10963 83
= 9661 8
imp 10965 83
all 10966
imp 10967 83
imp 92 10968
imp 10964 10969
all 10970
spec 109 9 261
spec 10971 0 10972
spec 10960 8 10973
imp 187 83
imp 10975 5513
imp 105 10976
spec 169 8 261
spec 10977 0 10978
mp 92 10979 261
mp 162 10980 261
mp 166 10974 10981
mp 158 10982 261
mp 10953 10954 10983
intro 10984
dne 10985
intro 10986
intro 10987
gen 10988
gen 10989
mp 174 10949 10990
intro 10991
spec 152 0 261
mp 146 10993 261
spec 9663 0 261
= 285 0
= 0 117
refl 119
law 10998
subst 10997 119 20 261 10999
subst 258 20 119 11000 5487
= 285 112
= 0 20
refl 8
law 11004
subst 11003 8 147 261 11005
+ 54 10905
+ 96 147
+ 111 9
= 0 11009
= 11009 0
+ 96 196
+ 111 2964
= 11013 0
+ 54 97
+ 111 8
+ 54 11016
= 11017 196
= 112 10833
spec 18 96 261
spec 11019 0 11020
refl 11015
law 11022
subst 11018 97 10905 11021 11023
+ 111 196
+ 54 112
= 11025 11026
+ 207 11
+ 8 2841
= 11028 11029
all 11030
spec 37 96 261
spec 11031 54 11032
spec 11027 0 11033
subst 11014 11015 11007 11024 11034
= 11009 112
refl 11008
law 11037
subst 11036 147 196 10894 11038
subst 11011 11012 11007 11035 11039
subst 11010 11008 11007 11040 11038
+ 1758 0
+ 2658 8
= 11043 0
+ 2658 0
= 11045 11026
+ 2964 0
+ 54 11
= 11047 11048
all 11049
spec 26 54 261
spec 11050 96 11051
spec 11046 0 11052
subst 11044 11015 11007 11024 11053
= 285 16
spec 11019 54 11020
= 0 5878
s 2914
s 2836
= 11059 147
refl 11058
law 11061
subst 11060 2914 96 2916 11062
addS 96 1
law 11064
subst 9169 11058 271 11063 11065
refl 412
law 11067
subst 11057 412 271 11066 11068
subst 6971 412 1758 11056 11069
refl 5509
law 11071
subst 11055 271 1758 11070 11072
subst 10996 11042 11007 11054 11073
subst 10996 11007 11008 11041 11074
subst 11002 147 8 11006 11075
subst 10996 119 20 11001 11076
mp 10955 10995 11077
intro 11078
mp 9665 261 11079
intro 11080
gen 11081
mp 150 10994 11082
intro 11083
dne 11084
mp 10958 261 11085
intro 11086
= 96 97
subst 9410 0 1 261 9412
= 0 2914
refl 2680
law 11091
subst 11090 2680 20 2682 11092
subst 11088 1 0 11089 11093
subst 2530 28 8 261 11094
mp 40 261 11095
intro 11096
dne 11097
mp 10958 261 11098
intro 11099
mp 146 11087 11100
intro 11101
dne 11102
mp 10958 261 11103
intro 11104
gen 11105
mp 91 261 11106
intro 11107
dne 11108
intro 11109
intro 11110
gen 11111
gen 11112
mp 170 10992 11113
intro 11114
= 11 130
imp 11116 83
all 11117
imp 11118 83
imp 182 11119
all 11120
imp 160 11121
all 11122
imp 86 83
= 11 1
imp 11125 83
all 11126
imp 11127 83
imp 11124 11128
all 11129
ind 160
spec 86 0 261
mp 86 261 11132
intro 11133
dne 11134
intro 11135
gen 11136
mp 11130 11131 11137
= 28 271
imp 11139 83
all 11140
imp 11141 83
= 11 284
imp 11143 83
all 11144
imp 11145 83
spec 137 0 261
spec 136 20 11147
imp 5976 83
imp 11149 9526
spec 11150 0 261
= 9661 9
imp 11152 83
all 11153
imp 11154 83
imp 5976 11155
spec 137 20 261
spec 11156 0 11157
mp 105 11158 261
subst 10968 147 8 11006 11159
mp 10958 261 11160
intro 11161
mp 10931 11151 11162
mp 345 11148 11163
subst 11146 147 8 11006 11164
mp 11142 261 11165
intro 11166
gen 11167
mp 150 10994 11168
intro 11169
dne 11170
mp 11119 261 11171
intro 11172
= 11 271
imp 11174 83
all 11175
imp 11176 83
spec 86 9 261
subst 11177 1 0 11089 11178
mp 11119 261 11179
intro 11180
mp 146 11173 11181
intro 11182
dne 11183
intro 11184
gen 11185
intro 11186
gen 11187
mp 11123 11138 11188
mp 161 11115 11189
intro 11190
= 147 1
imp 11192 83
= 9 147
imp 11194 83
all 11195
imp 11196 83
imp 11193 11197
imp 152 11198
all 11199
imp 5215 83
= 1 147
imp 11202 83
all 11203
imp 11204 83
imp 11201 11205
ind 152
mp 5215 261 5221
intro 11208
dne 11209
intro 11210
mp 11206 11207 11211
= 147 147
spec 11195 0 261
refl 147
law 11215
mp 11213 11214 11216
intro 11217
intro 11218
intro 11219
gen 11220
mp 11200 11212 11221
mp 153 11191 11222
intro 11223
nz 0
law 11225
+ 8 147
= 11227 2769
+ 0 9
= 11229 2
= 9 1
imp 11230 11231
+ 0 130
= 11233 16
= 130 8
imp 11234 11235
all 11236
spec 49 147 261
spec 11237 1 11238
spec 11232 8 11239
+ 20 9
= 11241 0
= 262 0
= 0 2680
refl 2769
law 11245
subst 11244 2769 8 2771 11246
subst 11243 8 2769 11247 261
+ 54 16
= 0 262
+ 2108 8
= 11251 0
+ 54 21
= 11253 196
= 28 45
spec 18 8 261
spec 11255 0 11256
refl 11048
law 11258
subst 11254 11 16 11257 11259
+ 2108 0
+ 54 28
= 11261 11262
spec 11050 8 11051
spec 11263 0 11264
subst 11252 11048 11249 11260 11265
= 262 16
spec 11255 54 11256
= 0 235
s 2680
= 11270 147
refl 10885
law 11272
subst 11271 2769 8 2771 11273
addS 8 1
law 11275
subst 4026 10885 9 11274 11276
refl 356
law 11278
subst 11269 356 9 11277 11279
subst 866 356 2964 11268 11280
refl 10
law 11282
subst 11267 9 2964 11281 11283
subst 11243 11047 11249 11266 11284
subst 11250 10 11249 11285 11283
+ 8 196
+ 20 2964
= 11288 0
+ 20 196
= 11290 11262
+ 96 11
+ 8 97
= 11292 11293
all 11294
spec 37 8 261
spec 11295 54 11296
spec 11291 0 11297
subst 11289 11048 11249 11260 11298
= 11241 28
refl 11227
law 11301
subst 11300 147 196 10894 11302
subst 11242 11287 11249 11299 11303
subst 11242 11249 10 11286 11304
subst 11242 10 2769 11248 11305
mp 11228 11240 11306
mp 11192 11226 11307
mp 83 261 11308
intro 11309
gen 11310
mp 141 261 11311
intro 11312
dne 11313
intro 11314
gen 11315
mp 144 11224 11316
intro 11317
= 5509 130
imp 11319 83
all 11320
imp 11321 83
spec 11320 0 261
= 6172 147
= 0 119
refl 28
law 11326
subst 11325 28 8 261 11327
subst 11003 8 28 11328 11005
+ 54 45
s 28
s 119
= 0 11332
= 11332 0
+ 45 54
+ 8 96
+ 11336 54
= 11337 0
+ 0 2108
= 11287 11048
spec 37 0 261
spec 36 54 11341
spec 11340 20 11342
+ 0 235
+ 8 412
= 11345 11
= 97 10905
spec 18 20 261
spec 11347 54 11348
refl 11344
law 11350
subst 11346 235 2108 11349 11351
+ 11336 0
= 11353 11293
spec 26 0 261
spec 25 20 11355
spec 11354 54 11356
subst 11338 11344 11339 11352 11357
subst 11338 11339 11330 11343 11358
s 45
= 0 11337
+ 45 1
s 11362
+ 11336 1
s 11364
= 11365 147
add0 45
law 11367
refl 11363
law 11369
subst 11366 11362 45 11368 11370
addS 45 1
law 11372
subst 11338 11363 11360 11371 11373
refl 11335
law 11375
subst 11361 11335 11360 11374 11376
= 11332 147
spec 11347 0 11348
refl 11331
law 11380
subst 11378 28 45 11379 11381
subst 11334 11360 11335 11377 11382
subst 11334 11335 11330 11359 11383
subst 11333 11331 11330 11384 11381
+ 1758 8
= 11386 0
+ 54 119
= 11388 196
refl 11262
law 11390
subst 11389 28 45 11379 11391
= 11042 11015
spec 11050 20 11051
spec 11393 0 11394
subst 11387 11262 11330 11392 11395
= 6172 16
= 11058 147
refl 11270
law 11399
subst 11398 2680 20 2682 11400
addS 20 1
law 11402
subst 9165 11270 130 11401 11403
subst 9402 235 130 11404 9404
subst 2546 235 2108 11349 11405
subst 11397 130 2108 11406 8769
subst 8298 11261 11330 11396 11407
subst 8298 11330 11331 11385 11408
subst 11324 28 8 11329 11409
mp 132 11323 11410
intro 11411
mp 11322 261 11412
intro 11413
gen 11414
mp 91 261 11415
intro 11416
dne 11417
intro 11418
gen 11419
gen 11420
mp 138 11318 11421
intro 11422
+ 207 96
+ 11424 0
= 11425 117
imp 11426 83
all 11427
imp 11428 83
+ 206 111
+ 11430 0
= 11431 11424
imp 11432 83
all 11433
imp 11434 83
+ 11424 11
= 11436 117
spec 11433 11 261
+ 11430 21
= 11439 10905
+ 207 8
+ 206 20
= 0 11442
refl 11441
law 11444
subst 11443 11441 111 261 11445
refl 111
law 11447
subst 8826 111 11441 11446 11448
+ 11442 0
= 11439 11450
= 0 11016
refl 97
law 11453
subst 11452 97 20 261 11454
subst 258 20 97 11455 5487
= 11439 0
+ 96 207
+ 8 11458
+ 0 11459
+ 11441 97
+ 11442 11016
= 0 11462
= 11462 0
+ 8 207
+ 11465 10905
+ 20 206
+ 8 111
+ 11467 11468
= 11469 0
+ 0 11458
+ 8 11471
spec 11295 0 11296
spec 35 11458 11473
+ 207 10905
+ 8 11475
+ 206 11468
+ 20 11477
= 11478 28
= 11477 0
+ 0 11424
+ 8 11430
= 11482 11
+ 0 206
= 238 11484
spec 18 207 261
spec 11485 96 11486
refl 11481
law 11488
subst 11483 11424 11458 11487 11489
+ 228 11
+ 8 6031
= 11491 11492
all 11493
spec 37 207 261
spec 11494 0 11495
spec 10809 96 11496
subst 11480 11481 11471 11490 11497
refl 11476
law 11499
subst 11479 11475 11471 11498 11500
+ 11467 0
+ 20 238
= 11502 11503
+ 119 0
= 11505 11292
all 11506
spec 26 8 261
spec 11507 207 11508
spec 11504 10905 11509
subst 11470 11476 11472 11501 11510
subst 11470 11472 11460 11474 11511
+ 11465 97
+ 11467 11016
= 11514 11502
refl 11513
law 11516
subst 11515 97 10905 11021 11517
+ 0 11016
= 11462 11519
spec 11485 8 11486
refl 11461
law 11522
subst 11520 11441 11465 11521 11523
subst 11464 11513 11466 11518 11524
subst 11464 11466 11460 11512 11525
subst 11463 11461 11460 11526 11523
+ 11458 16
+ 111 206
+ 11529 10899
= 11530 0
+ 0 11465
+ 96 11532
+ 8 11467
+ 111 11534
= 11535 0
+ 96 11465
+ 0 11537
+ 111 11467
+ 8 11539
= 11540 11
+ 111 28
+ 20 112
= 11542 11543
spec 11031 8 11032
spec 11544 207 11545
refl 11538
law 11547
subst 11541 11537 11459 11546 11548
+ 111 11
+ 8 112
= 11550 11551
spec 11031 0 11032
spec 11552 11465 11553
subst 11536 11538 11460 11549 11554
+ 207 16
+ 96 11556
+ 206 10899
+ 111 11558
= 11559 112
= 11558 0
+ 0 11441
+ 8 11442
= 11563 11
refl 11562
law 11565
subst 11564 11441 11465 11521 11566
spec 10809 8 11496
subst 11561 11562 11532 11567 11568
refl 11557
law 11570
subst 11560 11556 11532 11569 11571
+ 11529 0
+ 111 238
= 11573 11574
+ 11441 0
= 11576 11028
all 11577
spec 26 96 261
spec 11578 207 11579
spec 11575 16 11580
subst 11531 11557 11533 11572 11581
subst 11531 11533 11460 11555 11582
+ 11458 11
+ 11529 21
= 11585 11573
refl 11584
law 11587
subst 11586 11 16 11257 11588
+ 0 21
= 11439 11590
refl 11436
law 11592
subst 11591 11424 11458 11487 11593
subst 11457 11584 11528 11589 11594
subst 11457 11528 11460 11583 11595
subst 11457 11460 11461 11527 11596
subst 11451 97 20 11456 11597
subst 11440 11441 111 11449 11598
mp 11437 11438 11599
intro 11600
mp 11435 261 11601
intro 11602
gen 11603
mp 100 261 11604
intro 11605
dne 11606
mp 11429 261 11607
intro 11608
gen 11609
mp 115 261 11610
intro 11611
dne 11612
intro 11613
intro 11614
gen 11615
gen 11616
gen 11617
gen 11618
mp 129 11423 11619
intro 11620
= 112 20
imp 11622 83
all 11623
imp 11624 83
= 11550 20
spec 5346 11 261
+ 207 21
= 11628 0
= 11628 16
= 0 9302
refl 11016
law 11632
subst 11631 11016 96 261 11633
refl 96
law 11635
subst 8820 96 11016 11634 11636
+ 0 11468
+ 11016 0
+ 9302 8
= 0 11640
= 11640 0
+ 11468 0
+ 20 207
+ 11644 8
= 11645 0
+ 8 10833
spec 35 111 11473
+ 20 11441
= 11649 28
spec 10710 0 10711
refl 11551
law 11652
subst 11650 112 10833 11651 11653
+ 11644 0
+ 20 2841
= 11655 11656
spec 11507 111 11508
spec 11657 0 11658
subst 11646 11551 11647 11654 11659
subst 11646 11647 11638 11648 11660
= 11640 16
spec 10710 8 10711
refl 11639
law 11664
subst 11662 11016 11468 11663 11665
subst 11642 11643 11638 11661 11666
subst 11641 11639 11638 11667 11665
+ 111 16
+ 207 10899
= 11670 0
+ 8 9302
= 11672 11
refl 11519
law 11674
subst 11673 11016 11468 11663 11675
spec 10810 0 10811
spec 11030 8 11677
subst 11671 11519 11638 11676 11678
= 11628 2841
refl 11550
law 11681
subst 11680 11 16 11257 11682
subst 11629 11669 11638 11679 11683
subst 11629 11638 11639 11668 11684
subst 11630 11016 96 11637 11685
subst 11629 97 20 11456 11686
mp 11626 11627 11687
intro 11688
mp 5348 261 11689
intro 11690
gen 11691
mp 100 261 11692
intro 11693
dne 11694
mp 11625 261 11695
intro 11696
gen 11697
mp 100 261 11698
intro 11699
dne 11700
intro 11701
intro 11702
gen 11703
gen 11704
gen 11705
mp 110 11621 11706
intro 11707
= 2769 0
spec 90 1 261
= 2680 0
subst 11711 8 0 261 2771
mp 11709 11710 11712
intro 11713
intro 11714
gen 11715
gen 11716
mp 95 11708 11717
intro 11718
spec 84 0 261
mp 6 11720 10868
intro 11721
gen 11722
mp 87 11719 11723
intro 11724
* 188 8
= 11726 0
* 0 21
* 8 188
= 11729 0
* 0 20
+ 11731 64
* 8 96
* 8 20
+ 11733 11734
= 11735 0
+ 70 64
+ 10669 11734
= 11738 10671
spec 66 0 261
spec 65 8 11740
refl 11737
law 11742
subst 11739 64 59 11741 11743
+ 0 11734
= 11735 11745
spec 65 20 11740
refl 11732
law 11748
subst 11746 11731 70 11747 11749
subst 11736 11737 77 11744 11750
* 8 97
+ 11733 59
= 11752 11753
spec 74 0 261
spec 73 20 11755
spec 11754 8 11756
subst 11730 11732 77 11751 11757
* 188 0
* 0 188
= 11759 11760
spec 66 21 261
spec 11761 0 11762
subst 11727 11728 77 11758 11763
gen 11764
gen 11765
gen 11766
mp 81 11725 11767
intro 11768
* 20 11227
* 20 147
+ 69 11771
= 11770 11772
imp 72 11773
all 11774
* 8 2
* 8 1
+ 59 11777
= 11776 11778
ind 72
* 20 2769
= 11781 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 11785 11786
* 20 1
= 0 11788
mul0 8
law 11790
refl 11777
law 11792
subst 11789 11777 1 11791 11793
refl 11784
law 11795
subst 11787 1 11777 11794 11796
= 0 11785
add0 59
law 11799
subst 11798 11784 59 11800 11796
subst 11783 11784 11778 11797 11801
= 11781 70
refl 11776
law 11804
subst 11803 2 0 3077 11805
subst 11782 59 11778 11802 11806
mp 11779 11780 11807
* 96 11241
= 11809 0
* 20 12
s 21
* 96 11812
= 11813 0
+ 68 20
* 96 21
+ 11816 96
= 11817 0
+ 71 20
* 96 20
+ 11820 10669
+ 11821 96
= 11822 0
+ 70 20
+ 69 11824
+ 10669 96
+ 11820 11826
+ 11820 0
= 11827 11828
* 96 9
= 0 11830
mulS 20 0
law 11832
refl 11771
law 11834
subst 11831 11771 11824 11833 11835
refl 11825
law 11837
subst 11829 11824 11771 11836 11838
+ 11821 0
+ 11820 10671
= 11840 11841
* 111 96
+ 11843 8
+ 11844 0
+ 11843 11
= 11845 11846
all 11847
spec 26 69 261
spec 11848 70 11849
spec 11842 20 11850
subst 11823 11825 11772 11839 11851
= 11817 10905
refl 11815
law 11854
subst 11853 68 71 261 11855
subst 11818 11819 11772 11852 11856
mulS 20 11
law 11858
subst 11814 11815 11772 11857 11859
* 96 0
= 11809 11861
addS 8 0
law 11863
refl 11770
law 11865
subst 11862 11227 12 11864 11866
subst 11810 11811 11772 11860 11867
intro 11868
gen 11869
mp 11775 11808 11870
gen 11871
gen 11872
mp 75 11769 11873
intro 11874
* 8 147
* 147 8
= 11876 11877
imp 65 11878
all 11879
* 0 1
= 11881 51
ind 65
= 11777 0
= 0 462
refl 51
law 11886
subst 11885 51 1 2267 11887
mul0 0
law 11889
subst 11884 1 51 11888 11890
mp 11882 11883 11891
* 20 9
= 11893 0
+ 59 8
+ 69 20
= 11896 0
+ 64 8
* 9 20
= 0 11899
spec 62 0 261
spec 61 8 11901
refl 11877
law 11903
subst 11900 11877 11898 11902 11904
= 11896 45
refl 11895
law 11907
subst 11906 59 64 261 11908
subst 11897 11898 11877 11905 11909
mulS 8 0
law 11911
subst 11894 11895 11877 11910 11912
intro 11913
gen 11914
mp 11880 11892 11915
gen 11916
mp 67 11875 11917
intro 11918
* 9 147
+ 11876 147
= 11920 11921
imp 61 11922
all 11923
* 147 1
+ 11881 1
= 11925 11926
ind 61
* 9 1
= 11929 0
+ 11777 1
= 0 11931
add0 11881
law 11933
refl 11926
law 11935
subst 11932 11926 11881 11934 11936
= 0 11777
refl 11881
law 11939
subst 11938 11881 1 11890 11940
subst 3382 11881 11926 11937 11941
mul0 147
law 11943
subst 11930 1 11926 11942 11944
mp 11927 11928 11945
* 130 9
= 11947 0
+ 58 9
* 130 8
+ 11950 130
= 11951 0
+ 60 9
+ 69 8
+ 11954 130
= 11955 0
+ 60 8
s 11957
+ 11954 20
s 11959
= 11960 0
+ 11895 0
s 11962
+ 11896 8
s 11964
= 11965 0
+ 11895 147
+ 11896 9
= 11968 11229
= 0 11893
refl 11876
law 11971
subst 11970 11876 11895 11912 11972
refl 11967
law 11974
subst 11969 11895 11876 11973 11975
= 0 11968
addS 11895 0
law 11978
subst 11977 11967 11963 11979 11975
subst 11966 11967 11921 11976 11980
= 11960 147
+ 11954 0
+ 11786 8
= 11983 11984
+ 11820 8
+ 11986 0
+ 11828 8
= 11987 11988
all 11989
spec 32 59 261
spec 11990 0 11991
spec 11985 8 11992
refl 11958
law 11994
subst 11982 11957 11962 11993 11995
subst 11961 11963 11921 11981 11996
addS 60 8
law 11998
subst 11956 11958 11921 11997 11999
= 11951 11233
refl 11949
law 12002
subst 12001 58 60 261 12003
subst 11952 11953 11921 12000 12004
mulS 9 0
law 12006
subst 11948 11949 11921 12005 12007
intro 12008
gen 12009
mp 11924 11946 12010
gen 12011
mp 63 11919 12012
intro 12013
* 54 147
= 12015 147
imp 56 12016
all 12017
* 54 1
= 12019 1
ind 56
mul0 54
law 12022
mp 12020 12021 12023
* 54 9
= 12025 0
+ 441 54
= 12027 0
s 2059
+ 441 1
s 12030
= 12031 0
s 55
s 441
= 12034 147
refl 12033
law 12036
subst 12035 55 0 261 12037
= 12031 147
add0 55
law 12040
refl 12029
law 12042
subst 12039 2059 55 12041 12043
subst 12032 12033 147 12038 12044
addS 55 1
law 12046
subst 12028 12029 147 12045 12047
mulS 54 0
law 12049
subst 12026 1743 147 12048 12050
intro 12051
gen 12052
mp 12018 12024 12053
mp 57 12014 12054
intro 12055
* 1 147
= 12057 1
imp 52 12058
all 12059
* 1 1
= 12061 1
ind 52
mul0 1
law 12064
mp 12062 12063 12065
* 1 9
= 12067 0
+ 462 1
= 12069 0
add0 51
law 12071
subst 12070 51 1 261 12072
mulS 1 0
law 12074
subst 12068 1148 1 12073 12075
intro 12076
gen 12077
mp 12060 12066 12078
mp 53 12056 12079
intro 12080
= 97 28
= 96 20
imp 12082 12083
= 112 11
imp 12085 9296
all 12086
spec 43 20 261
spec 12087 8 12088
spec 12084 0 12089
= 119 0
= 11336 0
spec 17 8 10882
subst 12092 16 11 12093 261
subst 12091 45 11 12094 11379
mp 39 12090 12095
intro 12096
gen 12097
gen 12098
gen 12099
mp 50 12081 12100
intro 12101
+ 20 147
= 12103 11227
imp 12104 40
imp 41 12105
all 12106
= 2769 2
imp 12108 88
ind 41
subst 11711 2 0 3077 261
subst 187 2769 0 12111 11247
intro 12112
mp 12109 12110 12113
= 11331 12
inj 28 11
law 12116
+ 96 9
= 12118 0
subst 12119 11227 12 11864 261
= 0 12118
addS 20 0
law 12122
refl 12103
law 12124
subst 12121 12103 11331 12123 12125
subst 11334 12103 12 12120 12126
mp 12115 12117 12127
mp 39 261 12128
intro 12129
intro 12130
gen 12131
mp 12107 12114 12132
gen 12133
gen 12134
mp 44 12102 12135
intro 12136
+ 96 21
= 12138 0
+ 188 8
= 12140 0
+ 10899 0
+ 10900 0
+ 20 97
= 12143 12144
spec 11507 20 11508
spec 12145 0 12146
= 12140 16
spec 11347 8 11348
refl 22
law 12150
subst 12148 21 10899 12149 12151
subst 12141 12142 34 12147 12152
= 0 12140
+ 188 0
+ 96 28
= 12155 12156
= 11639 11550
all 12158
spec 26 20 261
spec 12159 8 12160
spec 12157 0 12161
subst 12154 22 23 12162 12151
subst 12139 22 34 12153 12163
gen 12164
gen 12165
gen 12166
mp 38 12137 12167
intro 12168
+ 20 16
+ 119 20
= 0 12171
spec 12159 0 12160
spec 11506 8 12173
refl 29
law 12175
subst 12172 29 12170 12174 12176
= 12138 97
refl 23
law 12179
subst 12178 11 16 11257 12180
subst 12139 12170 29 12177 12181
subst 12141 23 29 12182 12162
gen 12183
gen 12184
gen 12185
mp 33 12169 12186
intro 12187
+ 21 147
+ 20 11227
= 12189 12190
imp 24 12191
all 12192
+ 11 1
+ 8 2
= 12194 12195
ind 24
+ 21 1
= 12198 0
= 21 28
= 0 2769
refl 2
law 12202
subst 12201 2 0 3077 12203
refl 11
law 12205
subst 12200 0 2 12204 12206
add0 11
law 12208
subst 12199 11 12195 12207 12209
mp 12196 12197 12210
+ 188 9
= 12212 0
s 22
s 12140
= 12215 0
s 23
s 12138
= 12218 0
+ 20 12
+ 96 11812
= 12221 97
= 0 11241
subst 12223 11227 12 11864 11302
refl 12220
law 12225
subst 12222 12 11227 12224 12226
= 0 12221
addS 20 11
law 12229
subst 12228 12220 12217 12230 12226
subst 12219 12220 12190 12227 12231
= 12215 147
refl 12214
law 12234
subst 12233 22 23 261 12235
subst 12216 12217 12190 12232 12236
addS 21 0
law 12238
subst 12213 12214 12190 12237 12239
intro 12240
gen 12241
mp 12193 12211 12242
gen 12243
gen 12244
mp 27 12188 12245
intro 12246
+ 147 8
= 11227 12248
imp 17 12249
all 12250
= 2 5
ind 17
= 0 2763
refl 5
law 12255
subst 12254 5 0 10868 12256
subst 11709 0 5 12257 3077
mp 12252 12253 12258
= 11812 0
s 16
+ 9 20
= 0 12262
spec 14 0 261
spec 13 8 12264
refl 12248
law 12266
subst 12263 12248 12261 12265 12267
= 11812 147
refl 12
law 12270
subst 12269 11 16 261 12271
subst 12260 12261 12248 12268 12272
subst 11242 12 12248 12273 11864
intro 12274
gen 12275
mp 12251 12259 12276
gen 12277
mp 19 12247 12278
intro 12279
+ 9 147
s 11227
= 12281 12282
imp 13 12283
all 12284
+ 147 1
= 12286 10884
ind 13
+ 9 1
= 12289 0
subst 11194 0 2 12204 11216
add0 147
law 12292
subst 12290 147 10884 12291 12293
mp 12287 12288 12294
+ 130 9
= 12296 0
s 10
s 262
= 12299 0
s 12
s 11812
= 12302 147
refl 12301
law 12304
subst 12303 12 11227 12224 12305
= 12299 147
refl 12298
law 12308
subst 12307 10 12 261 12309
subst 12300 12301 12282 12306 12310
addS 9 0
law 12312
subst 12297 12298 12282 12311 12313
intro 12314
gen 12315
mp 12285 12295 12316
gen 12317
mp 15 12280 12318
intro 12319
+ 1 147
= 12321 147
imp 6 12322
all 12323
ind 6
mp 900 12325 2688
+ 1 9
= 12327 0
s 5
s 2763
= 12330 147
refl 12329
law 12332
subst 12331 5 0 261 12333
addS 1 0
law 12335
subst 12328 12329 147 12334 12336
intro 12337
gen 12338
mp 12324 12326 12339
mp 7 12320 12340
intro 12341
gen 3077
mp 4 12342 12343"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 8 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((Nat.succ n1) + n3) = n0) → ((((Nat.succ n2) + n4) = (Nat.succ n0)) → ((((((∀ n8 : Nat, ((((Nat.succ n1) + n8) = n2) → False)) → False) → ((n5 + (Nat.succ 0)) = n2)) → ((((∀ n8 : Nat, (((n2 + n8) = n1) → False)) → False) → (n5 = n2)) → False)) → False) → ((((Nat.succ n5) + n6) = n0) → ((((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = n4) → False)) → False) → ((n7 + (Nat.succ 0)) = n4)) → ((((∀ n8 : Nat, (((n4 + n8) = n3) → False)) → False) → (n7 = n4)) → False)) → False) → (n6 = n7)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((Nat.succ n1) + n3) = n0) → ((((Nat.succ n2) + n4) = (Nat.succ n0)) → ((((∃ n8 : Nat, (((Nat.succ n1) + n8) = n2)) → ((n5 + (Nat.succ 0)) = n2)) ∧ ((∃ n8 : Nat, ((n2 + n8) = n1)) → (n5 = n2))) → ((((Nat.succ n5) + n6) = n0) → ((((∃ n8 : Nat, (((Nat.succ n3) + n8) = n4)) → ((n7 + (Nat.succ 0)) = n4)) ∧ ((∃ n8 : Nat, ((n4 + n8) = n3)) → (n7 = n4))) → (n6 = n7)))))))))))))) :=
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
