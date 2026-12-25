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
v n2
= 1 2
s 2
v n0
+ 4 5
v n4
= 6 7
bot
imp 8 9
all 10
imp 11 9
= 5 0
imp 12 13
+ 7 5
= 15 2
imp 16 9
all 17
imp 18 9
= 5 1
imp 19 20
imp 21 9
imp 14 22
imp 23 9
s 7
+ 25 5
v n3
= 26 27
imp 28 9
all 29
imp 30 9
= 5 2
imp 31 32
imp 24 33
imp 3 34
all 35
all 36
all 37
all 38"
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
= 131 111
imp 228 83
all 229
imp 230 83
= 0 8
imp 231 232
= 112 20
imp 234 83
all 235
imp 236 83
= 0 9
imp 237 238
= 9 20
= 130 96
= 0 130
= 0 96
imp 242 243
imp 241 244
= 9 111
= 0 111
imp 238 247
imp 246 248
all 249
= 0 20
imp 238 251
imp 240 252
all 253
all 254
= 11 96
imp 256 83
all 257
imp 258 83
hyp
spec 173 0 260
spec 172 20 261
s 96
+ 263 0
= 264 8
imp 265 83
all 266
imp 267 83
imp 268 83
s 111
+ 270 0
= 271 8
imp 272 83
all 273
imp 274 83
imp 275 83
= 11 111
imp 277 83
all 278
imp 279 83
imp 276 280
spec 184 20 260
spec 281 0 282
+ 96 130
+ 284 8
s 285
+ 286 0
= 287 285
imp 288 83
all 289
imp 290 83
+ 20 9
+ 292 0
spec 143 293 260
+ 130 8
+ 295 263
+ 296 0
= 297 285
imp 298 83
all 299
imp 300 83
= 287 296
imp 302 83
all 303
imp 304 83
+ 111 263
+ 306 20
s 307
+ 308 0
+ 263 20
+ 310 270
= 309 311
imp 312 83
all 313
imp 314 83
+ 311 0
= 316 8
imp 317 83
all 318
imp 319 83
= 309 8
imp 321 83
all 322
imp 323 83
imp 320 324
imp 315 325
+ 207 270
+ 327 96
s 328
+ 329 0
= 330 20
imp 331 83
all 332
imp 333 83
= 330 8
imp 335 83
all 336
imp 337 83
imp 92 338
imp 334 339
all 340
+ 10 130
s 293
spec 109 343 260
spec 341 342 344
spec 326 293 345
+ 343 1
= 347 342
spec 303 1 260
+ 286 1
= 350 0
* 54 8
* 54 20
s 54
+ 353 354
+ 352 355
+ 55 356
= 0 296
= 296 0
+ 199 54
+ 352 360
+ 55 361
* 1 8
+ 353 54
+ 363 364
+ 51 365
+ 362 366
+ 361 365
= 368 356
+ 54 1
= 370 54
* 1 96
+ 372 54
+ 353 373
* 54 96
+ 375 54
+ 199 376
+ 374 377
+ 375 354
+ 353 379
= 378 380
+ 55 374
+ 51 377
+ 382 383
+ 55 380
= 384 385
imp 381 386
imp 371 387
* 1 111
+ 389 54
+ 375 390
* 54 111
+ 392 54
+ 372 393
+ 391 394
= 395 8
+ 55 391
+ 51 394
+ 397 398
+ 55 8
= 399 400
imp 396 401
imp 371 402
all 403
= 370 20
* 1 207
+ 406 54
+ 392 407
* 54 207
+ 409 54
+ 389 410
+ 408 411
= 412 8
+ 55 408
+ 51 411
+ 414 415
= 416 217
imp 413 417
imp 405 418
all 419
all 420
* 1 206
+ 422 54
+ 409 423
+ 424 96
= 425 8
+ 55 424
+ 51 96
+ 427 428
= 429 217
imp 426 430
imp 405 431
all 432
all 433
all 434
+ 55 111
+ 436 428
= 437 217
imp 211 438
imp 405 439
all 440
all 441
all 442
all 443
+ 54 207
= 445 20
+ 436 215
= 447 217
imp 211 448
imp 446 449
all 450
all 451
all 452
all 453
all 454
spec 226 54 260
spec 455 1 456
spec 444 361 457
spec 435 365 458
spec 421 54 459
spec 404 356 460
spec 388 0 461
spec 3 54 260
mp 371 462 463
+ 360 364
= 465 355
+ 373 376
= 467 379
+ 55 373
+ 51 376
+ 469 470
+ 55 379
= 471 472
imp 468 473
imp 371 474
+ 390 393
= 476 8
+ 55 390
+ 51 393
+ 478 479
= 480 400
imp 477 481
imp 371 482
all 483
+ 407 410
= 485 8
+ 55 407
+ 51 410
+ 487 488
= 489 217
imp 486 490
imp 405 491
all 492
all 493
+ 423 96
= 495 8
+ 55 423
+ 497 428
= 498 217
imp 496 499
imp 405 500
all 501
all 502
all 503
spec 444 360 457
spec 504 364 505
spec 494 54 506
spec 484 355 507
spec 475 8 508
mp 371 509 463
+ 54 54
= 511 354
+ 1 54
= 513 54
+ 51 54
+ 55 54
+ 515 516
+ 55 354
= 517 518
imp 512 519
imp 514 520
= 511 8
= 517 400
imp 522 523
imp 514 524
all 525
= 513 20
= 517 217
imp 522 528
imp 527 529
all 530
all 531
+ 54 96
= 533 8
+ 55 96
+ 515 535
= 536 217
imp 534 537
imp 527 538
all 539
all 540
all 541
+ 51 111
+ 543 535
= 544 217
imp 211 545
imp 527 546
all 547
all 548
all 549
all 550
+ 1 207
= 552 20
+ 543 215
= 554 217
imp 211 555
imp 553 556
all 557
all 558
all 559
all 560
all 561
spec 226 1 260
spec 562 54 563
spec 551 54 564
spec 542 54 565
spec 532 54 566
spec 526 354 567
spec 521 20 568
spec 6 54 260
mp 514 569 570
= 511 0
s 370
= 573 147
refl 573
law 575
subst 574 370 54 463 576
addS 54 1
law 578
subst 572 573 354 577 579
mp 512 571 580
mp 466 510 581
mp 369 464 582
= 130 366
= 10 362
+ 352 374
= 295 586
= 263 0
+ 586 0
= 296 589
imp 588 590
imp 587 591
= 310 8
= 270 0
= 311 11
imp 594 595
imp 593 596
all 597
+ 270 96
= 599 8
+ 599 20
= 601 11
imp 187 602
imp 600 603
all 604
all 605
spec 194 10 260
spec 606 130 607
spec 598 362 608
spec 592 366 609
= 295 0
+ 51 361
+ 199 1
+ 363 613
+ 55 614
+ 612 615
+ 361 614
= 617 361
+ 372 1
+ 199 619
+ 374 620
= 621 374
+ 51 374
+ 55 620
+ 623 624
= 625 382
imp 622 626
imp 514 627
+ 389 1
+ 372 629
+ 391 630
= 631 8
+ 51 391
+ 55 630
+ 633 634
= 635 400
imp 632 636
imp 514 637
all 638
+ 406 1
+ 389 640
+ 408 641
= 642 8
+ 51 408
+ 55 641
+ 644 645
= 646 217
imp 643 647
imp 527 648
all 649
all 650
+ 51 424
+ 652 535
= 653 217
imp 426 654
imp 527 655
all 656
all 657
all 658
spec 551 361 564
spec 659 614 660
spec 651 54 661
spec 639 361 662
spec 628 0 663
mp 514 664 570
+ 360 613
= 666 360
+ 373 619
= 668 373
+ 51 619
+ 469 670
= 671 469
imp 669 672
imp 371 673
+ 390 629
= 675 8
+ 51 629
+ 478 677
= 678 400
imp 676 679
imp 371 680
all 681
+ 407 640
= 683 8
+ 51 640
+ 487 685
= 686 217
imp 684 687
imp 405 688
all 689
all 690
spec 504 613 505
spec 691 54 692
spec 682 360 693
spec 674 8 694
mp 371 695 463
+ 1 1
= 697 1
+ 51 1
+ 515 699
= 700 515
imp 371 701
imp 698 702
= 370 8
+ 51 8
= 700 705
imp 704 706
imp 698 707
all 708
= 697 20
= 700 217
imp 704 711
imp 710 712
all 713
all 714
+ 515 428
= 716 217
imp 534 717
imp 710 718
all 719
all 720
all 721
+ 543 428
= 723 217
imp 211 724
imp 710 725
all 726
all 727
all 728
all 729
spec 562 1 563
spec 730 54 731
spec 722 1 732
spec 715 1 733
spec 709 54 734
spec 703 20 735
spec 3 1 260
mp 698 736 737
mp 371 738 463
mp 667 696 739
mp 618 665 740
= 0 615
= 9 612
+ 363 374
= 130 744
+ 744 0
= 295 746
imp 88 747
imp 745 748
= 263 8
= 310 11
imp 187 751
imp 750 752
all 753
= 270 8
+ 270 20
= 756 11
imp 187 757
imp 755 758
all 759
all 760
spec 194 9 260
spec 761 0 762
spec 754 612 763
spec 749 615 764
= 130 0
+ 54 8
+ 54 20
= 768 0
+ 363 360
+ 51 770
+ 352 613
+ 51 772
+ 771 773
+ 770 772
= 775 361
+ 199 373
+ 353 619
+ 777 778
= 779 374
+ 51 777
+ 51 778
+ 781 782
= 783 623
imp 780 784
imp 698 785
+ 372 390
+ 375 629
+ 787 788
= 789 8
+ 51 787
+ 51 788
+ 791 792
= 793 705
imp 790 794
imp 698 795
all 796
+ 389 407
+ 392 640
+ 798 799
= 800 8
+ 51 798
+ 51 799
+ 802 803
= 804 217
imp 801 805
imp 710 806
all 807
all 808
+ 406 423
+ 810 96
= 811 8
+ 51 810
+ 813 428
= 814 217
imp 812 815
imp 710 816
all 817
all 818
all 819
spec 730 770 731
spec 820 772 821
spec 809 1 822
spec 797 361 823
spec 786 0 824
mp 698 825 737
+ 51 373
+ 55 619
+ 827 828
= 829 469
imp 669 830
imp 514 831
+ 51 390
+ 55 629
+ 833 834
= 835 400
imp 676 836
imp 514 837
all 838
+ 51 407
+ 55 640
+ 840 841
= 842 217
imp 684 843
imp 527 844
all 845
all 846
+ 51 423
+ 848 535
= 849 217
imp 496 850
imp 527 851
all 852
all 853
all 854
spec 551 360 564
spec 855 613 856
spec 847 54 857
spec 839 360 858
spec 832 8 859
mp 514 860 570
mp 667 861 739
mp 776 826 862
= 8 773
= 54 771
+ 363 777
= 54 866
+ 866 0
= 768 868
imp 187 869
imp 867 870
= 54 8
= 96 0
= 533 11
imp 873 874
imp 872 875
all 876
= 768 11
imp 187 878
imp 872 879
all 880
all 881
spec 194 54 260
spec 882 8 883
spec 877 771 884
spec 871 773 885
= 54 770
= 54 0
+ 363 0
= 54 889
imp 888 890
spec 204 0 260
spec 203 54 892
spec 891 770 893
= 54 360
= 54 200
imp 888 896
+ 372 0
= 8 898
imp 88 899
all 900
spec 204 8 260
spec 901 54 902
spec 897 360 903
= 54 54
= 54 898
imp 888 906
+ 389 0
= 8 908
imp 88 909
all 910
spec 204 20 260
spec 911 54 912
spec 907 54 913
refl 54
law 915
mp 905 914 916
mp 895 904 917
mp 887 894 918
mp 865 886 919
+ 363 778
= 0 921
= 921 0
+ 1 8
spec 6 8 260
+ 1 772
+ 1 778
= 927 5
= 778 0
+ 8 1
add0 8
law 931
+ 8 613
+ 20 619
= 934 28
= 619 0
add0 1
law 937
= 619 2
spec 52 20 260
refl 613
law 941
subst 939 199 1 940 942
subst 936 697 1 938 943
refl 933
law 945
subst 935 613 1 944 946
+ 0 619
= 778 948
spec 56 8 260
refl 772
law 951
subst 949 352 8 950 952
subst 929 933 930 947 953
subst 929 930 8 932 954
refl 926
law 956
subst 928 772 8 955 957
+ 0 778
= 921 959
spec 52 0 260
refl 773
law 962
subst 960 51 1 961 963
subst 923 926 924 958 964
subst 923 924 8 925 965
subst 922 773 8 966 963
mp 864 920 967
subst 769 774 612 863 968
spec 197 8 260
subst 766 767 612 969 970
mp 743 765 971
+ 352 620
= 0 973
= 973 0
add0 0
law 976
+ 0 614
+ 8 620
= 979 11
= 620 0
+ 1 613
+ 1 619
= 983 5
refl 982
law 985
subst 984 613 1 944 986
= 620 948
spec 52 8 260
refl 614
law 990
subst 988 363 1 989 991
subst 981 982 697 987 992
subst 981 697 1 938 993
refl 978
law 995
subst 980 614 1 994 996
+ 0 620
= 973 998
spec 56 0 260
refl 615
law 1001
subst 999 55 0 1000 1002
subst 975 978 2 997 1003
subst 975 2 0 977 1004
subst 974 615 0 1005 1002
mp 742 972 1006
subst 611 616 362 741 1007
mp 585 610 1008
= 533 0
+ 353 1
+ 363 1011
+ 51 1012
+ 771 1013
+ 770 1012
= 1015 365
+ 375 1
+ 199 1017
+ 777 1018
= 1019 377
+ 51 1018
+ 781 1021
= 1022 383
imp 1020 1023
imp 698 1024
+ 392 1
+ 372 1026
+ 787 1027
= 1028 8
+ 51 1027
+ 791 1030
= 1031 705
imp 1029 1032
imp 698 1033
all 1034
+ 409 1
+ 389 1036
+ 798 1037
= 1038 8
+ 51 1037
+ 802 1040
= 1041 217
imp 1039 1042
imp 710 1043
all 1044
all 1045
spec 820 1012 821
spec 1046 1 1047
spec 1035 365 1048
spec 1025 0 1049
mp 698 1050 737
+ 360 1011
= 1052 364
+ 373 1017
= 1054 376
+ 51 1017
+ 827 1056
= 1057 470
imp 1055 1058
imp 698 1059
+ 390 1026
= 1061 8
+ 51 1026
+ 833 1063
= 1064 705
imp 1062 1065
imp 698 1066
all 1067
+ 407 1036
= 1069 8
+ 51 1036
+ 840 1071
= 1072 217
imp 1070 1073
imp 710 1074
all 1075
all 1076
+ 848 428
= 1078 217
imp 496 1079
imp 710 1080
all 1081
all 1082
all 1083
spec 730 360 731
spec 1084 1011 1085
spec 1077 1 1086
spec 1068 364 1087
spec 1060 8 1088
mp 698 1089 737
+ 55 1
+ 515 1091
= 1092 516
imp 371 1093
imp 514 1094
= 1092 400
imp 704 1096
imp 514 1097
all 1098
= 1092 217
imp 704 1100
imp 527 1101
all 1102
all 1103
spec 542 1 565
spec 1104 54 1105
spec 1099 54 1106
spec 1095 20 1107
mp 514 1108 570
mp 371 1109 463
mp 1053 1090 1110
mp 1016 1051 1111
= 20 1013
= 533 868
imp 873 1114
imp 867 1115
= 111 0
+ 54 111
= 1118 11
imp 1117 1119
imp 872 1120
all 1121
spec 882 20 883
spec 1122 771 1123
spec 1116 1013 1124
mp 865 1125 919
+ 363 1018
= 0 1127
= 1127 0
+ 1 20
spec 6 20 260
+ 1 1012
+ 1 1018
= 1133 5
= 1018 0
+ 1 1011
+ 1 1017
= 1137 5
= 1017 0
+ 20 1
add0 20
law 1141
= 1017 2
spec 56 20 260
refl 1011
law 1145
subst 1143 353 20 1144 1146
subst 1139 1140 20 1142 1147
refl 1136
law 1149
subst 1138 1011 20 1148 1150
+ 0 1017
= 1018 1152
refl 1012
law 1154
subst 1153 363 1 989 1155
subst 1135 1136 1130 1151 1156
subst 1135 1130 20 1131 1157
refl 1132
law 1159
subst 1134 1012 20 1158 1160
+ 0 1018
= 1127 1162
refl 1013
law 1164
subst 1163 51 1 961 1165
subst 1129 1132 1130 1161 1166
subst 1129 1130 20 1131 1167
subst 1128 1013 20 1168 1165
mp 1113 1126 1169
subst 1010 1014 366 1112 1170
spec 197 20 260
subst 588 768 366 1171 1172
mp 584 1009 1173
subst 359 367 357 583 1174
refl 342
law 1176
subst 358 342 357 1175 1177
+ 51 614
+ 357 1179
+ 356 614
= 1181 356
+ 380 620
= 1183 380
+ 51 620
+ 385 1185
= 1186 385
imp 1184 1187
imp 371 1188
+ 392 354
+ 375 1190
+ 1191 630
= 1192 8
+ 55 1191
+ 51 630
+ 1194 1195
= 1196 400
imp 1193 1197
imp 371 1198
all 1199
+ 409 354
+ 392 1201
+ 1202 641
= 1203 8
+ 55 1202
+ 51 641
+ 1205 1206
= 1207 217
imp 1204 1208
imp 405 1209
all 1210
all 1211
* 54 206
+ 1213 354
+ 409 1214
+ 1215 96
= 1216 8
+ 55 1215
+ 1218 428
= 1219 217
imp 1217 1220
imp 405 1221
all 1222
all 1223
all 1224
spec 444 356 457
spec 1225 614 1226
spec 1212 54 1227
spec 1200 356 1228
spec 1189 0 1229
mp 371 1230 463
+ 355 613
= 1232 355
+ 379 619
= 1234 379
+ 472 670
= 1236 472
imp 1235 1237
imp 371 1238
+ 1190 629
= 1240 8
+ 55 1190
+ 1242 677
= 1243 400
imp 1241 1244
imp 371 1245
all 1246
+ 1201 640
= 1248 8
+ 55 1201
+ 1250 685
= 1251 217
imp 1249 1252
imp 405 1253
all 1254
all 1255
+ 1214 96
= 1257 8
+ 55 1214
+ 1259 428
= 1260 217
imp 1258 1261
imp 405 1262
all 1263
all 1264
all 1265
spec 444 355 457
spec 1266 613 1267
spec 1256 54 1268
spec 1247 355 1269
spec 1239 8 1270
mp 371 1271 463
+ 354 1
= 1273 354
+ 518 699
= 1275 518
imp 1274 1276
imp 371 1277
= 1273 8
= 1275 400
imp 1279 1280
imp 371 1281
all 1282
= 1275 217
imp 1279 1284
imp 405 1285
all 1286
all 1287
+ 354 96
= 1289 8
+ 518 428
= 1291 217
imp 1290 1292
imp 405 1293
all 1294
all 1295
all 1296
spec 444 354 457
spec 1297 1 1298
spec 1288 54 1299
spec 1283 354 1300
spec 1278 20 1301
mp 371 1302 463
spec 3 354 260
mp 1274 1303 1304
mp 1233 1272 1305
mp 1182 1231 1306
= 1 1179
= 343 357
+ 352 380
= 286 1310
= 1 0
+ 1310 0
= 350 1313
imp 1312 1314
imp 1311 1315
= 308 8
+ 308 1
= 1318 11
imp 1312 1319
imp 1317 1320
all 1321
= 329 8
+ 329 20
= 1324 11
imp 187 1325
imp 1323 1326
all 1327
all 1328
spec 194 343 260
spec 1329 1 1330
spec 1322 357 1331
spec 1316 1179 1332
= 286 0
+ 54 293
+ 54 285
= 1336 0
+ 352 364
+ 55 1338
+ 771 1339
+ 770 1338
= 1341 356
+ 353 376
+ 777 1343
= 1344 380
+ 55 1343
+ 781 1346
= 1347 385
imp 1345 1348
imp 514 1349
+ 375 393
+ 787 1351
= 1352 8
+ 55 1351
+ 791 1354
= 1355 400
imp 1353 1356
imp 514 1357
all 1358
+ 392 410
+ 798 1360
= 1361 8
+ 55 1360
+ 802 1363
= 1364 217
imp 1362 1365
imp 527 1366
all 1367
all 1368
+ 813 535
= 1370 217
imp 812 1371
imp 527 1372
all 1373
all 1374
all 1375
spec 551 770 564
spec 1376 1338 1377
spec 1369 54 1378
spec 1359 356 1379
spec 1350 0 1380
mp 514 1381 570
+ 55 376
+ 827 1383
= 1384 472
imp 468 1385
imp 514 1386
+ 55 393
+ 833 1388
= 1389 400
imp 477 1390
imp 514 1391
all 1392
+ 55 410
+ 840 1394
= 1395 217
imp 486 1396
imp 527 1397
all 1398
all 1399
spec 855 364 856
spec 1400 54 1401
spec 1393 355 1402
spec 1387 8 1403
mp 514 1404 570
mp 466 1405 581
mp 1342 1382 1406
= 293 1339
= 285 0
= 1336 868
imp 1409 1410
imp 867 1411
= 307 0
+ 54 307
= 1414 11
imp 1413 1415
imp 872 1416
all 1417
spec 882 293 883
spec 1418 771 1419
spec 1412 1339 1420
mp 865 1421 919
+ 51 1338
+ 1423 615
+ 1338 614
= 1425 1338
+ 1343 620
= 1427 1343
+ 51 1343
+ 1429 624
= 1430 1346
imp 1428 1431
imp 514 1432
+ 1351 630
= 1434 8
+ 51 1351
+ 1436 634
= 1437 400
imp 1435 1438
imp 514 1439
all 1440
+ 1360 641
= 1442 8
+ 51 1360
+ 1444 645
= 1445 217
imp 1443 1446
imp 527 1447
all 1448
all 1449
+ 1213 54
+ 409 1451
+ 1452 96
= 1453 8
+ 51 1452
+ 1455 535
= 1456 217
imp 1454 1457
imp 527 1458
all 1459
all 1460
all 1461
spec 551 1338 564
spec 1462 614 1463
spec 1450 54 1464
spec 1441 1338 1465
spec 1433 0 1466
mp 514 1467 570
+ 364 613
= 1469 364
+ 376 619
= 1471 376
+ 1383 670
= 1473 1383
imp 1472 1474
imp 371 1475
+ 393 629
= 1477 8
+ 1388 677
= 1479 400
imp 1478 1480
imp 371 1481
all 1482
+ 410 640
= 1484 8
+ 1394 685
= 1486 217
imp 1485 1487
imp 405 1488
all 1489
all 1490
+ 1451 96
= 1492 8
+ 55 1451
+ 1494 428
= 1495 217
imp 1493 1496
imp 405 1497
all 1498
all 1499
all 1500
spec 444 364 457
spec 1501 613 1502
spec 1491 54 1503
spec 1483 364 1504
spec 1476 8 1505
mp 371 1506 463
+ 516 699
= 1508 516
imp 371 1509
imp 371 1510
= 1508 400
imp 704 1512
imp 371 1513
all 1514
= 1508 217
imp 704 1516
imp 405 1517
all 1518
all 1519
+ 516 428
= 1521 217
imp 534 1522
imp 405 1523
all 1524
all 1525
all 1526
spec 444 54 457
spec 1527 1 1528
spec 1520 54 1529
spec 1515 54 1530
spec 1511 20 1531
mp 371 1532 463
mp 371 1533 463
mp 1470 1507 1534
mp 1426 1468 1535
= 292 1423
+ 363 1343
= 284 1538
+ 1538 0
= 285 1540
imp 88 1541
imp 1539 1542
= 306 8
= 307 11
imp 187 1545
imp 1544 1546
all 1547
= 327 8
+ 327 20
= 1550 11
imp 187 1551
imp 1549 1552
all 1553
all 1554
spec 194 292 260
spec 1555 0 1556
spec 1548 1423 1557
spec 1543 615 1558
= 284 0
+ 1013 612
+ 1012 361
= 1562 1338
+ 1018 374
= 1564 1343
+ 1021 623
= 1566 1429
imp 1565 1567
imp 698 1568
+ 1027 391
= 1570 8
+ 1030 633
= 1572 705
imp 1571 1573
imp 698 1574
all 1575
+ 1037 408
= 1577 8
+ 1040 644
= 1579 217
imp 1578 1580
imp 710 1581
all 1582
all 1583
+ 1213 1
+ 406 1585
+ 1586 96
= 1587 8
+ 51 1586
+ 1589 428
= 1590 217
imp 1588 1591
imp 710 1592
all 1593
all 1594
all 1595
spec 730 1012 731
spec 1596 361 1597
spec 1584 1 1598
spec 1576 1338 1599
spec 1569 0 1600
mp 698 1601 737
+ 1011 360
= 1603 364
+ 1017 373
= 1605 376
+ 1056 469
= 1607 1383
imp 1606 1608
imp 514 1609
+ 1026 390
= 1611 8
+ 1063 478
= 1613 400
imp 1612 1614
imp 514 1615
all 1616
+ 1036 407
= 1618 8
+ 1071 487
= 1620 217
imp 1619 1621
imp 527 1622
all 1623
all 1624
+ 1585 96
= 1626 8
+ 51 1585
+ 1628 535
= 1629 217
imp 1627 1630
imp 527 1631
all 1632
all 1633
all 1634
spec 551 1011 564
spec 1635 360 1636
spec 1625 54 1637
spec 1617 364 1638
spec 1610 8 1639
mp 514 1640 570
+ 1091 515
= 1642 516
imp 514 1643
imp 371 1644
= 513 8
= 1642 400
imp 1646 1647
imp 371 1648
all 1649
= 1642 217
imp 1646 1651
imp 405 1652
all 1653
all 1654
+ 1 96
= 1656 8
+ 1091 428
= 1658 217
imp 1657 1659
imp 405 1660
all 1661
all 1662
all 1663
spec 444 1 457
spec 1664 54 1665
spec 1655 54 1666
spec 1650 54 1667
spec 1645 20 1668
mp 371 1669 463
mp 514 1670 570
mp 1604 1641 1671
mp 1563 1602 1672
= 96 1127
+ 1127 0
= 284 1675
imp 766 1676
imp 1674 1677
= 111 8
= 306 11
imp 588 1680
imp 1679 1681
all 1682
= 207 8
+ 207 20
= 1685 11
imp 187 1686
imp 1684 1687
all 1688
all 1689
spec 194 20 260
spec 1690 9 1691
spec 1683 1013 1692
spec 1678 612 1693
mp 1113 1694 1169
mp 743 1695 971
subst 1560 1561 1423 1673 1696
mp 1537 1559 1697
mp 742 1698 1006
subst 1409 1424 1339 1536 1699
mp 1408 1422 1700
subst 1337 1340 357 1407 1701
spec 197 293 260
subst 1334 1335 357 1702 1703
mp 1309 1333 1704
= 1 614
= 1 889
imp 1312 1707
spec 203 1 892
spec 1708 614 1709
= 1 613
= 1 200
imp 1312 1712
spec 901 1 902
spec 1713 613 1714
= 1 1
= 1 898
imp 1312 1717
spec 911 1 912
spec 1718 1 1719
refl 1
law 1721
mp 1716 1720 1722
mp 1711 1715 1723
mp 1706 1710 1724
mp 1308 1705 1725
subst 351 1180 357 1307 1726
subst 351 357 342 1178 1727
mp 348 349 1728
intro 1729
mp 305 346 1730
+ 295 0
= 1732 284
imp 1733 83
all 1734
imp 1735 83
+ 310 0
= 1737 306
imp 1738 83
all 1739
imp 1740 83
+ 306 8
= 316 1742
imp 1743 83
all 1744
imp 1745 83
imp 275 1746
imp 1741 1747
+ 599 0
= 1749 327
imp 1750 83
all 1751
imp 1752 83
+ 601 0
+ 327 8
= 1754 1755
imp 1756 83
all 1757
imp 1758 83
imp 92 1759
imp 1753 1760
all 1761
s 207
+ 1763 111
+ 1764 0
= 1765 96
imp 1766 83
all 1767
imp 1768 83
+ 1764 20
+ 1770 0
= 1771 119
imp 1772 83
all 1773
imp 1774 83
imp 92 1775
imp 1769 1776
all 1777
all 1778
spec 128 10 260
spec 1779 292 1780
spec 1762 130 1781
spec 1748 0 1782
= 11 130
imp 1784 83
all 1785
imp 1786 83
= 131 96
imp 1788 83
all 1789
imp 1790 83
= 264 111
imp 1792 83
all 1793
imp 1794 83
+ 111 8
= 1737 1796
imp 1797 83
all 1798
imp 1799 83
imp 92 1800
imp 1795 1801
= 271 207
imp 1803 83
all 1804
imp 1805 83
+ 756 0
+ 207 8
= 1807 1808
imp 1809 83
all 1810
imp 1811 83
imp 92 1812
imp 1806 1813
all 1814
+ 1763 0
= 1816 96
imp 1817 83
all 1818
imp 1819 83
+ 1763 20
+ 1821 0
= 1822 119
imp 1823 83
all 1824
imp 1825 83
imp 92 1826
imp 1820 1827
all 1828
all 1829
spec 128 9 260
spec 1830 20 1831
spec 1815 0 1832
spec 1802 9 1833
imp 766 268
spec 94 9 260
spec 1835 20 1836
mp 240 1837 260
mp 1791 1834 1838
spec 94 0 260
spec 93 9 1840
mp 238 1841 260
mp 1787 1839 1842
mp 1736 1783 1843
mp 268 1844 260
mp 301 1731 1845
mp 291 294 1846
intro 1847
mp 269 283 1848
mp 259 262 1849
= 10 96
imp 1851 83
all 1852
imp 1853 83
imp 1854 83
spec 184 0 260
spec 183 20 1856
+ 295 96
s 1858
+ 1859 0
= 1860 1858
imp 1861 83
all 1862
imp 1863 83
+ 10 20
spec 143 1865 260
+ 284 9
+ 1867 0
= 1868 1858
imp 1869 83
all 1870
imp 1871 83
= 1860 1867
imp 1873 83
all 1874
imp 1875 83
+ 310 111
s 1877
+ 1878 0
+ 306 130
= 1879 1880
imp 1881 83
all 1882
imp 1883 83
+ 1880 0
= 1885 8
imp 1886 83
all 1887
imp 1888 83
= 1879 8
imp 1890 83
all 1891
imp 1892 83
imp 1889 1893
imp 1884 1894
+ 599 207
s 1896
+ 1897 0
= 1898 20
imp 1899 83
all 1900
imp 1901 83
= 1898 8
imp 1903 83
all 1904
imp 1905 83
imp 92 1906
imp 1902 1907
all 1908
+ 292 147
s 1865
spec 109 1911 260
spec 1909 1910 1912
spec 1895 1865 1913
+ 1911 1
= 1915 1910
spec 1874 1 260
+ 1859 1
= 1918 0
= 0 1867
= 1867 0
+ 55 770
+ 1423 1922
+ 1338 770
= 1924 356
+ 1343 777
= 1926 380
+ 55 777
+ 1429 1928
= 1929 385
imp 1927 1930
imp 514 1931
+ 1351 787
= 1933 8
+ 55 787
+ 1436 1935
= 1936 400
imp 1934 1937
imp 514 1938
all 1939
+ 1360 798
= 1941 8
+ 55 798
+ 1444 1943
= 1944 217
imp 1942 1945
imp 527 1946
all 1947
all 1948
spec 1462 770 1463
spec 1949 54 1950
spec 1940 356 1951
spec 1932 0 1952
mp 514 1953 570
+ 364 360
= 1955 355
+ 376 373
= 1957 379
+ 1383 827
= 1959 472
imp 1958 1960
imp 371 1961
+ 393 390
= 1963 8
+ 1388 833
= 1965 400
imp 1964 1966
imp 371 1967
all 1968
+ 410 407
= 1970 8
+ 1394 840
= 1972 217
imp 1971 1973
imp 405 1974
all 1975
all 1976
spec 1501 360 1502
spec 1977 54 1978
spec 1969 355 1979
spec 1962 8 1980
mp 371 1981 463
+ 516 515
= 1983 518
imp 512 1984
imp 371 1985
= 1983 400
imp 522 1987
imp 371 1988
all 1989
= 1983 217
imp 522 1991
imp 405 1992
all 1993
all 1994
spec 1527 54 1528
spec 1995 54 1996
spec 1990 354 1997
spec 1986 20 1998
mp 371 1999 463
mp 512 2000 580
mp 1956 1982 2001
mp 1925 1954 2002
= 147 1922
= 9 0
= 1867 1540
imp 2005 2006
imp 1539 2007
= 1880 11
imp 766 2009
imp 1544 2010
all 2011
spec 1555 147 1556
spec 2012 1423 2013
spec 2008 1922 2014
mp 1537 2015 1697
= 767 0
+ 771 615
+ 770 614
= 2019 770
+ 777 620
= 2021 777
+ 781 624
= 2023 1928
imp 2022 2024
imp 514 2025
+ 787 630
= 2027 8
+ 791 634
= 2029 400
imp 2028 2030
imp 514 2031
all 2032
+ 798 641
= 2034 8
+ 802 645
= 2036 217
imp 2035 2037
imp 527 2038
all 2039
all 2040
spec 1376 614 1377
spec 2041 54 2042
spec 2033 770 2043
spec 2026 0 2044
mp 514 2045 570
+ 827 670
= 2047 827
imp 669 2048
imp 698 2049
+ 833 677
= 2051 705
imp 676 2052
imp 698 2053
all 2054
+ 840 685
= 2056 217
imp 684 2057
imp 710 2058
all 2059
all 2060
spec 1084 613 1085
spec 2061 1 2062
spec 2055 360 2063
spec 2050 8 2064
mp 698 2065 737
mp 667 2066 739
mp 2020 2046 2067
= 767 868
imp 88 2069
imp 867 2070
spec 882 0 883
spec 881 771 2072
spec 2071 615 2073
mp 865 2074 919
mp 742 2075 1006
subst 2017 2018 1922 2068 2076
spec 197 0 260
subst 2005 196 1922 2077 2078
mp 2004 2016 2079
subst 1921 1923 357 2003 2080
refl 1910
law 2082
subst 1920 1910 357 2081 2083
= 1911 357
= 1859 1310
= 1918 1313
imp 1312 2087
imp 2086 2088
= 1878 8
+ 1878 1
= 2091 11
imp 1312 2092
imp 2090 2093
all 2094
= 1897 8
+ 1897 20
= 2097 11
imp 187 2098
imp 2096 2099
all 2100
all 2101
spec 194 1911 260
spec 2102 1 2103
spec 2095 357 2104
spec 2089 1179 2105
= 1859 0
+ 54 1865
+ 54 1858
= 2109 0
= 1865 1339
= 1858 0
= 2109 868
imp 2112 2113
imp 867 2114
= 1877 0
+ 54 1877
= 2117 11
imp 2116 2118
imp 872 2119
all 2120
spec 882 1865 883
spec 2121 771 2122
spec 2115 1339 2123
mp 865 2124 919
+ 362 1013
+ 361 1012
= 2127 1338
+ 374 1018
= 2129 1343
+ 382 1021
= 2131 1346
imp 2130 2132
imp 371 2133
+ 391 1027
= 2135 8
+ 397 1030
= 2137 400
imp 2136 2138
imp 371 2139
all 2140
+ 408 1037
= 2142 8
+ 414 1040
= 2144 217
imp 2143 2145
imp 405 2146
all 2147
all 2148
spec 435 1012 458
spec 2149 54 2150
spec 2141 1338 2151
spec 2134 0 2152
mp 371 2153 463
+ 469 1056
= 2155 1383
imp 1055 2156
imp 371 2157
+ 478 1063
= 2159 400
imp 1062 2160
imp 371 2161
all 2162
+ 487 1071
= 2164 217
imp 1070 2165
imp 405 2166
all 2167
all 2168
spec 504 1011 505
spec 2169 54 2170
spec 2163 364 2171
spec 2158 8 2172
mp 371 2173 463
mp 1053 2174 1110
mp 2128 2154 2175
= 1858 589
imp 873 2177
imp 587 2178
= 1877 11
imp 1117 2180
imp 593 2181
all 2182
spec 606 20 607
spec 2183 362 2184
spec 2179 1013 2185
mp 585 2186 1008
mp 1113 2187 1169
subst 2112 2126 1339 2176 2188
mp 2111 2125 2189
subst 2110 1340 357 1407 2190
spec 197 1865 260
subst 2107 2108 357 2191 2192
mp 2085 2106 2193
mp 1308 2194 1725
subst 1919 1180 357 1307 2195
subst 1919 357 1910 2084 2196
mp 1916 1917 2197
intro 2198
mp 1876 1914 2199
+ 284 0
= 2201 295
imp 2202 83
all 2203
imp 2204 83
+ 306 0
= 2206 310
imp 2207 83
all 2208
imp 2209 83
+ 310 8
= 1885 2211
imp 2212 83
all 2213
imp 2214 83
imp 166 2215
imp 2210 2216
+ 327 0
= 2218 599
imp 2219 83
all 2220
imp 2221 83
+ 1550 0
+ 599 8
= 2223 2224
imp 2225 83
all 2226
imp 2227 83
imp 92 2228
imp 2222 2229
all 2230
+ 206 1763
+ 2232 0
= 2233 96
imp 2234 83
all 2235
imp 2236 83
+ 2232 20
+ 2238 0
= 2239 119
imp 2240 83
all 2241
imp 2242 83
imp 92 2243
imp 2237 2244
all 2245
all 2246
spec 128 292 260
spec 2247 10 2248
spec 2231 147 2249
spec 2217 20 2250
= 97 130
imp 2252 83
all 2253
imp 2254 83
= 112 263
imp 2256 83
all 2257
imp 2258 83
+ 263 8
= 2206 2260
imp 2261 83
all 2262
imp 2263 83
imp 268 2264
imp 2259 2265
+ 207 0
= 2267 270
imp 2268 83
all 2269
imp 2270 83
+ 1685 0
+ 270 8
= 2272 2273
imp 2274 83
all 2275
imp 2276 83
imp 92 2277
imp 2271 2278
all 2279
+ 206 0
= 2281 96
imp 2282 83
all 2283
imp 2284 83
+ 206 20
+ 2286 0
= 2287 119
imp 2288 83
all 2289
imp 2290 83
imp 92 2291
imp 2285 2292
all 2293
all 2294
spec 128 20 260
spec 2295 9 2296
spec 2280 9 2297
spec 2266 0 2298
= 20 9
= 112 8
imp 2301 83
all 2302
imp 2303 83
imp 873 2304
spec 94 20 260
spec 2305 9 2306
refl 9
law 2308
subst 242 9 20 260 2309
mp 2300 2307 2310
mp 2255 2299 2311
spec 1835 0 1836
refl 0
law 2314
subst 232 0 9 260 2315
mp 2005 2313 2316
mp 166 2312 2317
mp 2205 2251 2318
mp 1854 2319 260
mp 1872 2200 2320
mp 1864 1866 2321
intro 2322
mp 1855 1857 2323
mp 105 1850 2324
intro 2325
intro 2326
gen 2327
gen 2328
gen 2329
spec 255 20 2330
spec 250 8 2331
spec 245 0 2332
mp 240 2333 260
mp 238 2334 260
intro 2335
= 271 96
imp 2337 83
all 2338
imp 2339 83
= 147 96
= 1816 111
imp 2342 83
all 2343
imp 2344 83
= 2267 8
imp 2346 83
all 2347
imp 2348 83
imp 2345 2349
imp 2341 2350
= 147 8
s 206
+ 2353 0
= 2354 20
imp 2355 83
all 2356
imp 2357 83
= 2281 8
imp 2359 83
all 2360
imp 2361 83
imp 2358 2362
imp 2352 2363
all 2364
= 264 20
imp 2366 83
all 2367
imp 2368 83
imp 2369 105
imp 2352 2370
all 2371
all 2372
+ 9 20
+ 2374 96
s 2375
+ 2376 0
= 2377 2375
imp 2378 83
all 2379
imp 2380 83
+ 147 8
+ 2382 20
spec 143 2383 260
+ 20 263
+ 2385 9
+ 2386 0
= 2387 2375
imp 2388 83
all 2389
imp 2390 83
= 2377 2386
imp 2392 83
all 2393
imp 2394 83
+ 130 96
+ 2396 111
s 2397
+ 2398 0
+ 96 270
+ 2400 130
= 2399 2401
imp 2402 83
all 2403
imp 2404 83
+ 2401 0
= 2406 8
imp 2407 83
all 2408
imp 2409 83
= 2399 8
imp 2411 83
all 2412
imp 2413 83
imp 2410 2414
imp 2405 2415
+ 263 111
+ 2417 207
s 2418
+ 2419 0
= 2420 20
imp 2421 83
all 2422
imp 2423 83
= 2420 8
imp 2425 83
all 2426
imp 2427 83
imp 92 2428
imp 2424 2429
all 2430
+ 8 130
+ 2432 147
s 2383
spec 109 2434 260
spec 2431 2433 2435
spec 2416 2383 2436
+ 2434 1
= 2438 2433
spec 2393 1 260
+ 2376 1
= 2441 0
= 0 2386
= 2386 0
= 2432 1423
= 2385 1538
= 2386 1540
imp 2005 2447
imp 2446 2448
= 2400 8
= 2401 11
imp 766 2451
imp 2450 2452
all 2453
+ 111 1763
= 2455 8
+ 2455 20
= 2457 11
imp 187 2458
imp 2456 2459
all 2460
all 2461
spec 194 2432 260
spec 2462 147 2463
spec 2454 1423 2464
spec 2449 1922 2465
= 2385 0
+ 773 366
+ 772 365
= 2469 1338
+ 778 377
= 2471 1343
+ 782 383
= 2473 1429
imp 2472 2474
imp 698 2475
+ 788 394
= 2477 8
+ 792 398
= 2479 705
imp 2478 2480
imp 698 2481
all 2482
+ 799 411
= 2484 8
+ 803 415
= 2486 217
imp 2485 2487
imp 710 2488
all 2489
all 2490
+ 422 1
+ 409 2492
+ 2493 96
= 2494 8
+ 51 2493
+ 2496 428
= 2497 217
imp 2495 2498
imp 710 2499
all 2500
all 2501
all 2502
spec 730 772 731
spec 2503 365 2504
spec 2491 1 2505
spec 2483 1338 2506
spec 2476 0 2507
mp 698 2508 737
+ 613 364
= 2510 364
+ 619 376
= 2512 376
+ 828 470
= 2514 1383
imp 2513 2515
imp 371 2516
+ 629 393
= 2518 8
+ 834 479
= 2520 400
imp 2519 2521
imp 371 2522
all 2523
+ 640 410
= 2525 8
+ 841 488
= 2527 217
imp 2526 2528
imp 405 2529
all 2530
all 2531
+ 2492 96
= 2533 8
+ 55 2492
+ 2535 428
= 2536 217
imp 2534 2537
imp 405 2538
all 2539
all 2540
all 2541
spec 444 613 457
spec 2542 364 2543
spec 2532 54 2544
spec 2524 364 2545
spec 2517 8 2546
mp 371 2547 463
+ 699 516
= 2549 516
imp 514 2550
imp 514 2551
= 2549 400
imp 1646 2553
imp 514 2554
all 2555
= 2549 217
imp 1646 2557
imp 527 2558
all 2559
all 2560
+ 699 535
= 2562 217
imp 1657 2563
imp 527 2564
all 2565
all 2566
all 2567
spec 551 1 564
spec 2568 54 2569
spec 2561 54 2570
spec 2556 54 2571
spec 2552 20 2572
mp 514 2573 570
mp 514 2574 570
mp 2511 2548 2575
mp 2470 2509 2576
= 20 921
+ 921 0
= 2385 2579
imp 588 2580
imp 2578 2581
= 2400 11
imp 594 2583
imp 186 2584
all 2585
= 117 11
imp 187 2587
imp 1679 2588
all 2589
all 2590
spec 194 8 260
spec 2591 130 2592
spec 2586 773 2593
spec 2582 366 2594
mp 864 2595 967
mp 584 2596 1173
subst 2467 2468 1423 2577 2597
mp 2445 2466 2598
mp 2004 2599 2079
subst 2444 1923 357 2003 2600
refl 2433
law 2602
subst 2443 2433 357 2601 2603
= 2434 357
= 2376 1310
= 2441 1313
imp 1312 2607
imp 2606 2608
= 2398 8
+ 2398 1
= 2611 11
imp 1312 2612
imp 2610 2613
all 2614
= 2419 8
+ 2419 20
= 2617 11
imp 187 2618
imp 2616 2619
all 2620
all 2621
spec 194 2434 260
spec 2622 1 2623
spec 2615 357 2624
spec 2609 1179 2625
= 2376 0
+ 54 2383
+ 54 2375
= 2629 0
= 2383 1339
= 2375 0
= 2629 868
imp 2632 2633
imp 867 2634
= 2397 0
+ 54 2397
= 2637 11
imp 2636 2638
imp 872 2639
all 2640
spec 882 2383 883
spec 2641 771 2642
spec 2635 1339 2643
mp 865 2644 919
= 2382 362
= 2374 586
= 2375 589
imp 873 2648
imp 2647 2649
= 2396 8
= 2397 11
imp 1117 2652
imp 2651 2653
all 2654
= 2417 8
+ 2417 20
= 2657 11
imp 187 2658
imp 2656 2659
all 2660
all 2661
spec 194 2382 260
spec 2662 20 2663
spec 2655 362 2664
spec 2650 1013 2665
= 2374 0
+ 1922 773
+ 1928 782
= 2669 382
imp 780 2670
imp 371 2671
+ 1935 792
= 2673 400
imp 790 2674
imp 371 2675
all 2676
+ 1943 803
= 2678 217
imp 801 2679
imp 405 2680
all 2681
all 2682
+ 55 810
+ 2684 428
= 2685 217
imp 812 2686
imp 405 2687
all 2688
all 2689
all 2690
spec 444 770 457
spec 2691 772 2692
spec 2683 54 2693
spec 2677 361 2694
spec 2672 0 2695
mp 371 2696 463
mp 776 2697 862
+ 352 777
= 9 2699
+ 2699 0
= 2374 2701
imp 187 2702
imp 2700 2703
= 130 8
= 2396 11
imp 873 2706
imp 2705 2707
all 2708
all 754
spec 194 147 260
spec 2710 8 2711
spec 2709 1922 2712
spec 2704 773 2713
mp 2004 2714 2079
mp 864 2715 967
subst 2667 2668 362 2698 2716
mp 2646 2666 2717
mp 1113 2718 1169
subst 2632 2126 1339 2176 2719
mp 2631 2645 2720
subst 2630 1340 357 1407 2721
spec 197 2383 260
subst 2627 2628 357 2722 2723
mp 2605 2626 2724
mp 1308 2725 1725
subst 2442 1180 357 1307 2726
subst 2442 357 2433 2604 2727
mp 2439 2440 2728
intro 2729
mp 2395 2437 2730
+ 2385 0
= 2732 2374
imp 2733 83
all 2734
imp 2735 83
+ 2400 0
= 2737 2396
imp 2738 83
all 2739
imp 2740 83
+ 2396 8
= 2406 2742
imp 2743 83
all 2744
imp 2745 83
imp 166 2746
imp 2741 2747
+ 2455 0
= 2749 2417
imp 2750 83
all 2751
imp 2752 83
+ 2457 0
+ 2417 8
= 2754 2755
imp 2756 83
all 2757
imp 2758 83
imp 92 2759
imp 2753 2760
all 2761
+ 207 2353
+ 2763 0
= 2764 96
imp 2765 83
all 2766
imp 2767 83
+ 2763 20
+ 2769 0
= 2770 119
imp 2771 83
all 2772
imp 2773 83
imp 92 2774
imp 2768 2775
all 2776
all 2777
spec 128 2432 260
spec 2778 2382 2779
spec 2762 147 2780
spec 2748 20 2781
= 28 9
imp 2783 83
all 2784
imp 2785 83
= 2737 295
imp 2787 83
all 2788
imp 2789 83
imp 275 2790
imp 2255 2791
= 118 2260
imp 2793 83
all 2794
imp 2795 83
imp 92 2796
imp 2259 2797
all 2798
= 2267 96
imp 2800 83
all 2801
imp 2802 83
= 2272 119
imp 2804 83
all 2805
imp 2806 83
imp 92 2807
imp 2803 2808
all 2809
all 2810
spec 128 8 260
spec 2811 147 2812
spec 2799 130 2813
spec 2792 8 2814
imp 187 105
spec 94 8 260
spec 2816 147 2817
refl 147
law 2819
subst 238 147 8 260 2820
mp 148 2818 2821
mp 2786 2815 2822
mp 2369 2823 260
mp 2736 2782 2824
mp 1854 2825 260
mp 2391 2731 2826
mp 2381 2384 2827
intro 2828
mp 1855 1857 2829
intro 2830
intro 2831
gen 2832
gen 2833
gen 2834
spec 2373 96 2835
spec 2365 20 2836
spec 2351 8 2837
mp 240 2838 260
mp 2340 2839 260
mp 237 260 2840
mp 238 2336 2841
intro 2842
imp 239 83
imp 233 2844
mp 239 260 260
intro 2846
intro 2847
mp 2845 260 2848
intro 2849
dne 2850
mp 239 2843 2851
intro 2852
mp 233 260 260
intro 2854
intro 2855
mp 2845 260 2856
intro 2857
dne 2858
mp 233 2853 2859
intro 2860
intro 2861
intro 2862
gen 2863
gen 2864
gen 2865
gen 2866
intro 2867
v n7
* 2869 8
+ 2870 207
* 206 8
+ 2872 111
+ 2871 2873
= 2874 0
* 208 0
+ 2876 210
+ 2869 206
* 2878 8
+ 207 111
+ 2879 2880
= 2881 0
+ 70 210
* 96 8
+ 2884 2880
+ 2884 0
= 2885 2886
refl 2883
law 2888
subst 2887 210 8 260 2889
+ 64 2880
= 2881 2891
refl 2877
law 2893
subst 2892 208 20 260 2894
subst 2882 2883 217 2890 2895
* 0 207
* 0 206
+ 96 111
+ 2898 2899
+ 2897 2900
= 0 2881
+ 2897 2898
+ 2903 2899
* 8 206
* 8 2869
+ 2905 2906
+ 2907 0
+ 2906 0
+ 2905 2909
= 2908 2910
* 20 2869
+ 2912 8
+ 2913 0
+ 2912 11
= 2914 2915
all 2916
spec 26 2897 260
spec 2917 2898 2918
spec 2911 2899 2919
+ 2903 210
+ 2907 2880
= 2922 2908
+ 0 207
= 2267 2924
spec 18 111 260
spec 2925 96 2926
refl 2921
law 2928
subst 2923 210 2899 2927 2929
+ 0 2880
= 2881 2931
= 2879 0
+ 207 206
* 2934 0
+ 206 2869
* 2936 8
= 2937 0
+ 214 212
+ 2872 2870
= 2940 0
+ 2897 212
+ 2905 2870
+ 2905 0
= 2943 2944
* 2869 0
* 0 2869
= 2946 2947
spec 66 206 260
spec 2948 0 2949
refl 2942
law 2951
subst 2945 212 2898 2950 2952
+ 0 2870
= 2940 2954
= 212 2898
spec 66 207 260
spec 2956 0 2957
refl 2939
law 2959
subst 2955 214 2897 2958 2960
subst 2941 2942 2903 2953 2961
* 2936 0
+ 212 2946
= 2963 2964
+ 2869 8
* 2966 0
+ 2946 59
= 2967 2968
all 2969
spec 80 207 260
spec 2970 206 2971
spec 2965 0 2972
subst 2938 2939 2903 2962 2973
= 2879 64
+ 2869 0
+ 0 2869
= 2976 2977
spec 18 206 260
spec 2978 207 2979
refl 2876
law 2981
subst 2975 208 2934 2980 2982
subst 2933 2935 2903 2974 2983
subst 2932 2876 2903 2984 2894
subst 2882 2921 2904 2930 2985
subst 2882 2904 2901 2920 2986
subst 2902 2877 2901 2987 2894
+ 2898 111
+ 2897 96
+ 2989 2990
+ 2906 207
+ 2905 111
+ 2992 2993
= 2994 0
+ 2897 2899
+ 2898 2996
+ 2906 2944
= 2998 2910
v n8
* 20 3000
+ 3001 11
+ 3001 0
+ 8 3003
= 3002 3004
all 3005
spec 37 2898 260
spec 3006 2897 3007
spec 2999 2899 3008
+ 111 2990
+ 2898 3010
+ 207 2993
+ 2906 3012
= 3013 2909
= 3012 0
+ 2897 210
+ 2905 2880
= 3017 2944
refl 3016
law 3019
subst 3018 210 2899 2927 3020
+ 207 2944
+ 2905 2267
= 3022 3023
+ 206 11
+ 8 2281
= 3025 3026
all 3027
spec 37 111 260
spec 3028 2897 3029
spec 3024 96 3030
subst 3015 3016 2996 3021 3031
refl 3011
law 3033
subst 3014 3010 2996 3032 3034
+ 2992 0
+ 2906 2267
= 3036 3037
+ 3001 8
+ 3039 0
= 3040 3002
all 3041
spec 26 2898 260
spec 3042 111 3043
spec 3038 2990 3044
subst 2995 3011 2997 3035 3045
subst 2995 2997 2901 3009 3046
+ 2989 215
+ 2992 2873
= 3049 3036
+ 0 111
= 2873 3051
refl 215
law 3053
subst 3052 214 2897 2958 3054
refl 3048
law 3056
subst 3050 215 2990 3055 3057
+ 0 2873
= 2874 3059
= 2871 2924
refl 213
law 3062
subst 3061 212 2898 2950 3063
refl 216
law 3065
subst 3060 213 2989 3064 3066
subst 2875 3048 2991 3058 3067
subst 2875 2991 2901 3047 3068
subst 2875 2901 2877 2988 3069
subst 2875 2877 217 2896 3070
intro 3071
intro 3072
gen 3073
gen 3074
gen 3075
gen 3076
gen 3077
gen 3078
gen 3079
mp 227 2868 3080
intro 3081
+ 372 8
= 0 3083
= 3083 0
spec 6 0 260
= 3083 16
refl 200
law 3088
subst 3087 199 1 940 3089
subst 3085 5 0 3086 3090
subst 3084 200 0 3091 3089
subst 187 0 200 3092 260
intro 3093
gen 3094
gen 3095
gen 3096
mp 205 3082 3097
intro 3098
+ 0 54
spec 18 0 260
spec 17 54 3101
+ 8 54
= 0 3103
= 3103 0
s 2
s 930
= 3107 147
refl 3106
law 3109
subst 3108 2 0 977 3110
addS 0 1
law 3112
subst 3105 3106 147 3111 3113
refl 3100
law 3115
subst 3104 3100 147 3114 3116
subst 2005 3100 196 3102 3117
gen 3118
mp 198 3099 3119
intro 3120
= 210 0
+ 8 20
+ 20 96
= 3124 28
refl 3123
law 3126
subst 3125 20 0 260 3127
+ 0 96
= 210 3129
refl 188
law 3131
subst 3130 96 8 260 3132
subst 3122 3123 11 3128 3133
intro 3134
intro 3135
gen 3136
gen 3137
gen 3138
gen 3139
mp 195 3121 3140
intro 3141
imp 158 83
spec 180 0 260
spec 179 8 3144
mp 3143 3145 260
mp 166 260 3146
intro 3147
dne 3148
intro 3149
gen 3150
gen 3151
mp 185 3142 3152
intro 3153
imp 232 83
spec 169 0 260
spec 168 8 3156
imp 105 83
imp 3158 259
spec 160 8 260
spec 3159 0 3160
mp 154 3161 260
mp 158 3157 3162
spec 2816 0 2817
subst 232 0 8 260 2315
mp 88 3164 3165
mp 92 260 3166
intro 3167
mp 3155 3163 3168
intro 3169
gen 3170
gen 3171
mp 181 3154 3172
intro 3173
= 131 20
imp 3175 83
all 3176
imp 3177 83
spec 143 8 260
imp 92 268
imp 2369 3180
= 271 20
imp 3182 83
all 3183
imp 3184 83
imp 92 275
imp 3185 3186
all 3187
spec 109 9 260
spec 3188 0 3189
spec 3181 8 3190
imp 187 83
imp 3192 268
imp 105 3193
spec 169 8 260
spec 3194 0 3195
mp 92 3196 260
mp 162 3197 260
mp 166 3191 3198
mp 158 3199 260
mp 3178 3179 3200
intro 3201
dne 3202
intro 3203
intro 3204
gen 3205
gen 3206
mp 174 3174 3207
intro 3208
spec 152 0 260
mp 146 3210 260
spec 2338 0 260
= 2273 0
= 0 117
refl 119
law 3215
subst 3214 119 20 260 3216
refl 20
law 3218
subst 243 20 119 3217 3219
= 2273 112
refl 8
law 3222
subst 251 8 147 260 3223
+ 54 3129
+ 96 147
+ 111 9
= 0 3227
= 3227 0
+ 96 196
+ 111 767
= 3231 0
+ 54 97
+ 54 1796
= 3234 196
= 112 3051
spec 18 96 260
spec 3236 0 3237
refl 3233
law 3239
subst 3235 97 3129 3238 3240
+ 111 196
+ 54 112
= 3242 3243
+ 207 11
+ 8 2267
= 3245 3246
all 3247
spec 37 96 260
spec 3248 54 3249
spec 3244 0 3250
subst 3232 3233 3225 3241 3251
= 3227 112
refl 3226
law 3254
subst 3253 147 196 3118 3255
subst 3229 3230 3225 3252 3256
subst 3228 3226 3225 3257 3255
+ 533 0
+ 1118 8
= 3260 0
+ 1118 0
= 3262 3243
+ 767 0
+ 54 11
= 3264 3265
all 3266
spec 26 54 260
spec 3267 96 3268
spec 3263 0 3269
subst 3261 3233 3225 3241 3270
= 2273 16
+ 96 54
spec 3236 54 3237
+ 111 54
= 0 3275
= 3275 0
+ 96 1
s 3278
+ 111 1
s 3280
= 3281 147
add0 96
law 3283
refl 3279
law 3285
subst 3282 3278 96 3284 3286
addS 96 1
law 3288
subst 3277 3279 263 3287 3289
refl 3273
law 3291
subst 3276 3273 263 3290 3292
subst 594 3273 533 3274 3293
refl 264
law 3295
subst 3272 263 533 3294 3296
subst 3213 3259 3225 3271 3297
subst 3213 3225 3226 3258 3298
subst 3221 147 8 3224 3299
subst 3213 119 20 3220 3300
mp 2366 3212 3301
intro 3302
mp 2340 260 3303
intro 3304
gen 3305
mp 150 3211 3306
intro 3307
dne 3308
mp 2369 260 3309
intro 3310
= 96 97
subst 232 0 1 260 2315
= 0 3278
refl 1140
law 3315
subst 3314 1140 20 1142 3316
subst 3312 1 0 3313 3317
subst 873 28 8 260 3318
mp 40 260 3319
intro 3320
dne 3321
mp 2369 260 3322
intro 3323
mp 146 3311 3324
intro 3325
dne 3326
mp 2369 260 3327
intro 3328
gen 3329
mp 91 260 3330
intro 3331
dne 3332
intro 3333
intro 3334
gen 3335
gen 3336
mp 170 3209 3337
intro 3338
imp 182 1787
all 3340
imp 160 3341
all 3342
imp 86 83
= 11 1
imp 3345 83
all 3346
imp 3347 83
imp 3344 3348
all 3349
ind 160
spec 86 0 260
mp 86 260 3352
intro 3353
dne 3354
intro 3355
gen 3356
mp 3350 3351 3357
= 28 263
imp 3359 83
all 3360
imp 3361 83
= 11 270
imp 3363 83
all 3364
imp 3365 83
spec 137 0 260
spec 136 20 3367
imp 2304 83
imp 3369 280
spec 3370 0 260
= 271 9
imp 3372 83
all 3373
imp 3374 83
imp 2304 3375
spec 137 20 260
spec 3376 0 3377
mp 105 3378 260
subst 275 147 8 3224 3379
mp 2369 260 3380
intro 3381
mp 3158 3371 3382
mp 259 3368 3383
subst 3366 147 8 3224 3384
mp 3362 260 3385
intro 3386
gen 3387
mp 150 3211 3388
intro 3389
dne 3390
mp 1787 260 3391
intro 3392
= 11 263
imp 3394 83
all 3395
imp 3396 83
spec 86 9 260
subst 3397 1 0 3313 3398
mp 1787 260 3399
intro 3400
mp 146 3393 3401
intro 3402
dne 3403
intro 3404
gen 3405
intro 3406
gen 3407
mp 3343 3358 3408
mp 161 3339 3409
intro 3410
= 147 1
imp 3412 83
= 9 147
imp 3414 83
all 3415
imp 3416 83
imp 3413 3417
imp 152 3418
all 3419
imp 1716 83
= 1 147
imp 3422 83
all 3423
imp 3424 83
imp 3421 3425
ind 152
mp 1716 260 1722
intro 3428
dne 3429
intro 3430
mp 3426 3427 3431
= 147 147
spec 3415 0 260
mp 3433 3434 2820
intro 3435
intro 3436
intro 3437
gen 3438
mp 3420 3432 3439
mp 153 3411 3440
intro 3441
nz 0
law 3443
+ 8 147
= 3445 930
+ 0 9
= 3447 2
= 9 1
imp 3448 3449
+ 0 130
= 3451 16
imp 3452 2705
all 3453
spec 49 147 260
spec 3454 1 3455
spec 3450 8 3456
= 292 0
= 0 1140
refl 930
law 3460
subst 3459 930 8 932 3461
subst 611 8 930 3462 260
+ 54 16
= 0 295
+ 768 8
= 3466 0
+ 54 21
= 3468 196
= 28 45
spec 18 8 260
spec 3470 0 3471
refl 3265
law 3473
subst 3469 11 16 3472 3474
+ 768 0
+ 54 28
= 3476 3477
spec 3267 8 3268
spec 3478 0 3479
subst 3467 3265 3464 3475 3480
= 295 16
spec 3470 54 3471
+ 20 54
= 0 3484
= 3484 0
s 1140
= 3487 147
refl 3107
law 3489
subst 3488 930 8 932 3490
addS 8 1
law 3492
subst 3486 3107 9 3491 3493
refl 3103
law 3495
subst 3485 3103 9 3494 3496
subst 766 3103 767 3483 3497
refl 10
law 3499
subst 3482 9 767 3498 3500
subst 611 3264 3464 3481 3501
subst 3465 10 3464 3502 3500
+ 8 196
+ 20 767
= 3505 0
+ 20 196
= 3507 3477
+ 96 11
+ 8 97
= 3509 3510
all 3511
spec 37 8 260
spec 3512 54 3513
spec 3508 0 3514
subst 3506 3265 3464 3475 3515
= 292 28
refl 3445
law 3518
subst 3517 147 196 3118 3519
subst 3458 3504 3464 3516 3520
subst 3458 3464 10 3503 3521
subst 3458 10 930 3463 3522
mp 3446 3457 3523
mp 3412 3444 3524
mp 83 260 3525
intro 3526
gen 3527
mp 141 260 3528
intro 3529
dne 3530
intro 3531
gen 3532
mp 144 3442 3533
intro 3534
= 264 130
imp 3536 83
all 3537
imp 3538 83
spec 3537 0 260
= 2260 147
= 0 119
refl 28
law 3543
subst 3542 28 8 260 3544
subst 251 8 28 3545 3223
= 2260 0
+ 54 45
s 28
s 119
= 0 3550
= 3550 0
+ 45 54
+ 8 96
+ 3554 54
= 3555 0
+ 0 768
= 3504 3265
spec 37 0 260
spec 36 54 3559
spec 3558 20 3560
+ 0 3484
+ 8 3273
= 3563 11
= 97 3129
spec 18 20 260
spec 3565 54 3566
refl 3562
law 3568
subst 3564 3484 768 3567 3569
+ 3554 0
= 3571 3510
spec 26 0 260
spec 25 20 3573
spec 3572 54 3574
subst 3556 3562 3557 3570 3575
subst 3556 3557 3548 3561 3576
s 45
= 0 3555
+ 45 1
s 3580
+ 3554 1
s 3582
= 3583 147
add0 45
law 3585
refl 3581
law 3587
subst 3584 3580 45 3586 3588
addS 45 1
law 3590
subst 3556 3581 3578 3589 3591
refl 3553
law 3593
subst 3579 3553 3578 3592 3594
= 3550 147
spec 3565 0 3566
refl 3549
law 3598
subst 3596 28 45 3597 3599
subst 3552 3578 3553 3595 3600
subst 3552 3553 3548 3577 3601
subst 3551 3549 3548 3602 3599
+ 533 8
= 3604 0
+ 54 119
= 3606 196
refl 3477
law 3608
subst 3607 28 45 3597 3609
= 3259 3233
spec 3267 20 3268
spec 3611 0 3612
subst 3605 3477 3548 3610 3613
= 2260 16
= 0 3273
= 3273 0
= 3279 147
refl 3487
law 3619
subst 3618 1140 20 1142 3620
addS 20 1
law 3622
subst 3617 3487 130 3621 3623
refl 3484
law 3625
subst 3616 3484 130 3624 3626
subst 588 3484 768 3567 3627
refl 131
law 3629
subst 3615 130 768 3628 3630
subst 3547 3476 3548 3614 3631
subst 3547 3548 3549 3603 3632
subst 3541 28 8 3546 3633
mp 132 3540 3634
intro 3635
mp 3539 260 3636
intro 3637
gen 3638
mp 91 260 3639
intro 3640
dne 3641
intro 3642
gen 3643
gen 3644
mp 138 3535 3645
intro 3646
+ 207 96
+ 3648 0
= 3649 117
imp 3650 83
all 3651
imp 3652 83
+ 206 111
+ 3654 0
= 3655 3648
imp 3656 83
all 3657
imp 3658 83
+ 3648 11
= 3660 117
spec 3657 11 260
+ 3654 21
= 3663 3129
= 0 207
= 0 2286
refl 1808
law 3667
subst 3666 1808 111 260 3668
refl 111
law 3670
subst 3665 111 1808 3669 3671
= 3663 2287
= 0 1796
refl 97
law 3675
subst 3674 97 20 260 3676
subst 243 20 97 3677 3219
= 3663 0
+ 96 207
+ 8 3680
+ 0 3681
+ 1808 97
+ 2286 1796
= 0 3684
= 3684 0
+ 8 207
+ 3687 3129
+ 20 206
+ 8 111
+ 3689 3690
= 3691 0
+ 0 3680
+ 8 3693
spec 3512 0 3513
spec 35 3680 3695
+ 207 3129
+ 8 3697
+ 206 3690
+ 20 3699
= 3700 28
= 3699 0
+ 0 3648
+ 8 3654
= 3704 11
+ 0 206
= 2281 3706
spec 18 207 260
spec 3707 96 3708
refl 3703
law 3710
subst 3705 3648 3680 3709 3711
+ 2869 11
+ 8 2976
= 3713 3714
all 3715
spec 37 207 260
spec 3716 0 3717
spec 3027 96 3718
subst 3702 3703 3693 3712 3719
refl 3698
law 3721
subst 3701 3697 3693 3720 3722
+ 3689 0
+ 20 2281
= 3724 3725
+ 119 0
= 3727 3509
all 3728
spec 26 8 260
spec 3729 207 3730
spec 3726 3129 3731
subst 3692 3698 3694 3723 3732
subst 3692 3694 3682 3696 3733
+ 3687 97
+ 3689 1796
= 3736 3724
refl 3735
law 3738
subst 3737 97 3129 3238 3739
+ 0 1796
= 3684 3741
spec 3707 8 3708
refl 3683
law 3744
subst 3742 1808 3687 3743 3745
subst 3686 3735 3688 3740 3746
subst 3686 3688 3682 3734 3747
subst 3685 3683 3682 3748 3745
+ 3680 16
+ 111 206
+ 3751 3123
= 3752 0
+ 0 3687
+ 96 3754
+ 8 3689
+ 111 3756
= 3757 0
+ 96 3687
+ 0 3759
+ 111 3689
+ 8 3761
= 3762 11
+ 111 28
+ 20 112
= 3764 3765
spec 3248 8 3249
spec 3766 207 3767
refl 3760
law 3769
subst 3763 3759 3681 3768 3770
+ 111 11
+ 8 112
= 3772 3773
spec 3248 0 3249
spec 3774 3687 3775
subst 3758 3760 3682 3771 3776
+ 207 16
+ 96 3778
+ 206 3123
+ 111 3780
= 3781 112
= 3780 0
+ 0 1808
+ 8 2286
= 3785 11
refl 3784
law 3787
subst 3786 1808 3687 3743 3788
spec 3027 8 3718
subst 3783 3784 3754 3789 3790
refl 3779
law 3792
subst 3782 3778 3754 3791 3793
+ 3751 0
+ 111 2281
= 3795 3796
+ 1808 0
= 3798 3245
all 3799
spec 26 96 260
spec 3800 207 3801
spec 3797 16 3802
subst 3753 3779 3755 3794 3803
subst 3753 3755 3682 3777 3804
+ 3680 11
+ 3751 21
= 3807 3795
refl 3806
law 3809
subst 3808 11 16 3472 3810
+ 0 21
= 3663 3812
refl 3660
law 3814
subst 3813 3648 3680 3709 3815
subst 3679 3806 3750 3811 3816
subst 3679 3750 3682 3805 3817
subst 3679 3682 3683 3749 3818
subst 3673 97 20 3678 3819
subst 3664 1808 111 3672 3820
mp 3661 3662 3821
intro 3822
mp 3659 260 3823
intro 3824
gen 3825
mp 100 260 3826
intro 3827
dne 3828
mp 3653 260 3829
intro 3830
gen 3831
mp 115 260 3832
intro 3833
dne 3834
intro 3835
intro 3836
gen 3837
gen 3838
gen 3839
gen 3840
mp 129 3647 3841
intro 3842
= 3772 20
spec 2801 11 260
+ 207 21
= 3846 0
= 3846 16
= 0 1685
refl 1796
law 3850
subst 3849 1796 96 260 3851
refl 96
law 3853
subst 247 96 1796 3852 3854
+ 0 3690
+ 1796 0
+ 1685 8
= 0 3858
= 3858 0
+ 3690 0
+ 20 207
+ 3862 8
= 3863 0
+ 8 3051
spec 35 111 3695
+ 20 1808
= 3867 28
spec 2925 0 2926
refl 3773
law 3870
subst 3868 112 3051 3869 3871
+ 3862 0
+ 20 2267
= 3873 3874
spec 3729 111 3730
spec 3875 0 3876
subst 3864 3773 3865 3872 3877
subst 3864 3865 3856 3866 3878
= 3858 16
spec 2925 8 2926
refl 3857
law 3882
subst 3880 1796 3690 3881 3883
subst 3860 3861 3856 3879 3884
subst 3859 3857 3856 3885 3883
+ 111 16
+ 207 3123
= 3888 0
+ 8 1685
= 3890 11
refl 3741
law 3892
subst 3891 1796 3690 3881 3893
spec 3028 0 3029
spec 3247 8 3895
subst 3889 3741 3856 3894 3896
= 3846 2267
refl 3772
law 3899
subst 3898 11 16 3472 3900
subst 3847 3887 3856 3897 3901
subst 3847 3856 3857 3886 3902
subst 3848 1796 96 3855 3903
subst 3847 97 20 3678 3904
mp 3844 3845 3905
intro 3906
mp 2803 260 3907
intro 3908
gen 3909
mp 100 260 3910
intro 3911
dne 3912
mp 237 260 3913
intro 3914
gen 3915
mp 100 260 3916
intro 3917
dne 3918
intro 3919
intro 3920
gen 3921
gen 3922
gen 3923
mp 110 3843 3924
intro 3925
= 930 0
spec 90 1 260
= 1140 0
subst 3929 8 0 260 932
mp 3927 3928 3930
intro 3931
intro 3932
gen 3933
gen 3934
mp 95 3926 3935
intro 3936
spec 84 0 260
mp 6 3938 3086
intro 3939
gen 3940
mp 87 3937 3941
intro 3942
* 188 8
= 3944 0
* 0 21
* 8 188
= 3947 0
* 0 20
+ 3949 64
* 8 96
* 8 20
+ 3951 3952
= 3953 0
+ 70 64
+ 2884 3952
= 3956 2886
spec 66 0 260
spec 65 8 3958
refl 3955
law 3960
subst 3957 64 59 3959 3961
+ 0 3952
= 3953 3963
spec 65 20 3958
refl 3950
law 3966
subst 3964 3949 70 3965 3967
subst 3954 3955 77 3962 3968
* 8 97
+ 3951 59
= 3970 3971
spec 74 0 260
spec 73 20 3973
spec 3972 8 3974
subst 3948 3950 77 3969 3975
* 188 0
* 0 188
= 3977 3978
spec 66 21 260
spec 3979 0 3980
subst 3945 3946 77 3976 3981
gen 3982
gen 3983
gen 3984
mp 81 3943 3985
intro 3986
* 20 3445
* 20 147
+ 69 3989
= 3988 3990
imp 72 3991
all 3992
* 8 2
* 8 1
+ 59 3995
= 3994 3996
ind 72
* 20 930
= 3999 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 4003 4004
* 20 1
= 0 4006
mul0 8
law 4008
refl 3995
law 4010
subst 4007 3995 1 4009 4011
refl 4002
law 4013
subst 4005 1 3995 4012 4014
= 0 4003
add0 59
law 4017
subst 4016 4002 59 4018 4014
subst 4001 4002 3996 4015 4019
= 3999 70
refl 3994
law 4022
subst 4021 2 0 977 4023
subst 4000 59 3996 4020 4024
mp 3997 3998 4025
* 96 292
= 4027 0
* 20 12
s 21
* 96 4030
= 4031 0
+ 68 20
* 96 21
+ 4034 96
= 4035 0
+ 71 20
* 96 20
+ 4038 2884
+ 4039 96
= 4040 0
+ 70 20
+ 69 4042
+ 2884 96
+ 4038 4044
+ 4038 0
= 4045 4046
* 96 9
= 0 4048
mulS 20 0
law 4050
refl 3989
law 4052
subst 4049 3989 4042 4051 4053
refl 4043
law 4055
subst 4047 4042 3989 4054 4056
+ 4039 0
+ 4038 2886
= 4058 4059
* 111 96
+ 4061 8
+ 4062 0
+ 4061 11
= 4063 4064
all 4065
spec 26 69 260
spec 4066 70 4067
spec 4060 20 4068
subst 4041 4043 3990 4057 4069
= 4035 3129
refl 4033
law 4072
subst 4071 68 71 260 4073
subst 4036 4037 3990 4070 4074
mulS 20 11
law 4076
subst 4032 4033 3990 4075 4077
* 96 0
= 4027 4079
addS 8 0
law 4081
refl 3988
law 4083
subst 4080 3445 12 4082 4084
subst 4028 4029 3990 4078 4085
intro 4086
gen 4087
mp 3993 4026 4088
gen 4089
gen 4090
mp 75 3987 4091
intro 4092
* 8 147
* 147 8
= 4094 4095
imp 65 4096
all 4097
* 0 1
= 4099 51
ind 65
= 3995 0
= 0 363
refl 51
law 4104
subst 4103 51 1 961 4105
mul0 0
law 4107
subst 4102 1 51 4106 4108
mp 4100 4101 4109
* 20 9
= 4111 0
+ 59 8
+ 69 20
= 4114 0
+ 64 8
* 9 20
= 0 4117
spec 62 0 260
spec 61 8 4119
refl 4095
law 4121
subst 4118 4095 4116 4120 4122
= 4114 45
refl 4113
law 4125
subst 4124 59 64 260 4126
subst 4115 4116 4095 4123 4127
mulS 8 0
law 4129
subst 4112 4113 4095 4128 4130
intro 4131
gen 4132
mp 4098 4110 4133
gen 4134
mp 67 4093 4135
intro 4136
* 9 147
+ 4094 147
= 4138 4139
imp 61 4140
all 4141
* 147 1
+ 4099 1
= 4143 4144
ind 61
* 9 1
= 4147 0
+ 3995 1
= 0 4149
add0 4099
law 4151
refl 4144
law 4153
subst 4150 4144 4099 4152 4154
= 0 3995
refl 4099
law 4157
subst 4156 4099 1 4108 4158
subst 1312 4099 4144 4155 4159
mul0 147
law 4161
subst 4148 1 4144 4160 4162
mp 4145 4146 4163
* 130 9
= 4165 0
+ 58 9
* 130 8
+ 4168 130
= 4169 0
+ 60 9
+ 69 8
+ 4172 130
= 4173 0
+ 60 8
s 4175
+ 4172 20
s 4177
= 4178 0
+ 4113 0
s 4180
+ 4114 8
s 4182
= 4183 0
+ 4113 147
+ 4114 9
= 4186 3447
= 0 4111
refl 4094
law 4189
subst 4188 4094 4113 4130 4190
refl 4185
law 4192
subst 4187 4113 4094 4191 4193
= 0 4186
addS 4113 0
law 4196
subst 4195 4185 4181 4197 4193
subst 4184 4185 4139 4194 4198
= 4178 147
+ 4172 0
+ 4004 8
= 4201 4202
+ 4038 8
+ 4204 0
+ 4046 8
= 4205 4206
all 4207
spec 32 59 260
spec 4208 0 4209
spec 4203 8 4210
refl 4176
law 4212
subst 4200 4175 4180 4211 4213
subst 4179 4181 4139 4199 4214
addS 60 8
law 4216
subst 4174 4176 4139 4215 4217
= 4169 3451
refl 4167
law 4220
subst 4219 58 60 260 4221
subst 4170 4171 4139 4218 4222
mulS 9 0
law 4224
subst 4166 4167 4139 4223 4225
intro 4226
gen 4227
mp 4142 4164 4228
gen 4229
mp 63 4137 4230
intro 4231
* 54 147
= 4233 147
imp 56 4234
all 4235
* 54 1
= 4237 1
ind 56
mul0 54
law 4240
mp 4238 4239 4241
* 54 9
= 4243 0
+ 352 54
= 4245 0
s 1091
+ 352 1
s 4248
= 4249 0
s 55
s 352
= 4252 147
refl 4251
law 4254
subst 4253 55 0 260 4255
= 4249 147
add0 55
law 4258
refl 4247
law 4260
subst 4257 1091 55 4259 4261
subst 4250 4251 147 4256 4262
addS 55 1
law 4264
subst 4246 4247 147 4263 4265
mulS 54 0
law 4267
subst 4244 516 147 4266 4268
intro 4269
gen 4270
mp 4236 4242 4271
mp 57 4232 4272
intro 4273
* 1 147
= 4275 1
imp 52 4276
all 4277
* 1 1
= 4279 1
ind 52
mul0 1
law 4282
mp 4280 4281 4283
* 1 9
= 4285 0
+ 363 1
= 4287 0
add0 51
law 4289
subst 4288 51 1 260 4290
mulS 1 0
law 4292
subst 4286 699 1 4291 4293
intro 4294
gen 4295
mp 4278 4284 4296
mp 53 4274 4297
intro 4298
= 97 28
= 96 20
imp 4300 4301
= 112 11
imp 4303 1679
all 4304
spec 43 20 260
spec 4305 8 4306
spec 4302 0 4307
= 119 0
= 3554 0
spec 17 8 3101
subst 4310 16 11 4311 260
subst 4309 45 11 4312 3597
mp 39 4308 4313
intro 4314
gen 4315
gen 4316
gen 4317
mp 50 4299 4318
intro 4319
+ 20 147
= 4321 3445
imp 4322 40
imp 41 4323
all 4324
= 930 2
imp 4326 88
ind 41
subst 3929 2 0 977 260
subst 187 930 0 4329 3462
intro 4330
mp 4327 4328 4331
= 3549 12
inj 28 11
law 4334
+ 96 9
= 4336 0
subst 4337 3445 12 4082 260
= 0 4336
addS 20 0
law 4340
refl 4321
law 4342
subst 4339 4321 3549 4341 4343
subst 3552 4321 12 4338 4344
mp 4333 4335 4345
mp 39 260 4346
intro 4347
intro 4348
gen 4349
mp 4325 4332 4350
gen 4351
gen 4352
mp 44 4320 4353
intro 4354
+ 96 21
= 4356 0
+ 188 8
= 4358 0
+ 3123 0
+ 3124 0
+ 20 97
= 4361 4362
spec 3729 20 3730
spec 4363 0 4364
= 4358 16
spec 3565 8 3566
refl 22
law 4368
subst 4366 21 3123 4367 4369
subst 4359 4360 34 4365 4370
= 0 4358
+ 188 0
+ 96 28
= 4373 4374
= 3857 3772
all 4376
spec 26 20 260
spec 4377 8 4378
spec 4375 0 4379
subst 4372 22 23 4380 4369
subst 4357 22 34 4371 4381
gen 4382
gen 4383
gen 4384
mp 38 4355 4385
intro 4386
+ 20 16
+ 119 20
= 0 4389
spec 4377 0 4378
spec 3728 8 4391
refl 29
law 4393
subst 4390 29 4388 4392 4394
= 4356 97
refl 23
law 4397
subst 4396 11 16 3472 4398
subst 4357 4388 29 4395 4399
subst 4359 23 29 4400 4380
gen 4401
gen 4402
gen 4403
mp 33 4387 4404
intro 4405
+ 21 147
+ 20 3445
= 4407 4408
imp 24 4409
all 4410
+ 11 1
+ 8 2
= 4412 4413
ind 24
+ 21 1
= 4416 0
= 21 28
= 0 930
refl 2
law 4420
subst 4419 2 0 977 4421
refl 11
law 4423
subst 4418 0 2 4422 4424
add0 11
law 4426
subst 4417 11 4413 4425 4427
mp 4414 4415 4428
+ 188 9
= 4430 0
s 22
s 4358
= 4433 0
s 23
s 4356
= 4436 0
+ 20 12
+ 96 4030
= 4439 97
= 0 292
subst 4441 3445 12 4082 3519
refl 4438
law 4443
subst 4440 12 3445 4442 4444
= 0 4439
addS 20 11
law 4447
subst 4446 4438 4435 4448 4444
subst 4437 4438 4408 4445 4449
= 4433 147
refl 4432
law 4452
subst 4451 22 23 260 4453
subst 4434 4435 4408 4450 4454
addS 21 0
law 4456
subst 4431 4432 4408 4455 4457
intro 4458
gen 4459
mp 4411 4429 4460
gen 4461
gen 4462
mp 27 4406 4463
intro 4464
= 3445 2382
imp 17 4466
all 4467
= 2 5
ind 17
= 0 924
refl 5
law 4472
subst 4471 5 0 3086 4473
subst 3927 0 5 4474 977
mp 4469 4470 4475
= 4030 0
s 16
= 0 2374
spec 14 0 260
spec 13 8 4480
refl 2382
law 4482
subst 4479 2382 4478 4481 4483
= 4030 147
refl 12
law 4486
subst 4485 11 16 260 4487
subst 4477 4478 2382 4484 4488
subst 3458 12 2382 4489 4082
intro 4490
gen 4491
mp 4468 4476 4492
gen 4493
mp 19 4465 4494
intro 4495
+ 9 147
s 3445
= 4497 4498
imp 13 4499
all 4500
+ 147 1
= 4502 3106
ind 13
+ 9 1
= 4505 0
subst 3414 0 2 4422 2820
add0 147
law 4508
subst 4506 147 3106 4507 4509
mp 4503 4504 4510
+ 130 9
= 4512 0
s 10
s 295
= 4515 0
s 12
s 4030
= 4518 147
refl 4517
law 4520
subst 4519 12 3445 4442 4521
= 4515 147
refl 4514
law 4524
subst 4523 10 12 260 4525
subst 4516 4517 4498 4522 4526
addS 9 0
law 4528
subst 4513 4514 4498 4527 4529
intro 4530
gen 4531
mp 4501 4511 4532
gen 4533
mp 15 4496 4534
intro 4535
+ 1 147
= 4537 147
imp 6 4538
all 4539
ind 6
mp 698 4541 938
+ 1 9
= 4543 0
s 5
s 924
= 4546 147
refl 4545
law 4548
subst 4547 5 0 260 4549
addS 1 0
law 4551
subst 4544 4545 147 4550 4552
intro 4553
gen 4554
mp 4540 4542 4555
mp 7 4536 4556
intro 4557
gen 977
mp 4 4558 4559"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((Nat.succ n2) = n1) → ((((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (n3 = n2)) → ((((∀ n4 : Nat, (((n0 + n4) = n2) → False)) → False) → (n3 = (Nat.succ n2))) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n3 = n1)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((Nat.succ n2) = n1) → ((((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) → (n3 = n2)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n2)) → (n3 = (Nat.succ n2)))) → ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n3 = n1)))))))) :=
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
