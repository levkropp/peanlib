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
s 0
v n6
= 1 2
v n3
s 4
v n5
= 5 6
s 2
v n0
+ 8 9
v n7
= 10 11
bot
imp 12 13
all 14
imp 15 13
v n2
= 17 6
imp 16 18
+ 11 9
= 20 2
imp 21 13
all 22
imp 23 13
s 6
= 17 25
imp 24 26
imp 27 13
imp 19 28
imp 29 13
v n1
s 31
= 32 17
+ 1 9
= 34 6
imp 35 13
all 36
imp 37 13
= 9 4
imp 38 39
+ 6 9
= 41 0
imp 42 13
all 43
imp 44 13
= 9 5
imp 45 46
imp 47 13
imp 40 48
imp 49 13
= 9 31
imp 50 51
imp 33 52
imp 30 53
imp 7 54
imp 3 55
all 56
all 57
all 58
all 59
all 60
all 61
all 62"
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
s 206
+ 228 0
v n7
= 229 230
imp 231 83
all 232
imp 233 83
= 20 207
imp 234 235
+ 230 0
= 237 206
imp 238 83
all 239
imp 240 83
s 207
= 20 242
imp 241 243
s 111
+ 245 0
= 246 207
imp 247 83
all 248
imp 249 83
= 0 96
imp 250 251
+ 207 0
= 253 111
imp 254 83
all 255
imp 256 83
s 96
= 0 258
imp 257 259
imp 234 83
= 0 8
hyp
= 9 20
= 258 207
= 245 206
= 130 96
= 96 228
= 0 245
= 0 20
imp 269 270
imp 268 271
imp 267 272
imp 266 273
= 242 230
= 9 111
s 230
= 111 277
= 0 242
imp 279 262
imp 278 280
imp 276 281
imp 275 282
all 283
v n8
= 228 285
s 285
= 20 287
= 0 228
imp 289 262
imp 288 290
imp 264 291
imp 286 292
all 293
all 294
v n9
= 258 296
s 296
= 20 298
imp 259 262
imp 299 300
imp 264 301
imp 297 302
all 303
all 304
all 305
= 258 111
= 20 245
imp 308 300
imp 264 309
imp 307 310
all 311
all 312
all 313
all 314
spec 173 0 263
spec 172 8 316
+ 258 0
= 318 8
imp 319 83
all 320
imp 321 83
imp 322 83
= 11 96
imp 324 83
all 325
imp 326 83
imp 323 327
spec 184 8 263
spec 328 0 329
+ 207 130
+ 331 96
+ 332 245
+ 333 8
s 334
+ 335 0
= 336 334
imp 337 83
all 338
imp 339 83
+ 111 9
+ 341 20
+ 342 258
+ 343 0
spec 143 344 263
+ 245 96
+ 346 242
+ 347 8
+ 348 130
+ 349 0
= 350 334
imp 351 83
all 352
imp 353 83
= 336 349
imp 355 83
all 356
imp 357 83
+ 206 258
+ 359 111
+ 360 242
+ 361 20
s 362
+ 363 0
+ 242 111
+ 365 228
+ 366 20
+ 367 258
= 364 368
imp 369 83
all 370
imp 371 83
+ 368 0
= 373 8
imp 374 83
all 375
imp 376 83
= 364 8
imp 378 83
all 379
imp 380 83
imp 377 381
imp 372 382
+ 230 245
+ 384 207
+ 385 228
+ 386 96
s 387
+ 388 0
= 389 20
imp 390 83
all 391
imp 392 83
= 389 8
imp 394 83
all 395
imp 396 83
imp 92 397
imp 393 398
all 399
+ 258 20
+ 401 245
+ 402 0
+ 403 9
s 344
spec 109 405 263
spec 400 404 406
spec 383 344 407
+ 405 1
= 409 404
spec 356 1 263
+ 335 1
= 412 0
* 54 8
* 54 20
* 54 96
* 54 111
s 54
s 418
+ 417 419
+ 416 420
+ 415 421
+ 414 422
+ 55 423
= 0 349
= 349 0
* 1 8
+ 417 418
+ 416 428
+ 415 429
+ 427 430
+ 55 431
* 1 96
* 1 111
+ 434 54
+ 433 435
+ 199 436
+ 414 437
+ 51 438
+ 432 439
+ 431 438
= 441 423
+ 54 1
= 443 54
* 54 207
+ 445 418
+ 417 446
+ 416 447
+ 199 448
* 1 207
+ 450 54
+ 434 451
+ 433 452
+ 415 453
+ 449 454
+ 445 419
+ 417 456
+ 416 457
+ 415 458
= 455 459
+ 55 449
+ 51 454
+ 461 462
+ 55 459
= 463 464
imp 460 465
imp 444 466
* 54 206
+ 468 418
+ 445 469
+ 417 470
+ 433 471
* 1 206
+ 473 54
+ 450 474
+ 434 475
+ 416 476
+ 472 477
= 478 8
+ 55 472
+ 51 477
+ 480 481
+ 55 8
= 482 483
imp 479 484
imp 444 485
all 486
= 443 20
* 54 230
+ 489 418
+ 468 490
+ 445 491
+ 434 492
* 1 230
+ 494 54
+ 473 495
+ 450 496
+ 417 497
+ 493 498
= 499 8
+ 55 493
+ 51 498
+ 501 502
= 503 217
imp 500 504
imp 488 505
all 506
all 507
* 54 285
+ 509 418
+ 489 510
+ 468 511
+ 450 512
+ 513 96
= 514 8
+ 55 513
+ 51 96
+ 516 517
= 518 217
imp 515 519
imp 488 520
all 521
all 522
all 523
+ 55 111
+ 525 517
= 526 217
imp 211 527
imp 488 528
all 529
all 530
all 531
all 532
+ 54 207
= 534 20
+ 525 215
= 536 217
imp 211 537
imp 535 538
all 539
all 540
all 541
all 542
all 543
spec 226 54 263
spec 544 1 545
spec 533 431 546
spec 524 438 547
spec 508 54 548
spec 487 423 549
spec 467 0 550
spec 3 54 263
mp 444 551 552
+ 430 437
= 554 422
+ 1 54
= 556 54
+ 448 453
= 558 458
+ 51 448
+ 55 453
+ 560 561
+ 55 458
= 562 563
imp 559 564
imp 557 565
+ 471 476
= 567 8
+ 51 471
+ 55 476
+ 569 570
= 571 483
imp 568 572
imp 557 573
all 574
= 556 20
+ 492 497
= 577 8
+ 51 492
+ 55 497
+ 579 580
= 581 217
imp 578 582
imp 576 583
all 584
all 585
+ 512 96
= 587 8
+ 51 512
+ 55 96
+ 589 590
= 591 217
imp 588 592
imp 576 593
all 594
all 595
all 596
+ 51 111
+ 598 590
= 599 217
imp 211 600
imp 576 601
all 602
all 603
all 604
all 605
+ 1 207
= 607 20
+ 598 215
= 609 217
imp 211 610
imp 608 611
all 612
all 613
all 614
all 615
all 616
spec 226 1 263
spec 617 54 618
spec 606 430 619
spec 597 437 620
spec 586 54 621
spec 575 422 622
spec 566 8 623
spec 6 54 263
mp 557 624 625
+ 429 436
= 627 421
+ 447 452
= 629 457
+ 55 447
+ 51 452
+ 631 632
+ 55 457
= 633 634
imp 630 635
imp 444 636
+ 470 475
= 638 8
+ 55 470
+ 51 475
+ 640 641
= 642 483
imp 639 643
imp 444 644
all 645
+ 491 496
= 647 8
+ 55 491
+ 51 496
+ 649 650
= 651 217
imp 648 652
imp 488 653
all 654
all 655
+ 511 96
= 657 8
+ 55 511
+ 659 517
= 660 217
imp 658 661
imp 488 662
all 663
all 664
all 665
spec 533 429 546
spec 666 436 667
spec 656 54 668
spec 646 421 669
spec 637 20 670
mp 444 671 552
+ 428 435
= 673 420
+ 446 451
= 675 456
+ 55 446
+ 51 451
+ 677 678
+ 55 456
= 679 680
imp 676 681
imp 444 682
+ 469 474
= 684 8
+ 55 469
+ 51 474
+ 686 687
= 688 483
imp 685 689
imp 444 690
all 691
+ 490 495
= 693 8
+ 55 490
+ 51 495
+ 695 696
= 697 217
imp 694 698
imp 488 699
all 700
all 701
+ 510 96
= 703 8
+ 55 510
+ 705 517
= 706 217
imp 704 707
imp 488 708
all 709
all 710
all 711
spec 533 428 546
spec 712 435 713
spec 702 54 714
spec 692 420 715
spec 683 96 716
mp 444 717 552
+ 418 54
= 719 419
+ 55 418
+ 51 54
+ 721 722
+ 55 419
= 723 724
imp 720 725
imp 444 726
= 719 8
= 723 483
imp 728 729
imp 444 730
all 731
= 723 217
imp 728 733
imp 488 734
all 735
all 736
+ 418 96
= 738 8
+ 721 517
= 740 217
imp 739 741
imp 488 742
all 743
all 744
all 745
spec 533 418 546
spec 746 54 747
spec 737 54 748
spec 732 419 749
spec 727 111 750
mp 444 751 552
= 719 0
+ 418 1
s 754
= 755 147
spec 3 418 263
refl 755
law 758
subst 756 754 418 757 759
addS 418 1
law 761
subst 753 755 419 760 762
mp 720 752 763
mp 674 718 764
mp 628 672 765
mp 555 626 766
mp 442 553 767
= 9 439
= 403 432
+ 414 449
= 348 771
= 130 0
+ 771 0
= 349 774
imp 773 775
imp 772 776
= 367 8
= 258 0
= 368 11
imp 779 780
imp 778 781
all 782
+ 228 207
+ 784 277
+ 785 96
= 786 8
+ 786 20
= 788 11
imp 187 789
imp 787 790
all 791
all 792
spec 194 403 263
spec 793 9 794
spec 783 432 795
spec 777 439 796
= 348 0
+ 51 431
+ 434 1
+ 433 800
+ 199 801
+ 427 802
+ 55 803
+ 799 804
+ 431 803
= 806 431
+ 450 1
+ 434 808
+ 433 809
+ 199 810
+ 449 811
= 812 449
+ 51 449
+ 55 811
+ 814 815
= 816 461
imp 813 817
imp 557 818
+ 473 1
+ 450 820
+ 434 821
+ 433 822
+ 472 823
= 824 8
+ 51 472
+ 55 823
+ 826 827
= 828 483
imp 825 829
imp 557 830
all 831
+ 494 1
+ 473 833
+ 450 834
+ 434 835
+ 493 836
= 837 8
+ 51 493
+ 55 836
+ 839 840
= 841 217
imp 838 842
imp 576 843
all 844
all 845
+ 51 513
+ 847 590
= 848 217
imp 515 849
imp 576 850
all 851
all 852
all 853
spec 606 431 619
spec 854 803 855
spec 846 54 856
spec 832 431 857
spec 819 0 858
mp 557 859 625
+ 430 802
= 861 430
+ 1 1
= 863 1
+ 448 810
= 865 448
+ 51 810
+ 560 867
= 868 560
imp 866 869
imp 864 870
+ 471 822
= 872 8
+ 51 822
+ 569 874
+ 51 8
= 875 876
imp 873 877
imp 864 878
all 879
= 863 20
+ 492 835
= 882 8
+ 51 835
+ 579 884
= 885 217
imp 883 886
imp 881 887
all 888
all 889
+ 589 517
= 891 217
imp 588 892
imp 881 893
all 894
all 895
all 896
+ 598 517
= 898 217
imp 211 899
imp 881 900
all 901
all 902
all 903
all 904
spec 617 1 618
spec 905 430 906
spec 897 802 907
spec 890 1 908
spec 880 430 909
spec 871 8 910
spec 3 1 263
mp 864 911 912
+ 429 801
= 914 429
+ 447 809
= 916 447
+ 51 809
+ 631 918
= 919 631
imp 917 920
imp 444 921
+ 470 821
= 923 8
+ 51 821
+ 640 925
= 926 483
imp 924 927
imp 444 928
all 929
+ 491 834
= 931 8
+ 51 834
+ 649 933
= 934 217
imp 932 935
imp 488 936
all 937
all 938
spec 666 801 667
spec 939 54 940
spec 930 429 941
spec 922 20 942
mp 444 943 552
+ 428 800
= 945 428
+ 446 808
= 947 446
+ 51 808
+ 677 949
= 950 677
imp 948 951
imp 444 952
+ 469 820
= 954 8
+ 51 820
+ 686 956
= 957 483
imp 955 958
imp 444 959
all 960
+ 490 833
= 962 8
+ 51 833
+ 695 964
= 965 217
imp 963 966
imp 488 967
all 968
all 969
spec 712 800 713
spec 970 54 971
spec 961 428 972
spec 953 96 973
mp 444 974 552
= 754 418
+ 51 1
+ 721 977
= 978 721
imp 976 979
imp 444 980
= 754 8
= 978 483
imp 982 983
imp 444 984
all 985
= 978 217
imp 982 987
imp 488 988
all 989
all 990
spec 746 1 747
spec 991 54 992
spec 986 418 993
spec 981 111 994
mp 444 995 552
mp 976 996 757
mp 946 975 997
mp 915 944 998
mp 862 913 999
mp 807 860 1000
= 0 804
= 402 799
+ 427 449
= 347 1004
+ 1004 0
= 348 1006
imp 88 1007
imp 1005 1008
= 366 8
= 367 11
imp 187 1011
imp 1010 1012
all 1013
= 785 8
+ 785 20
= 1016 11
imp 187 1017
imp 1015 1018
all 1019
all 1020
spec 194 402 263
spec 1021 0 1022
spec 1014 799 1023
spec 1009 804 1024
= 347 0
+ 416 435
+ 415 1027
+ 427 1028
+ 51 1029
+ 417 54
+ 433 1031
+ 199 1032
+ 427 1033
+ 51 1034
+ 1030 1035
+ 1029 1034
= 1037 431
+ 417 451
+ 416 1039
+ 199 1040
+ 445 54
+ 434 1042
+ 433 1043
+ 199 1044
+ 1041 1045
= 1046 449
+ 51 1041
+ 51 1045
+ 1048 1049
= 1050 814
imp 1047 1051
imp 864 1052
+ 445 474
+ 417 1054
+ 433 1055
+ 468 54
+ 450 1057
+ 434 1058
+ 433 1059
+ 1056 1060
= 1061 8
+ 51 1056
+ 51 1060
+ 1063 1064
= 1065 876
imp 1062 1066
imp 864 1067
all 1068
+ 468 495
+ 445 1070
+ 434 1071
+ 489 54
+ 473 1073
+ 450 1074
+ 434 1075
+ 1072 1076
= 1077 8
+ 51 1072
+ 51 1076
+ 1079 1080
= 1081 217
imp 1078 1082
imp 881 1083
all 1084
all 1085
* 1 285
+ 1087 54
+ 489 1088
+ 468 1089
+ 450 1090
+ 1091 96
= 1092 8
+ 51 1091
+ 1094 517
= 1095 217
imp 1093 1096
imp 881 1097
all 1098
all 1099
all 1100
spec 905 1029 906
spec 1101 1034 1102
spec 1086 1 1103
spec 1069 431 1104
spec 1053 0 1105
mp 864 1106 912
+ 1028 1033
= 1108 430
+ 1040 1044
= 1110 448
+ 51 1040
+ 51 1044
+ 1112 1113
= 1114 560
imp 1111 1115
imp 864 1116
+ 1055 1059
= 1118 8
+ 51 1055
+ 51 1059
+ 1120 1121
= 1122 876
imp 1119 1123
imp 864 1124
all 1125
+ 1071 1075
= 1127 8
+ 51 1071
+ 51 1075
+ 1129 1130
= 1131 217
imp 1128 1132
imp 881 1133
all 1134
all 1135
+ 1090 96
= 1137 8
+ 51 1090
+ 1139 517
= 1140 217
imp 1138 1141
imp 881 1142
all 1143
all 1144
all 1145
spec 905 1028 906
spec 1146 1033 1147
spec 1136 1 1148
spec 1126 430 1149
spec 1117 8 1150
mp 864 1151 912
+ 1027 1032
= 1153 429
+ 1039 1043
= 1155 447
+ 55 1039
+ 51 1043
+ 1157 1158
= 1159 631
imp 1156 1160
imp 444 1161
+ 1054 1058
= 1163 8
+ 55 1054
+ 51 1058
+ 1165 1166
= 1167 483
imp 1164 1168
imp 444 1169
all 1170
+ 1070 1074
= 1172 8
+ 55 1070
+ 51 1074
+ 1174 1175
= 1176 217
imp 1173 1177
imp 488 1178
all 1179
all 1180
+ 1089 96
= 1182 8
+ 55 1089
+ 1184 517
= 1185 217
imp 1183 1186
imp 488 1187
all 1188
all 1189
all 1190
spec 533 1027 546
spec 1191 1032 1192
spec 1181 54 1193
spec 1171 429 1194
spec 1162 20 1195
mp 444 1196 552
+ 435 1031
= 1198 428
+ 451 1042
= 1200 446
+ 55 451
+ 51 1042
+ 1202 1203
= 1204 677
imp 1201 1205
imp 444 1206
+ 474 1057
= 1208 8
+ 55 474
+ 51 1057
+ 1210 1211
= 1212 483
imp 1209 1213
imp 444 1214
all 1215
+ 495 1073
= 1217 8
+ 55 495
+ 51 1073
+ 1219 1220
= 1221 217
imp 1218 1222
imp 488 1223
all 1224
all 1225
+ 1088 96
= 1227 8
+ 55 1088
+ 1229 517
= 1230 217
imp 1228 1231
imp 488 1232
all 1233
all 1234
all 1235
spec 533 435 546
spec 1236 1031 1237
spec 1226 54 1238
spec 1216 428 1239
spec 1207 96 1240
mp 444 1241 552
+ 54 54
= 1243 418
+ 55 54
+ 722 1245
= 1246 721
imp 1244 1247
imp 557 1248
= 1243 8
= 1246 483
imp 1250 1251
imp 557 1252
all 1253
= 1246 217
imp 1250 1255
imp 576 1256
all 1257
all 1258
+ 54 96
= 1260 8
+ 722 590
= 1262 217
imp 1261 1263
imp 576 1264
all 1265
all 1266
all 1267
spec 606 54 619
spec 1268 54 1269
spec 1259 54 1270
spec 1254 418 1271
spec 1249 111 1272
mp 557 1273 625
= 1243 0
s 443
= 1276 147
refl 1276
law 1278
subst 1277 443 54 552 1279
addS 54 1
law 1281
subst 1275 1276 418 1280 1282
mp 1244 1274 1283
mp 1199 1242 1284
mp 1154 1197 1285
mp 1109 1152 1286
mp 1038 1107 1287
= 245 1035
= 401 1030
+ 427 1041
= 346 1291
= 242 0
+ 1291 0
= 347 1294
imp 1293 1295
imp 1292 1296
= 365 8
= 228 0
= 366 11
imp 1299 1300
imp 1298 1301
all 1302
= 784 8
+ 784 20
= 1305 11
imp 187 1306
imp 1304 1307
all 1308
all 1309
spec 194 401 263
spec 1310 245 1311
spec 1303 1030 1312
spec 1297 1035 1313
= 346 0
+ 199 1027
+ 427 1316
+ 51 1317
+ 415 801
+ 427 1319
+ 51 1320
+ 1318 1321
+ 1317 1320
= 1323 1029
+ 433 1039
+ 199 1325
+ 416 809
+ 199 1327
+ 1326 1328
= 1329 1041
+ 51 1326
+ 51 1328
+ 1331 1332
= 1333 1048
imp 1330 1334
imp 864 1335
+ 434 1054
+ 433 1337
+ 417 821
+ 433 1339
+ 1338 1340
= 1341 8
+ 51 1338
+ 51 1340
+ 1343 1344
= 1345 876
imp 1342 1346
imp 864 1347
all 1348
+ 450 1070
+ 434 1350
+ 445 834
+ 434 1352
+ 1351 1353
= 1354 8
+ 51 1351
+ 51 1353
+ 1356 1357
= 1358 217
imp 1355 1359
imp 881 1360
all 1361
all 1362
+ 473 1089
+ 450 1364
+ 1365 96
= 1366 8
+ 51 1365
+ 1368 517
= 1369 217
imp 1367 1370
imp 881 1371
all 1372
all 1373
all 1374
spec 905 1317 906
spec 1375 1320 1376
spec 1363 1 1377
spec 1349 1029 1378
spec 1336 0 1379
mp 864 1380 912
+ 1316 1319
= 1382 1028
+ 1325 1327
= 1384 1040
+ 51 1325
+ 51 1327
+ 1386 1387
= 1388 1112
imp 1385 1389
imp 864 1390
+ 1337 1339
= 1392 8
+ 51 1337
+ 51 1339
+ 1394 1395
= 1396 876
imp 1393 1397
imp 864 1398
all 1399
+ 1350 1352
= 1401 8
+ 51 1350
+ 51 1352
+ 1403 1404
= 1405 217
imp 1402 1406
imp 881 1407
all 1408
all 1409
+ 1364 96
= 1411 8
+ 51 1364
+ 1413 517
= 1414 217
imp 1412 1415
imp 881 1416
all 1417
all 1418
all 1419
spec 905 1316 906
spec 1420 1319 1421
spec 1410 1 1422
spec 1400 1028 1423
spec 1391 8 1424
mp 864 1425 912
+ 1027 801
= 1427 1027
+ 1039 809
= 1429 1039
+ 51 1039
+ 55 809
+ 1431 1432
= 1433 1157
imp 1430 1434
imp 557 1435
+ 1054 821
= 1437 8
+ 51 1054
+ 55 821
+ 1439 1440
= 1441 483
imp 1438 1442
imp 557 1443
all 1444
+ 1070 834
= 1446 8
+ 51 1070
+ 55 834
+ 1448 1449
= 1450 217
imp 1447 1451
imp 576 1452
all 1453
all 1454
+ 51 1089
+ 1456 590
= 1457 217
imp 1183 1458
imp 576 1459
all 1460
all 1461
all 1462
spec 606 1027 619
spec 1463 801 1464
spec 1455 54 1465
spec 1445 1027 1466
spec 1436 20 1467
mp 557 1468 625
+ 435 800
= 1470 435
+ 451 808
= 1472 451
+ 1202 949
= 1474 1202
imp 1473 1475
imp 444 1476
+ 474 820
= 1478 8
+ 1210 956
= 1480 483
imp 1479 1481
imp 444 1482
all 1483
+ 495 833
= 1485 8
+ 1219 964
= 1487 217
imp 1486 1488
imp 488 1489
all 1490
all 1491
spec 1236 800 1237
spec 1492 54 1493
spec 1484 435 1494
spec 1477 96 1495
mp 444 1496 552
+ 722 977
= 1498 722
imp 444 1499
imp 864 1500
= 443 8
= 1498 876
imp 1502 1503
imp 864 1504
all 1505
= 1498 217
imp 1502 1507
imp 881 1508
all 1509
all 1510
+ 722 517
= 1512 217
imp 1261 1513
imp 881 1514
all 1515
all 1516
all 1517
spec 905 54 906
spec 1518 1 1519
spec 1511 1 1520
spec 1506 54 1521
spec 1501 111 1522
mp 864 1523 912
mp 444 1524 552
mp 1471 1497 1525
mp 1428 1469 1526
mp 1383 1426 1527
mp 1324 1381 1528
= 20 1321
= 258 1318
+ 427 1326
= 245 1532
= 96 0
+ 1532 0
= 346 1535
imp 1534 1536
imp 1533 1537
= 242 8
= 111 0
= 365 11
imp 1540 1541
imp 1539 1542
all 1543
= 228 8
+ 228 20
= 1546 11
imp 187 1547
imp 1545 1548
all 1549
all 1550
spec 194 258 263
spec 1551 20 1552
spec 1544 1318 1553
spec 1538 1321 1554
= 245 0
+ 54 111
= 1557 0
+ 427 437
+ 51 1559
+ 416 800
+ 199 1561
+ 427 1562
+ 51 1563
+ 1560 1564
+ 1559 1563
= 1566 1317
+ 199 453
+ 417 808
+ 433 1569
+ 199 1570
+ 1568 1571
= 1572 1326
+ 51 1568
+ 51 1571
+ 1574 1575
= 1576 1331
imp 1573 1577
imp 864 1578
+ 433 476
+ 445 820
+ 434 1581
+ 433 1582
+ 1580 1583
= 1584 8
+ 51 1580
+ 51 1583
+ 1586 1587
= 1588 876
imp 1585 1589
imp 864 1590
all 1591
+ 434 497
+ 468 833
+ 450 1594
+ 434 1595
+ 1593 1596
= 1597 8
+ 51 1593
+ 51 1596
+ 1599 1600
= 1601 217
imp 1598 1602
imp 881 1603
all 1604
all 1605
+ 494 1088
+ 473 1607
+ 450 1608
+ 1609 96
= 1610 8
+ 51 1609
+ 1612 517
= 1613 217
imp 1611 1614
imp 881 1615
all 1616
all 1617
all 1618
spec 905 1559 906
spec 1619 1563 1620
spec 1606 1 1621
spec 1592 1317 1622
spec 1579 0 1623
mp 864 1624 912
+ 437 1562
= 1626 1316
+ 453 1570
= 1628 1325
+ 51 453
+ 51 1570
+ 1630 1631
= 1632 1386
imp 1629 1633
imp 864 1634
+ 476 1582
= 1636 8
+ 51 476
+ 51 1582
+ 1638 1639
= 1640 876
imp 1637 1641
imp 864 1642
all 1643
+ 497 1595
= 1645 8
+ 51 497
+ 51 1595
+ 1647 1648
= 1649 217
imp 1646 1650
imp 881 1651
all 1652
all 1653
+ 1608 96
= 1655 8
+ 51 1608
+ 1657 517
= 1658 217
imp 1656 1659
imp 881 1660
all 1661
all 1662
all 1663
spec 905 437 906
spec 1664 1562 1665
spec 1654 1 1666
spec 1644 1316 1667
spec 1635 8 1668
mp 864 1669 912
+ 436 1561
= 1671 1027
+ 452 1569
= 1673 1039
+ 51 1569
+ 632 1675
= 1676 1431
imp 1674 1677
imp 864 1678
+ 475 1581
= 1680 8
+ 51 1581
+ 641 1682
= 1683 876
imp 1681 1684
imp 864 1685
all 1686
+ 496 1594
= 1688 8
+ 51 1594
+ 650 1690
= 1691 217
imp 1689 1692
imp 881 1693
all 1694
all 1695
+ 1607 96
= 1697 8
+ 51 1607
+ 1699 517
= 1700 217
imp 1698 1701
imp 881 1702
all 1703
all 1704
all 1705
spec 905 436 906
spec 1706 1561 1707
spec 1696 1 1708
spec 1687 1027 1709
spec 1679 20 1710
mp 864 1711 912
+ 55 808
+ 678 1713
= 1714 1202
imp 1473 1715
imp 557 1716
+ 55 820
+ 687 1718
= 1719 483
imp 1479 1720
imp 557 1721
all 1722
+ 55 833
+ 696 1724
= 1725 217
imp 1486 1726
imp 576 1727
all 1728
all 1729
+ 51 1088
+ 1731 590
= 1732 217
imp 1228 1733
imp 576 1734
all 1735
all 1736
all 1737
spec 606 435 619
spec 1738 800 1739
spec 1730 54 1740
spec 1723 435 1741
spec 1717 96 1742
mp 557 1743 625
mp 1471 1744 1525
mp 1672 1712 1745
mp 1627 1670 1746
mp 1567 1625 1747
= 96 1564
= 54 1560
+ 427 1568
= 54 1751
+ 1751 0
= 1557 1753
imp 1540 1754
imp 1752 1755
= 54 8
= 207 0
= 534 11
imp 1758 1759
imp 1757 1760
all 1761
+ 54 20
= 1763 11
imp 187 1764
imp 1757 1765
all 1766
all 1767
spec 194 54 263
spec 1768 96 1769
spec 1762 1560 1770
spec 1756 1564 1771
= 54 1559
= 54 0
+ 427 0
= 54 1775
imp 1774 1776
spec 204 0 263
spec 203 54 1778
spec 1777 1559 1779
= 54 437
= 54 200
imp 1774 1782
+ 433 0
= 8 1784
imp 88 1785
all 1786
spec 204 8 263
spec 1787 54 1788
spec 1783 437 1789
= 54 436
= 54 1784
imp 1774 1792
+ 434 0
= 8 1794
imp 88 1795
all 1796
spec 204 20 263
spec 1797 54 1798
spec 1793 436 1799
= 54 435
= 54 1794
imp 1774 1802
+ 450 0
= 8 1804
imp 88 1805
all 1806
spec 204 96 263
spec 1807 54 1808
spec 1803 435 1809
= 54 54
= 54 1804
imp 1774 1812
+ 473 0
= 8 1814
imp 88 1815
all 1816
spec 204 111 263
spec 1817 54 1818
spec 1813 54 1819
refl 54
law 1821
mp 1811 1820 1822
mp 1801 1810 1823
mp 1791 1800 1824
mp 1781 1790 1825
mp 1773 1780 1826
mp 1750 1772 1827
+ 427 1571
= 0 1829
= 1829 0
+ 1 96
spec 6 96 263
+ 1 1563
+ 1 1571
= 1835 5
= 1571 0
+ 1 1562
+ 1 1570
= 1839 5
= 1570 0
+ 1 1561
+ 1 1569
= 1843 5
= 1569 0
+ 96 1
add0 96
law 1847
+ 96 800
+ 111 808
= 1850 112
= 808 0
add0 1
law 1853
= 808 2
spec 52 111 263
refl 800
law 1857
subst 1855 434 1 1856 1858
subst 1852 863 1 1854 1859
refl 1849
law 1861
subst 1851 800 1 1860 1862
+ 0 808
= 1569 1864
spec 56 96 263
refl 1561
law 1867
subst 1865 416 96 1866 1868
subst 1845 1849 1846 1863 1869
subst 1845 1846 96 1848 1870
refl 1842
law 1872
subst 1844 1561 96 1871 1873
+ 0 1569
= 1570 1875
spec 52 20 263
refl 1562
law 1878
subst 1876 199 1 1877 1879
subst 1841 1842 1832 1874 1880
subst 1841 1832 96 1833 1881
refl 1838
law 1883
subst 1840 1562 96 1882 1884
+ 0 1570
= 1571 1886
spec 52 8 263
refl 1563
law 1889
subst 1887 427 1 1888 1890
subst 1837 1838 1832 1885 1891
subst 1837 1832 96 1833 1892
refl 1834
law 1894
subst 1836 1563 96 1893 1895
+ 0 1571
= 1829 1897
spec 52 0 263
refl 1564
law 1900
subst 1898 51 1 1899 1901
subst 1831 1834 1832 1896 1902
subst 1831 1832 96 1833 1903
subst 1830 1564 96 1904 1901
mp 1749 1828 1905
subst 1558 1565 1318 1748 1906
spec 197 96 263
subst 1556 1260 1318 1907 1908
mp 1531 1555 1909
+ 427 1328
= 0 1911
= 1911 0
+ 1 20
spec 6 20 263
+ 1 1320
+ 1 1328
= 1917 5
= 1328 0
+ 1 1319
+ 1 1327
= 1921 5
= 1327 0
+ 20 1
add0 20
law 1925
+ 20 801
+ 96 809
= 1928 97
= 809 0
+ 1 800
+ 1 808
= 1932 5
refl 1931
law 1934
subst 1933 800 1 1860 1935
= 809 1864
spec 52 96 263
refl 801
law 1939
subst 1937 433 1 1938 1940
subst 1930 1931 863 1936 1941
subst 1930 863 1 1854 1942
refl 1927
law 1944
subst 1929 801 1 1943 1945
+ 0 809
= 1327 1947
spec 56 20 263
refl 1319
law 1950
subst 1948 415 20 1949 1951
subst 1923 1927 1924 1946 1952
subst 1923 1924 20 1926 1953
refl 1920
law 1955
subst 1922 1319 20 1954 1956
+ 0 1327
= 1328 1958
refl 1320
law 1960
subst 1959 427 1 1888 1961
subst 1919 1920 1914 1957 1962
subst 1919 1914 20 1915 1963
refl 1916
law 1965
subst 1918 1320 20 1964 1966
+ 0 1328
= 1911 1968
refl 1321
law 1970
subst 1969 51 1 1899 1971
subst 1913 1916 1914 1967 1972
subst 1913 1914 20 1915 1973
subst 1912 1321 20 1974 1971
mp 1530 1910 1975
subst 1315 1322 1030 1529 1976
mp 1290 1314 1977
= 534 0
+ 417 1
+ 433 1980
+ 199 1981
+ 427 1982
+ 51 1983
+ 1560 1984
+ 1559 1983
= 1986 1034
+ 445 1
+ 434 1988
+ 433 1989
+ 199 1990
+ 1568 1991
= 1992 1045
+ 51 1991
+ 1574 1994
= 1995 1049
imp 1993 1996
imp 864 1997
+ 468 1
+ 450 1999
+ 434 2000
+ 433 2001
+ 1580 2002
= 2003 8
+ 51 2002
+ 1586 2005
= 2006 876
imp 2004 2007
imp 864 2008
all 2009
+ 489 1
+ 473 2011
+ 450 2012
+ 434 2013
+ 1593 2014
= 2015 8
+ 51 2014
+ 1599 2017
= 2018 217
imp 2016 2019
imp 881 2020
all 2021
all 2022
spec 1619 1983 1620
spec 2023 1 2024
spec 2010 1034 2025
spec 1998 0 2026
mp 864 2027 912
+ 437 1982
= 2029 1033
+ 453 1990
= 2031 1044
+ 51 1990
+ 1630 2033
= 2034 1113
imp 2032 2035
imp 864 2036
+ 476 2001
= 2038 8
+ 51 2001
+ 1638 2040
= 2041 876
imp 2039 2042
imp 864 2043
all 2044
+ 497 2013
= 2046 8
+ 51 2013
+ 1647 2048
= 2049 217
imp 2047 2050
imp 881 2051
all 2052
all 2053
spec 1664 1982 1665
spec 2054 1 2055
spec 2045 1033 2056
spec 2037 8 2057
mp 864 2058 912
+ 436 1981
= 2060 1032
+ 452 1989
= 2062 1043
+ 51 1989
+ 632 2064
= 2065 1158
imp 2063 2066
imp 864 2067
+ 475 2000
= 2069 8
+ 51 2000
+ 641 2071
= 2072 876
imp 2070 2073
imp 864 2074
all 2075
+ 496 2012
= 2077 8
+ 51 2012
+ 650 2079
= 2080 217
imp 2078 2081
imp 881 2082
all 2083
all 2084
spec 1706 1981 1707
spec 2085 1 2086
spec 2076 1032 2087
spec 2068 20 2088
mp 864 2089 912
+ 435 1980
= 2091 1031
+ 451 1988
= 2093 1042
+ 51 1988
+ 678 2095
= 2096 1203
imp 2094 2097
imp 864 2098
+ 474 1999
= 2100 8
+ 51 1999
+ 687 2102
= 2103 876
imp 2101 2104
imp 864 2105
all 2106
+ 495 2011
= 2108 8
+ 51 2011
+ 696 2110
= 2111 217
imp 2109 2112
imp 881 2113
all 2114
all 2115
+ 1731 517
= 2117 217
imp 1228 2118
imp 881 2119
all 2120
all 2121
all 2122
spec 905 435 906
spec 2123 1980 2124
spec 2116 1 2125
spec 2107 1031 2126
spec 2099 96 2127
mp 864 2128 912
+ 55 1
+ 722 2130
= 2131 1245
imp 444 2132
imp 557 2133
= 2131 483
imp 1502 2135
imp 557 2136
all 2137
= 2131 217
imp 1502 2139
imp 576 2140
all 2141
all 2142
spec 1268 1 1269
spec 2143 54 2144
spec 2138 54 2145
spec 2134 111 2146
mp 557 2147 625
mp 444 2148 552
mp 2092 2129 2149
mp 2061 2090 2150
mp 2030 2059 2151
mp 1987 2028 2152
= 111 1984
= 534 1753
imp 1758 2155
imp 1752 2156
= 206 0
+ 54 206
= 2159 11
imp 2158 2160
imp 1757 2161
all 2162
spec 1768 111 1769
spec 2163 1560 2164
spec 2157 1984 2165
mp 1750 2166 1827
+ 427 1991
= 0 2168
= 2168 0
+ 1 111
spec 6 111 263
+ 1 1983
+ 1 1991
= 2174 5
= 1991 0
+ 1 1982
+ 1 1990
= 2178 5
= 1990 0
+ 1 1981
+ 1 1989
= 2182 5
= 1989 0
+ 1 1980
+ 1 1988
= 2186 5
= 1988 0
+ 111 1
add0 111
law 2190
= 1988 2
spec 56 111 263
refl 1980
law 2194
subst 2192 417 111 2193 2195
subst 2188 2189 111 2191 2196
refl 2185
law 2198
subst 2187 1980 111 2197 2199
+ 0 1988
= 1989 2201
refl 1981
law 2203
subst 2202 433 1 1938 2204
subst 2184 2185 2171 2200 2205
subst 2184 2171 111 2172 2206
refl 2181
law 2208
subst 2183 1981 111 2207 2209
+ 0 1989
= 1990 2211
refl 1982
law 2213
subst 2212 199 1 1877 2214
subst 2180 2181 2171 2210 2215
subst 2180 2171 111 2172 2216
refl 2177
law 2218
subst 2179 1982 111 2217 2219
+ 0 1990
= 1991 2221
refl 1983
law 2223
subst 2222 427 1 1888 2224
subst 2176 2177 2171 2220 2225
subst 2176 2171 111 2172 2226
refl 2173
law 2228
subst 2175 1983 111 2227 2229
+ 0 1991
= 2168 2231
refl 1984
law 2233
subst 2232 51 1 1899 2234
subst 2170 2173 2171 2230 2235
subst 2170 2171 111 2172 2236
subst 2169 1984 111 2237 2234
mp 2154 2167 2238
subst 1979 1985 1035 2153 2239
spec 197 111 263
subst 1293 1557 1035 2240 2241
mp 1289 1978 2242
subst 1026 1036 799 1288 2243
mp 1003 1025 2244
+ 414 811
= 0 2246
= 2246 0
add0 0
law 2249
+ 0 803
+ 8 811
= 2252 11
= 811 0
+ 1 802
+ 1 810
= 2256 5
= 810 0
+ 1 801
+ 1 809
= 2260 5
refl 2259
law 2262
subst 2261 801 1 1943 2263
= 810 1947
refl 802
law 2266
subst 2265 199 1 1877 2267
subst 2258 2259 863 2264 2268
subst 2258 863 1 1854 2269
refl 2255
law 2271
subst 2257 802 1 2270 2272
+ 0 810
= 811 2274
refl 803
law 2276
subst 2275 427 1 1888 2277
subst 2254 2255 863 2273 2278
subst 2254 863 1 1854 2279
refl 2251
law 2281
subst 2253 803 1 2280 2282
+ 0 811
= 2246 2284
spec 56 0 263
refl 804
law 2287
subst 2285 55 0 2286 2288
subst 2248 2251 2 2283 2289
subst 2248 2 0 2250 2290
subst 2247 804 0 2291 2288
mp 1002 2245 2292
subst 798 805 432 1001 2293
mp 770 797 2294
+ 54 8
= 1763 0
+ 414 802
+ 51 2298
+ 1560 2299
+ 1559 2298
= 2301 438
+ 415 810
+ 1568 2303
= 2304 454
+ 51 2303
+ 1574 2306
= 2307 462
imp 2305 2308
imp 864 2309
+ 416 822
+ 1580 2311
= 2312 8
+ 51 2311
+ 1586 2314
= 2315 876
imp 2313 2316
imp 864 2317
all 2318
+ 417 835
+ 1593 2320
= 2321 8
+ 51 2320
+ 1599 2323
= 2324 217
imp 2322 2325
imp 881 2326
all 2327
all 2328
spec 1619 2298 1620
spec 2329 1 2330
spec 2319 438 2331
spec 2310 0 2332
mp 864 2333 912
+ 437 802
= 2335 437
+ 453 810
= 2337 453
+ 55 810
+ 1630 2339
= 2340 561
imp 2338 2341
imp 557 2342
+ 476 822
= 2344 8
+ 55 822
+ 1638 2346
= 2347 483
imp 2345 2348
imp 557 2349
all 2350
+ 497 835
= 2352 8
+ 55 835
+ 1647 2354
= 2355 217
imp 2353 2356
imp 576 2357
all 2358
all 2359
+ 1657 590
= 2361 217
imp 1656 2362
imp 576 2363
all 2364
all 2365
all 2366
spec 606 437 619
spec 2367 802 2368
spec 2360 54 2369
spec 2351 437 2370
spec 2343 8 2371
mp 557 2372 625
+ 436 801
= 2374 436
+ 452 809
= 2376 452
+ 632 918
= 2378 632
imp 2377 2379
imp 864 2380
+ 475 821
= 2382 8
+ 641 925
= 2384 876
imp 2383 2385
imp 864 2386
all 2387
+ 496 834
= 2389 8
+ 650 933
= 2391 217
imp 2390 2392
imp 881 2393
all 2394
all 2395
spec 1706 801 1707
spec 2396 1 2397
spec 2388 436 2398
spec 2381 20 2399
mp 864 2400 912
+ 678 949
= 2402 678
imp 1473 2403
imp 864 2404
+ 687 956
= 2406 876
imp 1479 2407
imp 864 2408
all 2409
+ 696 964
= 2411 217
imp 1486 2412
imp 881 2413
all 2414
all 2415
spec 2123 800 2124
spec 2416 1 2417
spec 2410 435 2418
spec 2405 96 2419
mp 864 2420 912
mp 1471 2421 1525
mp 2375 2401 2422
mp 2336 2373 2423
mp 2302 2334 2424
= 8 2299
= 1763 1753
imp 187 2427
imp 1752 2428
= 1260 11
imp 1534 2430
imp 1757 2431
all 2432
spec 1768 8 1769
spec 2433 1560 2434
spec 2429 2299 2435
mp 1750 2436 1827
+ 427 2303
= 0 2438
= 2438 0
+ 1 8
spec 6 8 263
+ 1 2298
+ 1 2303
= 2444 5
= 2303 0
+ 8 1
add0 8
law 2448
+ 8 802
+ 20 810
= 2451 28
refl 2450
law 2453
subst 2452 802 1 2270 2454
= 2303 2274
spec 56 8 263
refl 2298
law 2458
subst 2456 414 8 2457 2459
subst 2446 2450 2447 2455 2460
subst 2446 2447 8 2449 2461
refl 2443
law 2463
subst 2445 2298 8 2462 2464
+ 0 2303
= 2438 2466
refl 2299
law 2468
subst 2467 51 1 1899 2469
subst 2440 2443 2441 2465 2470
subst 2440 2441 8 2442 2471
subst 2439 2299 8 2472 2469
mp 2426 2437 2473
subst 2297 2300 439 2425 2474
spec 197 8 263
subst 773 2296 439 2475 2476
mp 769 2295 2477
subst 426 440 424 768 2478
refl 404
law 2480
subst 425 404 424 2479 2481
+ 51 803
+ 424 2483
+ 423 803
= 2485 423
+ 459 811
= 2487 459
+ 51 811
+ 464 2489
= 2490 464
imp 2488 2491
imp 444 2492
+ 468 419
+ 445 2494
+ 417 2495
+ 416 2496
+ 2497 823
= 2498 8
+ 55 2497
+ 51 823
+ 2500 2501
= 2502 483
imp 2499 2503
imp 444 2504
all 2505
+ 489 419
+ 468 2507
+ 445 2508
+ 417 2509
+ 2510 836
= 2511 8
+ 55 2510
+ 51 836
+ 2513 2514
= 2515 217
imp 2512 2516
imp 488 2517
all 2518
all 2519
+ 509 419
+ 489 2521
+ 468 2522
+ 445 2523
+ 2524 96
= 2525 8
+ 55 2524
+ 2527 517
= 2528 217
imp 2526 2529
imp 488 2530
all 2531
all 2532
all 2533
spec 533 423 546
spec 2534 803 2535
spec 2520 54 2536
spec 2506 423 2537
spec 2493 0 2538
mp 444 2539 552
+ 422 802
= 2541 422
+ 458 810
= 2543 458
+ 563 867
= 2545 563
imp 2544 2546
imp 444 2547
+ 2496 822
= 2549 8
+ 55 2496
+ 2551 874
= 2552 483
imp 2550 2553
imp 444 2554
all 2555
+ 2509 835
= 2557 8
+ 55 2509
+ 2559 884
= 2560 217
imp 2558 2561
imp 488 2562
all 2563
all 2564
+ 2523 96
= 2566 8
+ 55 2523
+ 2568 517
= 2569 217
imp 2567 2570
imp 488 2571
all 2572
all 2573
all 2574
spec 533 422 546
spec 2575 802 2576
spec 2565 54 2577
spec 2556 422 2578
spec 2548 8 2579
mp 444 2580 552
+ 421 801
= 2582 421
+ 457 809
= 2584 457
+ 634 918
= 2586 634
imp 2585 2587
imp 444 2588
+ 2495 821
= 2590 8
+ 55 2495
+ 2592 925
= 2593 483
imp 2591 2594
imp 444 2595
all 2596
+ 2508 834
= 2598 8
+ 55 2508
+ 2600 933
= 2601 217
imp 2599 2602
imp 488 2603
all 2604
all 2605
+ 2522 96
= 2607 8
+ 55 2522
+ 2609 517
= 2610 217
imp 2608 2611
imp 488 2612
all 2613
all 2614
all 2615
spec 533 421 546
spec 2616 801 2617
spec 2606 54 2618
spec 2597 421 2619
spec 2589 20 2620
mp 444 2621 552
+ 420 800
= 2623 420
+ 456 808
= 2625 456
+ 680 949
= 2627 680
imp 2626 2628
imp 444 2629
+ 2494 820
= 2631 8
+ 55 2494
+ 2633 956
= 2634 483
imp 2632 2635
imp 444 2636
all 2637
+ 2507 833
= 2639 8
+ 55 2507
+ 2641 964
= 2642 217
imp 2640 2643
imp 488 2644
all 2645
all 2646
+ 2521 96
= 2648 8
+ 55 2521
+ 2650 517
= 2651 217
imp 2649 2652
imp 488 2653
all 2654
all 2655
all 2656
spec 533 420 546
spec 2657 800 2658
spec 2647 54 2659
spec 2638 420 2660
spec 2630 96 2661
mp 444 2662 552
+ 419 1
= 2664 419
+ 724 977
= 2666 724
imp 2665 2667
imp 444 2668
= 2664 8
= 2666 483
imp 2670 2671
imp 444 2672
all 2673
= 2666 217
imp 2670 2675
imp 488 2676
all 2677
all 2678
+ 419 96
= 2680 8
+ 724 517
= 2682 217
imp 2681 2683
imp 488 2684
all 2685
all 2686
all 2687
spec 533 419 546
spec 2688 1 2689
spec 2679 54 2690
spec 2674 419 2691
spec 2669 111 2692
mp 444 2693 552
spec 3 419 263
mp 2665 2694 2695
mp 2624 2663 2696
mp 2583 2622 2697
mp 2542 2581 2698
mp 2486 2540 2699
= 1 2483
= 405 424
+ 414 459
= 335 2703
= 1 0
+ 2703 0
= 412 2706
imp 2705 2707
imp 2704 2708
= 363 8
+ 363 1
= 2711 11
imp 2705 2712
imp 2710 2713
all 2714
= 388 8
+ 388 20
= 2717 11
imp 187 2718
imp 2716 2719
all 2720
all 2721
spec 194 405 263
spec 2722 1 2723
spec 2715 424 2724
spec 2709 2483 2725
= 335 0
+ 54 344
+ 54 334
= 2729 0
+ 414 430
+ 55 2731
+ 1560 2732
+ 1559 2731
= 2734 423
+ 415 448
+ 1568 2736
= 2737 459
+ 55 2736
+ 1574 2739
= 2740 464
imp 2738 2741
imp 557 2742
+ 416 471
+ 1580 2744
= 2745 8
+ 55 2744
+ 1586 2747
= 2748 483
imp 2746 2749
imp 557 2750
all 2751
+ 417 492
+ 1593 2753
= 2754 8
+ 55 2753
+ 1599 2756
= 2757 217
imp 2755 2758
imp 576 2759
all 2760
all 2761
+ 1612 590
= 2763 217
imp 1611 2764
imp 576 2765
all 2766
all 2767
all 2768
spec 606 1559 619
spec 2769 2731 2770
spec 2762 54 2771
spec 2752 423 2772
spec 2743 0 2773
mp 557 2774 625
+ 437 430
= 2776 422
+ 453 448
= 2778 458
+ 55 448
+ 1630 2780
= 2781 563
imp 2779 2782
imp 557 2783
+ 476 471
= 2785 8
+ 55 471
+ 1638 2787
= 2788 483
imp 2786 2789
imp 557 2790
all 2791
+ 497 492
= 2793 8
+ 55 492
+ 1647 2795
= 2796 217
imp 2794 2797
imp 576 2798
all 2799
all 2800
spec 2367 430 2368
spec 2801 54 2802
spec 2792 422 2803
spec 2784 8 2804
mp 557 2805 625
+ 436 429
= 2807 421
+ 452 447
= 2809 457
+ 632 631
= 2811 634
imp 2810 2812
imp 557 2813
+ 475 470
= 2815 8
+ 641 640
= 2817 483
imp 2816 2818
imp 557 2819
all 2820
+ 496 491
= 2822 8
+ 650 649
= 2824 217
imp 2823 2825
imp 576 2826
all 2827
all 2828
+ 1699 590
= 2830 217
imp 1698 2831
imp 576 2832
all 2833
all 2834
all 2835
spec 606 436 619
spec 2836 429 2837
spec 2829 54 2838
spec 2821 421 2839
spec 2814 20 2840
mp 557 2841 625
+ 435 428
= 2843 420
+ 451 446
= 2845 456
+ 678 677
= 2847 680
imp 2846 2848
imp 557 2849
+ 474 469
= 2851 8
+ 687 686
= 2853 483
imp 2852 2854
imp 557 2855
all 2856
+ 495 490
= 2858 8
+ 696 695
= 2860 217
imp 2859 2861
imp 576 2862
all 2863
all 2864
spec 1738 428 1739
spec 2865 54 2866
spec 2857 420 2867
spec 2850 96 2868
mp 557 2869 625
+ 54 418
= 2871 419
+ 722 721
= 2873 724
imp 2872 2874
imp 557 2875
= 2871 8
= 2873 483
imp 2877 2878
imp 557 2879
all 2880
= 2873 217
imp 2877 2882
imp 576 2883
all 2884
all 2885
spec 1268 418 1269
spec 2886 54 2887
spec 2881 419 2888
spec 2876 111 2889
mp 557 2890 625
= 2871 0
+ 0 54
= 196 2893
spec 18 54 263
spec 2894 418 2895
subst 2892 719 419 763 2896
mp 2872 2891 2897
mp 2844 2870 2898
mp 2808 2842 2899
mp 2777 2806 2900
mp 2735 2775 2901
= 344 2732
= 334 0
= 2729 1753
imp 2904 2905
imp 1752 2906
= 362 0
+ 54 362
= 2909 11
imp 2908 2910
imp 1757 2911
all 2912
spec 1768 344 1769
spec 2913 1560 2914
spec 2907 2732 2915
mp 1750 2916 1827
+ 51 2731
+ 2918 804
+ 2731 803
= 2920 2731
+ 2736 811
= 2922 2736
+ 51 2736
+ 2924 815
= 2925 2739
imp 2923 2926
imp 557 2927
+ 2744 823
= 2929 8
+ 51 2744
+ 2931 827
= 2932 483
imp 2930 2933
imp 557 2934
all 2935
+ 2753 836
= 2937 8
+ 51 2753
+ 2939 840
= 2940 217
imp 2938 2941
imp 576 2942
all 2943
all 2944
+ 445 512
+ 2946 96
= 2947 8
+ 51 2946
+ 2949 590
= 2950 217
imp 2948 2951
imp 576 2952
all 2953
all 2954
all 2955
spec 606 2731 619
spec 2956 803 2957
spec 2945 54 2958
spec 2936 2731 2959
spec 2928 0 2960
mp 557 2961 625
+ 2780 867
= 2963 2780
imp 866 2964
imp 444 2965
+ 2787 874
= 2967 483
imp 873 2968
imp 444 2969
all 2970
+ 2795 884
= 2972 217
imp 883 2973
imp 488 2974
all 2975
all 2976
+ 55 512
+ 2978 517
= 2979 217
imp 588 2980
imp 488 2981
all 2982
all 2983
all 2984
spec 533 430 546
spec 2985 802 2986
spec 2977 54 2987
spec 2971 430 2988
spec 2966 8 2989
mp 444 2990 552
mp 862 2991 999
mp 2921 2962 2992
= 343 2918
+ 427 2736
= 333 2995
+ 2995 0
= 334 2997
imp 88 2998
imp 2996 2999
= 361 8
= 362 11
imp 187 3002
imp 3001 3003
all 3004
= 386 8
+ 386 20
= 3007 11
imp 187 3008
imp 3006 3009
all 3010
all 3011
spec 194 343 263
spec 3012 0 3013
spec 3005 2918 3014
spec 3000 804 3015
= 333 0
+ 415 1032
+ 414 3018
+ 51 3019
+ 3020 1318
+ 3019 1317
= 3022 2731
+ 416 1043
+ 415 3024
+ 3025 1326
= 3026 2736
+ 51 3025
+ 3028 1331
= 3029 2924
imp 3027 3030
imp 864 3031
+ 417 1058
+ 416 3033
+ 3034 1338
= 3035 8
+ 51 3034
+ 3037 1343
= 3038 876
imp 3036 3039
imp 864 3040
all 3041
+ 445 1074
+ 417 3043
+ 3044 1351
= 3045 8
+ 51 3044
+ 3047 1356
= 3048 217
imp 3046 3049
imp 881 3050
all 3051
all 3052
+ 509 54
+ 494 3054
+ 468 3055
+ 445 3056
+ 3057 96
= 3058 8
+ 51 3057
+ 3060 517
= 3061 217
imp 3059 3062
imp 881 3063
all 3064
all 3065
all 3066
spec 905 3019 906
spec 3067 1317 3068
spec 3053 1 3069
spec 3042 2731 3070
spec 3032 0 3071
mp 864 3072 912
+ 3018 1316
= 3074 430
+ 3024 1325
= 3076 448
+ 55 3024
+ 3078 1386
= 3079 2780
imp 3077 3080
imp 444 3081
+ 3033 1337
= 3083 8
+ 55 3033
+ 3085 1394
= 3086 483
imp 3084 3087
imp 444 3088
all 3089
+ 3043 1350
= 3091 8
+ 55 3043
+ 3093 1403
= 3094 217
imp 3092 3095
imp 488 3096
all 3097
all 3098
+ 3056 96
= 3100 8
+ 55 3056
+ 3102 517
= 3103 217
imp 3101 3104
imp 488 3105
all 3106
all 3107
all 3108
spec 533 3018 546
spec 3109 1316 3110
spec 3099 54 3111
spec 3090 430 3112
spec 3082 8 3113
mp 444 3114 552
+ 1032 1027
= 3116 429
+ 1043 1039
= 3118 447
+ 55 1043
+ 3120 1431
= 3121 631
imp 3119 3122
imp 444 3123
+ 1058 1054
= 3125 8
+ 55 1058
+ 3127 1439
= 3128 483
imp 3126 3129
imp 444 3130
all 3131
+ 1074 1070
= 3133 8
+ 55 1074
+ 3135 1448
= 3136 217
imp 3134 3137
imp 488 3138
all 3139
all 3140
+ 3055 96
= 3142 8
+ 55 3055
+ 3144 517
= 3145 217
imp 3143 3146
imp 488 3147
all 3148
all 3149
all 3150
spec 533 1032 546
spec 3151 1027 3152
spec 3141 54 3153
spec 3132 429 3154
spec 3124 20 3155
mp 444 3156 552
+ 1031 435
= 3158 428
+ 1042 451
= 3160 446
+ 1203 1202
= 3162 677
imp 3161 3163
imp 557 3164
+ 1057 474
= 3166 8
+ 1211 1210
= 3168 483
imp 3167 3169
imp 557 3170
all 3171
+ 1073 495
= 3173 8
+ 1220 1219
= 3175 217
imp 3174 3176
imp 576 3177
all 3178
all 3179
+ 3054 96
= 3181 8
+ 51 3054
+ 3183 590
= 3184 217
imp 3182 3185
imp 576 3186
all 3187
all 3188
all 3189
spec 606 1031 619
spec 3190 435 3191
spec 3180 54 3192
spec 3172 428 3193
spec 3165 96 3194
mp 557 3195 625
+ 1245 722
= 3197 721
imp 1244 3198
imp 444 3199
= 3197 483
imp 1250 3201
imp 444 3202
all 3203
= 3197 217
imp 1250 3205
imp 488 3206
all 3207
all 3208
+ 1245 517
= 3210 217
imp 1261 3211
imp 488 3212
all 3213
all 3214
all 3215
spec 533 54 546
spec 3216 54 3217
spec 3209 54 3218
spec 3204 418 3219
spec 3200 111 3220
mp 444 3221 552
mp 1244 3222 1283
mp 3159 3196 3223
mp 3117 3157 3224
mp 3075 3115 3225
mp 3023 3073 3226
= 342 3020
+ 427 3025
= 332 3229
+ 3229 0
= 333 3231
imp 1556 3232
imp 3230 3233
= 360 8
= 361 11
imp 1293 3236
imp 3235 3237
all 3238
= 385 8
+ 385 20
= 3241 11
imp 187 3242
imp 3240 3243
all 3244
all 3245
spec 194 342 263
spec 3246 258 3247
spec 3239 3020 3248
spec 3234 1318 3249
= 332 0
+ 414 1033
+ 51 3252
+ 3253 1321
+ 3252 1320
= 3255 3019
+ 415 1044
+ 3257 1328
= 3258 3025
+ 51 3257
+ 3260 1332
= 3261 3028
imp 3259 3262
imp 864 3263
+ 416 1059
+ 3265 1340
= 3266 8
+ 51 3265
+ 3268 1344
= 3269 876
imp 3267 3270
imp 864 3271
all 3272
+ 417 1075
+ 3274 1353
= 3275 8
+ 51 3274
+ 3277 1357
= 3278 217
imp 3276 3279
imp 881 3280
all 3281
all 3282
+ 473 3055
+ 445 3284
+ 3285 96
= 3286 8
+ 51 3285
+ 3288 517
= 3289 217
imp 3287 3290
imp 881 3291
all 3292
all 3293
all 3294
spec 905 3252 906
spec 3295 1320 3296
spec 3283 1 3297
spec 3273 3019 3298
spec 3264 0 3299
mp 864 3300 912
+ 1033 1319
= 3302 3018
+ 1044 1327
= 3304 3024
+ 55 1044
+ 3306 1387
= 3307 3078
imp 3305 3308
imp 444 3309
+ 1059 1339
= 3311 8
+ 55 1059
+ 3313 1395
= 3314 483
imp 3312 3315
imp 444 3316
all 3317
+ 1075 1352
= 3319 8
+ 55 1075
+ 3321 1404
= 3322 217
imp 3320 3323
imp 488 3324
all 3325
all 3326
+ 3284 96
= 3328 8
+ 55 3284
+ 3330 517
= 3331 217
imp 3329 3332
imp 488 3333
all 3334
all 3335
all 3336
spec 533 1033 546
spec 3337 1319 3338
spec 3327 54 3339
spec 3318 3018 3340
spec 3310 8 3341
mp 444 3342 552
+ 1032 801
= 3344 1032
+ 1043 809
= 3346 1043
+ 1158 1432
= 3348 3120
imp 3347 3349
imp 557 3350
+ 1058 821
= 3352 8
+ 1166 1440
= 3354 483
imp 3353 3355
imp 557 3356
all 3357
+ 1074 834
= 3359 8
+ 1175 1449
= 3361 217
imp 3360 3362
imp 576 3363
all 3364
all 3365
+ 51 3055
+ 3367 590
= 3368 217
imp 3143 3369
imp 576 3370
all 3371
all 3372
all 3373
spec 606 1032 619
spec 3374 801 3375
spec 3366 54 3376
spec 3358 1032 3377
spec 3351 20 3378
mp 557 3379 625
+ 1031 800
= 3381 1031
+ 1042 808
= 3383 1042
+ 1203 949
= 3385 1203
imp 3384 3386
imp 864 3387
+ 1057 820
= 3389 8
+ 1211 956
= 3391 876
imp 3390 3392
imp 864 3393
all 3394
+ 1073 833
= 3396 8
+ 1220 964
= 3398 217
imp 3397 3399
imp 881 3400
all 3401
all 3402
+ 3183 517
= 3404 217
imp 3182 3405
imp 881 3406
all 3407
all 3408
all 3409
spec 905 1031 906
spec 3410 800 3411
spec 3403 1 3412
spec 3395 1031 3413
spec 3388 96 3414
mp 864 3415 912
+ 1245 977
= 3417 1245
imp 444 3418
imp 444 3419
= 3417 483
imp 1502 3421
imp 444 3422
all 3423
= 3417 217
imp 1502 3425
imp 488 3426
all 3427
all 3428
spec 3216 1 3217
spec 3429 54 3430
spec 3424 54 3431
spec 3420 111 3432
mp 444 3433 552
mp 444 3434 552
mp 3382 3416 3435
mp 3345 3380 3436
mp 3303 3343 3437
mp 3256 3301 3438
= 341 3253
+ 427 3257
= 331 3441
+ 3441 0
= 332 3443
imp 1534 3444
imp 3442 3445
= 359 8
= 360 11
imp 1540 3448
imp 3447 3449
all 3450
= 384 8
+ 384 20
= 3453 11
imp 187 3454
imp 3452 3455
all 3456
all 3457
spec 194 341 263
spec 3458 20 3459
spec 3451 3253 3460
spec 3446 1321 3461
= 331 0
+ 1984 439
+ 1983 438
= 3465 3252
+ 1991 454
= 3467 3257
+ 1994 462
= 3469 3260
imp 3468 3470
imp 864 3471
+ 2002 477
= 3473 8
+ 2005 481
= 3475 876
imp 3474 3476
imp 864 3477
all 3478
+ 2014 498
= 3480 8
+ 2017 502
= 3482 217
imp 3481 3483
imp 881 3484
all 3485
all 3486
+ 509 1
+ 494 3488
+ 473 3489
+ 450 3490
+ 3491 96
= 3492 8
+ 51 3491
+ 3494 517
= 3495 217
imp 3493 3496
imp 881 3497
all 3498
all 3499
all 3500
spec 905 1983 906
spec 3501 438 3502
spec 3487 1 3503
spec 3479 3252 3504
spec 3472 0 3505
mp 864 3506 912
+ 1982 437
= 3508 1033
+ 1990 453
= 3510 1044
+ 2033 561
= 3512 3306
imp 3511 3513
imp 557 3514
+ 2001 476
= 3516 8
+ 2040 570
= 3518 483
imp 3517 3519
imp 557 3520
all 3521
+ 2013 497
= 3523 8
+ 2048 580
= 3525 217
imp 3524 3526
imp 576 3527
all 3528
all 3529
+ 3490 96
= 3531 8
+ 51 3490
+ 3533 590
= 3534 217
imp 3532 3535
imp 576 3536
all 3537
all 3538
all 3539
spec 606 1982 619
spec 3540 437 3541
spec 3530 54 3542
spec 3522 1033 3543
spec 3515 8 3544
mp 557 3545 625
+ 1981 436
= 3547 1032
+ 1989 452
= 3549 1043
+ 2064 632
= 3551 1158
imp 3550 3552
imp 864 3553
+ 2000 475
= 3555 8
+ 2071 641
= 3557 876
imp 3556 3558
imp 864 3559
all 3560
+ 2012 496
= 3562 8
+ 2079 650
= 3564 217
imp 3563 3565
imp 881 3566
all 3567
all 3568
+ 3489 96
= 3570 8
+ 51 3489
+ 3572 517
= 3573 217
imp 3571 3574
imp 881 3575
all 3576
all 3577
all 3578
spec 905 1981 906
spec 3579 436 3580
spec 3569 1 3581
spec 3561 1032 3582
spec 3554 20 3583
mp 864 3584 912
+ 1980 435
= 3586 1031
+ 1988 451
= 3588 1042
+ 2095 678
= 3590 1203
imp 3589 3591
imp 864 3592
+ 1999 474
= 3594 8
+ 2102 687
= 3596 876
imp 3595 3597
imp 864 3598
all 3599
+ 2011 495
= 3601 8
+ 2110 696
= 3603 217
imp 3602 3604
imp 881 3605
all 3606
all 3607
+ 3488 96
= 3609 8
+ 51 3488
+ 3611 517
= 3612 217
imp 3610 3613
imp 881 3614
all 3615
all 3616
all 3617
spec 905 1980 906
spec 3618 435 3619
spec 3608 1 3620
spec 3600 1031 3621
spec 3593 96 3622
mp 864 3623 912
+ 2130 722
= 3625 1245
imp 557 3626
imp 444 3627
= 556 8
= 3625 483
imp 3629 3630
imp 444 3631
all 3632
= 3625 217
imp 3629 3634
imp 488 3635
all 3636
all 3637
= 1832 8
+ 2130 517
= 3640 217
imp 3639 3641
imp 488 3642
all 3643
all 3644
all 3645
spec 533 1 546
spec 3646 54 3647
spec 3638 54 3648
spec 3633 54 3649
spec 3628 111 3650
mp 444 3651 552
mp 557 3652 625
mp 3587 3624 3653
mp 3548 3585 3654
mp 3509 3546 3655
mp 3466 3507 3656
= 207 2168
+ 2168 0
= 331 3659
imp 773 3660
imp 3658 3661
= 206 8
= 359 11
imp 779 3664
imp 3663 3665
all 3666
= 230 8
+ 230 20
= 3669 11
imp 187 3670
imp 3668 3671
all 3672
all 3673
spec 194 111 263
spec 3674 9 3675
spec 3667 1984 3676
spec 3662 439 3677
mp 2154 3678 2238
mp 769 3679 2477
subst 3463 3464 3253 3657 3680
mp 3440 3462 3681
mp 1530 3682 1975
subst 3251 3254 3020 3439 3683
mp 3228 3250 3684
mp 1531 3685 1909
subst 3017 3021 2918 3227 3686
mp 2994 3016 3687
mp 1002 3688 2292
subst 2904 2919 2732 2993 3689
mp 2903 2917 3690
subst 2730 2733 424 2902 3691
spec 197 344 263
subst 2727 2728 424 3692 3693
mp 2702 2726 3694
= 1 803
= 1 1775
imp 2705 3697
spec 203 1 1778
spec 3698 803 3699
= 1 802
= 1 200
imp 2705 3702
spec 1787 1 1788
spec 3703 802 3704
= 1 801
= 1 1784
imp 2705 3707
spec 1797 1 1798
spec 3708 801 3709
= 1 800
= 1 1794
imp 2705 3712
spec 1807 1 1808
spec 3713 800 3714
= 1 1
= 1 1804
imp 2705 3717
spec 1817 1 1818
spec 3718 1 3719
refl 1
law 3721
mp 3716 3720 3722
mp 3711 3715 3723
mp 3706 3710 3724
mp 3701 3705 3725
mp 3696 3700 3726
mp 2701 3695 3727
subst 413 2484 424 2700 3728
subst 413 424 404 2482 3729
mp 410 411 3730
intro 3731
mp 358 408 3732
+ 348 0
= 3734 333
imp 3735 83
all 3736
imp 3737 83
+ 367 0
= 3739 361
imp 3740 83
all 3741
imp 3742 83
+ 361 8
= 373 3744
imp 3745 83
all 3746
imp 3747 83
imp 322 3748
imp 3743 3749
+ 786 0
= 3751 386
imp 3752 83
all 3753
imp 3754 83
+ 788 0
+ 386 8
= 3756 3757
imp 3758 83
all 3759
imp 3760 83
imp 92 3761
imp 3755 3762
all 3763
+ 277 206
+ 3765 287
+ 3766 111
+ 3767 0
= 3768 96
imp 3769 83
all 3770
imp 3771 83
+ 3767 20
+ 3773 0
= 3774 119
imp 3775 83
all 3776
imp 3777 83
imp 92 3778
imp 3772 3779
all 3780
all 3781
spec 128 403 263
spec 3782 343 3783
spec 3764 9 3784
spec 3750 0 3785
= 11 245
imp 3787 83
all 3788
imp 3789 83
+ 347 0
= 3791 332
imp 3792 83
all 3793
imp 3794 83
+ 366 0
= 3796 360
imp 3797 83
all 3798
imp 3799 83
+ 360 8
= 3739 3801
imp 3802 83
all 3803
imp 3804 83
imp 92 3805
imp 3800 3806
+ 785 0
= 3808 385
imp 3809 83
all 3810
imp 3811 83
+ 1016 0
+ 385 8
= 3813 3814
imp 3815 83
all 3816
imp 3817 83
imp 92 3818
imp 3812 3819
all 3820
+ 3766 0
= 3822 96
imp 3823 83
all 3824
imp 3825 83
+ 3766 20
+ 3827 0
= 3828 119
imp 3829 83
all 3830
imp 3831 83
imp 92 3832
imp 3826 3833
all 3834
all 3835
spec 128 402 263
spec 3836 342 3837
spec 3821 0 3838
spec 3807 258 3839
+ 242 0
= 3841 96
imp 3842 83
all 3843
imp 3844 83
+ 346 0
= 3846 331
imp 3847 83
all 3848
imp 3849 83
+ 365 0
= 3851 359
imp 3852 83
all 3853
imp 3854 83
= 229 8
imp 3856 83
all 3857
imp 3858 83
+ 359 8
= 3796 3860
imp 3861 83
all 3862
imp 3863 83
imp 3859 3864
imp 3855 3865
+ 784 0
= 3867 384
imp 3868 83
all 3869
imp 3870 83
+ 1305 0
+ 384 8
= 3872 3873
imp 3874 83
all 3875
imp 3876 83
imp 92 3877
imp 3871 3878
all 3879
+ 3765 0
= 3881 96
imp 3882 83
all 3883
imp 3884 83
+ 3765 20
+ 3886 0
= 3887 119
imp 3888 83
all 3889
imp 3890 83
imp 92 3891
imp 3885 3892
all 3893
all 3894
spec 128 401 263
spec 3895 341 3896
spec 3880 245 3897
spec 3866 20 3898
= 97 130
imp 3900 83
all 3901
imp 3902 83
= 3841 206
imp 3904 83
all 3905
imp 3906 83
= 112 8
imp 3908 83
all 3909
imp 3910 83
+ 206 8
= 3851 3912
imp 3913 83
all 3914
imp 3915 83
imp 3911 3916
imp 3907 3917
+ 1546 0
+ 230 8
= 3919 3920
imp 3921 83
all 3922
imp 3923 83
imp 92 3924
imp 234 3925
all 3926
+ 277 0
= 3928 96
imp 3929 83
all 3930
imp 3931 83
+ 277 20
+ 3933 0
= 3934 119
imp 3935 83
all 3936
imp 3937 83
imp 92 3938
imp 3932 3939
all 3940
all 3941
spec 128 258 263
spec 3942 111 3943
spec 3927 20 3944
spec 3918 9 3945
= 3841 8
imp 3947 83
all 3948
imp 3949 83
imp 1556 3950
spec 94 258 263
spec 3951 111 3952
mp 307 3953 263
mp 250 3946 3954
= 20 9
imp 1534 3911
spec 94 20 263
spec 3957 9 3958
= 0 130
refl 9
law 3961
subst 3960 9 20 263 3962
mp 3956 3959 3963
mp 3903 3955 3964
mp 3850 3899 3965
= 245 20
imp 1293 3859
spec 94 245 263
spec 3968 20 3969
refl 20
law 3971
subst 251 20 245 263 3972
mp 3967 3970 3973
mp 3845 3966 3974
mp 3795 3840 3975
spec 94 0 263
spec 93 258 3977
mp 259 3978 263
mp 3790 3976 3979
mp 3738 3786 3980
mp 166 3981 263
mp 354 3733 3982
mp 340 345 3983
intro 3984
mp 182 330 3985
mp 158 317 3986
imp 178 83
spec 184 0 263
spec 183 8 3989
+ 348 20
s 3991
+ 3992 0
= 3993 3991
imp 3994 83
all 3995
imp 3996 83
+ 403 8
spec 143 3998 263
+ 333 9
+ 4000 0
= 4001 3991
imp 4002 83
all 4003
imp 4004 83
= 3993 4000
imp 4006 83
all 4007
imp 4008 83
+ 367 96
s 4010
+ 4011 0
+ 361 130
= 4012 4013
imp 4014 83
all 4015
imp 4016 83
+ 4013 0
= 4018 8
imp 4019 83
all 4020
imp 4021 83
= 4012 8
imp 4023 83
all 4024
imp 4025 83
imp 4022 4026
imp 4017 4027
+ 786 111
s 4029
+ 4030 0
= 4031 20
imp 4032 83
all 4033
imp 4034 83
= 4031 8
imp 4036 83
all 4037
imp 4038 83
imp 92 4039
imp 4035 4040
all 4041
+ 343 147
s 3998
spec 109 4044 263
spec 4042 4043 4045
spec 4028 3998 4046
+ 4044 1
= 4048 4043
spec 4007 1 263
+ 3992 1
= 4051 0
= 0 4000
= 4000 0
+ 55 1559
+ 2918 4055
+ 2731 1559
= 4057 423
+ 2736 1568
= 4059 459
+ 55 1568
+ 2924 4061
= 4062 464
imp 4060 4063
imp 557 4064
+ 2744 1580
= 4066 8
+ 55 1580
+ 2931 4068
= 4069 483
imp 4067 4070
imp 557 4071
all 4072
+ 2753 1593
= 4074 8
+ 55 1593
+ 2939 4076
= 4077 217
imp 4075 4078
imp 576 4079
all 4080
all 4081
spec 2956 1559 2957
spec 4082 54 4083
spec 4073 423 4084
spec 4065 0 4085
mp 557 4086 625
+ 2780 1630
= 4088 563
imp 559 4089
imp 444 4090
+ 2787 1638
= 4092 483
imp 568 4093
imp 444 4094
all 4095
+ 2795 1647
= 4097 217
imp 578 4098
imp 488 4099
all 4100
all 4101
spec 2985 437 2986
spec 4102 54 4103
spec 4096 422 4104
spec 4091 8 4105
mp 444 4106 552
mp 555 4107 766
mp 4058 4087 4108
= 147 4055
= 9 0
= 4000 2997
imp 4111 4112
imp 2996 4113
= 4013 11
imp 773 4115
imp 3001 4116
all 4117
spec 3012 147 3013
spec 4118 2918 4119
spec 4114 4055 4120
mp 2994 4121 3687
= 2296 0
+ 1560 804
+ 1559 803
= 4125 1559
+ 1568 811
= 4127 1568
+ 1574 815
= 4129 4061
imp 4128 4130
imp 557 4131
+ 1580 823
= 4133 8
+ 1586 827
= 4135 483
imp 4134 4136
imp 557 4137
all 4138
+ 1593 836
= 4140 8
+ 1599 840
= 4142 217
imp 4141 4143
imp 576 4144
all 4145
all 4146
spec 2769 803 2770
spec 4147 54 4148
spec 4139 1559 4149
spec 4132 0 4150
mp 557 4151 625
+ 1630 867
= 4153 1630
imp 2338 4154
imp 864 4155
+ 1638 874
= 4157 876
imp 2345 4158
imp 864 4159
all 4160
+ 1647 884
= 4162 217
imp 2353 4163
imp 881 4164
all 4165
all 4166
spec 1664 802 1665
spec 4167 1 4168
spec 4161 437 4169
spec 4156 8 4170
mp 864 4171 912
mp 2336 4172 2423
mp 4126 4152 4173
= 2296 1753
imp 88 4175
imp 1752 4176
spec 1768 0 1769
spec 1767 1560 4178
spec 4177 804 4179
mp 1750 4180 1827
mp 1002 4181 2292
subst 4123 4124 4055 4174 4182
spec 197 0 263
subst 4111 196 4055 4183 4184
mp 4110 4122 4185
subst 4054 4056 424 4109 4186
refl 4043
law 4188
subst 4053 4043 424 4187 4189
= 4044 424
= 3992 2703
= 4051 2706
imp 2705 4193
imp 4192 4194
= 4011 8
+ 4011 1
= 4197 11
imp 2705 4198
imp 4196 4199
all 4200
= 4030 8
+ 4030 20
= 4203 11
imp 187 4204
imp 4202 4205
all 4206
all 4207
spec 194 4044 263
spec 4208 1 4209
spec 4201 424 4210
spec 4195 2483 4211
= 3992 0
+ 54 3998
+ 54 3991
= 4215 0
= 3998 2732
= 3991 0
= 4215 1753
imp 4218 4219
imp 1752 4220
= 4010 0
+ 54 4010
= 4223 11
imp 4222 4224
imp 1757 4225
all 4226
spec 1768 3998 1769
spec 4227 1560 4228
spec 4221 2732 4229
mp 1750 4230 1827
+ 432 2299
+ 431 2298
= 4233 2731
+ 449 2303
= 4235 2736
+ 461 2306
= 4237 2739
imp 4236 4238
imp 444 4239
+ 472 2311
= 4241 8
+ 480 2314
= 4243 483
imp 4242 4244
imp 444 4245
all 4246
+ 493 2320
= 4248 8
+ 501 2323
= 4250 217
imp 4249 4251
imp 488 4252
all 4253
all 4254
spec 524 2298 547
spec 4255 54 4256
spec 4247 2731 4257
spec 4240 0 4258
mp 444 4259 552
+ 560 2339
= 4261 2780
imp 866 4262
imp 557 4263
+ 569 2346
= 4265 483
imp 873 4266
imp 557 4267
all 4268
+ 579 2354
= 4270 217
imp 883 4271
imp 576 4272
all 4273
all 4274
spec 597 802 620
spec 4275 54 4276
spec 4269 430 4277
spec 4264 8 4278
mp 557 4279 625
mp 862 4280 999
mp 4234 4260 4281
= 3991 774
imp 187 4283
imp 772 4284
= 4010 11
imp 1534 4286
imp 778 4287
all 4288
spec 793 8 794
spec 4289 432 4290
spec 4285 2299 4291
mp 770 4292 2294
mp 2426 4293 2473
subst 4218 4232 2732 4282 4294
mp 4217 4231 4295
subst 4216 2733 424 2902 4296
spec 197 3998 263
subst 4213 4214 424 4297 4298
mp 4191 4212 4299
mp 2701 4300 3727
subst 4052 2484 424 2700 4301
subst 4052 424 4043 4190 4302
mp 4049 4050 4303
intro 4304
mp 4009 4047 4305
+ 333 0
= 4307 348
imp 4308 83
all 4309
imp 4310 83
+ 361 0
= 4312 367
imp 4313 83
all 4314
imp 4315 83
+ 367 8
= 4018 4317
imp 4318 83
all 4319
imp 4320 83
imp 166 4321
imp 4316 4322
+ 386 0
= 4324 786
imp 4325 83
all 4326
imp 4327 83
+ 3007 0
+ 786 8
= 4329 4330
imp 4331 83
all 4332
imp 4333 83
imp 92 4334
imp 4328 4335
all 4336
+ 285 242
+ 4338 206
+ 4339 277
+ 4340 0
= 4341 96
imp 4342 83
all 4343
imp 4344 83
+ 4340 20
+ 4346 0
= 4347 119
imp 4348 83
all 4349
imp 4350 83
imp 92 4351
imp 4345 4352
all 4353
all 4354
spec 128 343 263
spec 4355 403 4356
spec 4337 147 4357
spec 4323 8 4358
= 246 8
imp 4360 83
all 4361
imp 4362 83
+ 332 0
= 4364 347
imp 4365 83
all 4366
imp 4367 83
+ 360 0
= 4369 366
imp 4370 83
all 4371
imp 4372 83
+ 366 8
= 4312 4374
imp 4375 83
all 4376
imp 4377 83
imp 3950 4378
imp 4373 4379
+ 385 0
= 4381 785
imp 4382 83
all 4383
imp 4384 83
+ 3241 0
+ 785 8
= 4386 4387
imp 4388 83
all 4389
imp 4390 83
imp 92 4391
imp 4385 4392
all 4393
+ 4339 0
= 4395 96
imp 4396 83
all 4397
imp 4398 83
+ 4339 20
+ 4400 0
= 4401 119
imp 4402 83
all 4403
imp 4404 83
imp 92 4405
imp 4399 4406
all 4407
all 4408
spec 128 342 263
spec 4409 402 4410
spec 4394 258 4411
spec 4380 0 4412
= 97 242
imp 4414 83
all 4415
imp 4416 83
+ 331 0
= 4418 346
imp 4419 83
all 4420
imp 4421 83
+ 359 0
= 4423 365
imp 4424 83
all 4425
imp 4426 83
+ 365 8
= 4369 4428
imp 4429 83
all 4430
imp 4431 83
imp 3911 4432
imp 4427 4433
+ 384 0
= 4435 784
imp 4436 83
all 4437
imp 4438 83
+ 3453 0
+ 784 8
= 4440 4441
imp 4442 83
all 4443
imp 4444 83
imp 92 4445
imp 4439 4446
all 4447
+ 4338 0
= 4449 96
imp 4450 83
all 4451
imp 4452 83
+ 4338 20
+ 4454 0
= 4455 119
imp 4456 83
all 4457
imp 4458 83
imp 92 4459
imp 4453 4460
all 4461
all 4462
spec 128 341 263
spec 4463 401 4464
spec 4448 20 4465
spec 4434 245 4466
= 131 96
imp 4468 83
all 4469
imp 4470 83
= 253 245
imp 4472 83
all 4473
imp 4474 83
+ 206 0
= 4476 242
imp 4477 83
all 4478
imp 4479 83
+ 242 8
= 4423 4481
imp 4482 83
all 4483
imp 4484 83
imp 322 4485
imp 4480 4486
= 237 228
imp 4488 83
all 4489
imp 4490 83
+ 3669 0
+ 228 8
= 4492 4493
imp 4494 83
all 4495
imp 4496 83
imp 92 4497
imp 4491 4498
all 4499
+ 285 0
= 4501 96
imp 4502 83
all 4503
imp 4504 83
+ 285 20
+ 4506 0
= 4507 119
imp 4508 83
all 4509
imp 4510 83
imp 92 4511
imp 4505 4512
all 4513
all 4514
spec 128 111 263
spec 4515 258 4516
spec 4500 9 4517
spec 4487 20 4518
= 111 258
= 4476 8
imp 4521 83
all 4522
imp 4523 83
imp 1758 4524
spec 94 111 263
spec 4525 258 4526
refl 258
law 4528
subst 269 258 111 263 4529
mp 4520 4527 4530
mp 4475 4519 4531
imp 773 322
spec 94 9 263
spec 4533 20 4534
mp 264 4535 263
mp 4471 4532 4536
mp 4422 4467 4537
spec 3957 245 3958
mp 308 4539 263
mp 4417 4538 4540
mp 4368 4413 4541
spec 3951 0 3952
refl 0
law 4544
subst 262 0 258 263 4545
mp 779 4543 4546
mp 4363 4542 4547
mp 4311 4359 4548
mp 178 4549 263
mp 4005 4306 4550
mp 3997 3999 4551
intro 4552
mp 3988 3990 4553
mp 92 3987 4554
intro 4555
intro 4556
intro 4557
intro 4558
gen 4559
gen 4560
gen 4561
gen 4562
gen 4563
spec 315 207 4564
spec 306 96 4565
spec 295 20 4566
spec 284 8 4567
spec 274 0 4568
mp 265 4569 263
mp 264 4570 263
mp 243 4571 263
mp 259 4572 263
intro 4573
= 147 206
= 4501 230
imp 4576 83
all 4577
imp 4578 83
imp 4579 4524
imp 4575 4580
imp 275 4581
= 9 285
= 147 230
+ 296 0
= 4585 285
imp 4586 83
all 4587
imp 4588 83
imp 4589 92
imp 4584 4590
imp 4583 4591
all 4592
= 9 296
= 147 20
v n10
+ 4596 0
= 4597 96
imp 4598 83
all 4599
imp 4600 83
imp 4601 92
imp 4595 4602
imp 4594 4603
all 4604
all 4605
= 9 96
imp 116 92
imp 4595 4608
imp 4607 4609
all 4610
all 4611
all 4612
+ 341 96
+ 4614 20
s 4615
+ 4616 0
= 4617 4615
imp 4618 83
all 4619
imp 4620 83
+ 96 147
+ 4622 20
+ 4623 8
spec 143 4624 263
+ 130 96
+ 4626 111
+ 4627 9
+ 4628 0
= 4629 4615
imp 4630 83
all 4631
imp 4632 83
= 4617 4628
imp 4634 83
all 4635
imp 4636 83
+ 331 111
+ 4638 96
s 4639
+ 4640 0
+ 258 111
+ 4642 207
+ 4643 130
= 4641 4644
imp 4645 83
all 4646
imp 4647 83
+ 4644 0
= 4649 8
imp 4650 83
all 4651
imp 4652 83
= 4641 8
imp 4654 83
all 4655
imp 4656 83
imp 4653 4657
imp 4648 4658
+ 359 207
+ 4660 111
s 4661
+ 4662 0
= 4663 20
imp 4664 83
all 4665
imp 4666 83
= 4663 8
imp 4668 83
all 4669
imp 4670 83
imp 92 4671
imp 4667 4672
all 4673
+ 9 20
+ 4675 96
+ 4676 147
s 4624
spec 109 4678 263
spec 4674 4677 4679
spec 4659 4624 4680
+ 4678 1
= 4682 4677
spec 4635 1 263
+ 4616 1
= 4685 0
+ 416 418
+ 415 4687
+ 414 4688
+ 55 4689
= 0 4628
= 4628 0
+ 416 54
+ 415 4693
+ 414 4694
+ 51 4695
+ 433 54
+ 199 4697
+ 427 4698
+ 55 4699
+ 4696 4700
+ 4695 4699
= 4702 4689
+ 416 1031
+ 415 4704
+ 4705 437
= 4706 430
+ 51 4705
+ 55 437
+ 4708 4709
+ 55 430
= 4710 4711
imp 4707 4712
imp 557 4713
+ 417 1042
+ 416 4715
+ 4716 453
= 4717 8
+ 51 4716
+ 4719 561
= 4720 483
imp 4718 4721
imp 557 4722
all 4723
+ 445 1057
+ 417 4725
+ 4726 476
= 4727 8
+ 51 4726
+ 4729 570
= 4730 217
imp 4728 4731
imp 576 4732
all 4733
all 4734
+ 468 1073
+ 445 4736
+ 4737 96
= 4738 8
+ 51 4737
+ 4740 590
= 4741 217
imp 4739 4742
imp 576 4743
all 4744
all 4745
all 4746
spec 606 4695 619
spec 4747 4699 4748
spec 4735 54 4749
spec 4724 4689 4750
spec 4714 0 4751
mp 557 4752 625
+ 4694 4698
= 4754 4688
+ 4704 436
= 4756 429
+ 55 4704
+ 51 436
+ 4758 4759
+ 55 429
= 4760 4761
imp 4757 4762
imp 444 4763
+ 4715 452
= 4765 8
+ 55 4715
+ 4767 632
= 4768 483
imp 4766 4769
imp 444 4770
all 4771
+ 4725 475
= 4773 8
+ 55 4725
+ 4775 641
= 4776 217
imp 4774 4777
imp 488 4778
all 4779
all 4780
+ 4736 96
= 4782 8
+ 55 4736
+ 4784 517
= 4785 217
imp 4783 4786
imp 488 4787
all 4788
all 4789
all 4790
spec 533 4694 546
spec 4791 4698 4792
spec 4781 54 4793
spec 4772 4688 4794
spec 4764 8 4795
mp 444 4796 552
+ 4693 4697
= 4798 4687
+ 55 1031
+ 51 435
+ 4800 4801
+ 55 428
= 4802 4803
imp 3159 4804
imp 444 4805
= 3160 8
+ 55 1042
+ 4808 678
= 4809 483
imp 4807 4810
imp 444 4811
all 4812
+ 55 1057
+ 4814 687
= 4815 217
imp 3167 4816
imp 488 4817
all 4818
all 4819
+ 1073 96
= 4821 8
+ 55 1073
+ 4823 517
= 4824 217
imp 4822 4825
imp 488 4826
all 4827
all 4828
all 4829
spec 533 4693 546
spec 4830 4697 4831
spec 4820 54 4832
spec 4813 4687 4833
spec 4806 20 4834
mp 444 4835 552
spec 3200 96 3220
mp 444 4837 552
mp 1244 4838 1283
mp 4799 4836 4839
mp 4755 4797 4840
mp 4703 4753 4841
= 147 4700
= 4676 4696
+ 427 4705
= 4627 4845
+ 4845 0
= 4628 4847
imp 4111 4848
imp 4846 4849
= 4643 8
= 4644 11
imp 773 4852
imp 4851 4853
all 4854
+ 245 207
+ 4856 206
= 4857 8
+ 4857 20
= 4859 11
imp 187 4860
imp 4858 4861
all 4862
all 4863
spec 194 4676 263
spec 4864 147 4865
spec 4855 4696 4866
spec 4850 4700 4867
= 4627 0
+ 415 4697
+ 414 4870
+ 51 4871
+ 416 1
+ 199 4873
+ 427 4874
+ 51 4875
+ 4872 4876
+ 4871 4875
= 4878 4695
+ 1028 1982
= 4880 4705
+ 51 1028
+ 51 1982
+ 4882 4883
= 4884 4708
imp 4881 4885
imp 864 4886
+ 1040 1990
= 4888 8
+ 1112 2033
= 4890 876
imp 4889 4891
imp 864 4892
all 4893
+ 1055 2001
= 4895 8
+ 1120 2040
= 4897 217
imp 4896 4898
imp 881 4899
all 4900
all 4901
+ 1071 96
= 4903 8
+ 1129 517
= 4905 217
imp 4904 4906
imp 881 4907
all 4908
all 4909
all 4910
spec 905 4871 906
spec 4911 4875 4912
spec 4902 1 4913
spec 4894 4695 4914
spec 4887 0 4915
mp 864 4916 912
+ 4870 4874
= 4918 4694
+ 1027 1981
= 4920 4704
+ 55 1027
+ 51 1981
+ 4922 4923
= 4924 4758
imp 4921 4925
imp 444 4926
+ 1039 1989
= 4928 8
+ 1157 2064
= 4930 483
imp 4929 4931
imp 444 4932
all 4933
+ 1054 2000
= 4935 8
+ 1165 2071
= 4937 217
imp 4936 4938
imp 488 4939
all 4940
all 4941
+ 1070 96
= 4943 8
+ 1174 517
= 4945 217
imp 4944 4946
imp 488 4947
all 4948
all 4949
all 4950
spec 533 4870 546
spec 4951 4874 4952
spec 4942 54 4953
spec 4934 4694 4954
spec 4927 8 4955
mp 444 4956 552
+ 4697 4873
= 4958 4693
+ 55 435
+ 51 1980
+ 4960 4961
= 4962 4800
imp 2092 4963
imp 444 4964
= 2093 8
+ 1202 2095
= 4967 483
imp 4966 4968
imp 444 4969
all 4970
+ 1210 2102
= 4972 217
imp 2101 4973
imp 488 4974
all 4975
all 4976
+ 495 96
= 4978 8
+ 1219 517
= 4980 217
imp 4979 4981
imp 488 4982
all 4983
all 4984
all 4985
spec 533 4697 546
spec 4986 4873 4987
spec 4977 54 4988
spec 4971 4693 4989
spec 4965 20 4990
mp 444 4991 552
spec 2134 96 2146
mp 557 4993 625
mp 444 4994 552
mp 4959 4992 4995
mp 4919 4957 4996
mp 4879 4917 4997
= 96 4876
= 4675 4872
= 4626 1029
+ 1029 0
= 4627 5002
imp 1540 5003
imp 5001 5004
= 4642 8
= 4643 11
imp 1758 5007
imp 5006 5008
all 5009
= 4856 8
+ 4856 20
= 5012 11
imp 187 5013
imp 5011 5014
all 5015
all 5016
spec 194 4675 263
spec 5017 96 5018
spec 5010 4872 5019
spec 5005 4876 5020
= 4626 0
+ 414 4698
+ 51 5023
+ 433 1
+ 415 5025
+ 427 5026
+ 51 5027
+ 5024 5028
+ 5023 5027
= 5030 4871
+ 415 436
+ 5032 1562
= 5033 1028
+ 51 5032
+ 51 1562
+ 5035 5036
= 5037 4882
imp 5034 5038
imp 864 5039
+ 416 452
+ 5041 1570
= 5042 8
+ 51 5041
+ 5044 1631
= 5045 876
imp 5043 5046
imp 864 5047
all 5048
+ 417 475
+ 5050 1582
= 5051 8
+ 51 5050
+ 5053 1639
= 5054 217
imp 5052 5055
imp 881 5056
all 5057
all 5058
+ 445 496
+ 5060 96
= 5061 8
+ 51 5060
+ 5063 517
= 5064 217
imp 5062 5065
imp 881 5066
all 5067
all 5068
all 5069
spec 905 5023 906
spec 5070 5027 5071
spec 5059 1 5072
spec 5049 4871 5073
spec 5040 0 5074
mp 864 5075 912
+ 4698 5026
= 5077 4870
+ 55 436
+ 51 1561
+ 5079 5080
= 5081 4922
imp 1672 5082
imp 444 5083
= 1673 8
+ 55 452
+ 5086 1675
= 5087 483
imp 5085 5088
imp 444 5089
all 5090
+ 55 475
+ 5092 1682
= 5093 217
imp 1681 5094
imp 488 5095
all 5096
all 5097
+ 496 96
= 5099 8
+ 55 496
+ 5101 517
= 5102 217
imp 5100 5103
imp 488 5104
all 5105
all 5106
all 5107
spec 533 4698 546
spec 5108 5026 5109
spec 5098 54 5110
spec 5091 4870 5111
spec 5084 8 5112
mp 444 5113 552
+ 4697 5025
= 5115 4697
+ 55 800
+ 4801 5117
= 5118 4960
imp 1471 5119
imp 557 5120
= 1472 8
= 1714 483
imp 5122 5123
imp 557 5124
all 5125
= 1719 217
imp 1479 5127
imp 576 5128
all 5129
all 5130
+ 696 590
= 5132 217
imp 4979 5133
imp 576 5134
all 5135
all 5136
all 5137
spec 606 4697 619
spec 5138 5025 5139
spec 5131 54 5140
spec 5126 4697 5141
spec 5121 20 5142
mp 557 5143 625
spec 1501 96 1522
mp 864 5145 912
mp 444 5146 552
mp 5116 5144 5147
mp 5078 5114 5148
mp 5031 5076 5149
= 20 5028
= 9 5024
+ 427 5032
= 130 5153
+ 5153 0
= 4626 5155
imp 1534 5156
imp 5154 5157
= 258 8
= 4642 11
imp 1540 5160
imp 5159 5161
all 5162
= 245 8
+ 245 20
= 5165 11
imp 187 5166
imp 5164 5167
all 5168
all 5169
spec 194 9 263
spec 5170 20 5171
spec 5163 5024 5172
spec 5158 5028 5173
+ 51 4699
+ 199 5025
+ 414 5176
+ 51 5177
+ 5175 5178
+ 4699 5177
= 5180 5023
+ 437 1319
= 5182 5032
+ 51 437
+ 51 1319
+ 5184 5185
= 5186 5035
imp 5183 5187
imp 864 5188
+ 453 1327
= 5190 8
+ 1630 1387
= 5192 876
imp 5191 5193
imp 864 5194
all 5195
+ 476 1339
= 5197 8
+ 1638 1395
= 5199 217
imp 5198 5200
imp 881 5201
all 5202
all 5203
+ 497 96
= 5205 8
+ 1647 517
= 5207 217
imp 5206 5208
imp 881 5209
all 5210
all 5211
all 5212
spec 905 4699 906
spec 5213 5177 5214
spec 5204 1 5215
spec 5196 5023 5216
spec 5189 0 5217
mp 864 5218 912
+ 4698 5176
= 5220 4698
+ 55 801
+ 4759 5222
= 5223 5079
imp 2375 5224
imp 557 5225
= 2376 8
+ 632 1432
= 5228 483
imp 5227 5229
imp 557 5230
all 5231
+ 641 1440
= 5233 217
imp 2383 5234
imp 576 5235
all 5236
all 5237
+ 650 590
= 5239 217
imp 5100 5240
imp 576 5241
all 5242
all 5243
all 5244
spec 606 4698 619
spec 5245 5176 5246
spec 5238 54 5247
spec 5232 4698 5248
spec 5226 8 5249
mp 557 5250 625
+ 51 800
+ 4801 5252
= 5253 4801
imp 1471 5254
imp 864 5255
= 2402 876
imp 5122 5257
imp 864 5258
all 5259
= 2406 217
imp 1479 5261
imp 881 5262
all 5263
all 5264
+ 696 517
= 5266 217
imp 4979 5267
imp 881 5268
all 5269
all 5270
all 5271
spec 905 4697 906
spec 5272 5025 5273
spec 5265 1 5274
spec 5260 4697 5275
spec 5256 20 5276
mp 864 5277 912
mp 5116 5278 5147
mp 5221 5251 5279
mp 5181 5219 5280
= 8 5178
= 54 5175
+ 1559 0
= 1763 5284
imp 187 5285
imp 1773 5286
spec 2433 5175 2434
spec 5287 5178 5288
= 54 4699
spec 1777 4699 1779
= 54 4698
spec 1783 4698 1789
= 54 4697
spec 1793 4697 1799
spec 1803 54 1809
mp 1811 5296 1822
mp 5294 5295 5297
mp 5292 5293 5298
mp 5290 5291 5299
mp 5283 5289 5300
= 0 1320
= 1320 0
+ 1 5177
= 1920 5
= 1319 0
+ 8 5176
= 1927 28
= 801 0
+ 1 5025
= 1931 5
= 800 0
= 800 2
refl 5025
law 5314
subst 5313 433 1 1938 5315
subst 5312 863 1 1854 5316
refl 5310
law 5318
subst 5311 5025 1 5317 5319
+ 0 800
= 801 5321
refl 5176
law 5323
subst 5322 199 1 1877 5324
subst 5309 5310 863 5320 5325
subst 5309 863 1 1854 5326
refl 5307
law 5328
subst 5308 5176 1 5327 5329
+ 0 801
= 1319 5331
refl 5177
law 5333
subst 5332 414 8 2457 5334
subst 5306 5307 2447 5330 5335
subst 5306 2447 8 2449 5336
refl 5304
law 5338
subst 5305 5177 8 5337 5339
+ 0 1319
= 1320 5341
refl 5178
law 5343
subst 5342 51 1 1899 5344
subst 5303 5304 2441 5340 5345
subst 5303 2441 8 2442 5346
subst 5302 5178 8 5347 5344
mp 5282 5301 5348
subst 2297 5179 5024 5281 5349
subst 773 2296 5024 5350 2476
mp 5152 5174 5351
= 0 1563
= 1563 0
+ 1 5027
= 1838 5
= 1562 0
+ 1 5026
= 1842 5
= 1561 0
+ 20 5025
= 1849 97
refl 5361
law 5363
subst 5362 5025 1 5317 5364
= 1561 5321
refl 5026
law 5367
subst 5366 415 20 1949 5368
subst 5360 5361 1924 5365 5369
subst 5360 1924 20 1926 5370
refl 5358
law 5372
subst 5359 5026 20 5371 5373
+ 0 1561
= 1562 5375
refl 5027
law 5377
subst 5376 427 1 1888 5378
subst 5357 5358 1914 5374 5379
subst 5357 1914 20 1915 5380
refl 5355
law 5382
subst 5356 5027 20 5381 5383
+ 0 1562
= 1563 5385
refl 5028
law 5387
subst 5386 51 1 1899 5388
subst 5354 5355 1914 5384 5389
subst 5354 1914 20 1915 5390
subst 5353 5028 20 5391 5388
mp 5151 5352 5392
subst 5022 5029 4872 5150 5393
mp 5000 5021 5394
= 0 1983
= 1983 0
+ 1 4875
= 2177 5
= 1982 0
+ 1 4874
= 2181 5
= 1981 0
+ 1 4873
= 2185 5
= 1980 0
= 1980 2
refl 4873
law 5408
subst 5407 416 96 1866 5409
subst 5406 1846 96 1848 5410
refl 5404
law 5412
subst 5405 4873 96 5411 5413
+ 0 1980
= 1981 5415
refl 4874
law 5417
subst 5416 199 1 1877 5418
subst 5403 5404 1832 5414 5419
subst 5403 1832 96 1833 5420
refl 5401
law 5422
subst 5402 4874 96 5421 5423
+ 0 1981
= 1982 5425
refl 4875
law 5427
subst 5426 427 1 1888 5428
subst 5400 5401 1832 5424 5429
subst 5400 1832 96 1833 5430
refl 5398
law 5432
subst 5399 4875 96 5431 5433
+ 0 1982
= 1983 5435
refl 4876
law 5437
subst 5436 51 1 1899 5438
subst 5397 5398 1832 5434 5439
subst 5397 1832 96 1833 5440
subst 5396 4876 96 5441 5438
mp 4999 5395 5442
subst 4869 4877 4696 4998 5443
mp 4844 4868 5444
+ 427 5176
+ 55 5446
+ 5175 5447
+ 4699 5446
= 5449 4699
+ 55 802
+ 5184 5451
= 5452 4709
imp 2336 5453
imp 557 5454
= 2337 8
= 2340 483
imp 5456 5457
imp 557 5458
all 5459
= 2347 217
imp 2345 5461
imp 576 5462
all 5463
all 5464
+ 1647 590
= 5466 217
imp 5206 5467
imp 576 5468
all 5469
all 5470
all 5471
spec 606 4699 619
spec 5472 5446 5473
spec 5465 54 5474
spec 5460 4699 5475
spec 5455 0 5476
mp 557 5477 625
+ 51 801
+ 4759 5479
= 5480 4759
imp 2375 5481
imp 864 5482
= 2378 876
imp 5227 5484
imp 864 5485
all 5486
= 2384 217
imp 2383 5488
imp 881 5489
all 5490
all 5491
+ 650 517
= 5493 217
imp 5100 5494
imp 881 5495
all 5496
all 5497
all 5498
spec 905 4698 906
spec 5499 5176 5500
spec 5492 1 5501
spec 5487 4698 5502
spec 5483 8 5503
mp 864 5504 912
mp 5221 5505 5279
mp 5450 5478 5506
= 0 5447
= 2296 5284
imp 88 5509
imp 1773 5510
spec 1767 5175 4178
spec 5511 5447 5512
mp 5283 5513 5300
= 0 2298
= 2298 0
+ 0 5446
= 2450 11
= 802 0
+ 1 5176
= 2259 5
refl 5520
law 5522
subst 5521 5176 1 5327 5523
= 802 5331
refl 5446
law 5526
subst 5525 427 1 1888 5527
subst 5519 5520 863 5524 5528
subst 5519 863 1 1854 5529
refl 5517
law 5531
subst 5518 5446 1 5530 5532
+ 0 802
= 2298 5534
refl 5447
law 5536
subst 5535 55 0 2286 5537
subst 5516 5517 2 5533 5538
subst 5516 2 0 2250 5539
subst 5515 5447 0 5540 5537
mp 5508 5514 5541
subst 4123 5448 4700 5507 5542
subst 4111 196 4700 5543 4184
mp 4843 5445 5544
subst 4692 4701 4690 4842 5545
refl 4677
law 5547
subst 4691 4677 4690 5546 5548
+ 51 5446
+ 4690 5550
+ 4689 5446
= 5552 4689
+ 51 802
+ 4711 5554
= 5555 4711
imp 862 5556
imp 444 5557
= 865 8
= 2963 483
imp 5559 5560
imp 444 5561
all 5562
= 2967 217
imp 873 5564
imp 488 5565
all 5566
all 5567
+ 492 96
= 5569 8
+ 2795 517
= 5571 217
imp 5570 5572
imp 488 5573
all 5574
all 5575
all 5576
spec 533 4689 546
spec 5577 5446 5578
spec 5568 54 5579
spec 5563 4689 5580
spec 5558 0 5581
mp 444 5582 552
+ 4688 5176
= 5584 4688
+ 4761 5479
= 5586 4761
imp 915 5587
imp 444 5588
= 916 8
= 919 483
imp 5590 5591
imp 444 5592
all 5593
= 926 217
imp 924 5595
imp 488 5596
all 5597
all 5598
+ 491 96
= 5600 8
+ 649 517
= 5602 217
imp 5601 5603
imp 488 5604
all 5605
all 5606
all 5607
spec 533 4688 546
spec 5608 5176 5609
spec 5599 54 5610
spec 5594 4688 5611
spec 5589 8 5612
mp 444 5613 552
+ 4687 5025
= 5615 4687
+ 4803 5252
= 5617 4803
imp 946 5618
imp 444 5619
= 947 8
= 950 483
imp 5621 5622
imp 444 5623
all 5624
= 957 217
imp 955 5626
imp 488 5627
all 5628
all 5629
+ 490 96
= 5631 8
+ 695 517
= 5633 217
imp 5632 5634
imp 488 5635
all 5636
all 5637
all 5638
spec 533 4687 546
spec 5639 5025 5640
spec 5630 54 5641
spec 5625 4687 5642
spec 5620 20 5643
mp 444 5644 552
spec 981 96 994
mp 444 5646 552
mp 976 5647 757
mp 5616 5645 5648
mp 5585 5614 5649
mp 5553 5583 5650
= 1 5550
= 4678 4690
= 4616 2731
+ 2731 0
= 4685 5655
imp 2705 5656
imp 5654 5657
= 4640 8
+ 4640 1
= 5660 11
imp 2705 5661
imp 5659 5662
all 5663
= 4662 8
+ 4662 20
= 5666 11
imp 187 5667
imp 5665 5668
all 5669
all 5670
spec 194 4678 263
spec 5671 1 5672
spec 5664 4690 5673
spec 5658 5550 5674
= 4616 0
+ 54 4624
+ 54 4615
= 5678 0
+ 55 4695
+ 5175 5680
+ 4699 4695
= 5682 4689
+ 437 4705
= 5684 430
+ 55 4705
+ 5184 5686
= 5687 4711
imp 5685 5688
imp 557 5689
+ 453 4716
= 5691 8
+ 55 4716
+ 1630 5693
= 5694 483
imp 5692 5695
imp 557 5696
all 5697
+ 476 4726
= 5699 8
+ 55 4726
+ 1638 5701
= 5702 217
imp 5700 5703
imp 576 5704
all 5705
all 5706
spec 5472 4695 5473
spec 5707 54 5708
spec 5698 4689 5709
spec 5690 0 5710
mp 557 5711 625
+ 4698 4694
= 5713 4688
+ 436 4704
= 5715 429
+ 4759 4758
= 5717 4761
imp 5716 5718
imp 557 5719
+ 452 4715
= 5721 8
+ 632 4767
= 5723 483
imp 5722 5724
imp 557 5725
all 5726
+ 475 4725
= 5728 8
+ 641 4775
= 5730 217
imp 5729 5731
imp 576 5732
all 5733
all 5734
spec 5245 4694 5246
spec 5735 54 5736
spec 5727 4688 5737
spec 5720 8 5738
mp 557 5739 625
+ 4697 4693
= 5741 4687
+ 4801 4800
= 5743 4803
imp 1199 5744
imp 557 5745
= 1200 8
+ 678 4808
= 5748 483
imp 5747 5749
imp 557 5750
all 5751
+ 687 4814
= 5753 217
imp 1209 5754
imp 576 5755
all 5756
all 5757
spec 5138 4693 5139
spec 5758 54 5759
spec 5752 4687 5760
spec 5746 20 5761
mp 557 5762 625
spec 1249 96 1272
mp 557 5764 625
mp 1244 5765 1283
mp 5742 5763 5766
mp 5714 5740 5767
mp 5683 5712 5768
= 4624 5680
= 4615 0
= 5678 5284
imp 5771 5772
imp 1773 5773
= 4639 0
+ 54 4639
= 5776 11
imp 5775 5777
imp 1757 5778
all 5779
spec 1768 4624 1769
spec 5780 5175 5781
spec 5774 5680 5782
mp 5283 5783 5300
+ 427 4694
+ 55 5785
+ 5786 5178
+ 5785 5177
= 5788 4695
+ 199 4704
+ 5790 1319
= 5791 4705
+ 55 5790
+ 5793 5185
= 5794 5686
imp 5792 5795
imp 444 5796
+ 433 4715
+ 5798 1327
= 5799 8
+ 55 5798
+ 5801 1387
= 5802 483
imp 5800 5803
imp 444 5804
all 5805
+ 434 4725
+ 5807 1339
= 5808 8
+ 55 5807
+ 5810 1395
= 5811 217
imp 5809 5812
imp 488 5813
all 5814
all 5815
+ 450 4736
+ 5817 96
= 5818 8
+ 55 5817
+ 5820 517
= 5821 217
imp 5819 5822
imp 488 5823
all 5824
all 5825
all 5826
spec 533 5785 546
spec 5827 5177 5828
spec 5816 54 5829
spec 5806 4695 5830
spec 5797 0 5831
mp 444 5832 552
+ 4694 5176
= 5834 4694
+ 4704 801
= 5836 4704
+ 51 4704
+ 5838 5222
= 5839 4758
imp 5837 5840
imp 557 5841
+ 4715 809
= 5843 8
+ 51 4715
+ 5845 1432
= 5846 483
imp 5844 5847
imp 557 5848
all 5849
+ 4725 821
= 5851 8
+ 51 4725
+ 5853 1440
= 5854 217
imp 5852 5855
imp 576 5856
all 5857
all 5858
+ 51 4736
+ 5860 590
= 5861 217
imp 4783 5862
imp 576 5863
all 5864
all 5865
all 5866
spec 606 4694 619
spec 5867 5176 5868
spec 5859 54 5869
spec 5850 4694 5870
spec 5842 8 5871
mp 557 5872 625
+ 4693 5025
= 5874 4693
+ 4800 5252
= 5876 4800
imp 3382 5877
imp 444 5878
= 3383 8
+ 4808 949
= 5881 483
imp 5880 5882
imp 444 5883
all 5884
+ 4814 956
= 5886 217
imp 3390 5887
imp 488 5888
all 5889
all 5890
spec 4830 5025 4831
spec 5891 54 5892
spec 5885 4693 5893
spec 5879 20 5894
mp 444 5895 552
spec 3420 96 3432
mp 444 5897 552
mp 444 5898 552
mp 5875 5896 5899
mp 5835 5873 5900
mp 5789 5833 5901
= 4623 5786
+ 414 5790
= 4614 5904
+ 5904 0
= 4615 5906
imp 187 5907
imp 5905 5908
= 4638 8
= 4639 11
imp 1534 5911
imp 5910 5912
all 5913
= 4660 8
+ 4660 20
= 5916 11
imp 187 5917
imp 5915 5918
all 5919
all 5920
spec 194 4623 263
spec 5921 8 5922
spec 5914 5786 5923
spec 5909 5178 5924
= 4614 0
+ 199 4693
+ 427 5927
+ 55 5928
+ 5929 5028
+ 5928 5027
= 5931 5785
+ 1033 1562
= 5933 5790
+ 55 1033
+ 5935 5036
= 5936 5793
imp 5934 5937
imp 444 5938
+ 1044 1570
= 5940 8
+ 3306 1631
= 5942 483
imp 5941 5943
imp 444 5944
all 5945
+ 1059 1582
= 5947 8
+ 3313 1639
= 5949 217
imp 5948 5950
imp 488 5951
all 5952
all 5953
+ 1075 96
= 5955 8
+ 3321 517
= 5957 217
imp 5956 5958
imp 488 5959
all 5960
all 5961
all 5962
spec 533 5928 546
spec 5963 5027 5964
spec 5954 54 5965
spec 5946 5785 5966
spec 5939 0 5967
mp 444 5968 552
+ 5927 5026
= 5970 4694
+ 1032 1561
= 5972 4704
+ 51 1032
+ 5974 5080
= 5975 5838
imp 5973 5976
imp 864 5977
+ 1043 1569
= 5979 8
+ 1158 1675
= 5981 876
imp 5980 5982
imp 864 5983
all 5984
+ 1058 1581
= 5986 8
+ 1166 1682
= 5988 217
imp 5987 5989
imp 881 5990
all 5991
all 5992
+ 1074 96
= 5994 8
+ 1175 517
= 5996 217
imp 5995 5997
imp 881 5998
all 5999
all 6000
all 6001
spec 905 5927 906
spec 6002 5026 6003
spec 5993 1 6004
spec 5985 4694 6005
spec 5978 8 6006
mp 864 6007 912
+ 51 1031
+ 6009 5117
= 6010 4800
imp 3382 6011
imp 557 6012
+ 1203 1713
= 6014 483
imp 5880 6015
imp 557 6016
all 6017
+ 1211 1718
= 6019 217
imp 3390 6020
imp 576 6021
all 6022
all 6023
+ 1220 590
= 6025 217
imp 4822 6026
imp 576 6027
all 6028
all 6029
all 6030
spec 606 4693 619
spec 6031 5025 6032
spec 6024 54 6033
spec 6018 4693 6034
spec 6013 20 6035
mp 557 6036 625
mp 5875 6037 5899
mp 5971 6008 6038
mp 5932 5969 6039
= 4622 5929
= 341 3252
+ 3252 0
= 4614 6043
imp 1534 6044
imp 6042 6045
= 331 8
= 4638 11
imp 1540 6048
imp 6047 6049
all 6050
+ 359 20
= 6052 11
imp 187 6053
imp 3447 6054
all 6055
all 6056
spec 194 4622 263
spec 6057 20 6058
spec 6051 5929 6059
spec 6046 5028 6060
= 341 0
+ 4876 4700
+ 4875 4699
= 6064 5928
+ 4883 4709
= 6066 5935
imp 3509 6067
imp 557 6068
= 3510 8
= 3512 483
imp 6070 6071
imp 557 6072
all 6073
= 3518 217
imp 3517 6075
imp 576 6076
all 6077
all 6078
+ 2013 96
= 6080 8
+ 2048 590
= 6082 217
imp 6081 6083
imp 576 6084
all 6085
all 6086
all 6087
spec 606 4875 619
spec 6088 4699 6089
spec 6079 54 6090
spec 6074 5928 6091
spec 6069 0 6092
mp 557 6093 625
+ 4874 4698
= 6095 5927
+ 4923 4759
= 6097 5974
imp 3548 6098
imp 864 6099
= 3549 8
= 3551 876
imp 6101 6102
imp 864 6103
all 6104
= 3557 217
imp 3556 6106
imp 881 6107
all 6108
all 6109
+ 2012 96
= 6111 8
+ 2079 517
= 6113 217
imp 6112 6114
imp 881 6115
all 6116
all 6117
all 6118
spec 905 4874 906
spec 6119 4698 6120
spec 6110 1 6121
spec 6105 5927 6122
spec 6100 8 6123
mp 864 6124 912
+ 4873 4697
= 6126 4693
+ 4961 4801
= 6128 6009
imp 3587 6129
imp 864 6130
= 3588 8
= 3590 876
imp 6132 6133
imp 864 6134
all 6135
= 3596 217
imp 3595 6137
imp 881 6138
all 6139
all 6140
+ 2011 96
= 6142 8
+ 2110 517
= 6144 217
imp 6143 6145
imp 881 6146
all 6147
all 6148
all 6149
spec 905 4873 906
spec 6150 4697 6151
spec 6141 1 6152
spec 6136 4693 6153
spec 6131 20 6154
mp 864 6155 912
spec 3628 96 3650
mp 444 6157 552
mp 557 6158 625
mp 6127 6156 6159
mp 6096 6125 6160
mp 6065 6094 6161
= 111 1983
+ 1983 0
= 341 6164
imp 4111 6165
imp 6163 6166
= 207 8
= 331 11
imp 773 6169
imp 6168 6170
all 6171
+ 206 20
= 6173 11
imp 187 6174
imp 3663 6175
all 6176
all 6177
spec 194 96 263
spec 6178 147 6179
spec 6172 4876 6180
spec 6167 4700 6181
mp 4999 6182 5442
mp 4843 6183 5544
subst 6062 6063 5929 6162 6184
mp 6041 6061 6185
mp 5151 6186 5392
subst 5926 5930 5786 6040 6187
mp 5903 5925 6188
mp 5282 6189 5348
subst 5771 5787 5680 5902 6190
mp 5770 5784 6191
subst 5679 5681 4690 5769 6192
spec 197 4624 263
subst 5676 5677 4690 6193 6194
mp 5653 5675 6195
= 1 5446
spec 3698 5446 3699
= 1 5176
spec 3703 5176 3704
= 1 5025
spec 3708 5025 3709
spec 3713 1 3714
mp 3716 6203 3722
mp 6201 6202 6204
mp 6199 6200 6205
mp 6197 6198 6206
mp 5652 6196 6207
subst 4686 5551 4690 5651 6208
subst 4686 4690 4677 5549 6209
mp 4683 4684 6210
intro 6211
mp 4637 4681 6212
+ 4627 0
= 6214 4614
imp 6215 83
all 6216
imp 6217 83
+ 4643 0
= 6219 4638
imp 6220 83
all 6221
imp 6222 83
+ 4638 8
= 4649 6224
imp 6225 83
all 6226
imp 6227 83
imp 166 6228
imp 6223 6229
+ 4857 0
= 6231 4660
imp 6232 83
all 6233
imp 6234 83
+ 4859 0
+ 4660 8
= 6236 6237
imp 6238 83
all 6239
imp 6240 83
imp 92 6241
imp 6235 6242
all 6243
+ 242 206
+ 6245 230
+ 6246 0
= 6247 96
imp 6248 83
all 6249
imp 6250 83
+ 6246 20
+ 6252 0
= 6253 119
imp 6254 83
all 6255
imp 6256 83
imp 92 6257
imp 6251 6258
all 6259
all 6260
spec 128 4676 263
spec 6261 4623 6262
spec 6244 147 6263
spec 6230 8 6264
+ 4626 0
= 6266 341
imp 6267 83
all 6268
imp 6269 83
+ 4642 0
= 6271 331
imp 6272 83
all 6273
imp 6274 83
= 253 8
imp 6276 83
all 6277
imp 6278 83
+ 331 8
= 6219 6280
imp 6281 83
all 6282
imp 6283 83
imp 6279 6284
imp 6275 6285
+ 4856 0
= 6287 359
imp 6288 83
all 6289
imp 6290 83
+ 5012 0
= 6292 3860
imp 6293 83
all 6294
imp 6295 83
imp 92 6296
imp 6291 6297
all 6298
+ 6245 0
= 6300 96
imp 6301 83
all 6302
imp 6303 83
+ 6245 20
+ 6305 0
= 6306 119
imp 6307 83
all 6308
imp 6309 83
imp 92 6310
imp 6304 6311
all 6312
all 6313
spec 128 4675 263
spec 6314 4622 6315
spec 6299 96 6316
spec 6286 20 6317
= 97 9
imp 6319 83
all 6320
imp 6321 83
= 131 111
imp 6323 83
all 6324
imp 6325 83
= 318 207
imp 6327 83
all 6328
imp 6329 83
+ 207 8
= 6271 6331
imp 6332 83
all 6333
imp 6334 83
imp 3911 6335
imp 6330 6336
= 246 206
imp 6338 83
all 6339
imp 6340 83
+ 5165 0
= 6342 3912
imp 6343 83
all 6344
imp 6345 83
imp 92 6346
imp 6341 6347
all 6348
+ 242 20
+ 6350 0
= 6351 119
imp 6352 83
all 6353
imp 6354 83
imp 92 6355
imp 3845 6356
all 6357
all 6358
spec 128 9 263
spec 6359 96 6360
spec 6349 20 6361
spec 6337 147 6362
spec 4533 96 4534
mp 4607 6364 263
mp 6326 6363 6365
= 20 147
spec 3957 147 3958
= 0 9
refl 147
law 6370
subst 6369 147 20 263 6371
mp 6367 6368 6372
mp 6322 6366 6373
mp 6270 6318 6374
mp 116 6375 263
mp 6218 6265 6376
mp 178 6377 263
mp 4633 6213 6378
mp 4621 4625 6379
intro 6380
mp 3988 3990 6381
intro 6382
intro 6383
intro 6384
gen 6385
gen 6386
gen 6387
gen 6388
spec 4613 206 6389
spec 4606 207 6390
spec 4593 111 6391
spec 4582 96 6392
mp 266 6393 263
mp 265 6394 263
mp 241 6395 263
mp 257 263 6396
mp 259 4574 6397
intro 6398
mp 241 263 263
mp 243 6399 6400
intro 6401
= 3928 8
imp 6403 83
all 6404
imp 6405 83
imp 6406 83
= 11 230
imp 6408 83
all 6409
imp 6410 83
imp 6407 6411
spec 184 207 263
spec 6412 206 6413
mp 261 6414 263
mp 241 6402 6415
mp 262 263 6416
intro 6417
= 96 206
= 0 111
imp 6420 270
imp 6419 6421
imp 267 6422
imp 266 6423
= 111 230
= 0 207
imp 6426 262
imp 6425 6427
imp 276 6428
imp 275 6429
all 6430
= 20 285
= 0 206
imp 6433 262
imp 6432 6434
imp 264 6435
imp 286 6436
all 6437
all 6438
= 20 296
imp 251 262
imp 6440 6441
imp 264 6442
imp 297 6443
all 6444
all 6445
all 6446
= 20 111
imp 6448 6441
imp 264 6449
imp 307 6450
all 6451
all 6452
all 6453
all 6454
+ 332 111
+ 6456 8
s 6457
+ 6458 0
= 6459 6457
imp 6460 83
all 6461
imp 6462 83
+ 342 96
+ 6464 0
spec 143 6465 263
+ 346 207
+ 6467 8
+ 6468 130
+ 6469 0
= 6470 6457
imp 6471 83
all 6472
imp 6473 83
= 6459 6469
imp 6475 83
all 6476
imp 6477 83
+ 360 207
+ 6479 20
s 6480
+ 6481 0
+ 365 206
+ 6483 20
+ 6484 258
= 6482 6485
imp 6486 83
all 6487
imp 6488 83
+ 6485 0
= 6490 8
imp 6491 83
all 6492
imp 6493 83
= 6482 8
imp 6495 83
all 6496
imp 6497 83
imp 6494 6498
imp 6489 6499
+ 385 206
+ 6501 96
s 6502
+ 6503 0
= 6504 20
imp 6505 83
all 6506
imp 6507 83
= 6504 8
imp 6509 83
all 6510
imp 6511 83
imp 92 6512
imp 6508 6513
all 6514
+ 401 111
+ 6516 0
+ 6517 9
s 6465
spec 109 6519 263
spec 6515 6518 6520
spec 6500 6465 6521
+ 6519 1
= 6523 6518
spec 6476 1 263
+ 6458 1
= 6526 0
= 0 6469
= 6469 0
+ 55 4845
+ 6530 439
+ 4845 438
= 6532 2731
+ 199 4716
+ 6534 454
= 6535 2736
+ 55 6534
+ 6537 462
= 6538 2739
imp 6536 6539
imp 444 6540
+ 433 4726
+ 6542 477
= 6543 8
+ 55 6542
+ 6545 481
= 6546 483
imp 6544 6547
imp 444 6548
all 6549
+ 434 4737
+ 6551 498
= 6552 8
+ 55 6551
+ 6554 502
= 6555 217
imp 6553 6556
imp 488 6557
all 6558
all 6559
+ 489 3054
+ 468 6561
+ 450 6562
+ 6563 96
= 6564 8
+ 55 6563
+ 6566 517
= 6567 217
imp 6565 6568
imp 488 6569
all 6570
all 6571
all 6572
spec 533 4845 546
spec 6573 438 6574
spec 6560 54 6575
spec 6550 2731 6576
spec 6541 0 6577
mp 444 6578 552
= 4717 448
= 4720 2780
imp 6580 6581
imp 557 6582
= 4730 483
imp 4728 6584
imp 557 6585
all 6586
+ 4737 497
= 6588 8
+ 4740 580
= 6590 217
imp 6589 6591
imp 576 6592
all 6593
all 6594
+ 6562 96
= 6596 8
+ 51 6562
+ 6598 590
= 6599 217
imp 6597 6600
imp 576 6601
all 6602
all 6603
all 6604
spec 606 4705 619
spec 6605 437 6606
spec 6595 54 6607
spec 6587 430 6608
spec 6583 8 6609
mp 557 6610 625
= 4765 447
= 4768 631
imp 6612 6613
imp 444 6614
= 4776 483
imp 4774 6616
imp 444 6617
all 6618
+ 4736 496
= 6620 8
+ 4784 650
= 6622 217
imp 6621 6623
imp 488 6624
all 6625
all 6626
+ 6561 96
= 6628 8
+ 55 6561
+ 6630 517
= 6631 217
imp 6629 6632
imp 488 6633
all 6634
all 6635
all 6636
spec 533 4704 546
spec 6637 436 6638
spec 6627 54 6639
spec 6619 429 6640
spec 6615 20 6641
mp 444 6642 552
= 4809 677
imp 3161 6644
imp 444 6645
= 4815 483
imp 3167 6647
imp 444 6648
all 6649
+ 4823 696
= 6651 217
imp 3174 6652
imp 488 6653
all 6654
all 6655
+ 55 3054
+ 6657 517
= 6658 217
imp 3182 6659
imp 488 6660
all 6661
all 6662
all 6663
spec 533 1031 546
spec 6664 435 6665
spec 6656 54 6666
spec 6650 428 6667
spec 6646 96 6668
mp 444 6669 552
mp 3159 6670 3223
mp 4757 6643 6671
mp 4707 6611 6672
mp 6533 6579 6673
= 6517 6530
+ 414 6534
= 6468 6676
+ 6676 0
= 6469 6678
imp 773 6679
imp 6677 6680
= 6484 8
= 6485 11
imp 779 6683
imp 6682 6684
all 6685
+ 784 230
+ 6687 96
= 6688 8
+ 6688 20
= 6690 11
imp 187 6691
imp 6689 6692
all 6693
all 6694
spec 194 6517 263
spec 6695 9 6696
spec 6686 6530 6697
spec 6681 439 6698
= 6468 0
+ 51 4845
+ 6701 804
+ 4845 803
= 6703 4845
+ 6534 811
= 6705 6534
+ 51 6534
+ 6707 815
= 6708 6537
imp 6706 6709
imp 557 6710
+ 6542 823
= 6712 8
+ 51 6542
+ 6714 827
= 6715 483
imp 6713 6716
imp 557 6717
all 6718
+ 6551 836
= 6720 8
+ 51 6551
+ 6722 840
= 6723 217
imp 6721 6724
imp 576 6725
all 6726
all 6727
+ 51 6563
+ 6729 590
= 6730 217
imp 6565 6731
imp 576 6732
all 6733
all 6734
all 6735
spec 606 4845 619
spec 6736 803 6737
spec 6728 54 6738
spec 6719 4845 6739
spec 6711 0 6740
mp 557 6741 625
+ 4705 802
= 6743 4705
+ 4716 810
= 6745 4716
+ 4719 867
= 6747 4719
imp 6746 6748
imp 864 6749
+ 4726 822
= 6751 8
+ 4729 874
= 6753 876
imp 6752 6754
imp 864 6755
all 6756
+ 4737 835
= 6758 8
+ 4740 884
= 6760 217
imp 6759 6761
imp 881 6762
all 6763
all 6764
+ 6598 517
= 6766 217
imp 6597 6767
imp 881 6768
all 6769
all 6770
all 6771
spec 905 4705 906
spec 6772 802 6773
spec 6765 1 6774
spec 6757 4705 6775
spec 6750 8 6776
mp 864 6777 912
= 5843 4715
+ 4767 918
= 6780 4767
imp 6779 6781
imp 444 6782
+ 4775 925
= 6784 483
imp 5852 6785
imp 444 6786
all 6787
+ 4736 834
= 6789 8
+ 4784 933
= 6791 217
imp 6790 6792
imp 488 6793
all 6794
all 6795
spec 6637 801 6638
spec 6796 54 6797
spec 6788 4704 6798
spec 6783 20 6799
mp 444 6800 552
= 5881 4808
imp 3384 6802
imp 444 6803
= 5886 483
imp 3390 6805
imp 444 6806
all 6807
+ 4823 964
= 6809 217
imp 3397 6810
imp 488 6811
all 6812
all 6813
spec 6664 800 6665
spec 6814 54 6815
spec 6808 1031 6816
spec 6804 96 6817
mp 444 6818 552
mp 3382 6819 3435
mp 5837 6801 6820
mp 6744 6778 6821
mp 6704 6742 6822
= 6516 6701
+ 427 6534
= 6467 6825
+ 6825 0
= 6468 6827
imp 88 6828
imp 6826 6829
= 6483 8
= 6484 11
imp 187 6832
imp 6831 6833
all 6834
= 6687 8
+ 6687 20
= 6837 11
imp 187 6838
imp 6836 6839
all 6840
all 6841
spec 194 6516 263
spec 6842 0 6843
spec 6835 6701 6844
spec 6830 804 6845
= 6467 0
+ 1030 1984
+ 1029 1983
= 6849 4845
+ 1041 1991
= 6851 6534
+ 1048 1994
= 6853 6707
imp 6852 6854
imp 864 6855
+ 1056 2002
= 6857 8
+ 1063 2005
= 6859 876
imp 6858 6860
imp 864 6861
all 6862
+ 1072 2014
= 6864 8
+ 1079 2017
= 6866 217
imp 6865 6867
imp 881 6868
all 6869
all 6870
spec 1101 1983 1102
spec 6871 1 6872
spec 6863 4845 6873
spec 6856 0 6874
mp 864 6875 912
= 4888 4716
= 4890 4719
imp 6877 6878
imp 864 6879
= 4897 876
imp 4896 6881
imp 864 6882
all 6883
+ 1071 2013
= 6885 8
+ 1129 2048
= 6887 217
imp 6886 6888
imp 881 6889
all 6890
all 6891
spec 1146 1982 1147
spec 6892 1 6893
spec 6884 4705 6894
spec 6880 8 6895
mp 864 6896 912
= 4928 4715
= 4930 4767
imp 6898 6899
imp 444 6900
= 4937 483
imp 4936 6902
imp 444 6903
all 6904
+ 1070 2012
= 6906 8
+ 1174 2079
= 6908 217
imp 6907 6909
imp 488 6910
all 6911
all 6912
spec 1191 1981 1192
spec 6913 54 6914
spec 6905 4704 6915
spec 6901 20 6916
mp 444 6917 552
= 4967 4808
imp 2094 6919
imp 444 6920
= 4972 483
imp 2101 6922
imp 444 6923
all 6924
+ 1219 2110
= 6926 217
imp 2109 6927
imp 488 6928
all 6929
all 6930
spec 1236 1980 1237
spec 6931 54 6932
spec 6925 1031 6933
spec 6921 96 6934
mp 444 6935 552
mp 2092 6936 2149
mp 4921 6918 6937
mp 4881 6897 6938
mp 6850 6876 6939
= 6467 1294
imp 1758 6941
imp 1292 6942
= 6483 11
imp 2158 6944
imp 1298 6945
all 6946
spec 1310 111 1311
spec 6947 1030 6948
spec 6943 1984 6949
mp 1290 6950 1977
mp 2154 6951 2238
subst 6847 6848 6701 6940 6952
mp 6824 6846 6953
mp 1002 6954 2292
subst 6700 6702 6530 6823 6955
mp 6675 6699 6956
mp 769 6957 2477
subst 6529 6531 2732 6674 6958
refl 6518
law 6960
subst 6528 6518 2732 6959 6961
+ 2732 2483
+ 2739 2489
= 6964 2739
imp 2923 6965
imp 444 6966
+ 2747 2501
= 6968 483
imp 2930 6969
imp 444 6970
all 6971
+ 2756 2514
= 6973 217
imp 2938 6974
imp 488 6975
all 6976
all 6977
+ 55 2946
+ 6979 517
= 6980 217
imp 2948 6981
imp 488 6982
all 6983
all 6984
all 6985
spec 533 2731 546
spec 6986 803 6987
spec 6978 54 6988
spec 6972 2731 6989
spec 6967 0 6990
mp 444 6991 552
mp 2921 6992 2992
= 6519 2732
+ 414 2736
= 6458 6995
+ 6995 0
= 6526 6997
imp 2705 6998
imp 6996 6999
= 6481 8
+ 6481 1
= 7002 11
imp 2705 7003
imp 7001 7004
all 7005
= 6503 8
+ 6503 20
= 7008 11
imp 187 7009
imp 7007 7010
all 7011
all 7012
spec 194 6519 263
spec 7013 1 7014
spec 7006 2732 7015
spec 7000 2483 7016
= 6458 0
+ 54 6465
+ 54 6457
= 7020 0
+ 414 4705
+ 55 7022
+ 1560 7023
+ 1559 7022
= 7025 2731
+ 415 4716
+ 1568 7027
= 7028 2736
+ 55 7027
+ 1574 7030
= 7031 2739
imp 7029 7032
imp 557 7033
+ 416 4726
+ 1580 7035
= 7036 8
+ 55 7035
+ 1586 7038
= 7039 483
imp 7037 7040
imp 557 7041
all 7042
+ 417 4737
+ 1593 7044
= 7045 8
+ 55 7044
+ 1599 7047
= 7048 217
imp 7046 7049
imp 576 7050
all 7051
all 7052
spec 2769 7022 2770
spec 7053 54 7054
spec 7043 2731 7055
spec 7034 0 7056
mp 557 7057 625
= 5691 448
= 5694 2780
imp 7059 7060
imp 557 7061
= 5702 483
imp 5700 7063
imp 557 7064
all 7065
+ 497 4737
= 7067 8
+ 55 4737
+ 1647 7069
= 7070 217
imp 7068 7071
imp 576 7072
all 7073
all 7074
spec 2367 4705 2368
spec 7075 54 7076
spec 7066 430 7077
spec 7062 8 7078
mp 557 7079 625
= 5721 447
= 5723 631
imp 7081 7082
imp 557 7083
= 5730 483
imp 5729 7085
imp 557 7086
all 7087
+ 496 4736
= 7089 8
+ 650 4784
= 7091 217
imp 7090 7092
imp 576 7093
all 7094
all 7095
spec 2836 4704 2837
spec 7096 54 7097
spec 7088 429 7098
spec 7084 20 7099
mp 557 7100 625
= 5748 677
imp 1201 7102
imp 557 7103
= 5753 483
imp 1209 7105
imp 557 7106
all 7107
+ 696 4823
= 7109 217
imp 1218 7110
imp 576 7111
all 7112
all 7113
spec 1738 1031 1739
spec 7114 54 7115
spec 7108 428 7116
spec 7104 96 7117
mp 557 7118 625
mp 1199 7119 1284
mp 5716 7101 7120
mp 5685 7080 7121
mp 7026 7058 7122
= 6465 7023
= 6457 0
= 7020 1753
imp 7125 7126
imp 1752 7127
= 6480 0
+ 54 6480
= 7130 11
imp 7129 7131
imp 1757 7132
all 7133
spec 1768 6465 1769
spec 7134 1560 7135
spec 7128 7023 7136
mp 1750 7137 1827
+ 51 7022
+ 7139 804
+ 7022 803
= 7141 7022
+ 7027 811
= 7143 7027
+ 51 7027
+ 7145 815
= 7146 7030
imp 7144 7147
imp 557 7148
+ 7035 823
= 7150 8
+ 51 7035
+ 7152 827
= 7153 483
imp 7151 7154
imp 557 7155
all 7156
+ 7044 836
= 7158 8
+ 51 7044
+ 7160 840
= 7161 217
imp 7159 7162
imp 576 7163
all 7164
all 7165
+ 445 6562
+ 7167 96
= 7168 8
+ 51 7167
+ 7170 590
= 7171 217
imp 7169 7172
imp 576 7173
all 7174
all 7175
all 7176
spec 606 7022 619
spec 7177 803 7178
spec 7166 54 7179
spec 7157 7022 7180
spec 7149 0 7181
mp 557 7182 625
+ 5693 867
= 7184 5693
imp 6746 7185
imp 444 7186
+ 5701 874
= 7188 483
imp 6752 7189
imp 444 7190
all 7191
+ 7069 884
= 7193 217
imp 6759 7194
imp 488 7195
all 7196
all 7197
+ 55 6562
+ 7199 517
= 7200 217
imp 6597 7201
imp 488 7202
all 7203
all 7204
all 7205
spec 533 4705 546
spec 7206 802 7207
spec 7198 54 7208
spec 7192 4705 7209
spec 7187 8 7210
mp 444 7211 552
mp 6744 7212 6821
mp 7142 7183 7213
= 6464 7139
+ 427 7027
= 6456 7216
+ 7216 0
= 6457 7218
imp 88 7219
imp 7217 7220
= 6479 8
= 6480 11
imp 187 7223
imp 7222 7224
all 7225
= 6501 8
+ 6501 20
= 7228 11
imp 187 7229
imp 7227 7230
all 7231
all 7232
spec 194 6464 263
spec 7233 0 7234
spec 7226 7139 7235
spec 7221 804 7236
= 6456 0
+ 3020 1564
+ 3019 1563
= 7240 7022
+ 3025 1571
= 7242 7027
+ 3028 1575
= 7244 7145
imp 7243 7245
imp 864 7246
+ 3034 1583
= 7248 8
+ 3037 1587
= 7250 876
imp 7249 7251
imp 864 7252
all 7253
+ 3044 1596
= 7255 8
+ 3047 1600
= 7257 217
imp 7256 7258
imp 881 7259
all 7260
all 7261
spec 3067 1563 3068
spec 7262 1 7263
spec 7254 7022 7264
spec 7247 0 7265
mp 864 7266 912
+ 3018 1562
= 7268 4705
+ 3024 1570
= 7270 4716
+ 3078 1631
= 7272 5693
imp 7271 7273
imp 444 7274
+ 3033 1582
= 7276 8
+ 3085 1639
= 7278 483
imp 7277 7279
imp 444 7280
all 7281
+ 3043 1595
= 7283 8
+ 3093 1648
= 7285 217
imp 7284 7286
imp 488 7287
all 7288
all 7289
spec 3109 1562 3110
spec 7290 54 7291
spec 7282 4705 7292
spec 7275 8 7293
mp 444 7294 552
= 5979 4715
+ 3120 1675
= 7297 4767
imp 7296 7298
imp 444 7299
+ 3127 1682
= 7301 483
imp 5987 7302
imp 444 7303
all 7304
+ 1074 1594
= 7306 8
+ 3135 1690
= 7308 217
imp 7307 7309
imp 488 7310
all 7311
all 7312
spec 3151 1561 3152
spec 7313 54 7314
spec 7305 4704 7315
spec 7300 20 7316
mp 444 7317 552
= 6014 4808
imp 3384 7319
imp 557 7320
= 6019 483
imp 3390 7322
imp 557 7323
all 7324
+ 1220 1724
= 7326 217
imp 3397 7327
imp 576 7328
all 7329
all 7330
spec 3190 800 3191
spec 7331 54 7332
spec 7325 1031 7333
spec 7321 96 7334
mp 557 7335 625
mp 3382 7336 3435
mp 5973 7318 7337
mp 7269 7295 7338
mp 7241 7267 7339
= 6456 3231
imp 1540 7341
imp 3230 7342
= 6479 11
imp 1758 7344
imp 3235 7345
all 7346
spec 3246 96 3247
spec 7347 3020 7348
spec 7343 1564 7349
mp 3228 7350 3684
mp 1749 7351 1905
subst 7238 7239 7139 7340 7352
mp 7215 7237 7353
mp 1002 7354 2292
subst 7125 7140 7023 7214 7355
mp 7124 7138 7356
subst 7021 7024 2732 7123 7357
spec 197 6465 263
subst 7018 7019 2732 7358 7359
mp 6994 7017 7360
mp 2701 7361 3727
subst 6527 6963 2732 6993 7362
subst 6527 2732 6518 6962 7363
mp 6524 6525 7364
intro 7365
mp 6478 6522 7366
+ 6468 0
= 7368 6456
imp 7369 83
all 7370
imp 7371 83
+ 6484 0
= 7373 6479
imp 7374 83
all 7375
imp 7376 83
+ 6479 8
= 6490 7378
imp 7379 83
all 7380
imp 7381 83
imp 322 7382
imp 7377 7383
+ 6688 0
= 7385 6501
imp 7386 83
all 7387
imp 7388 83
+ 6690 0
+ 6501 8
= 7390 7391
imp 7392 83
all 7393
imp 7394 83
imp 92 7395
imp 7389 7396
all 7397
+ 3765 285
+ 7399 111
+ 7400 0
= 7401 96
imp 7402 83
all 7403
imp 7404 83
+ 7400 20
+ 7406 0
= 7407 119
imp 7408 83
all 7409
imp 7410 83
imp 92 7411
imp 7405 7412
all 7413
all 7414
spec 128 6517 263
spec 7415 6464 7416
spec 7398 9 7417
spec 7384 0 7418
= 11 111
imp 7420 83
all 7421
imp 7422 83
+ 6467 0
= 7424 332
imp 7425 83
all 7426
imp 7427 83
+ 6483 0
= 7429 360
imp 7430 83
all 7431
imp 7432 83
= 7373 3801
imp 7434 83
all 7435
imp 7436 83
imp 92 7437
imp 7433 7438
+ 6687 0
= 7440 385
imp 7441 83
all 7442
imp 7443 83
+ 6837 0
= 7445 3814
imp 7446 83
all 7447
imp 7448 83
imp 92 7449
imp 7444 7450
all 7451
+ 7399 0
= 7453 96
imp 7454 83
all 7455
imp 7456 83
+ 7399 20
+ 7458 0
= 7459 119
imp 7460 83
all 7461
imp 7462 83
imp 92 7463
imp 7457 7464
all 7465
all 7466
spec 128 6516 263
spec 7467 342 7468
spec 7452 0 7469
spec 7439 96 7470
= 253 96
imp 7472 83
all 7473
imp 7474 83
= 7429 3860
imp 7476 83
all 7477
imp 7478 83
imp 4524 7479
imp 3855 7480
spec 3880 111 3897
spec 7481 20 7482
mp 3850 7483 3965
= 111 20
spec 4525 20 4526
subst 251 20 111 263 3972
mp 7485 7486 7487
mp 7475 7484 7488
mp 7428 7471 7489
spec 93 96 3977
mp 251 7491 263
mp 7423 7490 7492
mp 7372 7419 7493
mp 166 7494 263
mp 6474 7367 7495
mp 6463 6466 7496
intro 7497
mp 182 330 7498
mp 158 317 7499
+ 6468 20
s 7501
+ 7502 0
= 7503 7501
imp 7504 83
all 7505
imp 7506 83
+ 6517 8
spec 143 7508 263
+ 6456 9
+ 7510 0
= 7511 7501
imp 7512 83
all 7513
imp 7514 83
= 7503 7510
imp 7516 83
all 7517
imp 7518 83
+ 6484 96
s 7520
+ 7521 0
+ 6479 130
= 7522 7523
imp 7524 83
all 7525
imp 7526 83
+ 7523 0
= 7528 8
imp 7529 83
all 7530
imp 7531 83
= 7522 8
imp 7533 83
all 7534
imp 7535 83
imp 7532 7536
imp 7527 7537
+ 6688 111
s 7539
+ 7540 0
= 7541 20
imp 7542 83
all 7543
imp 7544 83
= 7541 8
imp 7546 83
all 7547
imp 7548 83
imp 92 7549
imp 7545 7550
all 7551
+ 6464 147
s 7508
spec 109 7554 263
spec 7552 7553 7555
spec 7538 7508 7556
+ 7554 1
= 7558 7553
spec 7517 1 263
+ 7502 1
= 7561 0
= 0 7510
= 7510 0
+ 7139 4055
+ 7022 1559
= 7566 2731
+ 7027 1568
= 7568 2736
+ 7145 4061
= 7570 2739
imp 7569 7571
imp 557 7572
+ 7035 1580
= 7574 8
+ 7152 4068
= 7576 483
imp 7575 7577
imp 557 7578
all 7579
+ 7044 1593
= 7581 8
+ 7160 4076
= 7583 217
imp 7582 7584
imp 576 7585
all 7586
all 7587
spec 7177 1559 7178
spec 7588 54 7589
spec 7580 2731 7590
spec 7573 0 7591
mp 557 7592 625
+ 5693 1630
= 7594 2780
imp 6580 7595
imp 444 7596
+ 5701 1638
= 7598 483
imp 4728 7599
imp 444 7600
all 7601
+ 7069 1647
= 7603 217
imp 6589 7604
imp 488 7605
all 7606
all 7607
spec 7206 437 7207
spec 7608 54 7609
spec 7602 430 7610
spec 7597 8 7611
mp 444 7612 552
mp 4707 7613 6672
mp 7567 7593 7614
= 7510 7218
imp 4111 7616
imp 7217 7617
= 7523 11
imp 773 7619
imp 7222 7620
all 7621
spec 7233 147 7234
spec 7622 7139 7623
spec 7618 4055 7624
mp 7215 7625 7353
mp 4110 7626 4185
subst 7564 7565 2732 7615 7627
refl 7553
law 7629
subst 7563 7553 2732 7628 7630
= 7554 2732
= 7502 6995
= 7561 6997
imp 2705 7634
imp 7633 7635
= 7521 8
+ 7521 1
= 7638 11
imp 2705 7639
imp 7637 7640
all 7641
= 7540 8
+ 7540 20
= 7644 11
imp 187 7645
imp 7643 7646
all 7647
all 7648
spec 194 7554 263
spec 7649 1 7650
spec 7642 2732 7651
spec 7636 2483 7652
= 7502 0
+ 54 7508
+ 54 7501
= 7656 0
= 7508 7023
= 7501 0
= 7656 1753
imp 7659 7660
imp 1752 7661
= 7520 0
+ 54 7520
= 7664 11
imp 7663 7665
imp 1757 7666
all 7667
spec 1768 7508 1769
spec 7668 1560 7669
spec 7662 7023 7670
mp 1750 7671 1827
+ 6530 2299
+ 4845 2298
= 7674 7022
+ 6534 2303
= 7676 7027
+ 6537 2306
= 7678 7030
imp 7677 7679
imp 444 7680
+ 6542 2311
= 7682 8
+ 6545 2314
= 7684 483
imp 7683 7685
imp 444 7686
all 7687
+ 6551 2320
= 7689 8
+ 6554 2323
= 7691 217
imp 7690 7692
imp 488 7693
all 7694
all 7695
spec 6573 2298 6574
spec 7696 54 7697
spec 7688 7022 7698
spec 7681 0 7699
mp 444 7700 552
+ 4719 2339
= 7702 5693
imp 6746 7703
imp 557 7704
+ 4729 2346
= 7706 483
imp 6752 7707
imp 557 7708
all 7709
+ 4740 2354
= 7711 217
imp 6759 7712
imp 576 7713
all 7714
all 7715
spec 6605 802 6606
spec 7716 54 7717
spec 7710 4705 7718
spec 7705 8 7719
mp 557 7720 625
mp 6744 7721 6821
mp 7675 7701 7722
= 7501 6678
imp 187 7724
imp 6677 7725
= 7520 11
imp 1534 7727
imp 6682 7728
all 7729
spec 6695 8 6696
spec 7730 6530 7731
spec 7726 2299 7732
mp 6675 7733 6956
mp 2426 7734 2473
subst 7659 7673 7023 7723 7735
mp 7658 7672 7736
subst 7657 7024 2732 7123 7737
spec 197 7508 263
subst 7654 7655 2732 7738 7739
mp 7632 7653 7740
mp 2701 7741 3727
subst 7562 6963 2732 6993 7742
subst 7562 2732 7553 7631 7743
mp 7559 7560 7744
intro 7745
mp 7519 7557 7746
+ 6456 0
= 7748 6468
imp 7749 83
all 7750
imp 7751 83
+ 6479 0
= 7753 6484
imp 7754 83
all 7755
imp 7756 83
+ 6484 8
= 7528 7758
imp 7759 83
all 7760
imp 7761 83
imp 166 7762
imp 7757 7763
+ 6501 0
= 7765 6688
imp 7766 83
all 7767
imp 7768 83
+ 7228 0
+ 6688 8
= 7770 7771
imp 7772 83
all 7773
imp 7774 83
imp 92 7775
imp 7769 7776
all 7777
+ 4339 230
+ 7779 0
= 7780 96
imp 7781 83
all 7782
imp 7783 83
+ 7779 20
+ 7785 0
= 7786 119
imp 7787 83
all 7788
imp 7789 83
imp 92 7790
imp 7784 7791
all 7792
all 7793
spec 128 6464 263
spec 7794 6517 7795
spec 7778 147 7796
spec 7764 8 7797
= 4364 6467
imp 7799 83
all 7800
imp 7801 83
= 4369 6483
imp 7803 83
all 7804
imp 7805 83
+ 6483 8
= 7753 7807
imp 7808 83
all 7809
imp 7810 83
imp 6279 7811
imp 7806 7812
= 4381 6687
imp 7814 83
all 7815
imp 7816 83
+ 6687 8
= 4386 7818
imp 7819 83
all 7820
imp 7821 83
imp 92 7822
imp 7817 7823
all 7824
spec 4409 6516 4410
spec 7825 96 7826
spec 7813 0 7827
= 97 207
imp 7829 83
all 7830
imp 7831 83
spec 4434 111 4466
mp 4422 7833 4537
spec 3957 111 3958
mp 6448 7835 263
mp 7832 7834 7836
mp 7802 7828 7837
imp 1540 6279
spec 94 96 263
spec 7839 0 7840
subst 262 0 96 263 4545
mp 1534 7841 7842
mp 3911 7838 7843
mp 7752 7798 7844
mp 178 7845 263
mp 7515 7747 7846
mp 7507 7509 7847
intro 7848
mp 3988 3990 7849
mp 92 7500 7850
intro 7851
intro 7852
intro 7853
intro 7854
gen 7855
gen 7856
gen 7857
gen 7858
gen 7859
spec 6455 207 7860
spec 6447 96 7861
spec 6439 20 7862
spec 6431 8 7863
spec 6424 0 7864
mp 265 7865 263
mp 264 7866 263
mp 235 7867 263
mp 251 7868 263
intro 7869
= 3928 285
imp 7871 83
all 7872
imp 7873 83
= 10 206
imp 7875 83
all 7876
imp 7877 83
imp 7874 7878
imp 4575 7879
imp 275 7880
+ 287 0
= 7882 296
imp 7883 83
all 7884
imp 7885 83
imp 7886 178
imp 4584 7887
imp 4583 7888
all 7889
= 318 4596
imp 7891 83
all 7892
imp 7893 83
imp 7894 178
imp 4595 7895
imp 4594 7896
all 7897
all 7898
= 318 111
imp 7900 83
all 7901
imp 7902 83
imp 7903 178
imp 4595 7904
imp 4607 7905
all 7906
all 7907
all 7908
imp 105 83
= 10 96
imp 7911 83
all 7912
imp 7913 83
imp 7910 7914
spec 180 8 263
spec 7915 0 7916
+ 4627 8
s 7918
+ 7919 0
= 7920 7918
imp 7921 83
all 7922
imp 7923 83
+ 4676 0
spec 143 7925 263
+ 341 258
+ 7927 20
+ 7928 0
= 7929 7918
imp 7930 83
all 7931
imp 7932 83
= 7920 7928
imp 7934 83
all 7935
imp 7936 83
+ 4643 20
s 7938
+ 7939 0
+ 331 245
+ 7941 96
= 7940 7942
imp 7943 83
all 7944
imp 7945 83
+ 7942 0
= 7947 8
imp 7948 83
all 7949
imp 7950 83
= 7940 8
imp 7952 83
all 7953
imp 7954 83
imp 7951 7955
imp 7946 7956
+ 4857 96
s 7958
+ 7959 0
= 7960 20
imp 7961 83
all 7962
imp 7963 83
= 7960 8
imp 7965 83
all 7966
imp 7967 83
imp 92 7968
imp 7964 7969
all 7970
+ 4622 130
+ 7972 8
s 7925
spec 109 7974 263
spec 7971 7973 7975
spec 7957 7925 7976
+ 7974 1
= 7978 7973
spec 7935 1 263
+ 7919 1
= 7981 0
= 0 7928
= 7928 0
+ 427 4688
+ 55 7985
+ 7986 5178
+ 7985 5177
= 7988 4689
+ 199 429
+ 7990 1319
= 7991 430
+ 55 7990
+ 7993 5185
= 7994 4711
imp 7992 7995
imp 444 7996
+ 433 447
+ 7998 1327
= 7999 8
+ 55 7998
+ 8001 1387
= 8002 483
imp 8000 8003
imp 444 8004
all 8005
+ 434 470
+ 8007 1339
= 8008 8
+ 55 8007
+ 8010 1395
= 8011 217
imp 8009 8012
imp 488 8013
all 8014
all 8015
+ 450 491
+ 8017 96
= 8018 8
+ 55 8017
+ 8020 517
= 8021 217
imp 8019 8022
imp 488 8023
all 8024
all 8025
all 8026
spec 533 7985 546
spec 8027 5177 8028
spec 8016 54 8029
spec 8006 4689 8030
spec 7997 0 8031
mp 444 8032 552
+ 51 429
+ 8034 5222
= 8035 4761
imp 915 8036
imp 557 8037
+ 51 447
+ 8039 1432
= 8040 483
imp 5590 8041
imp 557 8042
all 8043
+ 51 470
+ 8045 1440
= 8046 217
imp 924 8047
imp 576 8048
all 8049
all 8050
+ 51 491
+ 8052 590
= 8053 217
imp 5601 8054
imp 576 8055
all 8056
all 8057
all 8058
spec 606 4688 619
spec 8059 5176 8060
spec 8051 54 8061
spec 8044 4688 8062
spec 8038 8 8063
mp 557 8064 625
mp 5585 8065 5649
mp 7989 8033 8066
= 7972 7986
+ 414 7990
= 7927 8069
+ 8069 0
= 7928 8071
imp 187 8072
imp 8070 8073
= 7941 8
= 7942 11
imp 1534 8076
imp 8075 8077
all 8078
+ 359 242
= 8080 8
+ 8080 20
= 8082 11
imp 187 8083
imp 8081 8084
all 8085
all 8086
spec 194 7972 263
spec 8087 8 8088
spec 8079 7986 8089
spec 8074 5178 8090
= 7927 0
+ 427 4870
+ 51 8093
+ 5929 8094
+ 5928 8093
= 8096 7985
+ 1033 1316
= 8098 7990
+ 51 1316
+ 5935 8100
= 8101 7993
imp 8099 8102
imp 444 8103
+ 1044 1325
= 8105 8
+ 3306 1386
= 8107 483
imp 8106 8108
imp 444 8109
all 8110
+ 1059 1337
= 8112 8
+ 3313 1394
= 8114 217
imp 8113 8115
imp 488 8116
all 8117
all 8118
spec 5963 8093 5964
spec 8119 54 8120
spec 8111 7985 8121
spec 8104 0 8122
mp 444 8123 552
+ 5927 4870
= 8125 4688
+ 51 1027
+ 5974 8127
= 8128 8034
imp 3117 8129
imp 864 8130
= 3118 8
+ 1158 1431
= 8133 876
imp 8132 8134
imp 864 8135
all 8136
+ 1166 1439
= 8138 217
imp 3126 8139
imp 881 8140
all 8141
all 8142
spec 6002 4870 6003
spec 8143 1 8144
spec 8137 4688 8145
spec 8131 8 8146
mp 864 8147 912
+ 6009 4960
= 8149 4803
imp 3159 8150
imp 557 8151
= 3162 483
imp 4807 8153
imp 557 8154
all 8155
= 3168 217
imp 3167 8157
imp 576 8158
all 8159
all 8160
spec 6031 4697 6032
spec 8161 54 8162
spec 8156 4687 8163
spec 8152 20 8164
mp 557 8165 625
mp 4799 8166 4839
mp 8126 8148 8167
mp 8097 8124 8168
= 130 8094
= 7927 6043
imp 779 8171
imp 6042 8172
= 7941 11
imp 1556 8174
imp 6047 8175
all 8176
spec 6057 130 6058
spec 8177 5929 8178
spec 8173 8094 8179
mp 6041 8180 6185
= 1260 0
+ 5175 5028
+ 4699 5027
= 8184 8093
+ 5184 5036
= 8186 8100
imp 1627 8187
imp 864 8188
= 1628 8
= 1632 876
imp 8190 8191
imp 864 8192
all 8193
= 1640 217
imp 1637 8195
imp 881 8196
all 8197
all 8198
spec 5213 5027 5214
spec 8199 1 8200
spec 8194 8093 8201
spec 8189 0 8202
mp 864 8203 912
+ 4759 5080
= 8205 8127
imp 1672 8206
imp 864 8207
= 1676 876
imp 5085 8209
imp 864 8210
all 8211
= 1683 217
imp 1681 8213
imp 881 8214
all 8215
all 8216
spec 5499 5026 5500
spec 8217 1 8218
spec 8212 4870 8219
spec 8208 8 8220
mp 864 8221 912
mp 5078 8222 5148
mp 8185 8204 8223
= 1260 5284
imp 1534 8225
imp 1773 8226
= 1557 11
imp 1540 8228
imp 1757 8229
all 8230
spec 1768 20 1769
spec 8231 5175 8232
spec 8227 5028 8233
mp 5283 8234 5300
mp 5151 8235 5392
subst 8182 8183 8094 8224 8236
spec 197 20 263
subst 779 1763 8094 8237 8238
mp 8170 8181 8239
subst 8092 8095 7986 8169 8240
mp 8068 8091 8241
mp 5282 8242 5348
subst 7984 7987 4690 8067 8243
refl 7973
law 8245
subst 7983 7973 4690 8244 8246
= 7974 4690
= 7919 2731
= 7981 5655
imp 2705 8250
imp 8249 8251
= 7939 8
+ 7939 1
= 8254 11
imp 2705 8255
imp 8253 8256
all 8257
= 7959 8
+ 7959 20
= 8260 11
imp 187 8261
imp 8259 8262
all 8263
all 8264
spec 194 7974 263
spec 8265 1 8266
spec 8258 4690 8267
spec 8252 5550 8268
= 7919 0
+ 54 7925
+ 54 7918
= 8272 0
= 7925 5680
= 7918 0
= 8272 5284
imp 8275 8276
imp 1773 8277
= 7938 0
+ 54 7938
= 8280 11
imp 8279 8281
imp 1757 8282
all 8283
spec 1768 7925 1769
spec 8284 5175 8285
spec 8278 5680 8286
mp 5283 8287 5300
+ 4696 5447
+ 4695 5446
= 8290 4695
+ 4708 5451
= 8292 5686
imp 6744 8293
imp 557 8294
= 6745 8
= 7702 483
imp 8296 8297
imp 557 8298
all 8299
= 7706 217
imp 6752 8301
imp 576 8302
all 8303
all 8304
spec 4747 5446 4748
spec 8305 54 8306
spec 8300 4695 8307
spec 8295 0 8308
mp 557 8309 625
+ 4758 5479
= 8311 4758
imp 5837 8312
imp 444 8313
= 6780 483
imp 5844 8315
imp 444 8316
all 8317
= 6784 217
imp 5852 8319
imp 488 8320
all 8321
all 8322
spec 4791 5176 4792
spec 8323 54 8324
spec 8318 4694 8325
spec 8314 8 8326
mp 444 8327 552
mp 5835 8328 5900
mp 8291 8310 8329
= 7918 4847
imp 88 8331
imp 4846 8332
= 7938 11
imp 187 8334
imp 4851 8335
all 8336
spec 4864 0 4865
spec 8337 4696 8338
spec 8333 5447 8339
mp 4844 8340 5444
mp 5508 8341 5541
subst 8275 8289 5680 8330 8342
mp 8274 8288 8343
subst 8273 5681 4690 5769 8344
spec 197 7925 263
subst 8270 8271 4690 8345 8346
mp 8248 8269 8347
mp 5652 8348 6207
subst 7982 5551 4690 5651 8349
subst 7982 4690 7973 8247 8350
mp 7979 7980 8351
intro 8352
mp 7937 7977 8353
+ 7927 0
= 8355 4627
imp 8356 83
all 8357
imp 8358 83
+ 7941 0
= 8360 4643
imp 8361 83
all 8362
imp 8363 83
+ 4643 8
= 7947 8365
imp 8366 83
all 8367
imp 8368 83
imp 105 8369
imp 8364 8370
+ 8080 0
= 8372 4857
imp 8373 83
all 8374
imp 8375 83
+ 8082 0
+ 4857 8
= 8377 8378
imp 8379 83
all 8380
imp 8381 83
imp 92 8382
imp 8376 8383
all 8384
+ 384 228
+ 8386 0
= 8387 96
imp 8388 83
all 8389
imp 8390 83
+ 8386 20
+ 8392 0
= 8393 119
imp 8394 83
all 8395
imp 8396 83
imp 92 8397
imp 8391 8398
all 8399
all 8400
spec 128 7972 263
spec 8401 4676 8402
spec 8385 8 8403
spec 8371 0 8404
+ 341 0
= 8406 4626
imp 8407 83
all 8408
imp 8409 83
= 4418 4642
imp 8411 83
all 8412
imp 8413 83
+ 4642 8
= 8360 8415
imp 8416 83
all 8417
imp 8418 83
imp 4363 8419
imp 8414 8420
= 4423 4856
imp 8422 83
all 8423
imp 8424 83
+ 6052 0
+ 4856 8
= 8426 8427
imp 8428 83
all 8429
imp 8430 83
imp 92 8431
imp 8425 8432
all 8433
= 4435 96
imp 8435 83
all 8436
imp 8437 83
= 4440 119
imp 8439 83
all 8440
imp 8441 83
imp 92 8442
imp 8438 8443
all 8444
all 8445
spec 128 4622 263
spec 8446 4675 8447
spec 8434 130 8448
spec 8421 96 8449
= 112 130
imp 8451 83
all 8452
imp 8453 83
= 253 258
imp 8455 83
all 8456
imp 8457 83
+ 258 8
= 4418 8459
imp 8460 83
all 8461
imp 8462 83
imp 166 8463
imp 8458 8464
= 4476 245
imp 8466 83
all 8467
imp 8468 83
+ 6173 0
+ 245 8
= 8470 8471
imp 8472 83
all 8473
imp 8474 83
imp 92 8475
imp 8469 8476
all 8477
= 237 96
imp 8479 83
all 8480
imp 8481 83
= 4492 119
imp 8483 83
all 8484
imp 8485 83
imp 92 8486
imp 8482 8487
all 8488
all 8489
spec 128 96 263
spec 8490 9 8491
spec 8478 147 8492
spec 8465 20 8493
= 96 9
spec 7839 9 7840
subst 3960 9 96 263 3962
mp 8495 8496 8497
mp 8454 8494 8498
imp 4111 166
spec 94 147 263
spec 8500 20 8501
mp 4595 8502 263
mp 7914 8499 8503
mp 8410 8450 8504
mp 7903 8505 263
mp 8359 8405 8506
mp 92 8507 263
mp 7933 8354 8508
mp 7924 7926 8509
intro 8510
mp 154 7917 8511
intro 8512
intro 8513
intro 8514
gen 8515
gen 8516
gen 8517
gen 8518
spec 7909 206 8519
spec 7899 207 8520
spec 7890 111 8521
spec 7881 96 8522
mp 266 8523 263
mp 265 8524 263
mp 234 8525 263
mp 250 263 8526
mp 251 7870 8527
intro 8528
mp 234 263 263
mp 235 8529 8530
mp 262 263 8531
intro 8532
mp 261 6418 8533
intro 8534
dne 8535
intro 8536
imp 260 83
imp 252 8538
mp 260 263 263
intro 8540
intro 8541
mp 8539 263 8542
intro 8543
dne 8544
mp 260 8537 8545
intro 8546
mp 252 263 263
intro 8548
intro 8549
mp 8539 263 8550
intro 8551
dne 8552
mp 252 8547 8553
intro 8554
imp 244 83
imp 236 8556
mp 244 263 263
intro 8558
intro 8559
mp 8557 263 8560
intro 8561
dne 8562
mp 244 8555 8563
intro 8564
mp 236 263 263
intro 8566
intro 8567
mp 8557 263 8568
intro 8569
dne 8570
mp 236 8565 8571
intro 8572
intro 8573
intro 8574
intro 8575
intro 8576
gen 8577
gen 8578
gen 8579
gen 8580
gen 8581
gen 8582
gen 8583
intro 8584
* 230 8
+ 8586 207
* 206 8
+ 8588 111
+ 8587 8589
= 8590 0
* 208 0
+ 8592 210
+ 230 206
* 8594 8
+ 207 111
+ 8595 8596
= 8597 0
+ 70 210
* 96 8
+ 8600 8596
+ 8600 0
= 8601 8602
refl 8599
law 8604
subst 8603 210 8 263 8605
+ 64 8596
= 8597 8607
refl 8593
law 8609
subst 8608 208 20 263 8610
subst 8598 8599 217 8606 8611
* 0 207
* 0 206
+ 96 111
+ 8614 8615
+ 8613 8616
= 0 8597
+ 8613 8614
+ 8619 8615
* 8 206
* 8 230
+ 8621 8622
+ 8623 0
+ 8622 0
+ 8621 8625
= 8624 8626
* 20 230
+ 8628 8
+ 8629 0
+ 8628 11
= 8630 8631
all 8632
spec 26 8613 263
spec 8633 8614 8634
spec 8627 8615 8635
+ 8619 210
+ 8623 8596
= 8638 8624
+ 0 207
= 253 8640
spec 18 111 263
spec 8641 96 8642
refl 8637
law 8644
subst 8639 210 8615 8643 8645
+ 0 8596
= 8597 8647
= 8595 0
+ 207 206
* 8650 0
+ 206 230
* 8652 8
= 8653 0
+ 214 212
+ 8588 8586
= 8656 0
+ 8613 212
+ 8621 8586
+ 8621 0
= 8659 8660
* 230 0
* 0 230
= 8662 8663
spec 66 206 263
spec 8664 0 8665
refl 8658
law 8667
subst 8661 212 8614 8666 8668
+ 0 8586
= 8656 8670
= 212 8614
spec 66 207 263
spec 8672 0 8673
refl 8655
law 8675
subst 8671 214 8613 8674 8676
subst 8657 8658 8619 8669 8677
* 8652 0
+ 212 8662
= 8679 8680
* 3920 0
+ 8662 59
= 8682 8683
all 8684
spec 80 207 263
spec 8685 206 8686
spec 8681 0 8687
subst 8654 8655 8619 8678 8688
= 8595 64
+ 0 230
= 237 8691
spec 18 206 263
spec 8692 207 8693
refl 8592
law 8695
subst 8690 208 8650 8694 8696
subst 8649 8651 8619 8689 8697
subst 8648 8592 8619 8698 8610
subst 8598 8637 8620 8646 8699
subst 8598 8620 8617 8636 8700
subst 8618 8593 8617 8701 8610
+ 8614 111
+ 8613 96
+ 8703 8704
+ 8622 207
+ 8621 111
+ 8706 8707
= 8708 0
+ 8613 8615
+ 8614 8710
+ 8622 8660
= 8712 8626
* 20 285
+ 8714 11
+ 8714 0
+ 8 8716
= 8715 8717
all 8718
spec 37 8614 263
spec 8719 8613 8720
spec 8713 8615 8721
+ 111 8704
+ 8614 8723
+ 207 8707
+ 8622 8725
= 8726 8625
= 8725 0
+ 8613 210
+ 8621 8596
= 8730 8660
refl 8729
law 8732
subst 8731 210 8615 8643 8733
+ 207 8660
+ 8621 253
= 8735 8736
+ 206 11
+ 8 4476
= 8738 8739
all 8740
spec 37 111 263
spec 8741 8613 8742
spec 8737 96 8743
subst 8728 8729 8710 8734 8744
refl 8724
law 8746
subst 8727 8723 8710 8745 8747
+ 8706 0
+ 8622 253
= 8749 8750
+ 8714 8
+ 8752 0
= 8753 8715
all 8754
spec 26 8614 263
spec 8755 111 8756
spec 8751 8704 8757
subst 8709 8724 8711 8748 8758
subst 8709 8711 8617 8722 8759
+ 8703 215
+ 8706 8589
= 8762 8749
+ 0 111
= 8589 8764
refl 215
law 8766
subst 8765 214 8613 8674 8767
refl 8761
law 8769
subst 8763 215 8704 8768 8770
+ 0 8589
= 8590 8772
= 8587 8640
refl 213
law 8775
subst 8774 212 8614 8666 8776
refl 216
law 8778
subst 8773 213 8703 8777 8779
subst 8591 8761 8705 8771 8780
subst 8591 8705 8617 8760 8781
subst 8591 8617 8593 8702 8782
subst 8591 8593 217 8612 8783
intro 8784
intro 8785
gen 8786
gen 8787
gen 8788
gen 8789
gen 8790
gen 8791
gen 8792
mp 227 8585 8793
intro 8794
+ 433 8
= 0 8796
= 8796 0
spec 6 0 263
= 8796 16
refl 200
law 8801
subst 8800 199 1 1877 8802
subst 8798 5 0 8799 8803
subst 8797 200 0 8804 8802
subst 187 0 200 8805 263
intro 8806
gen 8807
gen 8808
gen 8809
mp 205 8795 8810
intro 8811
spec 18 0 263
spec 17 54 8813
+ 8 54
= 0 8815
= 8815 0
s 2
s 2447
= 8819 147
refl 8818
law 8821
subst 8820 2 0 2250 8822
addS 0 1
law 8824
subst 8817 8818 147 8823 8825
refl 2893
law 8827
subst 8816 2893 147 8826 8828
subst 4111 2893 196 8814 8829
gen 8830
mp 198 8812 8831
intro 8832
= 210 0
+ 8 20
+ 20 96
= 8836 28
refl 8835
law 8838
subst 8837 20 0 263 8839
+ 0 96
= 210 8841
refl 188
law 8843
subst 8842 96 8 263 8844
subst 8834 8835 11 8840 8845
intro 8846
intro 8847
gen 8848
gen 8849
gen 8850
gen 8851
mp 195 8833 8852
intro 8853
imp 158 83
spec 180 0 263
spec 179 8 8856
mp 8855 8857 263
mp 166 263 8858
intro 8859
dne 8860
intro 8861
gen 8862
gen 8863
mp 185 8854 8864
intro 8865
imp 262 83
spec 169 0 263
spec 168 8 8868
imp 7910 327
spec 160 8 263
spec 8870 0 8871
mp 154 8872 263
mp 158 8869 8873
imp 187 105
spec 94 8 263
spec 8875 0 8876
subst 262 0 8 263 4545
mp 88 8877 8878
mp 92 263 8879
intro 8880
mp 8867 8874 8881
intro 8882
gen 8883
gen 8884
mp 181 8866 8885
intro 8886
= 131 20
imp 8888 83
all 8889
imp 8890 83
spec 143 8 263
= 318 20
imp 8893 83
all 8894
imp 8895 83
imp 92 322
imp 8896 8897
= 246 20
imp 8899 83
all 8900
imp 8901 83
imp 92 4363
imp 8902 8903
all 8904
spec 109 9 263
spec 8905 0 8906
spec 8898 8 8907
imp 187 83
imp 8909 322
imp 105 8910
spec 169 8 263
spec 8911 0 8912
mp 92 8913 263
mp 162 8914 263
mp 166 8908 8915
mp 158 8916 263
mp 8891 8892 8917
intro 8918
dne 8919
intro 8920
intro 8921
gen 8922
gen 8923
mp 174 8887 8924
intro 8925
spec 152 0 263
mp 146 8927 263
= 246 96
imp 8929 83
all 8930
imp 8931 83
spec 8930 0 263
= 8471 0
= 0 117
refl 119
law 8936
subst 8935 119 20 263 8937
subst 251 20 119 8938 3972
= 8471 112
refl 8
law 8941
subst 270 8 147 263 8942
+ 54 8841
= 0 341
+ 96 196
+ 111 2296
= 8947 0
+ 54 97
+ 111 8
+ 54 8950
= 8951 196
= 112 8764
spec 18 96 263
spec 8953 0 8954
refl 8949
law 8956
subst 8952 97 8841 8955 8957
+ 111 196
+ 54 112
= 8959 8960
+ 207 11
+ 8 253
= 8962 8963
all 8964
spec 37 96 263
spec 8965 54 8966
spec 8961 0 8967
subst 8948 8949 8944 8958 8968
= 341 112
refl 4622
law 8971
subst 8970 147 196 8830 8972
subst 6062 8946 8944 8969 8973
subst 8945 4622 8944 8974 8972
+ 1260 0
+ 1557 8
= 8977 0
+ 1557 0
= 8979 8960
+ 2296 0
+ 54 11
= 8981 8982
all 8983
spec 26 54 263
spec 8984 96 8985
spec 8980 0 8986
subst 8978 8949 8944 8958 8987
= 8471 16
+ 96 54
spec 8953 54 8954
+ 111 54
= 0 8992
= 8992 0
s 1846
s 2189
= 8996 147
refl 8995
law 8998
subst 8997 1846 96 1848 8999
addS 96 1
law 9001
subst 8994 8995 258 9000 9002
refl 8990
law 9004
subst 8993 8990 258 9003 9005
subst 1556 8990 1260 8991 9006
refl 318
law 9008
subst 8989 258 1260 9007 9009
subst 8934 8976 8944 8988 9010
subst 8934 8944 4622 8975 9011
subst 8940 147 8 8943 9012
subst 8934 119 20 8939 9013
mp 8893 8933 9014
intro 9015
mp 8932 263 9016
intro 9017
gen 9018
mp 150 8928 9019
intro 9020
dne 9021
mp 8896 263 9022
intro 9023
= 96 97
subst 262 0 1 263 4545
= 0 1846
refl 1924
law 9028
subst 9027 1924 20 1926 9029
subst 9025 1 0 9026 9030
subst 1534 28 8 263 9031
mp 40 263 9032
intro 9033
dne 9034
mp 8896 263 9035
intro 9036
mp 146 9024 9037
intro 9038
dne 9039
mp 8896 263 9040
intro 9041
gen 9042
mp 91 263 9043
intro 9044
dne 9045
intro 9046
intro 9047
gen 9048
gen 9049
mp 170 8926 9050
intro 9051
= 11 130
imp 9053 83
all 9054
imp 9055 83
imp 182 9056
all 9057
imp 160 9058
all 9059
imp 86 83
= 11 1
imp 9062 83
all 9063
imp 9064 83
imp 9061 9065
all 9066
ind 160
spec 86 0 263
mp 86 263 9069
intro 9070
dne 9071
intro 9072
gen 9073
mp 9067 9068 9074
= 28 258
imp 9076 83
all 9077
imp 9078 83
spec 137 0 263
spec 136 20 9080
imp 3911 83
imp 9082 7423
spec 9083 0 263
= 246 9
imp 9085 83
all 9086
imp 9087 83
imp 3911 9088
spec 137 20 263
spec 9089 0 9090
mp 105 9091 263
subst 4363 147 8 8943 9092
mp 8896 263 9093
intro 9094
mp 7910 9084 9095
mp 327 9081 9096
subst 3790 147 8 8943 9097
mp 9079 263 9098
intro 9099
gen 9100
mp 150 8928 9101
intro 9102
dne 9103
mp 9056 263 9104
intro 9105
= 11 258
imp 9107 83
all 9108
imp 9109 83
spec 86 9 263
subst 9110 1 0 9026 9111
mp 9056 263 9112
intro 9113
mp 146 9106 9114
intro 9115
dne 9116
intro 9117
gen 9118
intro 9119
gen 9120
mp 9060 9075 9121
mp 161 9052 9122
intro 9123
= 147 1
imp 9125 83
= 9 147
imp 9127 83
all 9128
imp 9129 83
imp 9126 9130
imp 152 9131
all 9132
imp 3716 83
= 1 147
imp 9135 83
all 9136
imp 9137 83
imp 9134 9138
ind 152
mp 3716 263 3722
intro 9141
dne 9142
intro 9143
mp 9139 9140 9144
= 147 147
spec 9128 0 263
mp 9146 9147 6371
intro 9148
intro 9149
intro 9150
gen 9151
mp 9133 9145 9152
mp 153 9124 9153
intro 9154
nz 0
law 9156
+ 8 147
= 9158 2447
+ 0 9
= 9160 2
= 9 1
imp 9161 9162
+ 0 130
= 9164 16
= 130 8
imp 9165 9166
all 9167
spec 49 147 263
spec 9168 1 9169
spec 9163 8 9170
+ 20 9
= 9172 0
+ 130 8
= 9174 0
= 0 1924
refl 2447
law 9177
subst 9176 2447 8 2449 9178
subst 9175 8 2447 9179 263
+ 54 16
= 0 9174
+ 1763 8
= 9183 0
+ 54 21
= 9185 196
= 28 45
spec 18 8 263
spec 9187 0 9188
refl 8982
law 9190
subst 9186 11 16 9189 9191
+ 1763 0
+ 54 28
= 9193 9194
spec 8984 8 8985
spec 9195 0 9196
subst 9184 8982 9181 9192 9197
= 9174 16
spec 9187 54 9188
+ 20 54
= 0 9201
= 9201 0
s 1924
= 9204 147
refl 8819
law 9206
subst 9205 2447 8 2449 9207
addS 8 1
law 9209
subst 9203 8819 9 9208 9210
refl 8815
law 9212
subst 9202 8815 9 9211 9213
subst 773 8815 2296 9200 9214
refl 10
law 9216
subst 9199 9 2296 9215 9217
subst 9175 8981 9181 9198 9218
subst 9182 10 9181 9219 9217
+ 8 196
+ 20 2296
= 9222 0
+ 20 196
= 9224 9194
+ 96 11
+ 8 97
= 9226 9227
all 9228
spec 37 8 263
spec 9229 54 9230
spec 9225 0 9231
subst 9223 8982 9181 9192 9232
= 9172 28
refl 9158
law 9235
subst 9234 147 196 8830 9236
subst 9173 9221 9181 9233 9237
subst 9173 9181 10 9220 9238
subst 9173 10 2447 9180 9239
mp 9159 9171 9240
mp 9125 9157 9241
mp 83 263 9242
intro 9243
gen 9244
mp 141 263 9245
intro 9246
dne 9247
intro 9248
gen 9249
mp 144 9155 9250
intro 9251
= 318 130
imp 9253 83
all 9254
imp 9255 83
spec 9254 0 263
= 8459 147
= 0 119
refl 28
law 9260
subst 9259 28 8 263 9261
subst 270 8 28 9262 8942
= 8459 0
+ 54 45
s 28
s 119
= 0 9267
= 9267 0
+ 45 54
+ 8 96
+ 9271 54
= 9272 0
+ 0 1763
= 9221 8982
spec 37 0 263
spec 36 54 9276
spec 9275 20 9277
+ 0 9201
+ 8 8990
= 9280 11
= 97 8841
spec 18 20 263
spec 9282 54 9283
refl 9279
law 9285
subst 9281 9201 1763 9284 9286
+ 9271 0
= 9288 9227
spec 26 0 263
spec 25 20 9290
spec 9289 54 9291
subst 9273 9279 9274 9287 9292
subst 9273 9274 9265 9278 9293
s 45
= 0 9272
+ 45 1
s 9297
+ 9271 1
s 9299
= 9300 147
add0 45
law 9302
refl 9298
law 9304
subst 9301 9297 45 9303 9305
addS 45 1
law 9307
subst 9273 9298 9295 9306 9308
refl 9270
law 9310
subst 9296 9270 9295 9309 9311
= 9267 147
spec 9282 0 9283
refl 9266
law 9315
subst 9313 28 45 9314 9316
subst 9269 9295 9270 9312 9317
subst 9269 9270 9265 9294 9318
subst 9268 9266 9265 9319 9316
+ 1260 8
= 9321 0
+ 54 119
= 9323 196
refl 9194
law 9325
subst 9324 28 45 9314 9326
= 8976 8949
spec 8984 20 8985
spec 9328 0 9329
subst 9322 9194 9265 9327 9330
= 8459 16
= 0 8990
= 8990 0
= 8995 147
refl 9204
law 9336
subst 9335 1924 20 1926 9337
addS 20 1
law 9339
subst 9334 9204 130 9338 9340
refl 9201
law 9342
subst 9333 9201 130 9341 9343
subst 779 9201 1763 9284 9344
refl 131
law 9346
subst 9332 130 1763 9345 9347
subst 9264 9193 9265 9331 9348
subst 9264 9265 9266 9320 9349
subst 9258 28 8 9263 9350
mp 132 9257 9351
intro 9352
mp 9256 263 9353
intro 9354
gen 9355
mp 91 263 9356
intro 9357
dne 9358
intro 9359
gen 9360
gen 9361
mp 138 9252 9362
intro 9363
+ 207 96
+ 9365 0
= 9366 117
imp 9367 83
all 9368
imp 9369 83
+ 206 111
+ 9371 0
= 9372 9365
imp 9373 83
all 9374
imp 9375 83
+ 9365 11
= 9377 117
spec 9374 11 263
+ 9371 21
= 9380 8841
= 0 6173
refl 6331
law 9383
subst 9382 6331 111 263 9384
refl 111
law 9386
subst 6426 111 6331 9385 9387
= 9380 8470
= 0 8950
refl 97
law 9391
subst 9390 97 20 263 9392
subst 251 20 97 9393 3972
= 9380 0
+ 96 207
+ 8 9396
+ 0 9397
+ 6331 97
+ 6173 8950
= 0 9400
= 9400 0
+ 8 207
+ 9403 8841
+ 20 206
+ 8 111
+ 9405 9406
= 9407 0
+ 0 9396
+ 8 9409
spec 9229 0 9230
spec 35 9396 9411
+ 207 8841
+ 8 9413
+ 206 9406
+ 20 9415
= 9416 28
= 9415 0
+ 0 9365
+ 8 9371
= 9420 11
+ 0 206
= 4476 9422
spec 18 207 263
spec 9423 96 9424
refl 9419
law 9426
subst 9421 9365 9396 9425 9427
+ 230 11
+ 8 237
= 9429 9430
all 9431
spec 37 207 263
spec 9432 0 9433
spec 8740 96 9434
subst 9418 9419 9409 9428 9435
refl 9414
law 9437
subst 9417 9413 9409 9436 9438
+ 9405 0
+ 20 4476
= 9440 9441
+ 119 0
= 9443 9226
all 9444
spec 26 8 263
spec 9445 207 9446
spec 9442 8841 9447
subst 9408 9414 9410 9439 9448
subst 9408 9410 9398 9412 9449
+ 9403 97
+ 9405 8950
= 9452 9440
refl 9451
law 9454
subst 9453 97 8841 8955 9455
+ 0 8950
= 9400 9457
spec 9423 8 9424
refl 9399
law 9460
subst 9458 6331 9403 9459 9461
subst 9402 9451 9404 9456 9462
subst 9402 9404 9398 9450 9463
subst 9401 9399 9398 9464 9461
+ 9396 16
+ 111 206
+ 9467 8835
= 9468 0
+ 0 9403
+ 96 9470
+ 8 9405
+ 111 9472
= 9473 0
+ 96 9403
+ 0 9475
+ 111 9405
+ 8 9477
= 9478 11
+ 111 28
+ 20 112
= 9480 9481
spec 8965 8 8966
spec 9482 207 9483
refl 9476
law 9485
subst 9479 9475 9397 9484 9486
+ 111 11
+ 8 112
= 9488 9489
spec 8965 0 8966
spec 9490 9403 9491
subst 9474 9476 9398 9487 9492
+ 207 16
+ 96 9494
+ 206 8835
+ 111 9496
= 9497 112
= 9496 0
+ 0 6331
+ 8 6173
= 9501 11
refl 9500
law 9503
subst 9502 6331 9403 9459 9504
spec 8740 8 9434
subst 9499 9500 9470 9505 9506
refl 9495
law 9508
subst 9498 9494 9470 9507 9509
+ 9467 0
+ 111 4476
= 9511 9512
+ 6331 0
= 9514 8962
all 9515
spec 26 96 263
spec 9516 207 9517
spec 9513 16 9518
subst 9469 9495 9471 9510 9519
subst 9469 9471 9398 9493 9520
+ 9396 11
+ 9467 21
= 9523 9511
refl 9522
law 9525
subst 9524 11 16 9189 9526
+ 0 21
= 9380 9528
refl 9377
law 9530
subst 9529 9365 9396 9425 9531
subst 9395 9522 9466 9527 9532
subst 9395 9466 9398 9521 9533
subst 9395 9398 9399 9465 9534
subst 9389 97 20 9394 9535
subst 9381 6331 111 9388 9536
mp 9378 9379 9537
intro 9538
mp 9376 263 9539
intro 9540
gen 9541
mp 100 263 9542
intro 9543
dne 9544
mp 9370 263 9545
intro 9546
gen 9547
mp 115 263 9548
intro 9549
dne 9550
intro 9551
intro 9552
gen 9553
gen 9554
gen 9555
gen 9556
mp 129 9364 9557
intro 9558
= 112 20
imp 9560 83
all 9561
imp 9562 83
= 9488 20
spec 7473 11 263
+ 207 21
= 9566 0
= 9566 16
+ 207 20
= 0 9569
refl 8950
law 9571
subst 9570 8950 96 263 9572
refl 96
law 9574
subst 6420 96 8950 9573 9575
+ 0 9406
+ 8950 0
+ 9569 8
= 0 9579
= 9579 0
+ 9406 0
+ 20 207
+ 9583 8
= 9584 0
+ 8 8764
spec 35 111 9411
+ 20 6331
= 9588 28
spec 8641 0 8642
refl 9489
law 9591
subst 9589 112 8764 9590 9592
+ 9583 0
+ 20 253
= 9594 9595
spec 9445 111 9446
spec 9596 0 9597
subst 9585 9489 9586 9593 9598
subst 9585 9586 9577 9587 9599
= 9579 16
spec 8641 8 8642
refl 9578
law 9603
subst 9601 8950 9406 9602 9604
subst 9581 9582 9577 9600 9605
subst 9580 9578 9577 9606 9604
+ 111 16
+ 207 8835
= 9609 0
+ 8 9569
= 9611 11
refl 9457
law 9613
subst 9612 8950 9406 9602 9614
spec 8741 0 8742
spec 8964 8 9616
subst 9610 9457 9577 9615 9617
= 9566 253
refl 9488
law 9620
subst 9619 11 16 9189 9621
subst 9567 9608 9577 9618 9622
subst 9567 9577 9578 9607 9623
subst 9568 8950 96 9576 9624
subst 9567 97 20 9394 9625
mp 9564 9565 9626
intro 9627
mp 7475 263 9628
intro 9629
gen 9630
mp 100 263 9631
intro 9632
dne 9633
mp 9563 263 9634
intro 9635
gen 9636
mp 100 263 9637
intro 9638
dne 9639
intro 9640
intro 9641
gen 9642
gen 9643
gen 9644
mp 110 9559 9645
intro 9646
= 2447 0
spec 90 1 263
= 1924 0
subst 9650 8 0 263 2449
mp 9648 9649 9651
intro 9652
intro 9653
gen 9654
gen 9655
mp 95 9647 9656
intro 9657
spec 84 0 263
mp 6 9659 8799
intro 9660
gen 9661
mp 87 9658 9662
intro 9663
* 188 8
= 9665 0
* 0 21
* 8 188
= 9668 0
* 0 20
+ 9670 64
* 8 96
* 8 20
+ 9672 9673
= 9674 0
+ 70 64
+ 8600 9673
= 9677 8602
spec 66 0 263
spec 65 8 9679
refl 9676
law 9681
subst 9678 64 59 9680 9682
+ 0 9673
= 9674 9684
spec 65 20 9679
refl 9671
law 9687
subst 9685 9670 70 9686 9688
subst 9675 9676 77 9683 9689
* 8 97
+ 9672 59
= 9691 9692
spec 74 0 263
spec 73 20 9694
spec 9693 8 9695
subst 9669 9671 77 9690 9696
* 188 0
* 0 188
= 9698 9699
spec 66 21 263
spec 9700 0 9701
subst 9666 9667 77 9697 9702
gen 9703
gen 9704
gen 9705
mp 81 9664 9706
intro 9707
* 20 9158
* 20 147
+ 69 9710
= 9709 9711
imp 72 9712
all 9713
* 8 2
* 8 1
+ 59 9716
= 9715 9717
ind 72
* 20 2447
= 9720 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 9724 9725
* 20 1
= 0 9727
mul0 8
law 9729
refl 9716
law 9731
subst 9728 9716 1 9730 9732
refl 9723
law 9734
subst 9726 1 9716 9733 9735
= 0 9724
add0 59
law 9738
subst 9737 9723 59 9739 9735
subst 9722 9723 9717 9736 9740
= 9720 70
refl 9715
law 9743
subst 9742 2 0 2250 9744
subst 9721 59 9717 9741 9745
mp 9718 9719 9746
* 96 9172
= 9748 0
* 20 12
s 21
* 96 9751
= 9752 0
+ 68 20
* 96 21
+ 9755 96
= 9756 0
+ 71 20
* 96 20
+ 9759 8600
+ 9760 96
= 9761 0
+ 70 20
+ 69 9763
+ 8600 96
+ 9759 9765
+ 9759 0
= 9766 9767
* 96 9
= 0 9769
mulS 20 0
law 9771
refl 9710
law 9773
subst 9770 9710 9763 9772 9774
refl 9764
law 9776
subst 9768 9763 9710 9775 9777
+ 9760 0
+ 9759 8602
= 9779 9780
* 111 96
+ 9782 8
+ 9783 0
+ 9782 11
= 9784 9785
all 9786
spec 26 69 263
spec 9787 70 9788
spec 9781 20 9789
subst 9762 9764 9711 9778 9790
= 9756 8841
refl 9754
law 9793
subst 9792 68 71 263 9794
subst 9757 9758 9711 9791 9795
mulS 20 11
law 9797
subst 9753 9754 9711 9796 9798
* 96 0
= 9748 9800
addS 8 0
law 9802
refl 9709
law 9804
subst 9801 9158 12 9803 9805
subst 9749 9750 9711 9799 9806
intro 9807
gen 9808
mp 9714 9747 9809
gen 9810
gen 9811
mp 75 9708 9812
intro 9813
* 8 147
* 147 8
= 9815 9816
imp 65 9817
all 9818
* 0 1
= 9820 51
ind 65
= 9716 0
= 0 427
refl 51
law 9825
subst 9824 51 1 1899 9826
mul0 0
law 9828
subst 9823 1 51 9827 9829
mp 9821 9822 9830
* 20 9
= 9832 0
+ 59 8
+ 69 20
= 9835 0
+ 64 8
* 9 20
= 0 9838
spec 62 0 263
spec 61 8 9840
refl 9816
law 9842
subst 9839 9816 9837 9841 9843
= 9835 45
refl 9834
law 9846
subst 9845 59 64 263 9847
subst 9836 9837 9816 9844 9848
mulS 8 0
law 9850
subst 9833 9834 9816 9849 9851
intro 9852
gen 9853
mp 9819 9831 9854
gen 9855
mp 67 9814 9856
intro 9857
* 9 147
+ 9815 147
= 9859 9860
imp 61 9861
all 9862
* 147 1
+ 9820 1
= 9864 9865
ind 61
* 9 1
= 9868 0
+ 9716 1
= 0 9870
add0 9820
law 9872
refl 9865
law 9874
subst 9871 9865 9820 9873 9875
= 0 9716
refl 9820
law 9878
subst 9877 9820 1 9829 9879
subst 2705 9820 9865 9876 9880
mul0 147
law 9882
subst 9869 1 9865 9881 9883
mp 9866 9867 9884
* 130 9
= 9886 0
+ 58 9
* 130 8
+ 9889 130
= 9890 0
+ 60 9
+ 69 8
+ 9893 130
= 9894 0
+ 60 8
s 9896
+ 9893 20
s 9898
= 9899 0
+ 9834 0
s 9901
+ 9835 8
s 9903
= 9904 0
+ 9834 147
+ 9835 9
= 9907 9160
= 0 9832
refl 9815
law 9910
subst 9909 9815 9834 9851 9911
refl 9906
law 9913
subst 9908 9834 9815 9912 9914
= 0 9907
addS 9834 0
law 9917
subst 9916 9906 9902 9918 9914
subst 9905 9906 9860 9915 9919
= 9899 147
+ 9893 0
+ 9725 8
= 9922 9923
+ 9759 8
+ 9925 0
+ 9767 8
= 9926 9927
all 9928
spec 32 59 263
spec 9929 0 9930
spec 9924 8 9931
refl 9897
law 9933
subst 9921 9896 9901 9932 9934
subst 9900 9902 9860 9920 9935
addS 60 8
law 9937
subst 9895 9897 9860 9936 9938
= 9890 9164
refl 9888
law 9941
subst 9940 58 60 263 9942
subst 9891 9892 9860 9939 9943
mulS 9 0
law 9945
subst 9887 9888 9860 9944 9946
intro 9947
gen 9948
mp 9863 9885 9949
gen 9950
mp 63 9858 9951
intro 9952
* 54 147
= 9954 147
imp 56 9955
all 9956
* 54 1
= 9958 1
ind 56
mul0 54
law 9961
mp 9959 9960 9962
* 54 9
= 9964 0
+ 414 54
= 9966 0
s 2130
+ 414 1
s 9969
= 9970 0
s 55
s 414
= 9973 147
refl 9972
law 9975
subst 9974 55 0 263 9976
= 9970 147
add0 55
law 9979
refl 9968
law 9981
subst 9978 2130 55 9980 9982
subst 9971 9972 147 9977 9983
addS 55 1
law 9985
subst 9967 9968 147 9984 9986
mulS 54 0
law 9988
subst 9965 1245 147 9987 9989
intro 9990
gen 9991
mp 9957 9963 9992
mp 57 9953 9993
intro 9994
* 1 147
= 9996 1
imp 52 9997
all 9998
* 1 1
= 10000 1
ind 52
mul0 1
law 10003
mp 10001 10002 10004
* 1 9
= 10006 0
+ 427 1
= 10008 0
add0 51
law 10010
subst 10009 51 1 263 10011
mulS 1 0
law 10013
subst 10007 977 1 10012 10014
intro 10015
gen 10016
mp 9999 10005 10017
mp 53 9995 10018
intro 10019
= 97 28
= 96 20
imp 10021 10022
= 112 11
= 111 8
imp 10024 10025
all 10026
spec 43 20 263
spec 10027 8 10028
spec 10023 0 10029
= 119 0
= 9271 0
spec 17 8 8813
subst 10032 16 11 10033 263
subst 10031 45 11 10034 9314
mp 39 10030 10035
intro 10036
gen 10037
gen 10038
gen 10039
mp 50 10020 10040
intro 10041
+ 20 147
= 10043 9158
imp 10044 40
imp 41 10045
all 10046
= 2447 2
imp 10048 88
ind 41
subst 9650 2 0 2250 263
subst 187 2447 0 10051 9179
intro 10052
mp 10049 10050 10053
= 9266 12
inj 28 11
law 10056
+ 96 9
= 10058 0
subst 10059 9158 12 9803 263
= 0 10058
addS 20 0
law 10062
refl 10043
law 10064
subst 10061 10043 9266 10063 10065
subst 9269 10043 12 10060 10066
mp 10055 10057 10067
mp 39 263 10068
intro 10069
intro 10070
gen 10071
mp 10047 10054 10072
gen 10073
gen 10074
mp 44 10042 10075
intro 10076
+ 96 21
= 10078 0
+ 188 8
= 10080 0
+ 8835 0
+ 8836 0
+ 20 97
= 10083 10084
spec 9445 20 9446
spec 10085 0 10086
= 10080 16
spec 9282 8 9283
refl 22
law 10090
subst 10088 21 8835 10089 10091
subst 10081 10082 34 10087 10092
= 0 10080
+ 188 0
+ 96 28
= 10095 10096
= 9578 9488
all 10098
spec 26 20 263
spec 10099 8 10100
spec 10097 0 10101
subst 10094 22 23 10102 10091
subst 10079 22 34 10093 10103
gen 10104
gen 10105
gen 10106
mp 38 10077 10107
intro 10108
+ 20 16
+ 119 20
= 0 10111
spec 10099 0 10100
spec 9444 8 10113
refl 29
law 10115
subst 10112 29 10110 10114 10116
= 10078 97
refl 23
law 10119
subst 10118 11 16 9189 10120
subst 10079 10110 29 10117 10121
subst 10081 23 29 10122 10102
gen 10123
gen 10124
gen 10125
mp 33 10109 10126
intro 10127
+ 21 147
+ 20 9158
= 10129 10130
imp 24 10131
all 10132
+ 11 1
+ 8 2
= 10134 10135
ind 24
+ 21 1
= 10138 0
= 21 28
= 0 2447
refl 2
law 10142
subst 10141 2 0 2250 10143
refl 11
law 10145
subst 10140 0 2 10144 10146
add0 11
law 10148
subst 10139 11 10135 10147 10149
mp 10136 10137 10150
+ 188 9
= 10152 0
s 22
s 10080
= 10155 0
s 23
s 10078
= 10158 0
+ 20 12
+ 96 9751
= 10161 97
= 0 9172
subst 10163 9158 12 9803 9236
refl 10160
law 10165
subst 10162 12 9158 10164 10166
= 0 10161
addS 20 11
law 10169
subst 10168 10160 10157 10170 10166
subst 10159 10160 10130 10167 10171
= 10155 147
refl 10154
law 10174
subst 10173 22 23 263 10175
subst 10156 10157 10130 10172 10176
addS 21 0
law 10178
subst 10153 10154 10130 10177 10179
intro 10180
gen 10181
mp 10133 10151 10182
gen 10183
gen 10184
mp 27 10128 10185
intro 10186
+ 147 8
= 9158 10188
imp 17 10189
all 10190
= 2 5
ind 17
= 0 2441
refl 5
law 10195
subst 10194 5 0 8799 10196
subst 9648 0 5 10197 2250
mp 10192 10193 10198
= 9751 0
s 16
= 0 4675
spec 14 0 263
spec 13 8 10203
refl 10188
law 10205
subst 10202 10188 10201 10204 10206
= 9751 147
refl 12
law 10209
subst 10208 11 16 263 10210
subst 10200 10201 10188 10207 10211
subst 9173 12 10188 10212 9803
intro 10213
gen 10214
mp 10191 10199 10215
gen 10216
mp 19 10187 10217
intro 10218
+ 9 147
s 9158
= 10220 10221
imp 13 10222
all 10223
+ 147 1
= 10225 8818
ind 13
+ 9 1
= 10228 0
subst 9127 0 2 10144 6371
add0 147
law 10231
subst 10229 147 8818 10230 10232
mp 10226 10227 10233
+ 130 9
= 10235 0
s 10
s 9174
= 10238 0
s 12
s 9751
= 10241 147
refl 10240
law 10243
subst 10242 12 9158 10164 10244
= 10238 147
refl 10237
law 10247
subst 10246 10 12 263 10248
subst 10239 10240 10221 10245 10249
addS 9 0
law 10251
subst 10236 10237 10221 10250 10252
intro 10253
gen 10254
mp 10224 10234 10255
gen 10256
mp 15 10219 10257
intro 10258
+ 1 147
= 10260 147
imp 6 10261
all 10262
ind 6
mp 864 10264 1854
+ 1 9
= 10266 0
s 5
s 2441
= 10269 147
refl 10268
law 10271
subst 10270 5 0 263 10272
addS 1 0
law 10274
subst 10267 10268 147 10273 10275
intro 10276
gen 10277
mp 10263 10265 10278
mp 7 10259 10279
intro 10280
gen 2250
mp 4 10281 10282"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((Nat.succ n2) = n0) → (((Nat.succ n3) = n1) → ((((((∀ n7 : Nat, ((((Nat.succ n1) + n7) = n0) → False)) → False) → (n4 = n1)) → ((((∀ n7 : Nat, (((n0 + n7) = n1) → False)) → False) → (n4 = (Nat.succ n1))) → False)) → False) → (((Nat.succ n5) = n4) → ((((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n2) → False)) → False) → (n6 = n3)) → ((((∀ n7 : Nat, (((n2 + n7) = n3) → False)) → False) → (n6 = (Nat.succ n3))) → False)) → False) → (n6 = n5))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((Nat.succ n2) = n0) → (((Nat.succ n3) = n1) → ((((∃ n7 : Nat, (((Nat.succ n1) + n7) = n0)) → (n4 = n1)) ∧ ((∃ n7 : Nat, ((n0 + n7) = n1)) → (n4 = (Nat.succ n1)))) → (((Nat.succ n5) = n4) → ((((∃ n7 : Nat, (((Nat.succ n3) + n7) = n2)) → (n6 = n3)) ∧ ((∃ n7 : Nat, ((n2 + n7) = n3)) → (n6 = (Nat.succ n3)))) → (n6 = n5))))))))))))) :=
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
