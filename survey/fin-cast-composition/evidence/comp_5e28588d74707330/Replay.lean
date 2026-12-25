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
s 0
v n2
+ 1 2
v n4
s 4
= 3 5
v n1
s 7
= 8 0
v n0
+ 8 10
= 11 4
= 10 2
imp 12 13
imp 9 14
imp 6 15
all 16
all 17
all 18
all 19
all 20"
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
= 10 111
= 9 96
s 96
+ 230 20
s 111
= 231 232
+ 232 96
s 207
= 234 235
= 130 111
= 131 207
= 0 96
imp 238 239
imp 237 240
imp 236 241
+ 235 111
s 206
= 243 244
= 9 207
= 10 206
= 0 111
imp 247 248
imp 246 249
imp 245 250
all 251
+ 244 20
v n7
s 254
= 253 255
= 9 206
= 10 254
= 0 20
imp 258 259
imp 257 260
imp 256 261
all 262
all 263
v n8
s 265
= 231 266
= 10 265
imp 268 259
imp 229 269
imp 267 270
all 271
all 272
all 273
imp 228 259
imp 229 275
imp 233 276
all 277
all 278
all 279
all 280
= 11 96
imp 282 83
all 283
imp 284 83
hyp
spec 173 0 286
spec 172 20 287
+ 230 0
= 289 8
imp 290 83
all 291
imp 292 83
imp 293 83
+ 232 0
= 295 8
imp 296 83
all 297
imp 298 83
imp 299 83
= 11 111
imp 301 83
all 302
imp 303 83
imp 300 304
spec 184 20 286
spec 305 0 306
+ 234 130
+ 308 207
+ 309 8
s 310
+ 311 0
= 312 310
imp 313 83
all 314
imp 315 83
+ 231 9
+ 317 111
+ 318 0
spec 143 319 286
+ 130 8
+ 243 321
+ 322 230
+ 323 0
= 324 310
imp 325 83
all 326
imp 327 83
= 312 323
imp 329 83
all 330
imp 331 83
+ 243 230
+ 333 206
+ 334 20
s 335
+ 336 0
+ 244 207
+ 338 231
+ 339 232
= 337 340
imp 341 83
all 342
imp 343 83
+ 340 0
= 345 8
imp 346 83
all 347
imp 348 83
= 337 8
imp 350 83
all 351
imp 352 83
imp 349 353
imp 344 354
+ 338 232
+ 356 254
+ 357 96
s 358
+ 359 0
= 360 20
imp 361 83
all 362
imp 363 83
= 360 8
imp 365 83
all 366
imp 367 83
imp 92 368
imp 364 369
all 370
+ 234 10
+ 372 130
s 319
spec 109 374 286
spec 371 373 375
spec 355 319 376
+ 374 1
= 378 373
spec 330 1 286
+ 311 1
= 381 0
* 54 8
* 54 20
* 54 96
* 54 111
s 54
s 387
+ 386 388
+ 385 389
+ 384 390
+ 383 391
+ 55 392
= 0 323
= 323 0
+ 386 387
+ 385 396
+ 199 397
+ 383 398
+ 55 399
* 1 8
* 1 96
* 1 111
+ 403 54
+ 402 404
+ 384 405
+ 401 406
+ 51 407
+ 400 408
+ 399 407
= 410 392
+ 54 1
= 412 54
* 54 207
+ 414 387
+ 386 415
+ 402 416
+ 384 417
* 1 207
+ 419 54
+ 403 420
+ 385 421
+ 199 422
+ 418 423
+ 414 388
+ 386 425
+ 385 426
+ 384 427
= 424 428
+ 55 418
+ 51 423
+ 430 431
+ 55 428
= 432 433
imp 429 434
imp 413 435
* 54 206
+ 437 387
+ 414 438
+ 403 439
+ 385 440
* 1 206
+ 442 54
+ 419 443
+ 386 444
+ 402 445
+ 441 446
= 447 8
+ 55 441
+ 51 446
+ 449 450
+ 55 8
= 451 452
imp 448 453
imp 413 454
all 455
= 412 20
* 54 254
+ 458 387
+ 437 459
+ 419 460
+ 386 461
* 1 254
+ 463 54
+ 442 464
+ 414 465
+ 403 466
+ 462 467
= 468 8
+ 55 462
+ 51 467
+ 470 471
= 472 217
imp 469 473
imp 457 474
all 475
all 476
* 54 265
+ 478 387
+ 458 479
+ 442 480
+ 414 481
+ 482 96
= 483 8
+ 55 482
+ 51 96
+ 485 486
= 487 217
imp 484 488
imp 457 489
all 490
all 491
all 492
+ 55 111
+ 494 486
= 495 217
imp 211 496
imp 457 497
all 498
all 499
all 500
all 501
+ 54 207
= 503 20
+ 494 215
= 505 217
imp 211 506
imp 504 507
all 508
all 509
all 510
all 511
all 512
spec 226 54 286
spec 513 1 514
spec 502 399 515
spec 493 407 516
spec 477 54 517
spec 456 392 518
spec 436 0 519
spec 3 54 286
mp 413 520 521
+ 398 406
= 523 391
+ 417 422
= 525 427
+ 55 417
+ 51 422
+ 527 528
+ 55 427
= 529 530
imp 526 531
imp 413 532
+ 440 445
= 534 8
+ 55 440
+ 51 445
+ 536 537
= 538 452
imp 535 539
imp 413 540
all 541
+ 461 466
= 543 8
+ 55 461
+ 51 466
+ 545 546
= 547 217
imp 544 548
imp 457 549
all 550
all 551
+ 481 96
= 553 8
+ 55 481
+ 555 486
= 556 217
imp 554 557
imp 457 558
all 559
all 560
all 561
spec 502 398 515
spec 562 406 563
spec 552 54 564
spec 542 391 565
spec 533 8 566
mp 413 567 521
+ 397 405
= 569 390
+ 1 54
= 571 54
+ 416 421
= 573 426
+ 51 416
+ 55 421
+ 575 576
+ 55 426
= 577 578
imp 574 579
imp 572 580
+ 439 444
= 582 8
+ 51 439
+ 55 444
+ 584 585
= 586 452
imp 583 587
imp 572 588
all 589
= 571 20
+ 460 465
= 592 8
+ 51 460
+ 55 465
+ 594 595
= 596 217
imp 593 597
imp 591 598
all 599
all 600
+ 480 96
= 602 8
+ 51 480
+ 55 96
+ 604 605
= 606 217
imp 603 607
imp 591 608
all 609
all 610
all 611
+ 51 111
+ 613 605
= 614 217
imp 211 615
imp 591 616
all 617
all 618
all 619
all 620
+ 1 207
= 622 20
+ 613 215
= 624 217
imp 211 625
imp 623 626
all 627
all 628
all 629
all 630
all 631
spec 226 1 286
spec 632 54 633
spec 621 397 634
spec 612 405 635
spec 601 54 636
spec 590 390 637
spec 581 20 638
spec 6 54 286
mp 572 639 640
+ 396 404
= 642 389
+ 415 420
= 644 425
+ 55 415
+ 51 420
+ 646 647
+ 55 425
= 648 649
imp 645 650
imp 413 651
+ 438 443
= 653 8
+ 55 438
+ 51 443
+ 655 656
= 657 452
imp 654 658
imp 413 659
all 660
+ 459 464
= 662 8
+ 55 459
+ 51 464
+ 664 665
= 666 217
imp 663 667
imp 457 668
all 669
all 670
+ 479 96
= 672 8
+ 55 479
+ 674 486
= 675 217
imp 673 676
imp 457 677
all 678
all 679
all 680
spec 502 396 515
spec 681 404 682
spec 671 54 683
spec 661 389 684
spec 652 96 685
mp 413 686 521
+ 387 54
= 688 388
+ 55 387
+ 51 54
+ 690 691
+ 55 388
= 692 693
imp 689 694
imp 413 695
= 688 8
= 692 452
imp 697 698
imp 413 699
all 700
= 692 217
imp 697 702
imp 457 703
all 704
all 705
+ 387 96
= 707 8
+ 690 486
= 709 217
imp 708 710
imp 457 711
all 712
all 713
all 714
spec 502 387 515
spec 715 54 716
spec 706 54 717
spec 701 388 718
spec 696 111 719
mp 413 720 521
= 688 0
+ 387 1
s 723
= 724 147
spec 3 387 286
refl 724
law 727
subst 725 723 387 726 728
addS 387 1
law 730
subst 722 724 388 729 731
mp 689 721 732
mp 643 687 733
mp 570 641 734
mp 524 568 735
mp 411 522 736
= 130 408
= 372 400
+ 383 418
= 322 740
= 230 0
+ 740 0
= 323 743
imp 742 744
imp 741 745
= 339 8
= 232 0
= 340 11
imp 748 749
imp 747 750
all 751
+ 255 206
+ 753 234
= 754 8
+ 754 20
= 756 11
imp 187 757
imp 755 758
all 759
all 760
spec 194 372 286
spec 761 130 762
spec 752 400 763
spec 746 408 764
= 322 0
+ 386 54
+ 385 767
+ 199 768
+ 401 769
+ 51 770
+ 199 405
+ 383 772
+ 55 773
+ 771 774
+ 770 773
= 776 399
+ 414 54
+ 386 778
+ 402 779
+ 199 780
+ 402 421
+ 384 782
+ 781 783
= 784 418
+ 51 781
+ 55 783
+ 786 787
= 788 430
imp 785 789
imp 572 790
+ 437 54
+ 414 792
+ 403 793
+ 402 794
+ 403 444
+ 385 796
+ 795 797
= 798 8
+ 51 795
+ 55 797
+ 800 801
= 802 452
imp 799 803
imp 572 804
all 805
+ 458 54
+ 437 807
+ 419 808
+ 403 809
+ 419 465
+ 386 811
+ 810 812
= 813 8
+ 51 810
+ 55 812
+ 815 816
= 817 217
imp 814 818
imp 591 819
all 820
all 821
+ 478 54
+ 458 823
+ 442 824
+ 419 825
+ 826 96
= 827 8
+ 51 826
+ 829 605
= 830 217
imp 828 831
imp 591 832
all 833
all 834
all 835
spec 621 770 634
spec 836 773 837
spec 822 54 838
spec 806 399 839
spec 791 0 840
mp 572 841 640
+ 769 772
= 843 398
+ 780 782
= 845 417
+ 51 780
+ 55 782
+ 847 848
= 849 527
imp 846 850
imp 572 851
+ 794 796
= 853 8
+ 51 794
+ 55 796
+ 855 856
= 857 452
imp 854 858
imp 572 859
all 860
+ 809 811
= 862 8
+ 51 809
+ 55 811
+ 864 865
= 866 217
imp 863 867
imp 591 868
all 869
all 870
+ 825 96
= 872 8
+ 51 825
+ 874 605
= 875 217
imp 873 876
imp 591 877
all 878
all 879
all 880
spec 621 769 634
spec 881 772 882
spec 871 54 883
spec 861 398 884
spec 852 8 885
mp 572 886 640
+ 768 405
= 888 397
+ 1 1
= 890 1
+ 779 421
= 892 416
+ 51 779
+ 51 421
+ 894 895
= 896 575
imp 893 897
imp 891 898
+ 793 444
= 900 8
+ 51 793
+ 51 444
+ 902 903
+ 51 8
= 904 905
imp 901 906
imp 891 907
all 908
= 890 20
+ 808 465
= 911 8
+ 51 808
+ 51 465
+ 913 914
= 915 217
imp 912 916
imp 910 917
all 918
all 919
+ 824 96
= 921 8
+ 51 824
+ 923 486
= 924 217
imp 922 925
imp 910 926
all 927
all 928
all 929
+ 613 486
= 931 217
imp 211 932
imp 910 933
all 934
all 935
all 936
all 937
spec 632 1 633
spec 938 768 939
spec 930 405 940
spec 920 1 941
spec 909 397 942
spec 899 20 943
spec 3 1 286
mp 891 944 945
+ 767 404
= 947 396
+ 778 420
= 949 415
+ 55 778
+ 951 647
= 952 646
imp 950 953
imp 413 954
+ 792 443
= 956 8
+ 55 792
+ 958 656
= 959 452
imp 957 960
imp 413 961
all 962
+ 807 464
= 964 8
+ 55 807
+ 966 665
= 967 217
imp 965 968
imp 457 969
all 970
all 971
+ 823 96
= 973 8
+ 55 823
+ 975 486
= 976 217
imp 974 977
imp 457 978
all 979
all 980
all 981
spec 502 767 515
spec 982 404 983
spec 972 54 984
spec 963 396 985
spec 955 96 986
mp 413 987 521
+ 54 54
= 989 387
+ 55 54
+ 991 691
= 992 690
imp 990 993
imp 413 994
= 989 8
= 992 452
imp 996 997
imp 413 998
all 999
= 992 217
imp 996 1001
imp 457 1002
all 1003
all 1004
+ 54 96
= 1006 8
+ 991 486
= 1008 217
imp 1007 1009
imp 457 1010
all 1011
all 1012
all 1013
spec 502 54 515
spec 1014 54 1015
spec 1005 54 1016
spec 1000 387 1017
spec 995 111 1018
mp 413 1019 521
= 989 0
s 412
= 1022 147
refl 1022
law 1024
subst 1023 412 54 521 1025
addS 54 1
law 1027
subst 1021 1022 387 1026 1028
mp 990 1020 1029
mp 948 988 1030
mp 889 946 1031
mp 844 887 1032
mp 777 842 1033
= 10 774
= 234 771
+ 401 781
= 243 1037
= 321 0
+ 1037 0
= 322 1040
imp 1039 1041
imp 1038 1042
= 338 8
= 231 0
= 339 11
imp 1045 1046
imp 1044 1047
all 1048
= 753 8
+ 753 20
= 1051 11
imp 187 1052
imp 1050 1053
all 1054
all 1055
spec 194 234 286
spec 1056 10 1057
spec 1049 771 1058
spec 1043 774 1059
= 243 0
+ 402 767
+ 199 1062
+ 401 1063
+ 51 1064
+ 403 1
+ 385 1066
+ 199 1067
+ 401 1068
+ 51 1069
+ 1065 1070
+ 1064 1069
= 1072 770
+ 403 778
+ 402 1074
+ 199 1075
+ 419 1
+ 386 1077
+ 402 1078
+ 199 1079
+ 1076 1080
= 1081 781
+ 51 1076
+ 51 1080
+ 1083 1084
= 1085 786
imp 1082 1086
imp 891 1087
+ 419 792
+ 403 1089
+ 402 1090
+ 442 1
+ 414 1092
+ 403 1093
+ 402 1094
+ 1091 1095
= 1096 8
+ 51 1091
+ 51 1095
+ 1098 1099
= 1100 905
imp 1097 1101
imp 891 1102
all 1103
+ 442 807
+ 419 1105
+ 403 1106
+ 463 1
+ 437 1108
+ 419 1109
+ 403 1110
+ 1107 1111
= 1112 8
+ 51 1107
+ 51 1111
+ 1114 1115
= 1116 217
imp 1113 1117
imp 910 1118
all 1119
all 1120
+ 463 823
+ 442 1122
+ 419 1123
+ 1124 96
= 1125 8
+ 51 1124
+ 1127 486
= 1128 217
imp 1126 1129
imp 910 1130
all 1131
all 1132
all 1133
spec 938 1064 939
spec 1134 1069 1135
spec 1121 1 1136
spec 1104 770 1137
spec 1088 0 1138
mp 891 1139 945
+ 1063 1068
= 1141 769
+ 1075 1079
= 1143 780
+ 51 1075
+ 51 1079
+ 1145 1146
= 1147 847
imp 1144 1148
imp 891 1149
+ 1090 1094
= 1151 8
+ 51 1090
+ 51 1094
+ 1153 1154
= 1155 905
imp 1152 1156
imp 891 1157
all 1158
+ 1106 1110
= 1160 8
+ 51 1106
+ 51 1110
+ 1162 1163
= 1164 217
imp 1161 1165
imp 910 1166
all 1167
all 1168
+ 1123 96
= 1170 8
+ 51 1123
+ 1172 486
= 1173 217
imp 1171 1174
imp 910 1175
all 1176
all 1177
all 1178
spec 938 1063 939
spec 1179 1068 1180
spec 1169 1 1181
spec 1159 769 1182
spec 1150 8 1183
mp 891 1184 945
+ 1062 1067
= 1186 768
+ 1074 1078
= 1188 779
+ 51 1074
+ 51 1078
+ 1190 1191
= 1192 894
imp 1189 1193
imp 891 1194
+ 1089 1093
= 1196 8
+ 51 1089
+ 51 1093
+ 1198 1199
= 1200 905
imp 1197 1201
imp 891 1202
all 1203
+ 1105 1109
= 1205 8
+ 51 1105
+ 51 1109
+ 1207 1208
= 1209 217
imp 1206 1210
imp 910 1211
all 1212
all 1213
+ 1122 96
= 1215 8
+ 51 1122
+ 1217 486
= 1218 217
imp 1216 1219
imp 910 1220
all 1221
all 1222
all 1223
spec 938 1062 939
spec 1224 1067 1225
spec 1214 1 1226
spec 1204 768 1227
spec 1195 20 1228
mp 891 1229 945
+ 767 1066
= 1231 767
+ 778 1077
= 1233 778
+ 51 778
+ 55 1077
+ 1235 1236
= 1237 951
imp 1234 1238
imp 572 1239
+ 792 1092
= 1241 8
+ 51 792
+ 55 1092
+ 1243 1244
= 1245 452
imp 1242 1246
imp 572 1247
all 1248
+ 807 1108
= 1250 8
+ 51 807
+ 55 1108
+ 1252 1253
= 1254 217
imp 1251 1255
imp 591 1256
all 1257
all 1258
+ 51 823
+ 1260 605
= 1261 217
imp 974 1262
imp 591 1263
all 1264
all 1265
all 1266
spec 621 767 634
spec 1267 1066 1268
spec 1259 54 1269
spec 1249 767 1270
spec 1240 96 1271
mp 572 1272 640
+ 51 1
+ 991 1274
= 1275 991
imp 413 1276
imp 413 1277
= 412 8
= 1275 452
imp 1279 1280
imp 413 1281
all 1282
= 1275 217
imp 1279 1284
imp 457 1285
all 1286
all 1287
spec 1014 1 1015
spec 1288 54 1289
spec 1283 54 1290
spec 1278 111 1291
mp 413 1292 521
mp 413 1293 521
mp 1232 1273 1294
mp 1187 1230 1295
mp 1142 1185 1296
mp 1073 1140 1297
= 96 1070
= 232 1065
+ 401 1076
= 235 1301
= 111 0
+ 1301 0
= 243 1304
imp 1303 1305
imp 1302 1306
= 244 8
= 207 0
= 338 11
imp 1309 1310
imp 1308 1311
all 1312
= 255 8
+ 255 20
= 1315 11
imp 187 1316
imp 1314 1317
all 1318
all 1319
spec 194 232 286
spec 1320 96 1321
spec 1313 1065 1322
spec 1307 1070 1323
= 235 0
+ 54 111
= 503 0
+ 401 772
+ 51 1328
+ 386 1
+ 402 1330
+ 199 1331
+ 401 1332
+ 51 1333
+ 1329 1334
+ 1328 1333
= 1336 1064
+ 199 782
+ 414 1
+ 403 1339
+ 402 1340
+ 199 1341
+ 1338 1342
= 1343 1076
+ 51 1338
+ 51 1342
+ 1345 1346
= 1347 1083
imp 1344 1348
imp 891 1349
+ 402 796
+ 437 1
+ 419 1352
+ 403 1353
+ 402 1354
+ 1351 1355
= 1356 8
+ 51 1351
+ 51 1355
+ 1358 1359
= 1360 905
imp 1357 1361
imp 891 1362
all 1363
+ 403 811
+ 458 1
+ 442 1366
+ 419 1367
+ 403 1368
+ 1365 1369
= 1370 8
+ 51 1365
+ 51 1369
+ 1372 1373
= 1374 217
imp 1371 1375
imp 910 1376
all 1377
all 1378
* 1 265
+ 1380 54
+ 463 1381
+ 442 1382
+ 419 1383
+ 1384 96
= 1385 8
+ 51 1384
+ 1387 486
= 1388 217
imp 1386 1389
imp 910 1390
all 1391
all 1392
all 1393
spec 938 1328 939
spec 1394 1333 1395
spec 1379 1 1396
spec 1364 1064 1397
spec 1350 0 1398
mp 891 1399 945
+ 772 1332
= 1401 1063
+ 782 1341
= 1403 1075
+ 51 782
+ 51 1341
+ 1405 1406
= 1407 1145
imp 1404 1408
imp 891 1409
+ 796 1354
= 1411 8
+ 51 796
+ 51 1354
+ 1413 1414
= 1415 905
imp 1412 1416
imp 891 1417
all 1418
+ 811 1368
= 1420 8
+ 51 811
+ 51 1368
+ 1422 1423
= 1424 217
imp 1421 1425
imp 910 1426
all 1427
all 1428
+ 1383 96
= 1430 8
+ 51 1383
+ 1432 486
= 1433 217
imp 1431 1434
imp 910 1435
all 1436
all 1437
all 1438
spec 938 772 939
spec 1439 1332 1440
spec 1429 1 1441
spec 1419 1063 1442
spec 1410 8 1443
mp 891 1444 945
+ 405 1331
= 1446 1062
+ 421 1340
= 1448 1074
+ 51 1340
+ 895 1450
= 1451 1190
imp 1449 1452
imp 891 1453
+ 444 1353
= 1455 8
+ 51 1353
+ 903 1457
= 1458 905
imp 1456 1459
imp 891 1460
all 1461
+ 465 1367
= 1463 8
+ 51 1367
+ 914 1465
= 1466 217
imp 1464 1467
imp 910 1468
all 1469
all 1470
+ 1382 96
= 1472 8
+ 51 1382
+ 1474 486
= 1475 217
imp 1473 1476
imp 910 1477
all 1478
all 1479
all 1480
spec 938 405 939
spec 1481 1331 1482
spec 1471 1 1483
spec 1462 1062 1484
spec 1454 20 1485
mp 891 1486 945
+ 404 1330
= 1488 767
+ 420 1339
= 1490 778
+ 51 1339
+ 647 1492
= 1493 1235
imp 1491 1494
imp 891 1495
+ 443 1352
= 1497 8
+ 51 1352
+ 656 1499
= 1500 905
imp 1498 1501
imp 891 1502
all 1503
+ 464 1366
= 1505 8
+ 51 1366
+ 665 1507
= 1508 217
imp 1506 1509
imp 910 1510
all 1511
all 1512
+ 1381 96
= 1514 8
+ 51 1381
+ 1516 486
= 1517 217
imp 1515 1518
imp 910 1519
all 1520
all 1521
all 1522
spec 938 404 939
spec 1523 1330 1524
spec 1513 1 1525
spec 1504 767 1526
spec 1496 96 1527
mp 891 1528 945
+ 55 1
+ 691 1530
= 1531 991
imp 413 1532
imp 572 1533
= 1531 452
imp 1279 1535
imp 572 1536
all 1537
= 1531 217
imp 1279 1539
imp 591 1540
all 1541
all 1542
+ 691 605
= 1544 217
imp 1007 1545
imp 591 1546
all 1547
all 1548
all 1549
spec 621 54 634
spec 1550 1 1551
spec 1543 54 1552
spec 1538 54 1553
spec 1534 111 1554
mp 572 1555 640
mp 413 1556 521
mp 1489 1529 1557
mp 1447 1487 1558
mp 1402 1445 1559
mp 1337 1400 1560
= 111 1334
= 54 1329
+ 401 1338
= 54 1564
+ 1564 0
= 503 1566
imp 1309 1567
imp 1565 1568
= 54 8
= 206 0
+ 54 206
= 1572 11
imp 1571 1573
imp 1570 1574
all 1575
+ 54 20
= 1577 11
imp 187 1578
imp 1570 1579
all 1580
all 1581
spec 194 54 286
spec 1582 111 1583
spec 1576 1329 1584
spec 1569 1334 1585
= 54 1328
= 54 0
+ 401 0
= 54 1589
imp 1588 1590
spec 204 0 286
spec 203 54 1592
spec 1591 1328 1593
= 54 772
= 54 200
imp 1588 1596
+ 402 0
= 8 1598
imp 88 1599
all 1600
spec 204 8 286
spec 1601 54 1602
spec 1597 772 1603
= 54 405
= 54 1598
imp 1588 1606
+ 403 0
= 8 1608
imp 88 1609
all 1610
spec 204 20 286
spec 1611 54 1612
spec 1607 405 1613
= 54 404
= 54 1608
imp 1588 1616
+ 419 0
= 8 1618
imp 88 1619
all 1620
spec 204 96 286
spec 1621 54 1622
spec 1617 404 1623
= 54 54
= 54 1618
imp 1588 1626
+ 442 0
= 8 1628
imp 88 1629
all 1630
spec 204 111 286
spec 1631 54 1632
spec 1627 54 1633
refl 54
law 1635
mp 1625 1634 1636
mp 1615 1624 1637
mp 1605 1614 1638
mp 1595 1604 1639
mp 1587 1594 1640
mp 1563 1586 1641
+ 401 1342
= 0 1643
= 1643 0
+ 1 111
spec 6 111 286
+ 1 1333
+ 1 1342
= 1649 5
= 1342 0
+ 1 1332
+ 1 1341
= 1653 5
= 1341 0
+ 1 1331
+ 1 1340
= 1657 5
= 1340 0
+ 1 1330
+ 1 1339
= 1661 5
= 1339 0
+ 111 1
add0 111
law 1665
= 1339 2
spec 56 111 286
refl 1330
law 1669
subst 1667 386 111 1668 1670
subst 1663 1664 111 1666 1671
refl 1660
law 1673
subst 1662 1330 111 1672 1674
+ 0 1339
= 1340 1676
spec 52 96 286
refl 1331
law 1679
subst 1677 402 1 1678 1680
subst 1659 1660 1646 1675 1681
subst 1659 1646 111 1647 1682
refl 1656
law 1684
subst 1658 1331 111 1683 1685
+ 0 1340
= 1341 1687
spec 52 20 286
refl 1332
law 1690
subst 1688 199 1 1689 1691
subst 1655 1656 1646 1686 1692
subst 1655 1646 111 1647 1693
refl 1652
law 1695
subst 1654 1332 111 1694 1696
+ 0 1341
= 1342 1698
spec 52 8 286
refl 1333
law 1701
subst 1699 401 1 1700 1702
subst 1651 1652 1646 1697 1703
subst 1651 1646 111 1647 1704
refl 1648
law 1706
subst 1650 1333 111 1705 1707
+ 0 1342
= 1643 1709
spec 52 0 286
refl 1334
law 1712
subst 1710 51 1 1711 1713
subst 1645 1648 1646 1708 1714
subst 1645 1646 111 1647 1715
subst 1644 1334 111 1716 1713
mp 1562 1642 1717
subst 1327 1335 1065 1561 1718
spec 197 111 286
subst 1325 1326 1065 1719 1720
mp 1300 1324 1721
+ 401 1080
= 0 1723
= 1723 0
+ 1 96
spec 6 96 286
+ 1 1069
+ 1 1080
= 1729 5
= 1080 0
+ 1 1068
+ 1 1079
= 1733 5
= 1079 0
+ 1 1067
+ 1 1078
= 1737 5
= 1078 0
+ 96 1
add0 96
law 1741
+ 96 1066
+ 111 1077
= 1744 112
= 1077 0
add0 1
law 1747
= 1077 2
spec 52 111 286
refl 1066
law 1751
subst 1749 403 1 1750 1752
subst 1746 890 1 1748 1753
refl 1743
law 1755
subst 1745 1066 1 1754 1756
+ 0 1077
= 1078 1758
spec 56 96 286
refl 1067
law 1761
subst 1759 385 96 1760 1762
subst 1739 1743 1740 1757 1763
subst 1739 1740 96 1742 1764
refl 1736
law 1766
subst 1738 1067 96 1765 1767
+ 0 1078
= 1079 1769
refl 1068
law 1771
subst 1770 199 1 1689 1772
subst 1735 1736 1726 1768 1773
subst 1735 1726 96 1727 1774
refl 1732
law 1776
subst 1734 1068 96 1775 1777
+ 0 1079
= 1080 1779
refl 1069
law 1781
subst 1780 401 1 1700 1782
subst 1731 1732 1726 1778 1783
subst 1731 1726 96 1727 1784
refl 1728
law 1786
subst 1730 1069 96 1785 1787
+ 0 1080
= 1723 1789
refl 1070
law 1791
subst 1790 51 1 1711 1792
subst 1725 1728 1726 1788 1793
subst 1725 1726 96 1727 1794
subst 1724 1070 96 1795 1792
mp 1299 1722 1796
subst 1061 1071 771 1298 1797
mp 1036 1060 1798
+ 51 773
+ 402 1066
+ 199 1801
+ 401 1802
+ 55 1803
+ 1800 1804
+ 773 1803
= 1806 773
+ 403 1077
+ 402 1808
+ 199 1809
+ 783 1810
= 1811 783
+ 51 783
+ 55 1810
+ 1813 1814
= 1815 787
imp 1812 1816
imp 572 1817
+ 419 1092
+ 403 1819
+ 402 1820
+ 797 1821
= 1822 8
+ 51 797
+ 55 1821
+ 1824 1825
= 1826 452
imp 1823 1827
imp 572 1828
all 1829
+ 442 1108
+ 419 1831
+ 403 1832
+ 812 1833
= 1834 8
+ 51 812
+ 55 1833
+ 1836 1837
= 1838 217
imp 1835 1839
imp 591 1840
all 1841
all 1842
+ 414 1383
+ 1844 96
= 1845 8
+ 51 1844
+ 1847 605
= 1848 217
imp 1846 1849
imp 591 1850
all 1851
all 1852
all 1853
spec 621 773 634
spec 1854 1803 1855
spec 1843 54 1856
spec 1830 773 1857
spec 1818 0 1858
mp 572 1859 640
+ 772 1802
= 1861 772
+ 782 1809
= 1863 782
+ 51 1809
+ 848 1865
= 1866 848
imp 1864 1867
imp 413 1868
+ 796 1820
= 1870 8
+ 51 1820
+ 856 1872
= 1873 452
imp 1871 1874
imp 413 1875
all 1876
+ 811 1832
= 1878 8
+ 51 1832
+ 865 1880
= 1881 217
imp 1879 1882
imp 457 1883
all 1884
all 1885
+ 55 1383
+ 1887 486
= 1888 217
imp 1431 1889
imp 457 1890
all 1891
all 1892
all 1893
spec 502 772 515
spec 1894 1802 1895
spec 1886 54 1896
spec 1877 772 1897
spec 1869 8 1898
mp 413 1899 521
+ 405 1801
= 1901 405
+ 421 1808
= 1903 421
+ 51 1808
+ 895 1905
= 1906 895
imp 1904 1907
imp 891 1908
+ 444 1819
= 1910 8
+ 51 1819
+ 903 1912
= 1913 905
imp 1911 1914
imp 891 1915
all 1916
+ 465 1831
= 1918 8
+ 51 1831
+ 914 1920
= 1921 217
imp 1919 1922
imp 910 1923
all 1924
all 1925
spec 1481 1801 1482
spec 1926 1 1927
spec 1917 405 1928
spec 1909 20 1929
mp 891 1930 945
+ 404 1066
= 1932 404
+ 420 1077
= 1934 420
+ 51 1077
+ 647 1936
= 1937 647
imp 1935 1938
imp 891 1939
+ 443 1092
= 1941 8
+ 51 1092
+ 656 1943
= 1944 905
imp 1942 1945
imp 891 1946
all 1947
+ 464 1108
= 1949 8
+ 51 1108
+ 665 1951
= 1952 217
imp 1950 1953
imp 910 1954
all 1955
all 1956
spec 1523 1066 1524
spec 1957 1 1958
spec 1948 404 1959
spec 1940 96 1960
mp 891 1961 945
+ 691 1274
= 1963 691
imp 413 1964
imp 891 1965
= 1963 905
imp 1279 1967
imp 891 1968
all 1969
= 1963 217
imp 1279 1971
imp 910 1972
all 1973
all 1974
+ 691 486
= 1976 217
imp 1007 1977
imp 910 1978
all 1979
all 1980
all 1981
spec 938 54 939
spec 1982 1 1983
spec 1975 1 1984
spec 1970 54 1985
spec 1966 111 1986
mp 891 1987 945
mp 413 1988 521
mp 1933 1962 1989
mp 1902 1931 1990
mp 1862 1900 1991
mp 1807 1860 1992
= 0 1804
= 9 1800
+ 401 783
= 130 1996
+ 1996 0
= 321 1998
imp 88 1999
imp 1997 2000
= 230 8
= 231 11
imp 187 2003
imp 2002 2004
all 2005
= 232 8
+ 232 20
= 2008 11
imp 187 2009
imp 2007 2010
all 2011
all 2012
spec 194 9 286
spec 2013 0 2014
spec 2006 1800 2015
spec 2001 1804 2016
= 130 0
+ 54 8
= 1577 0
+ 383 1802
+ 51 2021
+ 1329 2022
+ 1328 2021
= 2024 773
+ 384 1809
+ 1338 2026
= 2027 783
+ 51 2026
+ 1345 2029
= 2030 1813
imp 2028 2031
imp 891 2032
+ 385 1820
+ 1351 2034
= 2035 8
+ 51 2034
+ 1358 2037
= 2038 905
imp 2036 2039
imp 891 2040
all 2041
+ 386 1832
+ 1365 2043
= 2044 8
+ 51 2043
+ 1372 2046
= 2047 217
imp 2045 2048
imp 910 2049
all 2050
all 2051
spec 1394 2021 1395
spec 2052 1 2053
spec 2042 773 2054
spec 2033 0 2055
mp 891 2056 945
+ 55 1809
+ 1405 2058
= 2059 848
imp 1864 2060
imp 572 2061
+ 55 1820
+ 1413 2063
= 2064 452
imp 1871 2065
imp 572 2066
all 2067
+ 55 1832
+ 1422 2069
= 2070 217
imp 1879 2071
imp 591 2072
all 2073
all 2074
+ 1432 605
= 2076 217
imp 1431 2077
imp 591 2078
all 2079
all 2080
all 2081
spec 621 772 634
spec 2082 1802 2083
spec 2075 54 2084
spec 2068 772 2085
spec 2062 8 2086
mp 572 2087 640
mp 1862 2088 1991
mp 2025 2057 2089
= 8 2022
= 1577 1566
imp 187 2092
imp 1565 2093
= 96 0
= 1006 11
imp 2095 2096
imp 1570 2097
all 2098
spec 1582 8 1583
spec 2099 1329 2100
spec 2094 2022 2101
mp 1563 2102 1641
+ 401 2026
= 0 2104
= 2104 0
+ 1 8
spec 6 8 286
+ 1 2021
+ 1 2026
= 2110 5
= 2026 0
+ 8 1
add0 8
law 2114
+ 8 1802
+ 20 1809
= 2117 28
= 1809 0
+ 1 1801
+ 1 1808
= 2121 5
= 1808 0
+ 1 1066
+ 1 1077
= 2125 5
refl 2124
law 2127
subst 2126 1066 1 1754 2128
= 1808 1758
refl 1801
law 2131
subst 2130 402 1 1678 2132
subst 2123 2124 890 2129 2133
subst 2123 890 1 1748 2134
refl 2120
law 2136
subst 2122 1801 1 2135 2137
+ 0 1808
= 1809 2139
refl 1802
law 2141
subst 2140 199 1 1689 2142
subst 2119 2120 890 2138 2143
subst 2119 890 1 1748 2144
refl 2116
law 2146
subst 2118 1802 1 2145 2147
+ 0 1809
= 2026 2149
spec 56 8 286
refl 2021
law 2152
subst 2150 383 8 2151 2153
subst 2112 2116 2113 2148 2154
subst 2112 2113 8 2115 2155
refl 2109
law 2157
subst 2111 2021 8 2156 2158
+ 0 2026
= 2104 2160
refl 2022
law 2162
subst 2161 51 1 1711 2163
subst 2106 2109 2107 2159 2164
subst 2106 2107 8 2108 2165
subst 2105 2022 8 2166 2163
mp 2091 2103 2167
subst 2020 2023 1800 2090 2168
spec 197 8 286
subst 2018 2019 1800 2169 2170
mp 1995 2017 2171
+ 383 1810
= 0 2173
= 2173 0
add0 0
law 2176
+ 0 1803
+ 8 1810
= 2179 11
= 1810 0
+ 1 1802
+ 1 1809
= 2183 5
refl 2182
law 2185
subst 2184 1802 1 2145 2186
= 1810 2149
refl 1803
law 2189
subst 2188 401 1 1700 2190
subst 2181 2182 890 2187 2191
subst 2181 890 1 1748 2192
refl 2178
law 2194
subst 2180 1803 1 2193 2195
+ 0 1810
= 2173 2197
spec 56 0 286
refl 1804
law 2200
subst 2198 55 0 2199 2201
subst 2175 2178 2 2196 2202
subst 2175 2 0 2177 2203
subst 2174 1804 0 2204 2201
mp 1994 2172 2205
subst 1039 1805 774 1993 2206
mp 1035 1799 2207
subst 766 775 400 1034 2208
mp 739 765 2209
= 1006 0
+ 384 1801
+ 401 2212
+ 51 2213
+ 1329 2214
+ 1328 2213
= 2216 407
+ 385 1808
+ 199 2218
+ 1338 2219
= 2220 423
+ 51 2219
+ 1345 2222
= 2223 431
imp 2221 2224
imp 891 2225
+ 386 1819
+ 402 2227
+ 1351 2228
= 2229 8
+ 51 2228
+ 1358 2231
= 2232 905
imp 2230 2233
imp 891 2234
all 2235
+ 414 1831
+ 403 2237
+ 1365 2238
= 2239 8
+ 51 2238
+ 1372 2241
= 2242 217
imp 2240 2243
imp 910 2244
all 2245
all 2246
spec 1394 2213 1395
spec 2247 1 2248
spec 2236 407 2249
spec 2226 0 2250
mp 891 2251 945
+ 772 2212
= 2253 406
+ 782 2218
= 2255 422
+ 51 2218
+ 1405 2257
= 2258 528
imp 2256 2259
imp 891 2260
+ 796 2227
= 2262 8
+ 51 2227
+ 1413 2264
= 2265 905
imp 2263 2266
imp 891 2267
all 2268
+ 811 2237
= 2270 8
+ 51 2237
+ 1422 2272
= 2273 217
imp 2271 2274
imp 910 2275
all 2276
all 2277
spec 1439 2212 1440
spec 2278 1 2279
spec 2269 406 2280
spec 2261 8 2281
mp 891 2282 945
+ 55 1808
+ 895 2284
= 2285 576
imp 1904 2286
imp 572 2287
+ 55 1819
+ 903 2289
= 2290 452
imp 1911 2291
imp 572 2292
all 2293
+ 55 1831
+ 914 2295
= 2296 217
imp 1919 2297
imp 591 2298
all 2299
all 2300
+ 1474 605
= 2302 217
imp 1473 2303
imp 591 2304
all 2305
all 2306
all 2307
spec 621 405 634
spec 2308 1801 2309
spec 2301 54 2310
spec 2294 405 2311
spec 2288 20 2312
mp 572 2313 640
mp 1902 2314 1990
mp 2254 2283 2315
mp 2217 2252 2316
= 20 2214
= 1006 1566
imp 2095 2319
imp 1565 2320
= 1326 11
imp 1303 2322
imp 1570 2323
all 2324
spec 1582 20 1583
spec 2325 1329 2326
spec 2321 2214 2327
mp 1563 2328 1641
+ 401 2219
= 0 2330
= 2330 0
+ 1 20
spec 6 20 286
+ 1 2213
+ 1 2219
= 2336 5
= 2219 0
+ 1 2212
+ 1 2218
= 2340 5
= 2218 0
+ 20 1
add0 20
law 2344
+ 20 1801
+ 96 1808
= 2347 97
refl 2346
law 2349
subst 2348 1801 1 2135 2350
= 2218 2139
spec 56 20 286
refl 2212
law 2354
subst 2352 384 20 2353 2355
subst 2342 2346 2343 2351 2356
subst 2342 2343 20 2345 2357
refl 2339
law 2359
subst 2341 2212 20 2358 2360
+ 0 2218
= 2219 2362
refl 2213
law 2364
subst 2363 401 1 1700 2365
subst 2338 2339 2333 2361 2366
subst 2338 2333 20 2334 2367
refl 2335
law 2369
subst 2337 2213 20 2368 2370
+ 0 2219
= 2330 2372
refl 2214
law 2374
subst 2373 51 1 1711 2375
subst 2332 2335 2333 2371 2376
subst 2332 2333 20 2334 2377
subst 2331 2214 20 2378 2375
mp 2318 2329 2379
subst 2211 2215 408 2317 2380
spec 197 20 286
subst 742 1577 408 2381 2382
mp 738 2210 2383
subst 395 409 393 737 2384
refl 373
law 2386
subst 394 373 393 2385 2387
+ 51 1803
+ 393 2389
+ 392 1803
= 2391 392
+ 428 1810
= 2393 428
+ 51 1810
+ 433 2395
= 2396 433
imp 2394 2397
imp 413 2398
+ 437 388
+ 414 2400
+ 386 2401
+ 385 2402
+ 2403 1821
= 2404 8
+ 55 2403
+ 51 1821
+ 2406 2407
= 2408 452
imp 2405 2409
imp 413 2410
all 2411
+ 458 388
+ 437 2413
+ 414 2414
+ 386 2415
+ 2416 1833
= 2417 8
+ 55 2416
+ 51 1833
+ 2419 2420
= 2421 217
imp 2418 2422
imp 457 2423
all 2424
all 2425
+ 478 388
+ 458 2427
+ 437 2428
+ 414 2429
+ 2430 96
= 2431 8
+ 55 2430
+ 2433 486
= 2434 217
imp 2432 2435
imp 457 2436
all 2437
all 2438
all 2439
spec 502 392 515
spec 2440 1803 2441
spec 2426 54 2442
spec 2412 392 2443
spec 2399 0 2444
mp 413 2445 521
+ 391 1802
= 2447 391
+ 427 1809
= 2449 427
+ 530 1865
= 2451 530
imp 2450 2452
imp 413 2453
+ 2402 1820
= 2455 8
+ 55 2402
+ 2457 1872
= 2458 452
imp 2456 2459
imp 413 2460
all 2461
+ 2415 1832
= 2463 8
+ 55 2415
+ 2465 1880
= 2466 217
imp 2464 2467
imp 457 2468
all 2469
all 2470
+ 2429 96
= 2472 8
+ 55 2429
+ 2474 486
= 2475 217
imp 2473 2476
imp 457 2477
all 2478
all 2479
all 2480
spec 502 391 515
spec 2481 1802 2482
spec 2471 54 2483
spec 2462 391 2484
spec 2454 8 2485
mp 413 2486 521
+ 390 1801
= 2488 390
+ 426 1808
= 2490 426
+ 578 1905
= 2492 578
imp 2491 2493
imp 413 2494
+ 2401 1819
= 2496 8
+ 55 2401
+ 2498 1912
= 2499 452
imp 2497 2500
imp 413 2501
all 2502
+ 2414 1831
= 2504 8
+ 55 2414
+ 2506 1920
= 2507 217
imp 2505 2508
imp 457 2509
all 2510
all 2511
+ 2428 96
= 2513 8
+ 55 2428
+ 2515 486
= 2516 217
imp 2514 2517
imp 457 2518
all 2519
all 2520
all 2521
spec 502 390 515
spec 2522 1801 2523
spec 2512 54 2524
spec 2503 390 2525
spec 2495 20 2526
mp 413 2527 521
+ 389 1066
= 2529 389
+ 425 1077
= 2531 425
+ 649 1936
= 2533 649
imp 2532 2534
imp 413 2535
+ 2400 1092
= 2537 8
+ 55 2400
+ 2539 1943
= 2540 452
imp 2538 2541
imp 413 2542
all 2543
+ 2413 1108
= 2545 8
+ 55 2413
+ 2547 1951
= 2548 217
imp 2546 2549
imp 457 2550
all 2551
all 2552
+ 2427 96
= 2554 8
+ 55 2427
+ 2556 486
= 2557 217
imp 2555 2558
imp 457 2559
all 2560
all 2561
all 2562
spec 502 389 515
spec 2563 1066 2564
spec 2553 54 2565
spec 2544 389 2566
spec 2536 96 2567
mp 413 2568 521
+ 388 1
= 2570 388
+ 693 1274
= 2572 693
imp 2571 2573
imp 413 2574
= 2570 8
= 2572 452
imp 2576 2577
imp 413 2578
all 2579
= 2572 217
imp 2576 2581
imp 457 2582
all 2583
all 2584
+ 388 96
= 2586 8
+ 693 486
= 2588 217
imp 2587 2589
imp 457 2590
all 2591
all 2592
all 2593
spec 502 388 515
spec 2594 1 2595
spec 2585 54 2596
spec 2580 388 2597
spec 2575 111 2598
mp 413 2599 521
spec 3 388 286
mp 2571 2600 2601
mp 2530 2569 2602
mp 2489 2528 2603
mp 2448 2487 2604
mp 2392 2446 2605
= 1 2389
= 374 393
+ 383 428
= 311 2609
= 1 0
+ 2609 0
= 381 2612
imp 2611 2613
imp 2610 2614
= 336 8
+ 336 1
= 2617 11
imp 2611 2618
imp 2616 2619
all 2620
= 359 8
+ 359 20
= 2623 11
imp 187 2624
imp 2622 2625
all 2626
all 2627
spec 194 374 286
spec 2628 1 2629
spec 2621 393 2630
spec 2615 2389 2631
= 311 0
+ 54 319
+ 54 310
= 2635 0
+ 384 397
+ 383 2637
+ 55 2638
+ 1329 2639
+ 1328 2638
= 2641 392
+ 385 416
+ 384 2643
+ 1338 2644
= 2645 428
+ 55 2644
+ 1345 2647
= 2648 433
imp 2646 2649
imp 572 2650
+ 386 439
+ 385 2652
+ 1351 2653
= 2654 8
+ 55 2653
+ 1358 2656
= 2657 452
imp 2655 2658
imp 572 2659
all 2660
+ 414 460
+ 386 2662
+ 1365 2663
= 2664 8
+ 55 2663
+ 1372 2666
= 2667 217
imp 2665 2668
imp 591 2669
all 2670
all 2671
+ 1387 605
= 2673 217
imp 1386 2674
imp 591 2675
all 2676
all 2677
all 2678
spec 621 1328 634
spec 2679 2638 2680
spec 2672 54 2681
spec 2661 392 2682
spec 2651 0 2683
mp 572 2684 640
+ 772 2637
= 2686 391
+ 782 2643
= 2688 427
+ 55 2643
+ 1405 2690
= 2691 530
imp 2689 2692
imp 572 2693
+ 796 2652
= 2695 8
+ 55 2652
+ 1413 2697
= 2698 452
imp 2696 2699
imp 572 2700
all 2701
+ 811 2662
= 2703 8
+ 55 2662
+ 1422 2705
= 2706 217
imp 2704 2707
imp 591 2708
all 2709
all 2710
spec 2082 2637 2083
spec 2711 54 2712
spec 2702 391 2713
spec 2694 8 2714
mp 572 2715 640
+ 405 397
= 2717 390
+ 421 416
= 2719 426
+ 55 416
+ 895 2721
= 2722 578
imp 2720 2723
imp 572 2724
+ 444 439
= 2726 8
+ 55 439
+ 903 2728
= 2729 452
imp 2727 2730
imp 572 2731
all 2732
+ 465 460
= 2734 8
+ 55 460
+ 914 2736
= 2737 217
imp 2735 2738
imp 591 2739
all 2740
all 2741
spec 2308 397 2309
spec 2742 54 2743
spec 2733 390 2744
spec 2725 20 2745
mp 572 2746 640
+ 404 396
= 2748 389
+ 420 415
= 2750 425
+ 647 646
= 2752 649
imp 2751 2753
imp 572 2754
+ 443 438
= 2756 8
+ 656 655
= 2758 452
imp 2757 2759
imp 572 2760
all 2761
+ 464 459
= 2763 8
+ 665 664
= 2765 217
imp 2764 2766
imp 591 2767
all 2768
all 2769
+ 1516 605
= 2771 217
imp 1515 2772
imp 591 2773
all 2774
all 2775
all 2776
spec 621 404 634
spec 2777 396 2778
spec 2770 54 2779
spec 2762 389 2780
spec 2755 96 2781
mp 572 2782 640
+ 54 387
= 2784 388
+ 691 690
= 2786 693
imp 2785 2787
imp 572 2788
= 2784 8
= 2786 452
imp 2790 2791
imp 572 2792
all 2793
= 2786 217
imp 2790 2795
imp 591 2796
all 2797
all 2798
spec 1550 387 1551
spec 2799 54 2800
spec 2794 388 2801
spec 2789 111 2802
mp 572 2803 640
= 2784 0
+ 0 54
= 196 2806
spec 18 54 286
spec 2807 387 2808
subst 2805 688 388 732 2809
mp 2785 2804 2810
mp 2749 2783 2811
mp 2718 2747 2812
mp 2687 2716 2813
mp 2642 2685 2814
= 319 2639
= 310 0
= 2635 1566
imp 2817 2818
imp 1565 2819
= 335 0
+ 54 335
= 2822 11
imp 2821 2823
imp 1570 2824
all 2825
spec 1582 319 1583
spec 2826 1329 2827
spec 2820 2639 2828
mp 1563 2829 1641
+ 51 2638
+ 2831 1804
+ 2638 1803
= 2833 2638
+ 2644 1810
= 2835 2644
+ 51 2644
+ 2837 1814
= 2838 2647
imp 2836 2839
imp 572 2840
+ 2653 1821
= 2842 8
+ 51 2653
+ 2844 1825
= 2845 452
imp 2843 2846
imp 572 2847
all 2848
+ 2663 1833
= 2850 8
+ 51 2663
+ 2852 1837
= 2853 217
imp 2851 2854
imp 591 2855
all 2856
all 2857
+ 437 480
+ 414 2859
+ 2860 96
= 2861 8
+ 51 2860
+ 2863 605
= 2864 217
imp 2862 2865
imp 591 2866
all 2867
all 2868
all 2869
spec 621 2638 634
spec 2870 1803 2871
spec 2858 54 2872
spec 2849 2638 2873
spec 2841 0 2874
mp 572 2875 640
+ 2637 1802
= 2877 2637
+ 2643 1809
= 2879 2643
+ 2690 1865
= 2881 2690
imp 2880 2882
imp 413 2883
+ 2652 1820
= 2885 8
+ 2697 1872
= 2887 452
imp 2886 2888
imp 413 2889
all 2890
+ 2662 1832
= 2892 8
+ 2705 1880
= 2894 217
imp 2893 2895
imp 457 2896
all 2897
all 2898
+ 2859 96
= 2900 8
+ 55 2859
+ 2902 486
= 2903 217
imp 2901 2904
imp 457 2905
all 2906
all 2907
all 2908
spec 502 2637 515
spec 2909 1802 2910
spec 2899 54 2911
spec 2891 2637 2912
spec 2884 8 2913
mp 413 2914 521
+ 397 1801
= 2916 397
+ 416 1808
= 2918 416
+ 2721 1905
= 2920 2721
imp 2919 2921
imp 413 2922
+ 439 1819
= 2924 8
+ 2728 1912
= 2926 452
imp 2925 2927
imp 413 2928
all 2929
+ 460 1831
= 2931 8
+ 2736 1920
= 2933 217
imp 2932 2934
imp 457 2935
all 2936
all 2937
+ 55 480
+ 2939 486
= 2940 217
imp 603 2941
imp 457 2942
all 2943
all 2944
all 2945
spec 502 397 515
spec 2946 1801 2947
spec 2938 54 2948
spec 2930 397 2949
spec 2923 20 2950
mp 413 2951 521
+ 396 1066
= 2953 396
+ 415 1077
= 2955 415
+ 646 1936
= 2957 646
imp 2956 2958
imp 413 2959
+ 438 1092
= 2961 8
+ 655 1943
= 2963 452
imp 2962 2964
imp 413 2965
all 2966
+ 459 1108
= 2968 8
+ 664 1951
= 2970 217
imp 2969 2971
imp 457 2972
all 2973
all 2974
spec 681 1066 682
spec 2975 54 2976
spec 2967 396 2977
spec 2960 96 2978
mp 413 2979 521
= 723 387
+ 690 1274
= 2982 690
imp 2981 2983
imp 413 2984
= 723 8
= 2982 452
imp 2986 2987
imp 413 2988
all 2989
= 2982 217
imp 2986 2991
imp 457 2992
all 2993
all 2994
spec 715 1 716
spec 2995 54 2996
spec 2990 387 2997
spec 2985 111 2998
mp 413 2999 521
mp 2981 3000 726
mp 2954 2980 3001
mp 2917 2952 3002
mp 2878 2915 3003
mp 2834 2876 3004
= 318 2831
+ 401 2644
= 309 3007
+ 3007 0
= 310 3009
imp 88 3010
imp 3008 3011
= 334 8
= 335 11
imp 187 3014
imp 3013 3015
all 3016
= 357 8
+ 357 20
= 3019 11
imp 187 3020
imp 3018 3021
all 3022
all 3023
spec 194 318 286
spec 3024 0 3025
spec 3017 2831 3026
spec 3012 1804 3027
= 309 0
+ 403 387
+ 385 3030
+ 384 3031
+ 383 3032
+ 51 3033
+ 3034 1334
+ 3033 1333
= 3036 2638
+ 419 387
+ 386 3038
+ 385 3039
+ 384 3040
+ 3041 1342
= 3042 2644
+ 51 3041
+ 3044 1346
= 3045 2837
imp 3043 3046
imp 891 3047
+ 442 387
+ 414 3049
+ 386 3050
+ 385 3051
+ 3052 1355
= 3053 8
+ 51 3052
+ 3055 1359
= 3056 905
imp 3054 3057
imp 891 3058
all 3059
+ 463 387
+ 437 3061
+ 414 3062
+ 386 3063
+ 3064 1369
= 3065 8
+ 51 3064
+ 3067 1373
= 3068 217
imp 3066 3069
imp 910 3070
all 3071
all 3072
+ 1380 387
+ 458 3074
+ 437 3075
+ 414 3076
+ 3077 96
= 3078 8
+ 51 3077
+ 3080 486
= 3081 217
imp 3079 3082
imp 910 3083
all 3084
all 3085
all 3086
spec 938 3033 939
spec 3087 1333 3088
spec 3073 1 3089
spec 3060 2638 3090
spec 3048 0 3091
mp 891 3092 945
+ 3032 1332
= 3094 2637
+ 3040 1341
= 3096 2643
+ 55 3040
+ 3098 1406
= 3099 2690
imp 3097 3100
imp 413 3101
+ 3051 1354
= 3103 8
+ 55 3051
+ 3105 1414
= 3106 452
imp 3104 3107
imp 413 3108
all 3109
+ 3063 1368
= 3111 8
+ 55 3063
+ 3113 1423
= 3114 217
imp 3112 3115
imp 457 3116
all 3117
all 3118
+ 3076 96
= 3120 8
+ 55 3076
+ 3122 486
= 3123 217
imp 3121 3124
imp 457 3125
all 3126
all 3127
all 3128
spec 502 3032 515
spec 3129 1332 3130
spec 3119 54 3131
spec 3110 2637 3132
spec 3102 8 3133
mp 413 3134 521
+ 3031 1331
= 3136 397
+ 3039 1340
= 3138 416
+ 55 3039
+ 3140 1450
= 3141 2721
imp 3139 3142
imp 413 3143
+ 3050 1353
= 3145 8
+ 55 3050
+ 3147 1457
= 3148 452
imp 3146 3149
imp 413 3150
all 3151
+ 3062 1367
= 3153 8
+ 55 3062
+ 3155 1465
= 3156 217
imp 3154 3157
imp 457 3158
all 3159
all 3160
+ 3075 96
= 3162 8
+ 55 3075
+ 3164 486
= 3165 217
imp 3163 3166
imp 457 3167
all 3168
all 3169
all 3170
spec 502 3031 515
spec 3171 1331 3172
spec 3161 54 3173
spec 3152 397 3174
spec 3144 20 3175
mp 413 3176 521
+ 3030 1330
= 3178 396
+ 3038 1339
= 3180 415
+ 55 3038
+ 3182 1492
= 3183 646
imp 3181 3184
imp 413 3185
+ 3049 1352
= 3187 8
+ 55 3049
+ 3189 1499
= 3190 452
imp 3188 3191
imp 413 3192
all 3193
+ 3061 1366
= 3195 8
+ 55 3061
+ 3197 1507
= 3198 217
imp 3196 3199
imp 457 3200
all 3201
all 3202
+ 3074 96
= 3204 8
+ 55 3074
+ 3206 486
= 3207 217
imp 3205 3208
imp 457 3209
all 3210
all 3211
all 3212
spec 502 3030 515
spec 3213 1330 3214
spec 3203 54 3215
spec 3194 396 3216
spec 3186 96 3217
mp 413 3218 521
+ 51 387
+ 3220 1530
= 3221 690
imp 2981 3222
imp 572 3223
= 3221 452
imp 2986 3225
imp 572 3226
all 3227
= 3221 217
imp 2986 3229
imp 591 3230
all 3231
all 3232
+ 3220 605
= 3234 217
imp 708 3235
imp 591 3236
all 3237
all 3238
all 3239
spec 621 387 634
spec 3240 1 3241
spec 3233 54 3242
spec 3228 387 3243
spec 3224 111 3244
mp 572 3245 640
mp 2981 3246 726
mp 3179 3219 3247
mp 3137 3177 3248
mp 3095 3135 3249
mp 3037 3093 3250
= 317 3034
+ 401 3041
= 308 3253
+ 3253 0
= 309 3255
imp 1309 3256
imp 3254 3257
= 333 8
= 334 11
imp 1571 3260
imp 3259 3261
all 3262
= 356 8
+ 356 20
= 3265 11
imp 187 3266
imp 3264 3267
all 3268
all 3269
spec 194 317 286
spec 3270 111 3271
spec 3263 3034 3272
spec 3258 1334 3273
= 308 0
+ 385 404
+ 384 3276
+ 401 3277
+ 51 3278
+ 3279 1800
+ 3278 773
= 3281 3033
+ 386 420
+ 385 3283
+ 199 3284
+ 3285 783
= 3286 3041
+ 51 3285
+ 3288 1813
= 3289 3044
imp 3287 3290
imp 891 3291
+ 414 443
+ 386 3293
+ 402 3294
+ 3295 797
= 3296 8
+ 51 3295
+ 3298 1824
= 3299 905
imp 3297 3300
imp 891 3301
all 3302
+ 437 464
+ 414 3304
+ 403 3305
+ 3306 812
= 3307 8
+ 51 3306
+ 3309 1836
= 3310 217
imp 3308 3311
imp 910 3312
all 3313
all 3314
+ 458 1381
+ 437 3316
+ 419 3317
+ 3318 96
= 3319 8
+ 51 3318
+ 3321 486
= 3322 217
imp 3320 3323
imp 910 3324
all 3325
all 3326
all 3327
spec 938 3278 939
spec 3328 773 3329
spec 3315 1 3330
spec 3303 3033 3331
spec 3292 0 3332
mp 891 3333 945
+ 3277 772
= 3335 3032
+ 3284 782
= 3337 3040
+ 51 3284
+ 3339 848
= 3340 3098
imp 3338 3341
imp 572 3342
+ 3294 796
= 3344 8
+ 51 3294
+ 3346 856
= 3347 452
imp 3345 3348
imp 572 3349
all 3350
+ 3305 811
= 3352 8
+ 51 3305
+ 3354 865
= 3355 217
imp 3353 3356
imp 591 3357
all 3358
all 3359
+ 3317 96
= 3361 8
+ 51 3317
+ 3363 605
= 3364 217
imp 3362 3365
imp 591 3366
all 3367
all 3368
all 3369
spec 621 3277 634
spec 3370 772 3371
spec 3360 54 3372
spec 3351 3032 3373
spec 3343 8 3374
mp 572 3375 640
+ 3276 405
= 3377 3031
+ 3283 421
= 3379 3039
+ 55 3283
+ 3381 895
= 3382 3140
imp 3380 3383
imp 413 3384
+ 3293 444
= 3386 8
+ 55 3293
+ 3388 903
= 3389 452
imp 3387 3390
imp 413 3391
all 3392
+ 3304 465
= 3394 8
+ 55 3304
+ 3396 914
= 3397 217
imp 3395 3398
imp 457 3399
all 3400
all 3401
+ 3316 96
= 3403 8
+ 55 3316
+ 3405 486
= 3406 217
imp 3404 3407
imp 457 3408
all 3409
all 3410
all 3411
spec 502 3276 515
spec 3412 405 3413
spec 3402 54 3414
spec 3393 3031 3415
spec 3385 20 3416
mp 413 3417 521
+ 404 404
= 3419 3030
+ 420 420
= 3421 3038
+ 55 420
+ 3423 647
= 3424 3182
imp 3422 3425
imp 413 3426
+ 443 443
= 3428 8
+ 55 443
+ 3430 656
= 3431 452
imp 3429 3432
imp 413 3433
all 3434
+ 464 464
= 3436 8
+ 55 464
+ 3438 665
= 3439 217
imp 3437 3440
imp 457 3441
all 3442
all 3443
+ 55 1381
+ 3445 486
= 3446 217
imp 1515 3447
imp 457 3448
all 3449
all 3450
all 3451
spec 502 404 515
spec 3452 404 3453
spec 3444 54 3454
spec 3435 3030 3455
spec 3427 96 3456
mp 413 3457 521
+ 691 691
= 3459 3220
imp 990 3460
imp 891 3461
= 3459 905
imp 996 3463
imp 891 3464
all 3465
= 3459 217
imp 996 3467
imp 910 3468
all 3469
all 3470
spec 1982 54 1983
spec 3471 1 3472
spec 3466 387 3473
spec 3462 111 3474
mp 891 3475 945
mp 990 3476 1029
mp 3420 3458 3477
mp 3378 3418 3478
mp 3336 3376 3479
mp 3282 3334 3480
= 231 3279
+ 401 3285
= 234 3483
+ 3483 0
= 308 3485
imp 2018 3486
imp 3484 3487
= 243 8
= 333 11
imp 742 3490
imp 3489 3491
all 3492
+ 338 20
= 3494 11
imp 187 3495
imp 1044 3496
all 3497
all 3498
spec 194 231 286
spec 3499 9 3500
spec 3493 3279 3501
spec 3488 1800 3502
= 234 0
+ 199 3276
+ 401 3505
+ 51 3506
+ 3507 2214
+ 3506 2213
= 3509 3278
+ 402 3283
+ 199 3511
+ 3512 2219
= 3513 3285
+ 51 3512
+ 3515 2222
= 3516 3288
imp 3514 3517
imp 891 3518
+ 403 3293
+ 402 3520
+ 3521 2228
= 3522 8
+ 51 3521
+ 3524 2231
= 3525 905
imp 3523 3526
imp 891 3527
all 3528
+ 419 3304
+ 403 3530
+ 3531 2238
= 3532 8
+ 51 3531
+ 3534 2241
= 3535 217
imp 3533 3536
imp 910 3537
all 3538
all 3539
+ 442 3316
+ 419 3541
+ 3542 96
= 3543 8
+ 51 3542
+ 3545 486
= 3546 217
imp 3544 3547
imp 910 3548
all 3549
all 3550
all 3551
spec 938 3506 939
spec 3552 2213 3553
spec 3540 1 3554
spec 3529 3278 3555
spec 3519 0 3556
mp 891 3557 945
+ 3505 2212
= 3559 3277
+ 3511 2218
= 3561 3284
+ 51 3511
+ 3563 2257
= 3564 3339
imp 3562 3565
imp 891 3566
+ 3520 2227
= 3568 8
+ 51 3520
+ 3570 2264
= 3571 905
imp 3569 3572
imp 891 3573
all 3574
+ 3530 2237
= 3576 8
+ 51 3530
+ 3578 2272
= 3579 217
imp 3577 3580
imp 910 3581
all 3582
all 3583
+ 3541 96
= 3585 8
+ 51 3541
+ 3587 486
= 3588 217
imp 3586 3589
imp 910 3590
all 3591
all 3592
all 3593
spec 938 3505 939
spec 3594 2212 3595
spec 3584 1 3596
spec 3575 3277 3597
spec 3567 8 3598
mp 891 3599 945
+ 3276 1801
= 3601 3276
+ 3283 1808
= 3603 3283
+ 51 3283
+ 3605 2284
= 3606 3381
imp 3604 3607
imp 572 3608
+ 3293 1819
= 3610 8
+ 51 3293
+ 3612 2289
= 3613 452
imp 3611 3614
imp 572 3615
all 3616
+ 3304 1831
= 3618 8
+ 51 3304
+ 3620 2295
= 3621 217
imp 3619 3622
imp 591 3623
all 3624
all 3625
+ 51 3316
+ 3627 605
= 3628 217
imp 3404 3629
imp 591 3630
all 3631
all 3632
all 3633
spec 621 3276 634
spec 3634 1801 3635
spec 3626 54 3636
spec 3617 3276 3637
spec 3609 20 3638
mp 572 3639 640
+ 3423 1936
= 3641 3423
imp 1935 3642
imp 413 3643
+ 3430 1943
= 3645 452
imp 1942 3646
imp 413 3647
all 3648
+ 3438 1951
= 3650 217
imp 1950 3651
imp 457 3652
all 3653
all 3654
spec 3452 1066 3453
spec 3655 54 3656
spec 3649 404 3657
spec 3644 96 3658
mp 413 3659 521
mp 1933 3660 1989
mp 3602 3640 3661
mp 3560 3600 3662
mp 3510 3558 3663
= 230 3507
+ 401 3512
= 232 3666
+ 3666 0
= 234 3668
imp 2095 3669
imp 3667 3670
= 235 8
= 243 11
imp 1303 3673
imp 3672 3674
all 3675
= 253 11
imp 187 3677
imp 1308 3678
all 3679
all 3680
spec 194 230 286
spec 3681 20 3682
spec 3676 3507 3683
spec 3671 2214 3684
= 1326 0
+ 1329 1070
+ 1328 1069
= 3688 3506
+ 1338 1080
= 3690 3512
+ 1345 1084
= 3692 3515
imp 3691 3693
imp 891 3694
+ 1351 1095
= 3696 8
+ 1358 1099
= 3698 905
imp 3697 3699
imp 891 3700
all 3701
+ 1365 1111
= 3703 8
+ 1372 1115
= 3705 217
imp 3704 3706
imp 910 3707
all 3708
all 3709
spec 1394 1069 1395
spec 3710 1 3711
spec 3702 3506 3712
spec 3695 0 3713
mp 891 3714 945
+ 772 1068
= 3716 3505
+ 782 1079
= 3718 3511
+ 1405 1146
= 3720 3563
imp 3719 3721
imp 891 3722
+ 796 1094
= 3724 8
+ 1413 1154
= 3726 905
imp 3725 3727
imp 891 3728
all 3729
+ 811 1110
= 3731 8
+ 1422 1163
= 3733 217
imp 3732 3734
imp 910 3735
all 3736
all 3737
spec 1439 1068 1440
spec 3738 1 3739
spec 3730 3505 3740
spec 3723 8 3741
mp 891 3742 945
+ 405 1067
= 3744 3276
+ 421 1078
= 3746 3283
+ 895 1191
= 3748 3605
imp 3747 3749
imp 891 3750
+ 444 1093
= 3752 8
+ 903 1199
= 3754 905
imp 3753 3755
imp 891 3756
all 3757
+ 465 1109
= 3759 8
+ 914 1208
= 3761 217
imp 3760 3762
imp 910 3763
all 3764
all 3765
spec 1481 1067 1482
spec 3766 1 3767
spec 3758 3276 3768
spec 3751 20 3769
mp 891 3770 945
+ 647 1236
= 3772 3423
imp 1935 3773
imp 572 3774
+ 656 1244
= 3776 452
imp 1942 3777
imp 572 3778
all 3779
+ 665 1253
= 3781 217
imp 1950 3782
imp 591 3783
all 3784
all 3785
spec 2777 1066 2778
spec 3786 54 3787
spec 3780 404 3788
spec 3775 96 3789
mp 572 3790 640
mp 1933 3791 1989
mp 3745 3771 3792
mp 3717 3743 3793
mp 3689 3715 3794
= 1326 1566
imp 1303 3796
imp 1565 3797
= 503 11
imp 1309 3799
imp 1570 3800
all 3801
spec 1582 96 1583
spec 3802 1329 3803
spec 3798 1070 3804
mp 1563 3805 1641
mp 1299 3806 1796
subst 3686 3687 3507 3795 3807
spec 197 96 286
subst 748 1006 3507 3808 3809
mp 3665 3685 3810
mp 2318 3811 2379
subst 3504 3508 3279 3664 3812
mp 3482 3503 3813
mp 1995 3814 2171
subst 3275 3280 3034 3481 3815
mp 3252 3274 3816
mp 1562 3817 1717
subst 3029 3035 2831 3251 3818
mp 3006 3028 3819
mp 1994 3820 2205
subst 2817 2832 2639 3005 3821
mp 2816 2830 3822
subst 2636 2640 393 2815 3823
spec 197 319 286
subst 2633 2634 393 3824 3825
mp 2608 2632 3826
= 1 1803
= 1 1589
imp 2611 3829
spec 203 1 1592
spec 3830 1803 3831
= 1 1802
= 1 200
imp 2611 3834
spec 1601 1 1602
spec 3835 1802 3836
= 1 1801
= 1 1598
imp 2611 3839
spec 1611 1 1612
spec 3840 1801 3841
= 1 1066
= 1 1608
imp 2611 3844
spec 1621 1 1622
spec 3845 1066 3846
= 1 1
= 1 1618
imp 2611 3849
spec 1631 1 1632
spec 3850 1 3851
refl 1
law 3853
mp 3848 3852 3854
mp 3843 3847 3855
mp 3838 3842 3856
mp 3833 3837 3857
mp 3828 3832 3858
mp 2607 3827 3859
subst 382 2390 393 2606 3860
subst 382 393 373 2388 3861
mp 379 380 3862
intro 3863
mp 332 377 3864
+ 322 0
= 3866 309
imp 3867 83
all 3868
imp 3869 83
+ 339 0
= 3871 334
imp 3872 83
all 3873
imp 3874 83
+ 334 8
= 345 3876
imp 3877 83
all 3878
imp 3879 83
imp 299 3880
imp 3875 3881
+ 754 0
= 3883 357
imp 3884 83
all 3885
imp 3886 83
+ 756 0
+ 357 8
= 3888 3889
imp 3890 83
all 3891
imp 3892 83
imp 92 3893
imp 3887 3894
all 3895
+ 266 254
+ 3897 243
+ 3898 0
= 3899 96
imp 3900 83
all 3901
imp 3902 83
+ 3898 20
+ 3904 0
= 3905 119
imp 3906 83
all 3907
imp 3908 83
imp 92 3909
imp 3903 3910
all 3911
all 3912
spec 128 372 286
spec 3913 318 3914
spec 3896 130 3915
spec 3882 0 3916
+ 321 0
= 3918 207
imp 3919 83
all 3920
imp 3921 83
+ 243 0
= 3923 308
imp 3924 83
all 3925
imp 3926 83
+ 338 0
= 3928 333
imp 3929 83
all 3930
imp 3931 83
+ 231 0
= 3933 8
imp 3934 83
all 3935
imp 3936 83
+ 333 8
= 3871 3938
imp 3939 83
all 3940
imp 3941 83
imp 3937 3942
imp 3932 3943
+ 753 0
= 3945 356
imp 3946 83
all 3947
imp 3948 83
+ 1051 0
+ 356 8
= 3950 3951
imp 3952 83
all 3953
imp 3954 83
imp 92 3955
imp 3949 3956
all 3957
+ 3897 0
= 3959 96
imp 3960 83
all 3961
imp 3962 83
+ 3897 20
+ 3964 0
= 3965 119
imp 3966 83
all 3967
imp 3968 83
imp 92 3969
imp 3963 3970
all 3971
all 3972
spec 128 234 286
spec 3973 317 3974
spec 3958 10 3975
spec 3944 111 3976
= 112 130
imp 3978 83
all 3979
imp 3980 83
+ 235 0
= 3982 234
imp 3983 83
all 3984
imp 3985 83
+ 244 0
= 3987 243
imp 3988 83
all 3989
imp 3990 83
+ 207 0
= 3992 8
imp 3993 83
all 3994
imp 3995 83
+ 243 8
= 3928 3997
imp 3998 83
all 3999
imp 4000 83
imp 3996 4001
imp 3991 4002
+ 255 0
= 4004 338
imp 4005 83
all 4006
imp 4007 83
+ 1315 0
+ 338 8
= 4009 4010
imp 4011 83
all 4012
imp 4013 83
imp 92 4014
imp 4008 4015
all 4016
+ 266 0
= 4018 96
imp 4019 83
all 4020
imp 4021 83
+ 266 20
+ 4023 0
= 4024 119
imp 4025 83
all 4026
imp 4027 83
imp 92 4028
imp 4022 4029
all 4030
all 4031
spec 128 232 286
spec 4032 231 4033
spec 4017 96 4034
spec 4003 9 4035
= 232 231
= 3987 8
imp 4038 83
all 4039
imp 4040 83
imp 1325 4041
spec 94 232 286
spec 4042 231 4043
= 0 234
refl 231
law 4046
subst 4045 231 232 286 4047
mp 4037 4044 4048
mp 3986 4036 4049
= 96 9
imp 1303 3996
spec 94 96 286
spec 4052 9 4053
= 0 130
refl 9
law 4056
subst 4055 9 96 286 4057
mp 4051 4054 4058
mp 3981 4050 4059
mp 3927 3977 4060
imp 1039 3937
spec 94 10 286
spec 4062 111 4063
mp 228 4064 286
mp 3922 4061 4065
mp 3870 3917 4066
mp 293 4067 286
mp 328 3865 4068
mp 316 320 4069
intro 4070
mp 294 307 4071
mp 285 288 4072
= 10 96
imp 4074 83
all 4075
imp 4076 83
imp 4077 83
spec 184 0 286
spec 183 20 4079
+ 322 96
s 4081
+ 4082 0
= 4083 4081
imp 4084 83
all 4085
imp 4086 83
+ 372 20
spec 143 4088 286
+ 309 9
+ 4090 0
= 4091 4081
imp 4092 83
all 4093
imp 4094 83
= 4083 4090
imp 4096 83
all 4097
imp 4098 83
+ 339 111
s 4100
+ 4101 0
+ 334 130
= 4102 4103
imp 4104 83
all 4105
imp 4106 83
+ 4103 0
= 4108 8
imp 4109 83
all 4110
imp 4111 83
= 4102 8
imp 4113 83
all 4114
imp 4115 83
imp 4112 4116
imp 4107 4117
+ 754 207
s 4119
+ 4120 0
= 4121 20
imp 4122 83
all 4123
imp 4124 83
= 4121 8
imp 4126 83
all 4127
imp 4128 83
imp 92 4129
imp 4125 4130
all 4131
+ 318 147
s 4088
spec 109 4134 286
spec 4132 4133 4135
spec 4118 4088 4136
+ 4134 1
= 4138 4133
spec 4097 1 286
+ 4082 1
= 4141 0
= 0 4090
= 4090 0
+ 55 1328
+ 2831 4145
+ 2638 1328
= 4147 392
+ 2644 1338
= 4149 428
+ 55 1338
+ 2837 4151
= 4152 433
imp 4150 4153
imp 572 4154
+ 2653 1351
= 4156 8
+ 55 1351
+ 2844 4158
= 4159 452
imp 4157 4160
imp 572 4161
all 4162
+ 2663 1365
= 4164 8
+ 55 1365
+ 2852 4166
= 4167 217
imp 4165 4168
imp 591 4169
all 4170
all 4171
spec 2870 1328 2871
spec 4172 54 4173
spec 4163 392 4174
spec 4155 0 4175
mp 572 4176 640
+ 2637 772
= 4178 391
+ 2643 782
= 4180 427
+ 2690 1405
= 4182 530
imp 4181 4183
imp 413 4184
+ 2652 796
= 4186 8
+ 2697 1413
= 4188 452
imp 4187 4189
imp 413 4190
all 4191
+ 2662 811
= 4193 8
+ 2705 1422
= 4195 217
imp 4194 4196
imp 457 4197
all 4198
all 4199
spec 2909 772 2910
spec 4200 54 4201
spec 4192 391 4202
spec 4185 8 4203
mp 413 4204 521
+ 2721 895
= 4206 578
imp 574 4207
imp 413 4208
+ 2728 903
= 4210 452
imp 583 4211
imp 413 4212
all 4213
+ 2736 914
= 4215 217
imp 593 4216
imp 457 4217
all 4218
all 4219
spec 2946 405 2947
spec 4220 54 4221
spec 4214 390 4222
spec 4209 20 4223
mp 413 4224 521
mp 570 4225 734
mp 4179 4205 4226
mp 4148 4177 4227
= 147 4145
= 9 0
= 4090 3009
imp 4230 4231
imp 3008 4232
= 4103 11
imp 2018 4234
imp 3013 4235
all 4236
spec 3024 147 3025
spec 4237 2831 4238
spec 4233 4145 4239
mp 3006 4240 3819
= 2019 0
+ 1329 1804
+ 1328 1803
= 4244 1328
+ 1338 1810
= 4246 1338
+ 1345 1814
= 4248 4151
imp 4247 4249
imp 572 4250
+ 1351 1821
= 4252 8
+ 1358 1825
= 4254 452
imp 4253 4255
imp 572 4256
all 4257
+ 1365 1833
= 4259 8
+ 1372 1837
= 4261 217
imp 4260 4262
imp 591 4263
all 4264
all 4265
spec 2679 1803 2680
spec 4266 54 4267
spec 4258 1328 4268
spec 4251 0 4269
mp 572 4270 640
+ 1405 1865
= 4272 1405
imp 1864 4273
imp 891 4274
+ 1413 1872
= 4276 905
imp 1871 4277
imp 891 4278
all 4279
+ 1422 1880
= 4281 217
imp 1879 4282
imp 910 4283
all 4284
all 4285
spec 1439 1802 1440
spec 4286 1 4287
spec 4280 772 4288
spec 4275 8 4289
mp 891 4290 945
mp 1862 4291 1991
mp 4245 4271 4292
= 2019 1566
imp 88 4294
imp 1565 4295
spec 1582 0 1583
spec 1581 1329 4297
spec 4296 1804 4298
mp 1563 4299 1641
mp 1994 4300 2205
subst 4242 4243 4145 4293 4301
spec 197 0 286
subst 4230 196 4145 4302 4303
mp 4229 4241 4304
subst 4144 4146 393 4228 4305
refl 4133
law 4307
subst 4143 4133 393 4306 4308
= 4134 393
= 4082 2609
= 4141 2612
imp 2611 4312
imp 4311 4313
= 4101 8
+ 4101 1
= 4316 11
imp 2611 4317
imp 4315 4318
all 4319
= 4120 8
+ 4120 20
= 4322 11
imp 187 4323
imp 4321 4324
all 4325
all 4326
spec 194 4134 286
spec 4327 1 4328
spec 4320 393 4329
spec 4314 2389 4330
= 4082 0
+ 54 4088
+ 54 4081
= 4334 0
= 4088 2639
= 4081 0
= 4334 1566
imp 4337 4338
imp 1565 4339
= 4100 0
+ 54 4100
= 4342 11
imp 4341 4343
imp 1570 4344
all 4345
spec 1582 4088 1583
spec 4346 1329 4347
spec 4340 2639 4348
mp 1563 4349 1641
+ 400 2214
+ 399 2213
= 4352 2638
+ 418 2219
= 4354 2644
+ 430 2222
= 4356 2647
imp 4355 4357
imp 413 4358
+ 441 2228
= 4360 8
+ 449 2231
= 4362 452
imp 4361 4363
imp 413 4364
all 4365
+ 462 2238
= 4367 8
+ 470 2241
= 4369 217
imp 4368 4370
imp 457 4371
all 4372
all 4373
spec 493 2213 516
spec 4374 54 4375
spec 4366 2638 4376
spec 4359 0 4377
mp 413 4378 521
+ 398 2212
= 4380 2637
+ 417 2218
= 4382 2643
+ 527 2257
= 4384 2690
imp 4383 4385
imp 413 4386
+ 440 2227
= 4388 8
+ 536 2264
= 4390 452
imp 4389 4391
imp 413 4392
all 4393
+ 461 2237
= 4395 8
+ 545 2272
= 4397 217
imp 4396 4398
imp 457 4399
all 4400
all 4401
spec 562 2212 563
spec 4402 54 4403
spec 4394 2637 4404
spec 4387 8 4405
mp 413 4406 521
+ 575 2284
= 4408 2721
imp 2919 4409
imp 572 4410
+ 584 2289
= 4412 452
imp 2925 4413
imp 572 4414
all 4415
+ 594 2295
= 4417 217
imp 2932 4418
imp 591 4419
all 4420
all 4421
spec 612 1801 635
spec 4422 54 4423
spec 4416 397 4424
spec 4411 20 4425
mp 572 4426 640
mp 2917 4427 3002
mp 4381 4407 4428
mp 4353 4379 4429
= 4081 743
imp 2095 4431
imp 741 4432
= 4100 11
imp 1303 4434
imp 747 4435
all 4436
spec 761 20 762
spec 4437 400 4438
spec 4433 2214 4439
mp 739 4440 2209
mp 2318 4441 2379
subst 4337 4351 2639 4430 4442
mp 4336 4350 4443
subst 4335 2640 393 2815 4444
spec 197 4088 286
subst 4332 4333 393 4445 4446
mp 4310 4331 4447
mp 2607 4448 3859
subst 4142 2390 393 2606 4449
subst 4142 393 4133 4309 4450
mp 4139 4140 4451
intro 4452
mp 4099 4137 4453
+ 309 0
= 4455 322
imp 4456 83
all 4457
imp 4458 83
+ 334 0
= 4460 339
imp 4461 83
all 4462
imp 4463 83
+ 339 8
= 4108 4465
imp 4466 83
all 4467
imp 4468 83
imp 166 4469
imp 4464 4470
+ 357 0
= 4472 754
imp 4473 83
all 4474
imp 4475 83
+ 3019 0
+ 754 8
= 4477 4478
imp 4479 83
all 4480
imp 4481 83
imp 92 4482
imp 4476 4483
all 4484
+ 753 235
+ 4486 265
+ 4487 0
= 4488 96
imp 4489 83
all 4490
imp 4491 83
+ 4487 20
+ 4493 0
= 4494 119
imp 4495 83
all 4496
imp 4497 83
imp 92 4498
imp 4492 4499
all 4500
all 4501
spec 128 318 286
spec 4502 372 4503
spec 4485 147 4504
spec 4471 20 4505
= 3992 321
imp 4507 83
all 4508
imp 4509 83
+ 308 0
= 4511 243
imp 4512 83
all 4513
imp 4514 83
+ 333 0
= 4516 338
imp 4517 83
all 4518
imp 4519 83
+ 206 0
= 4521 8
imp 4522 83
all 4523
imp 4524 83
= 4460 4010
imp 4526 83
all 4527
imp 4528 83
imp 4525 4529
imp 4520 4530
+ 356 0
= 4532 753
imp 4533 83
all 4534
imp 4535 83
+ 3265 0
+ 753 8
= 4537 4538
imp 4539 83
all 4540
imp 4541 83
imp 92 4542
imp 4536 4543
all 4544
+ 4486 0
= 4546 96
imp 4547 83
all 4548
imp 4549 83
+ 4486 20
+ 4551 0
= 4552 119
imp 4553 83
all 4554
imp 4555 83
imp 92 4556
imp 4550 4557
all 4558
all 4559
spec 128 317 286
spec 4560 234 4561
spec 4545 111 4562
spec 4531 10 4563
= 131 111
imp 4565 83
all 4566
imp 4567 83
+ 234 0
= 4569 235
imp 4570 83
all 4571
imp 4572 83
= 3923 244
imp 4574 83
all 4575
imp 4576 83
+ 244 8
= 4516 4578
imp 4579 83
all 4580
imp 4581 83
imp 293 4582
imp 4577 4583
= 3928 255
imp 4585 83
all 4586
imp 4587 83
+ 3494 0
+ 255 8
= 4589 4590
imp 4591 83
all 4592
imp 4593 83
imp 92 4594
imp 4588 4595
all 4596
= 3945 96
imp 4598 83
all 4599
imp 4600 83
= 3950 119
imp 4602 83
all 4603
imp 4604 83
imp 92 4605
imp 4601 4606
all 4607
all 4608
spec 128 231 286
spec 4609 232 4610
spec 4597 9 4611
spec 4584 96 4612
= 3923 8
imp 4614 83
all 4615
imp 4616 83
imp 3504 4617
spec 94 231 286
spec 4618 232 4619
mp 233 4620 286
mp 4573 4613 4621
imp 2018 293
spec 94 9 286
spec 4623 96 4624
mp 229 4625 286
mp 4568 4622 4626
mp 4515 4564 4627
= 111 10
imp 1309 4525
spec 94 111 286
spec 4630 10 4631
= 0 321
refl 10
law 4634
subst 4633 10 111 286 4635
mp 4629 4632 4636
mp 4510 4628 4637
mp 4459 4506 4638
mp 4077 4639 286
mp 4095 4454 4640
mp 4087 4089 4641
intro 4642
mp 4078 4080 4643
mp 105 4073 4644
intro 4645
intro 4646
intro 4647
gen 4648
gen 4649
gen 4650
gen 4651
gen 4652
spec 281 111 4653
spec 274 96 4654
spec 264 20 4655
spec 252 8 4656
spec 242 0 4657
mp 233 4658 286
mp 229 4659 286
mp 228 4660 286
intro 4661
intro 4662
intro 4663
gen 4664
gen 4665
gen 4666
gen 4667
gen 4668
intro 4669
* 254 8
+ 4671 207
* 206 8
+ 4673 111
+ 4672 4674
= 4675 0
* 208 0
+ 4677 210
+ 254 206
* 4679 8
+ 207 111
+ 4680 4681
= 4682 0
+ 70 210
* 96 8
+ 4685 4681
+ 4685 0
= 4686 4687
refl 4684
law 4689
subst 4688 210 8 286 4690
+ 64 4681
= 4682 4692
refl 4678
law 4694
subst 4693 208 20 286 4695
subst 4683 4684 217 4691 4696
* 0 207
* 0 206
+ 96 111
+ 4699 4700
+ 4698 4701
= 0 4682
+ 4698 4699
+ 4704 4700
* 8 206
* 8 254
+ 4706 4707
+ 4708 0
+ 4707 0
+ 4706 4710
= 4709 4711
* 20 254
+ 4713 8
+ 4714 0
+ 4713 11
= 4715 4716
all 4717
spec 26 4698 286
spec 4718 4699 4719
spec 4712 4700 4720
+ 4704 210
+ 4708 4681
= 4723 4709
+ 0 207
= 3992 4725
spec 18 111 286
spec 4726 96 4727
refl 4722
law 4729
subst 4724 210 4700 4728 4730
+ 0 4681
= 4682 4732
= 4680 0
+ 207 206
* 4735 0
+ 206 254
* 4737 8
= 4738 0
+ 214 212
+ 4673 4671
= 4741 0
+ 4698 212
+ 4706 4671
+ 4706 0
= 4744 4745
* 254 0
* 0 254
= 4747 4748
spec 66 206 286
spec 4749 0 4750
refl 4743
law 4752
subst 4746 212 4699 4751 4753
+ 0 4671
= 4741 4755
= 212 4699
spec 66 207 286
spec 4757 0 4758
refl 4740
law 4760
subst 4756 214 4698 4759 4761
subst 4742 4743 4704 4754 4762
* 4737 0
+ 212 4747
= 4764 4765
+ 254 8
* 4767 0
+ 4747 59
= 4768 4769
all 4770
spec 80 207 286
spec 4771 206 4772
spec 4766 0 4773
subst 4739 4740 4704 4763 4774
= 4680 64
+ 254 0
+ 0 254
= 4777 4778
spec 18 206 286
spec 4779 207 4780
refl 4677
law 4782
subst 4776 208 4735 4781 4783
subst 4734 4736 4704 4775 4784
subst 4733 4677 4704 4785 4695
subst 4683 4722 4705 4731 4786
subst 4683 4705 4702 4721 4787
subst 4703 4678 4702 4788 4695
+ 4699 111
+ 4698 96
+ 4790 4791
+ 4707 207
+ 4706 111
+ 4793 4794
= 4795 0
+ 4698 4700
+ 4699 4797
+ 4707 4745
= 4799 4711
* 20 265
+ 4801 11
+ 4801 0
+ 8 4803
= 4802 4804
all 4805
spec 37 4699 286
spec 4806 4698 4807
spec 4800 4700 4808
+ 111 4791
+ 4699 4810
+ 207 4794
+ 4707 4812
= 4813 4710
= 4812 0
+ 4698 210
+ 4706 4681
= 4817 4745
refl 4816
law 4819
subst 4818 210 4700 4728 4820
+ 207 4745
+ 4706 3992
= 4822 4823
+ 206 11
+ 8 4521
= 4825 4826
all 4827
spec 37 111 286
spec 4828 4698 4829
spec 4824 96 4830
subst 4815 4816 4797 4821 4831
refl 4811
law 4833
subst 4814 4810 4797 4832 4834
+ 4793 0
+ 4707 3992
= 4836 4837
+ 4801 8
+ 4839 0
= 4840 4802
all 4841
spec 26 4699 286
spec 4842 111 4843
spec 4838 4791 4844
subst 4796 4811 4798 4835 4845
subst 4796 4798 4702 4809 4846
+ 4790 215
+ 4793 4674
= 4849 4836
+ 0 111
= 4674 4851
refl 215
law 4853
subst 4852 214 4698 4759 4854
refl 4848
law 4856
subst 4850 215 4791 4855 4857
+ 0 4674
= 4675 4859
= 4672 4725
refl 213
law 4862
subst 4861 212 4699 4751 4863
refl 216
law 4865
subst 4860 213 4790 4864 4866
subst 4676 4848 4792 4858 4867
subst 4676 4792 4702 4847 4868
subst 4676 4702 4678 4789 4869
subst 4676 4678 217 4697 4870
intro 4871
intro 4872
gen 4873
gen 4874
gen 4875
gen 4876
gen 4877
gen 4878
gen 4879
mp 227 4670 4880
intro 4881
+ 402 8
= 0 4883
= 4883 0
spec 6 0 286
= 4883 16
refl 200
law 4888
subst 4887 199 1 1689 4889
subst 4885 5 0 4886 4890
subst 4884 200 0 4891 4889
subst 187 0 200 4892 286
intro 4893
gen 4894
gen 4895
gen 4896
mp 205 4882 4897
intro 4898
spec 18 0 286
spec 17 54 4900
+ 8 54
= 0 4902
= 4902 0
s 2
s 2113
= 4906 147
refl 4905
law 4908
subst 4907 2 0 2177 4909
addS 0 1
law 4911
subst 4904 4905 147 4910 4912
refl 2806
law 4914
subst 4903 2806 147 4913 4915
subst 4230 2806 196 4901 4916
gen 4917
mp 198 4899 4918
intro 4919
= 210 0
+ 8 20
+ 20 96
= 4923 28
refl 4922
law 4925
subst 4924 20 0 286 4926
+ 0 96
= 210 4928
refl 188
law 4930
subst 4929 96 8 286 4931
subst 4921 4922 11 4927 4932
intro 4933
intro 4934
gen 4935
gen 4936
gen 4937
gen 4938
mp 195 4920 4939
intro 4940
imp 158 83
spec 180 0 286
spec 179 8 4943
mp 4942 4944 286
mp 166 286 4945
intro 4946
dne 4947
intro 4948
gen 4949
gen 4950
mp 185 4941 4951
intro 4952
= 0 8
imp 4954 83
spec 169 0 286
spec 168 8 4956
imp 105 83
imp 4958 285
spec 160 8 286
spec 4959 0 4960
mp 154 4961 286
mp 158 4957 4962
imp 187 105
spec 94 8 286
spec 4964 0 4965
refl 0
law 4967
subst 4954 0 8 286 4968
mp 88 4966 4969
mp 92 286 4970
intro 4971
mp 4955 4963 4972
intro 4973
gen 4974
gen 4975
mp 181 4953 4976
intro 4977
= 131 20
imp 4979 83
all 4980
imp 4981 83
spec 143 8 286
= 289 20
imp 4984 83
all 4985
imp 4986 83
imp 92 293
imp 4987 4988
= 295 20
imp 4990 83
all 4991
imp 4992 83
imp 92 299
imp 4993 4994
all 4995
spec 109 9 286
spec 4996 0 4997
spec 4989 8 4998
imp 187 83
imp 5000 293
imp 105 5001
spec 169 8 286
spec 5002 0 5003
mp 92 5004 286
mp 162 5005 286
mp 166 4999 5006
mp 158 5007 286
mp 4982 4983 5008
intro 5009
dne 5010
intro 5011
intro 5012
gen 5013
gen 5014
mp 174 4978 5015
intro 5016
spec 152 0 286
mp 146 5018 286
= 295 96
imp 5020 83
all 5021
imp 5022 83
spec 5021 0 286
+ 232 8
= 5025 0
= 0 117
refl 119
law 5028
subst 5027 119 20 286 5029
refl 20
law 5031
subst 239 20 119 5030 5032
= 5025 112
refl 8
law 5035
subst 259 8 147 286 5036
+ 54 4928
+ 96 147
+ 111 9
= 0 5040
= 5040 0
+ 96 196
+ 111 2019
= 5044 0
+ 54 97
+ 111 8
+ 54 5047
= 5048 196
= 112 4851
spec 18 96 286
spec 5050 0 5051
refl 5046
law 5053
subst 5049 97 4928 5052 5054
+ 111 196
+ 54 112
= 5056 5057
+ 207 11
+ 8 3992
= 5059 5060
all 5061
spec 37 96 286
spec 5062 54 5063
spec 5058 0 5064
subst 5045 5046 5038 5055 5065
= 5040 112
refl 5039
law 5068
subst 5067 147 196 4917 5069
subst 5042 5043 5038 5066 5070
subst 5041 5039 5038 5071 5069
+ 1006 0
+ 1326 8
= 5074 0
+ 1326 0
= 5076 5057
+ 2019 0
+ 54 11
= 5078 5079
all 5080
spec 26 54 286
spec 5081 96 5082
spec 5077 0 5083
subst 5075 5046 5038 5055 5084
= 5025 16
+ 96 54
spec 5050 54 5051
+ 111 54
= 0 5089
= 5089 0
s 1740
s 1664
= 5093 147
refl 5092
law 5095
subst 5094 1740 96 1742 5096
addS 96 1
law 5098
subst 5091 5092 230 5097 5099
refl 5087
law 5101
subst 5090 5087 230 5100 5102
subst 748 5087 1006 5088 5103
refl 289
law 5105
subst 5086 230 1006 5104 5106
subst 5026 5073 5038 5085 5107
subst 5026 5038 5039 5072 5108
subst 5034 147 8 5037 5109
subst 5026 119 20 5033 5110
mp 4984 5024 5111
intro 5112
mp 5023 286 5113
intro 5114
gen 5115
mp 150 5019 5116
intro 5117
dne 5118
mp 4987 286 5119
intro 5120
= 96 97
subst 4954 0 1 286 4968
= 0 1740
refl 2343
law 5125
subst 5124 2343 20 2345 5126
subst 5122 1 0 5123 5127
subst 2095 28 8 286 5128
mp 40 286 5129
intro 5130
dne 5131
mp 4987 286 5132
intro 5133
mp 146 5121 5134
intro 5135
dne 5136
mp 4987 286 5137
intro 5138
gen 5139
mp 91 286 5140
intro 5141
dne 5142
intro 5143
intro 5144
gen 5145
gen 5146
mp 170 5017 5147
intro 5148
= 11 130
imp 5150 83
all 5151
imp 5152 83
imp 182 5153
all 5154
imp 160 5155
all 5156
imp 86 83
= 11 1
imp 5159 83
all 5160
imp 5161 83
imp 5158 5162
all 5163
ind 160
spec 86 0 286
mp 86 286 5166
intro 5167
dne 5168
intro 5169
gen 5170
mp 5164 5165 5171
= 28 230
imp 5173 83
all 5174
imp 5175 83
= 11 232
imp 5177 83
all 5178
imp 5179 83
spec 137 0 286
spec 136 20 5181
= 112 8
imp 5183 83
all 5184
imp 5185 83
imp 5186 83
imp 5187 304
spec 5188 0 286
= 295 9
imp 5190 83
all 5191
imp 5192 83
imp 5186 5193
spec 137 20 286
spec 5194 0 5195
mp 105 5196 286
subst 299 147 8 5037 5197
mp 4987 286 5198
intro 5199
mp 4958 5189 5200
mp 285 5182 5201
subst 5180 147 8 5037 5202
mp 5176 286 5203
intro 5204
gen 5205
mp 150 5019 5206
intro 5207
dne 5208
mp 5153 286 5209
intro 5210
= 11 230
imp 5212 83
all 5213
imp 5214 83
spec 86 9 286
subst 5215 1 0 5123 5216
mp 5153 286 5217
intro 5218
mp 146 5211 5219
intro 5220
dne 5221
intro 5222
gen 5223
intro 5224
gen 5225
mp 5157 5172 5226
mp 161 5149 5227
intro 5228
= 147 1
imp 5230 83
= 9 147
imp 5232 83
all 5233
imp 5234 83
imp 5231 5235
imp 152 5236
all 5237
imp 3848 83
= 1 147
imp 5240 83
all 5241
imp 5242 83
imp 5239 5243
ind 152
mp 3848 286 3854
intro 5246
dne 5247
intro 5248
mp 5244 5245 5249
= 147 147
spec 5233 0 286
refl 147
law 5253
mp 5251 5252 5254
intro 5255
intro 5256
intro 5257
gen 5258
mp 5238 5250 5259
mp 153 5229 5260
intro 5261
nz 0
law 5263
+ 8 147
= 5265 2113
+ 0 9
= 5267 2
= 9 1
imp 5268 5269
+ 0 130
= 5271 16
= 130 8
imp 5272 5273
all 5274
spec 49 147 286
spec 5275 1 5276
spec 5270 8 5277
+ 20 9
= 5279 0
= 0 2343
refl 2113
law 5282
subst 5281 2113 8 2115 5283
subst 1039 8 2113 5284 286
+ 54 16
+ 1577 8
= 5287 0
+ 54 21
= 5289 196
= 28 45
spec 18 8 286
spec 5291 0 5292
refl 5079
law 5294
subst 5290 11 16 5293 5295
+ 1577 0
+ 54 28
= 5297 5298
spec 5081 8 5082
spec 5299 0 5300
subst 5288 5079 5286 5296 5301
= 321 16
spec 5291 54 5292
+ 20 54
= 0 5305
= 5305 0
s 2343
= 5308 147
refl 4906
law 5310
subst 5309 2113 8 2115 5311
addS 8 1
law 5313
subst 5307 4906 9 5312 5314
refl 4902
law 5316
subst 5306 4902 9 5315 5317
subst 2018 4902 2019 5304 5318
subst 5303 9 2019 5319 4635
subst 1039 5078 5286 5302 5320
subst 4633 10 5286 5321 4635
+ 8 196
+ 20 2019
= 5324 0
+ 20 196
= 5326 5298
+ 96 11
+ 8 97
= 5328 5329
all 5330
spec 37 8 286
spec 5331 54 5332
spec 5327 0 5333
subst 5325 5079 5286 5296 5334
= 5279 28
refl 5265
law 5337
subst 5336 147 196 4917 5338
subst 5280 5323 5286 5335 5339
subst 5280 5286 10 5322 5340
subst 5280 10 2113 5285 5341
mp 5266 5278 5342
mp 5230 5264 5343
mp 83 286 5344
intro 5345
gen 5346
mp 141 286 5347
intro 5348
dne 5349
intro 5350
gen 5351
mp 144 5262 5352
intro 5353
= 289 130
imp 5355 83
all 5356
imp 5357 83
spec 5356 0 286
+ 230 8
= 5360 147
= 0 119
refl 28
law 5363
subst 5362 28 8 286 5364
subst 259 8 28 5365 5036
= 5360 0
+ 54 45
s 28
s 119
= 0 5370
= 5370 0
+ 45 54
+ 8 96
+ 5374 54
= 5375 0
+ 0 1577
= 5323 5079
spec 37 0 286
spec 36 54 5379
spec 5378 20 5380
+ 0 5305
+ 8 5087
= 5383 11
= 97 4928
spec 18 20 286
spec 5385 54 5386
refl 5382
law 5388
subst 5384 5305 1577 5387 5389
+ 5374 0
= 5391 5329
spec 26 0 286
spec 25 20 5393
spec 5392 54 5394
subst 5376 5382 5377 5390 5395
subst 5376 5377 5368 5381 5396
s 45
= 0 5375
+ 45 1
s 5400
+ 5374 1
s 5402
= 5403 147
add0 45
law 5405
refl 5401
law 5407
subst 5404 5400 45 5406 5408
addS 45 1
law 5410
subst 5376 5401 5398 5409 5411
refl 5373
law 5413
subst 5399 5373 5398 5412 5414
= 5370 147
spec 5385 0 5386
refl 5369
law 5418
subst 5416 28 45 5417 5419
subst 5372 5398 5373 5415 5420
subst 5372 5373 5368 5397 5421
subst 5371 5369 5368 5422 5419
+ 1006 8
= 5424 0
+ 54 119
= 5426 196
refl 5298
law 5428
subst 5427 28 45 5417 5429
= 5073 5046
spec 5081 20 5082
spec 5431 0 5432
subst 5425 5298 5368 5430 5433
= 5360 16
= 0 5087
= 5087 0
= 5092 147
refl 5308
law 5439
subst 5438 2343 20 2345 5440
addS 20 1
law 5442
subst 5437 5308 130 5441 5443
refl 5305
law 5445
subst 5436 5305 130 5444 5446
subst 742 5305 1577 5387 5447
refl 131
law 5449
subst 5435 130 1577 5448 5450
subst 5367 5297 5368 5434 5451
subst 5367 5368 5369 5423 5452
subst 5361 28 8 5366 5453
mp 132 5359 5454
intro 5455
mp 5358 286 5456
intro 5457
gen 5458
mp 91 286 5459
intro 5460
dne 5461
intro 5462
gen 5463
gen 5464
mp 138 5354 5465
intro 5466
+ 207 96
+ 5468 0
= 5469 117
imp 5470 83
all 5471
imp 5472 83
+ 206 111
+ 5474 0
= 5475 5468
imp 5476 83
all 5477
imp 5478 83
+ 5468 11
= 5480 117
spec 5477 11 286
+ 5474 21
= 5483 4928
+ 207 8
= 0 207
+ 206 20
= 0 5487
refl 5485
law 5489
subst 5488 5485 111 286 5490
refl 111
law 5492
subst 5486 111 5485 5491 5493
+ 5487 0
= 5483 5495
= 0 5047
refl 97
law 5498
subst 5497 97 20 286 5499
subst 239 20 97 5500 5032
= 5483 0
+ 96 207
+ 8 5503
+ 0 5504
+ 5485 97
+ 5487 5047
= 0 5507
= 5507 0
+ 8 207
+ 5510 4928
+ 20 206
+ 8 111
+ 5512 5513
= 5514 0
+ 0 5503
+ 8 5516
spec 5331 0 5332
spec 35 5503 5518
+ 207 4928
+ 8 5520
+ 206 5513
+ 20 5522
= 5523 28
= 5522 0
+ 0 5468
+ 8 5474
= 5527 11
+ 0 206
= 4521 5529
spec 18 207 286
spec 5530 96 5531
refl 5526
law 5533
subst 5528 5468 5503 5532 5534
+ 254 11
+ 8 4777
= 5536 5537
all 5538
spec 37 207 286
spec 5539 0 5540
spec 4827 96 5541
subst 5525 5526 5516 5535 5542
refl 5521
law 5544
subst 5524 5520 5516 5543 5545
+ 5512 0
+ 20 4521
= 5547 5548
+ 119 0
= 5550 5328
all 5551
spec 26 8 286
spec 5552 207 5553
spec 5549 4928 5554
subst 5515 5521 5517 5546 5555
subst 5515 5517 5505 5519 5556
+ 5510 97
+ 5512 5047
= 5559 5547
refl 5558
law 5561
subst 5560 97 4928 5052 5562
+ 0 5047
= 5507 5564
spec 5530 8 5531
refl 5506
law 5567
subst 5565 5485 5510 5566 5568
subst 5509 5558 5511 5563 5569
subst 5509 5511 5505 5557 5570
subst 5508 5506 5505 5571 5568
+ 5503 16
+ 111 206
+ 5574 4922
= 5575 0
+ 0 5510
+ 96 5577
+ 8 5512
+ 111 5579
= 5580 0
+ 96 5510
+ 0 5582
+ 111 5512
+ 8 5584
= 5585 11
+ 111 28
+ 20 112
= 5587 5588
spec 5062 8 5063
spec 5589 207 5590
refl 5583
law 5592
subst 5586 5582 5504 5591 5593
+ 111 11
+ 8 112
= 5595 5596
spec 5062 0 5063
spec 5597 5510 5598
subst 5581 5583 5505 5594 5599
+ 207 16
+ 96 5601
+ 206 4922
+ 111 5603
= 5604 112
= 5603 0
+ 0 5485
+ 8 5487
= 5608 11
refl 5607
law 5610
subst 5609 5485 5510 5566 5611
spec 4827 8 5541
subst 5606 5607 5577 5612 5613
refl 5602
law 5615
subst 5605 5601 5577 5614 5616
+ 5574 0
+ 111 4521
= 5618 5619
+ 5485 0
= 5621 5059
all 5622
spec 26 96 286
spec 5623 207 5624
spec 5620 16 5625
subst 5576 5602 5578 5617 5626
subst 5576 5578 5505 5600 5627
+ 5503 11
+ 5574 21
= 5630 5618
refl 5629
law 5632
subst 5631 11 16 5293 5633
+ 0 21
= 5483 5635
refl 5480
law 5637
subst 5636 5468 5503 5532 5638
subst 5502 5629 5573 5634 5639
subst 5502 5573 5505 5628 5640
subst 5502 5505 5506 5572 5641
subst 5496 97 20 5501 5642
subst 5484 5485 111 5494 5643
mp 5481 5482 5644
intro 5645
mp 5479 286 5646
intro 5647
gen 5648
mp 100 286 5649
intro 5650
dne 5651
mp 5473 286 5652
intro 5653
gen 5654
mp 115 286 5655
intro 5656
dne 5657
intro 5658
intro 5659
gen 5660
gen 5661
gen 5662
gen 5663
mp 129 5467 5664
intro 5665
= 112 20
imp 5667 83
all 5668
imp 5669 83
= 3992 96
imp 5671 83
all 5672
imp 5673 83
= 5595 20
spec 5672 11 286
+ 207 21
= 5677 0
= 5677 16
+ 207 20
= 0 5680
refl 5047
law 5682
subst 5681 5047 96 286 5683
refl 96
law 5685
subst 248 96 5047 5684 5686
+ 0 5513
+ 5047 0
+ 5680 8
= 0 5690
= 5690 0
+ 5513 0
+ 20 207
+ 5694 8
= 5695 0
+ 8 4851
spec 35 111 5518
+ 20 5485
= 5699 28
spec 4726 0 4727
refl 5596
law 5702
subst 5700 112 4851 5701 5703
+ 5694 0
+ 20 3992
= 5705 5706
spec 5552 111 5553
spec 5707 0 5708
subst 5696 5596 5697 5704 5709
subst 5696 5697 5688 5698 5710
= 5690 16
spec 4726 8 4727
refl 5689
law 5714
subst 5712 5047 5513 5713 5715
subst 5692 5693 5688 5711 5716
subst 5691 5689 5688 5717 5715
+ 111 16
+ 207 4922
= 5720 0
+ 8 5680
= 5722 11
refl 5564
law 5724
subst 5723 5047 5513 5713 5725
spec 4828 0 4829
spec 5061 8 5727
subst 5721 5564 5688 5726 5728
= 5677 3992
refl 5595
law 5731
subst 5730 11 16 5293 5732
subst 5678 5719 5688 5729 5733
subst 5678 5688 5689 5718 5734
subst 5679 5047 96 5687 5735
subst 5678 97 20 5501 5736
mp 5675 5676 5737
intro 5738
mp 5674 286 5739
intro 5740
gen 5741
mp 100 286 5742
intro 5743
dne 5744
mp 5670 286 5745
intro 5746
gen 5747
mp 100 286 5748
intro 5749
dne 5750
intro 5751
intro 5752
gen 5753
gen 5754
gen 5755
mp 110 5666 5756
intro 5757
= 2113 0
spec 90 1 286
= 2343 0
subst 5761 8 0 286 2115
mp 5759 5760 5762
intro 5763
intro 5764
gen 5765
gen 5766
mp 95 5758 5767
intro 5768
spec 84 0 286
mp 6 5770 4886
intro 5771
gen 5772
mp 87 5769 5773
intro 5774
* 188 8
= 5776 0
* 0 21
* 8 188
= 5779 0
* 0 20
+ 5781 64
* 8 96
* 8 20
+ 5783 5784
= 5785 0
+ 70 64
+ 4685 5784
= 5788 4687
spec 66 0 286
spec 65 8 5790
refl 5787
law 5792
subst 5789 64 59 5791 5793
+ 0 5784
= 5785 5795
spec 65 20 5790
refl 5782
law 5798
subst 5796 5781 70 5797 5799
subst 5786 5787 77 5794 5800
* 8 97
+ 5783 59
= 5802 5803
spec 74 0 286
spec 73 20 5805
spec 5804 8 5806
subst 5780 5782 77 5801 5807
* 188 0
* 0 188
= 5809 5810
spec 66 21 286
spec 5811 0 5812
subst 5777 5778 77 5808 5813
gen 5814
gen 5815
gen 5816
mp 81 5775 5817
intro 5818
* 20 5265
* 20 147
+ 69 5821
= 5820 5822
imp 72 5823
all 5824
* 8 2
* 8 1
+ 59 5827
= 5826 5828
ind 72
* 20 2113
= 5831 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 5835 5836
* 20 1
= 0 5838
mul0 8
law 5840
refl 5827
law 5842
subst 5839 5827 1 5841 5843
refl 5834
law 5845
subst 5837 1 5827 5844 5846
= 0 5835
add0 59
law 5849
subst 5848 5834 59 5850 5846
subst 5833 5834 5828 5847 5851
= 5831 70
refl 5826
law 5854
subst 5853 2 0 2177 5855
subst 5832 59 5828 5852 5856
mp 5829 5830 5857
* 96 5279
= 5859 0
* 20 12
s 21
* 96 5862
= 5863 0
+ 68 20
* 96 21
+ 5866 96
= 5867 0
+ 71 20
* 96 20
+ 5870 4685
+ 5871 96
= 5872 0
+ 70 20
+ 69 5874
+ 4685 96
+ 5870 5876
+ 5870 0
= 5877 5878
* 96 9
= 0 5880
mulS 20 0
law 5882
refl 5821
law 5884
subst 5881 5821 5874 5883 5885
refl 5875
law 5887
subst 5879 5874 5821 5886 5888
+ 5871 0
+ 5870 4687
= 5890 5891
* 111 96
+ 5893 8
+ 5894 0
+ 5893 11
= 5895 5896
all 5897
spec 26 69 286
spec 5898 70 5899
spec 5892 20 5900
subst 5873 5875 5822 5889 5901
= 5867 4928
refl 5865
law 5904
subst 5903 68 71 286 5905
subst 5868 5869 5822 5902 5906
mulS 20 11
law 5908
subst 5864 5865 5822 5907 5909
* 96 0
= 5859 5911
addS 8 0
law 5913
refl 5820
law 5915
subst 5912 5265 12 5914 5916
subst 5860 5861 5822 5910 5917
intro 5918
gen 5919
mp 5825 5858 5920
gen 5921
gen 5922
mp 75 5819 5923
intro 5924
* 8 147
* 147 8
= 5926 5927
imp 65 5928
all 5929
* 0 1
= 5931 51
ind 65
= 5827 0
= 0 401
refl 51
law 5936
subst 5935 51 1 1711 5937
mul0 0
law 5939
subst 5934 1 51 5938 5940
mp 5932 5933 5941
* 20 9
= 5943 0
+ 59 8
+ 69 20
= 5946 0
+ 64 8
* 9 20
= 0 5949
spec 62 0 286
spec 61 8 5951
refl 5927
law 5953
subst 5950 5927 5948 5952 5954
= 5946 45
refl 5945
law 5957
subst 5956 59 64 286 5958
subst 5947 5948 5927 5955 5959
mulS 8 0
law 5961
subst 5944 5945 5927 5960 5962
intro 5963
gen 5964
mp 5930 5942 5965
gen 5966
mp 67 5925 5967
intro 5968
* 9 147
+ 5926 147
= 5970 5971
imp 61 5972
all 5973
* 147 1
+ 5931 1
= 5975 5976
ind 61
* 9 1
= 5979 0
+ 5827 1
= 0 5981
add0 5931
law 5983
refl 5976
law 5985
subst 5982 5976 5931 5984 5986
= 0 5827
refl 5931
law 5989
subst 5988 5931 1 5940 5990
subst 2611 5931 5976 5987 5991
mul0 147
law 5993
subst 5980 1 5976 5992 5994
mp 5977 5978 5995
* 130 9
= 5997 0
+ 58 9
* 130 8
+ 6000 130
= 6001 0
+ 60 9
+ 69 8
+ 6004 130
= 6005 0
+ 60 8
s 6007
+ 6004 20
s 6009
= 6010 0
+ 5945 0
s 6012
+ 5946 8
s 6014
= 6015 0
+ 5945 147
+ 5946 9
= 6018 5267
= 0 5943
refl 5926
law 6021
subst 6020 5926 5945 5962 6022
refl 6017
law 6024
subst 6019 5945 5926 6023 6025
= 0 6018
addS 5945 0
law 6028
subst 6027 6017 6013 6029 6025
subst 6016 6017 5971 6026 6030
= 6010 147
+ 6004 0
+ 5836 8
= 6033 6034
+ 5870 8
+ 6036 0
+ 5878 8
= 6037 6038
all 6039
spec 32 59 286
spec 6040 0 6041
spec 6035 8 6042
refl 6008
law 6044
subst 6032 6007 6012 6043 6045
subst 6011 6013 5971 6031 6046
addS 60 8
law 6048
subst 6006 6008 5971 6047 6049
= 6001 5271
refl 5999
law 6052
subst 6051 58 60 286 6053
subst 6002 6003 5971 6050 6054
mulS 9 0
law 6056
subst 5998 5999 5971 6055 6057
intro 6058
gen 6059
mp 5974 5996 6060
gen 6061
mp 63 5969 6062
intro 6063
* 54 147
= 6065 147
imp 56 6066
all 6067
* 54 1
= 6069 1
ind 56
mul0 54
law 6072
mp 6070 6071 6073
* 54 9
= 6075 0
+ 383 54
= 6077 0
s 1530
+ 383 1
s 6080
= 6081 0
s 55
s 383
= 6084 147
refl 6083
law 6086
subst 6085 55 0 286 6087
= 6081 147
add0 55
law 6090
refl 6079
law 6092
subst 6089 1530 55 6091 6093
subst 6082 6083 147 6088 6094
addS 55 1
law 6096
subst 6078 6079 147 6095 6097
mulS 54 0
law 6099
subst 6076 991 147 6098 6100
intro 6101
gen 6102
mp 6068 6074 6103
mp 57 6064 6104
intro 6105
* 1 147
= 6107 1
imp 52 6108
all 6109
* 1 1
= 6111 1
ind 52
mul0 1
law 6114
mp 6112 6113 6115
* 1 9
= 6117 0
+ 401 1
= 6119 0
add0 51
law 6121
subst 6120 51 1 286 6122
mulS 1 0
law 6124
subst 6118 1274 1 6123 6125
intro 6126
gen 6127
mp 6110 6116 6128
mp 53 6106 6129
intro 6130
= 97 28
= 96 20
imp 6132 6133
= 112 11
= 111 8
imp 6135 6136
all 6137
spec 43 20 286
spec 6138 8 6139
spec 6134 0 6140
= 119 0
= 5374 0
spec 17 8 4900
subst 6143 16 11 6144 286
subst 6142 45 11 6145 5417
mp 39 6141 6146
intro 6147
gen 6148
gen 6149
gen 6150
mp 50 6131 6151
intro 6152
+ 20 147
= 6154 5265
imp 6155 40
imp 41 6156
all 6157
= 2113 2
imp 6159 88
ind 41
subst 5761 2 0 2177 286
subst 187 2113 0 6162 5284
intro 6163
mp 6160 6161 6164
= 5369 12
inj 28 11
law 6167
+ 96 9
= 6169 0
subst 6170 5265 12 5914 286
= 0 6169
addS 20 0
law 6173
refl 6154
law 6175
subst 6172 6154 5369 6174 6176
subst 5372 6154 12 6171 6177
mp 6166 6168 6178
mp 39 286 6179
intro 6180
intro 6181
gen 6182
mp 6158 6165 6183
gen 6184
gen 6185
mp 44 6153 6186
intro 6187
+ 96 21
= 6189 0
+ 188 8
= 6191 0
+ 4922 0
+ 4923 0
+ 20 97
= 6194 6195
spec 5552 20 5553
spec 6196 0 6197
= 6191 16
spec 5385 8 5386
refl 22
law 6201
subst 6199 21 4922 6200 6202
subst 6192 6193 34 6198 6203
= 0 6191
+ 188 0
+ 96 28
= 6206 6207
= 5689 5595
all 6209
spec 26 20 286
spec 6210 8 6211
spec 6208 0 6212
subst 6205 22 23 6213 6202
subst 6190 22 34 6204 6214
gen 6215
gen 6216
gen 6217
mp 38 6188 6218
intro 6219
+ 20 16
+ 119 20
= 0 6222
spec 6210 0 6211
spec 5551 8 6224
refl 29
law 6226
subst 6223 29 6221 6225 6227
= 6189 97
refl 23
law 6230
subst 6229 11 16 5293 6231
subst 6190 6221 29 6228 6232
subst 6192 23 29 6233 6213
gen 6234
gen 6235
gen 6236
mp 33 6220 6237
intro 6238
+ 21 147
+ 20 5265
= 6240 6241
imp 24 6242
all 6243
+ 11 1
+ 8 2
= 6245 6246
ind 24
+ 21 1
= 6249 0
= 21 28
= 0 2113
refl 2
law 6253
subst 6252 2 0 2177 6254
refl 11
law 6256
subst 6251 0 2 6255 6257
add0 11
law 6259
subst 6250 11 6246 6258 6260
mp 6247 6248 6261
+ 188 9
= 6263 0
s 22
s 6191
= 6266 0
s 23
s 6189
= 6269 0
+ 20 12
+ 96 5862
= 6272 97
= 0 5279
subst 6274 5265 12 5914 5338
refl 6271
law 6276
subst 6273 12 5265 6275 6277
= 0 6272
addS 20 11
law 6280
subst 6279 6271 6268 6281 6277
subst 6270 6271 6241 6278 6282
= 6266 147
refl 6265
law 6285
subst 6284 22 23 286 6286
subst 6267 6268 6241 6283 6287
addS 21 0
law 6289
subst 6264 6265 6241 6288 6290
intro 6291
gen 6292
mp 6244 6262 6293
gen 6294
gen 6295
mp 27 6239 6296
intro 6297
+ 147 8
= 5265 6299
imp 17 6300
all 6301
= 2 5
ind 17
= 0 2107
refl 5
law 6306
subst 6305 5 0 4886 6307
subst 5759 0 5 6308 2177
mp 6303 6304 6309
= 5862 0
s 16
+ 9 20
= 0 6313
spec 14 0 286
spec 13 8 6315
refl 6299
law 6317
subst 6314 6299 6312 6316 6318
= 5862 147
refl 12
law 6321
subst 6320 11 16 286 6322
subst 6311 6312 6299 6319 6323
subst 5280 12 6299 6324 5914
intro 6325
gen 6326
mp 6302 6310 6327
gen 6328
mp 19 6298 6329
intro 6330
+ 9 147
s 5265
= 6332 6333
imp 13 6334
all 6335
+ 147 1
= 6337 4905
ind 13
+ 9 1
= 6340 0
subst 5232 0 2 6255 5254
add0 147
law 6343
subst 6341 147 4905 6342 6344
mp 6338 6339 6345
+ 130 9
= 6347 0
s 10
s 321
= 6350 0
s 12
s 5862
= 6353 147
refl 6352
law 6355
subst 6354 12 5265 6275 6356
= 6350 147
refl 6349
law 6359
subst 6358 10 12 286 6360
subst 6351 6352 6333 6357 6361
addS 9 0
law 6363
subst 6348 6349 6333 6362 6364
intro 6365
gen 6366
mp 6336 6346 6367
gen 6368
mp 15 6331 6369
intro 6370
+ 1 147
= 6372 147
imp 6 6373
all 6374
ind 6
mp 891 6376 1748
+ 1 9
= 6378 0
s 5
s 2107
= 6381 147
refl 6380
law 6383
subst 6382 5 0 286 6384
addS 1 0
law 6386
subst 6379 6380 147 6385 6387
intro 6388
gen 6389
mp 6375 6377 6390
mp 7 6371 6391
intro 6392
gen 2177
mp 4 6393 6394"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ n0)) → (((Nat.succ n3) = n1) → ((((Nat.succ n3) + n4) = n0) → (n4 = n2))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ n0)) → (((Nat.succ n3) = n1) → ((((Nat.succ n3) + n4) = n0) → (n4 = n2))))))))) :=
  exportedNegative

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
