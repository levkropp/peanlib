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
s 0
v n0
+ 1 2
= 3 0
bot
imp 4 5
all 6
imp 7 5
v n1
= 2 9
imp 8 10
+ 0 2
= 12 0
imp 13 5
all 14
imp 15 5
s 9
= 2 17
imp 16 18
imp 19 5
imp 11 20
imp 21 5
imp 22 18
all 23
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
s 20
+ 111 0
= 112 9
imp 113 83
all 114
imp 115 83
imp 92 116
all 117
all 118
= 10 8
imp 120 83
all 121
imp 122 83
imp 123 83
all 124
= 0 1
imp 126 83
s 0
= 8 128
imp 129 83
all 130
imp 131 83
imp 127 132
all 133
imp 92 83
= 11 20
imp 136 83
all 137
imp 138 83
imp 135 139
all 140
all 141
imp 88 83
= 112 8
imp 144 83
all 145
imp 146 83
imp 143 147
imp 92 148
all 149
all 150
= 10 20
imp 152 83
all 153
imp 154 83
imp 135 155
all 156
all 157
imp 147 83
imp 159 139
all 160
all 161
= 96 8
= 20 0
+ 96 20
= 165 11
imp 164 166
imp 163 167
all 168
all 169
all 170
all 171
+ 54 0
= 128 173
all 174
* 1 20
+ 176 0
= 8 177
imp 88 178
all 179
all 180
all 181
v n6
v n5
+ 183 184
= 185 20
v n4
+ 187 96
= 188 8
* 183 0
+ 190 187
* 184 0
+ 192 96
+ 191 193
+ 70 8
= 194 195
imp 189 196
imp 186 197
all 198
all 199
all 200
all 201
all 202
all 203
all 204
= 112 20
imp 206 83
all 207
imp 208 83
= 0 8
imp 209 210
= 28 20
imp 212 83
all 213
imp 214 83
= 0 9
imp 215 216
hyp
intro 218
= 11 8
imp 220 83
all 221
imp 222 83
spec 161 0 218
spec 160 0 224
spec 124 0 218
= 10 9
imp 227 83
all 228
imp 229 83
= 112 111
imp 231 83
all 232
imp 233 83
imp 147 147
imp 234 235
s 96
+ 237 0
= 238 20
imp 239 83
all 240
imp 241 83
= 238 8
imp 243 83
all 244
imp 245 83
imp 92 246
imp 242 247
all 248
spec 109 128 218
spec 249 128 250
spec 236 0 251
+ 128 1
= 253 128
spec 228 1 218
+ 9 1
= 256 0
+ 55 54
= 9 0
+ 54 8
= 260 0
+ 51 54
+ 55 1
+ 262 263
+ 54 1
= 265 54
+ 1 54
= 267 54
= 264 258
imp 266 269
imp 268 270
= 265 8
+ 55 8
= 264 273
imp 272 274
imp 268 275
all 276
= 267 20
= 264 195
imp 272 279
imp 278 280
all 281
all 282
+ 54 96
= 284 8
+ 55 96
+ 262 286
= 287 195
imp 285 288
imp 278 289
all 290
all 291
all 292
+ 51 187
+ 294 286
= 295 195
imp 189 296
imp 278 297
all 298
all 299
all 300
all 301
+ 1 184
= 303 20
+ 294 193
= 305 195
imp 189 306
imp 304 307
all 308
all 309
all 310
all 311
all 312
spec 204 1 218
spec 313 54 314
spec 302 54 315
spec 293 1 316
spec 283 54 317
spec 277 54 318
spec 271 0 319
spec 6 54 218
mp 268 320 321
spec 3 54 218
mp 266 322 323
= 0 263
= 54 262
* 1 8
+ 327 54
= 54 328
+ 328 0
= 260 330
imp 88 331
imp 329 332
= 54 8
+ 54 20
= 335 11
imp 164 336
imp 334 337
all 338
all 339
spec 171 54 218
spec 340 0 341
spec 339 262 342
spec 333 263 343
= 54 54
= 54 0
+ 327 0
= 54 347
imp 346 348
spec 181 0 218
spec 180 54 350
spec 349 54 351
refl 54
law 353
mp 345 352 354
mp 326 344 355
* 54 8
+ 357 1
= 0 358
= 358 0
add0 0
law 361
= 358 2
spec 56 0 218
refl 263
law 365
subst 363 55 0 364 366
subst 360 2 0 362 367
subst 359 263 0 368 366
mp 325 356 369
subst 261 264 258 324 370
spec 174 0 218
subst 259 173 258 371 372
refl 128
law 374
subst 216 128 258 373 375
+ 51 1
+ 258 377
= 378 258
imp 266 379
imp 266 380
= 378 273
imp 272 382
imp 266 383
all 384
= 265 20
= 378 195
imp 272 387
imp 386 388
all 389
all 390
+ 51 96
+ 258 392
= 393 195
imp 285 394
imp 386 395
all 396
all 397
all 398
+ 55 187
+ 400 392
= 401 195
imp 189 402
imp 386 403
all 404
all 405
all 406
all 407
+ 54 184
= 409 20
+ 400 193
= 411 195
imp 189 412
imp 410 413
all 414
all 415
all 416
all 417
all 418
spec 204 54 218
spec 419 1 420
spec 408 54 421
spec 399 1 422
spec 391 54 423
spec 385 54 424
spec 381 0 425
mp 266 426 323
mp 266 427 323
= 1 377
= 128 258
+ 357 54
= 9 431
= 1 0
+ 431 0
= 256 434
imp 433 435
imp 432 436
= 111 8
+ 111 1
= 439 11
imp 433 440
imp 438 441
all 442
= 237 8
+ 237 20
= 445 11
imp 164 446
imp 444 447
all 448
all 449
spec 171 128 218
spec 450 1 451
spec 443 258 452
spec 437 377 453
mp 430 454 373
= 1 1
= 1 347
imp 433 457
spec 180 1 350
spec 458 1 459
refl 1
law 461
mp 456 460 462
mp 429 455 463
subst 257 378 258 428 464
subst 257 258 128 376 465
mp 254 255 466
intro 467
mp 230 252 468
mp 123 469 218
mp 123 226 470
intro 471
mp 124 225 472
gen 473
spec 223 8 474
mp 215 218 475
mp 216 219 476
intro 477
imp 217 83
imp 211 479
mp 217 218 218
intro 481
intro 482
mp 480 218 483
intro 484
dne 485
mp 217 478 486
intro 487
mp 211 218 218
intro 489
intro 490
mp 480 218 491
intro 492
dne 493
mp 211 488 494
intro 495
gen 496
gen 497
intro 498
v n7
* 500 8
+ 501 184
* 183 8
+ 503 187
+ 502 504
= 505 0
* 185 0
+ 507 188
+ 500 183
* 509 8
+ 184 187
+ 510 511
= 512 0
+ 70 188
* 96 8
+ 515 511
+ 515 0
= 516 517
refl 514
law 519
subst 518 188 8 218 520
+ 64 511
= 512 522
refl 508
law 524
subst 523 185 20 218 525
subst 513 514 195 521 526
* 0 184
* 0 183
+ 96 187
+ 529 530
+ 528 531
= 0 512
+ 528 529
+ 534 530
* 8 183
* 8 500
+ 536 537
+ 538 0
+ 537 0
+ 536 540
= 539 541
* 20 500
+ 543 8
+ 544 0
+ 543 11
= 545 546
all 547
spec 26 528 218
spec 548 529 549
spec 542 530 550
+ 534 188
+ 538 511
= 553 539
+ 184 0
+ 0 184
= 555 556
spec 18 187 218
spec 557 96 558
refl 552
law 560
subst 554 188 530 559 561
+ 0 511
= 512 563
= 510 0
+ 184 183
* 566 0
+ 183 500
* 568 8
= 569 0
+ 192 190
+ 503 501
= 572 0
+ 528 190
+ 536 501
+ 536 0
= 575 576
* 500 0
* 0 500
= 578 579
spec 66 183 218
spec 580 0 581
refl 574
law 583
subst 577 190 529 582 584
+ 0 501
= 572 586
= 190 529
spec 66 184 218
spec 588 0 589
refl 571
law 591
subst 587 192 528 590 592
subst 573 574 534 585 593
* 568 0
+ 190 578
= 595 596
+ 500 8
* 598 0
+ 578 59
= 599 600
all 601
spec 80 184 218
spec 602 183 603
spec 597 0 604
subst 570 571 534 594 605
= 510 64
+ 500 0
+ 0 500
= 608 609
spec 18 183 218
spec 610 184 611
refl 507
law 613
subst 607 185 566 612 614
subst 565 567 534 606 615
subst 564 507 534 616 525
subst 513 552 535 562 617
subst 513 535 532 551 618
subst 533 508 532 619 525
+ 529 187
+ 528 96
+ 621 622
+ 537 184
+ 536 187
+ 624 625
= 626 0
+ 528 530
+ 529 628
+ 537 576
= 630 541
v n8
* 20 632
+ 633 11
+ 633 0
+ 8 635
= 634 636
all 637
spec 37 529 218
spec 638 528 639
spec 631 530 640
+ 187 622
+ 529 642
+ 184 625
+ 537 644
= 645 540
= 644 0
+ 528 188
+ 536 511
= 649 576
refl 648
law 651
subst 650 188 530 559 652
+ 184 576
+ 536 555
= 654 655
+ 183 11
+ 183 0
+ 8 658
= 657 659
all 660
spec 37 187 218
spec 661 528 662
spec 656 96 663
subst 647 648 628 653 664
refl 643
law 666
subst 646 642 628 665 667
+ 624 0
+ 537 555
= 669 670
+ 633 8
+ 672 0
= 673 634
all 674
spec 26 529 218
spec 675 187 676
spec 671 622 677
subst 627 643 629 668 678
subst 627 629 532 641 679
+ 621 193
+ 624 504
= 682 669
+ 0 187
= 504 684
refl 193
law 686
subst 685 192 528 590 687
refl 681
law 689
subst 683 193 622 688 690
+ 0 504
= 505 692
= 502 556
refl 191
law 695
subst 694 190 529 582 696
refl 194
law 698
subst 693 191 621 697 699
subst 506 681 623 691 700
subst 506 623 532 680 701
subst 506 532 508 620 702
subst 506 508 195 527 703
intro 704
intro 705
gen 706
gen 707
gen 708
gen 709
gen 710
gen 711
gen 712
mp 205 499 713
intro 714
* 1 96
+ 716 8
= 0 717
= 717 0
spec 6 0 218
= 717 16
spec 52 20 218
refl 177
law 723
subst 721 176 1 722 724
subst 719 5 0 720 725
subst 718 177 0 726 724
subst 164 0 177 727 218
intro 728
gen 729
gen 730
gen 731
mp 182 715 732
intro 733
+ 0 54
spec 18 0 218
spec 17 54 736
+ 8 54
= 0 738
= 738 0
s 2
+ 8 1
s 742
= 743 128
refl 741
law 745
subst 744 2 0 362 746
addS 0 1
law 748
subst 740 741 128 747 749
refl 735
law 751
subst 739 735 128 750 752
subst 259 735 173 737 753
gen 754
mp 175 734 755
intro 756
= 188 0
+ 8 20
+ 20 96
= 760 28
refl 759
law 762
subst 761 20 0 218 763
+ 0 96
= 188 765
refl 165
law 767
subst 766 96 8 218 768
subst 758 759 11 764 769
intro 770
intro 771
gen 772
gen 773
gen 774
gen 775
mp 172 757 776
intro 777
imp 139 83
spec 157 0 218
spec 156 8 780
mp 779 781 218
mp 147 218 782
intro 783
dne 784
intro 785
gen 786
gen 787
mp 162 778 788
intro 789
imp 210 83
spec 150 0 218
spec 149 8 792
imp 105 83
= 11 96
imp 795 83
all 796
imp 797 83
imp 794 798
spec 141 8 218
spec 799 0 800
mp 135 801 218
mp 139 793 802
imp 164 105
spec 94 8 218
spec 804 0 805
refl 0
law 807
subst 210 0 8 218 808
mp 88 806 809
mp 92 218 810
intro 811
mp 791 803 812
intro 813
gen 814
gen 815
mp 158 790 816
intro 817
spec 133 0 218
mp 127 819 218
s 187
+ 821 0
= 822 96
imp 823 83
all 824
imp 825 83
spec 824 0 218
+ 821 8
= 828 0
+ 96 8
= 0 96
+ 187 20
= 0 832
refl 830
law 834
subst 833 830 20 218 835
refl 20
law 837
subst 831 20 830 836 838
+ 187 0
= 828 840
= 0 20
refl 8
law 843
subst 842 8 128 218 844
+ 54 765
+ 96 128
+ 187 9
= 0 848
= 848 0
+ 96 173
+ 187 260
= 852 0
+ 54 97
+ 187 8
+ 54 855
= 856 173
= 840 684
spec 18 96 218
spec 858 0 859
refl 854
law 861
subst 857 97 765 860 862
+ 187 173
+ 54 840
= 864 865
+ 184 11
+ 8 555
= 867 868
all 869
spec 37 96 218
spec 870 54 871
spec 866 0 872
subst 853 854 846 863 873
= 848 840
refl 847
law 876
subst 875 128 173 754 877
subst 850 851 846 874 878
subst 849 847 846 879 877
+ 284 0
+ 54 187
+ 882 8
= 883 0
+ 882 0
= 885 865
+ 260 0
+ 54 11
= 887 888
all 889
spec 26 54 218
spec 890 96 891
spec 886 0 892
subst 884 854 846 863 893
= 828 16
= 821 0
+ 96 54
spec 858 54 859
+ 187 54
= 0 899
= 899 0
+ 96 1
s 902
+ 187 1
s 904
= 905 128
add0 96
law 907
refl 903
law 909
subst 906 902 96 908 910
addS 96 1
law 912
subst 901 903 237 911 913
refl 897
law 915
subst 900 897 237 914 916
subst 896 897 284 898 917
refl 238
law 919
subst 895 237 284 918 920
subst 829 881 846 894 921
subst 829 846 847 880 922
subst 841 128 8 845 923
subst 829 830 20 839 924
mp 239 827 925
intro 926
mp 826 218 927
intro 928
gen 929
mp 131 820 930
intro 931
dne 932
mp 242 218 933
intro 934
= 96 0
= 96 97
subst 210 0 1 218 808
= 0 902
+ 20 1
add0 20
law 941
refl 940
law 943
subst 939 940 20 942 944
subst 937 1 0 938 945
subst 936 28 8 218 946
mp 40 218 947
intro 948
dne 949
mp 242 218 950
intro 951
mp 127 935 952
intro 953
dne 954
mp 242 218 955
intro 956
gen 957
mp 91 218 958
intro 959
dne 960
intro 961
intro 962
gen 963
gen 964
mp 151 818 965
intro 966
= 11 111
imp 968 83
all 969
imp 970 83
imp 159 971
all 972
imp 141 973
all 974
imp 86 83
= 11 1
imp 977 83
all 978
imp 979 83
imp 976 980
all 981
ind 141
spec 86 0 218
mp 86 218 984
intro 985
dne 986
intro 987
gen 988
mp 982 983 989
= 28 237
imp 991 83
all 992
imp 993 83
= 11 821
imp 995 83
all 996
imp 997 83
spec 118 0 218
spec 117 20 999
= 840 8
imp 1001 83
all 1002
imp 1003 83
imp 1004 83
= 11 187
imp 1006 83
all 1007
imp 1008 83
imp 1005 1009
spec 1010 0 218
= 822 8
imp 1012 83
all 1013
imp 1014 83
= 822 9
imp 1016 83
all 1017
imp 1018 83
imp 1004 1019
spec 118 20 218
spec 1020 0 1021
mp 105 1022 218
subst 1015 128 8 845 1023
mp 242 218 1024
intro 1025
mp 794 1011 1026
mp 798 1000 1027
subst 998 128 8 845 1028
mp 994 218 1029
intro 1030
gen 1031
mp 131 820 1032
intro 1033
dne 1034
mp 971 218 1035
intro 1036
= 11 237
imp 1038 83
all 1039
imp 1040 83
spec 86 9 218
subst 1041 1 0 938 1042
mp 971 218 1043
intro 1044
mp 127 1037 1045
intro 1046
dne 1047
intro 1048
gen 1049
intro 1050
gen 1051
mp 975 990 1052
mp 142 967 1053
intro 1054
= 128 1
imp 1056 83
= 9 128
imp 1058 83
all 1059
imp 1060 83
imp 1057 1061
imp 133 1062
all 1063
imp 456 83
= 1 128
imp 1066 83
all 1067
imp 1068 83
imp 1065 1069
ind 133
mp 456 218 462
intro 1072
dne 1073
intro 1074
mp 1070 1071 1075
= 128 128
spec 1059 0 218
mp 1077 1078 375
intro 1079
intro 1080
intro 1081
gen 1082
mp 1064 1076 1083
mp 134 1055 1084
intro 1085
nz 0
law 1087
+ 8 128
= 1089 742
+ 0 9
= 1091 2
= 9 1
imp 1092 1093
+ 0 111
= 1095 16
imp 1096 438
all 1097
spec 49 128 218
spec 1098 1 1099
spec 1094 8 1100
+ 20 9
= 1102 0
+ 111 8
= 1104 0
= 0 940
add0 8
law 1107
refl 742
law 1109
subst 1106 742 8 1108 1110
subst 1105 8 742 1111 218
+ 54 16
= 0 1104
+ 335 8
= 1115 0
+ 54 21
= 1117 173
= 28 45
spec 18 8 218
spec 1119 0 1120
refl 888
law 1122
subst 1118 11 16 1121 1123
+ 335 0
+ 54 28
= 1125 1126
spec 890 8 891
spec 1127 0 1128
subst 1116 888 1113 1124 1129
= 1104 16
= 111 0
spec 1119 54 1120
+ 20 54
= 0 1134
= 1134 0
s 940
= 1137 128
refl 743
law 1139
subst 1138 742 8 1108 1140
addS 8 1
law 1142
subst 1136 743 9 1141 1143
refl 738
law 1145
subst 1135 738 9 1144 1146
subst 1132 738 260 1133 1147
refl 10
law 1149
subst 1131 9 260 1148 1150
subst 1105 887 1113 1130 1151
subst 1114 10 1113 1152 1150
+ 8 173
+ 20 260
= 1155 0
+ 20 173
= 1157 1126
+ 96 11
+ 8 97
= 1159 1160
all 1161
spec 37 8 218
spec 1162 54 1163
spec 1158 0 1164
subst 1156 888 1113 1124 1165
= 1102 28
refl 1089
law 1168
subst 1167 128 173 754 1169
subst 1103 1154 1113 1166 1170
subst 1103 1113 10 1153 1171
subst 1103 10 742 1112 1172
mp 1090 1101 1173
mp 1056 1088 1174
mp 83 218 1175
intro 1176
gen 1177
mp 122 218 1178
intro 1179
dne 1180
intro 1181
gen 1182
mp 125 1086 1183
intro 1184
= 238 111
imp 1186 83
all 1187
imp 1188 83
spec 1187 0 218
+ 237 8
= 1191 128
= 0 830
refl 28
law 1194
subst 1193 28 8 218 1195
subst 842 8 28 1196 844
= 1191 0
+ 54 45
s 28
s 830
= 0 1201
= 1201 0
+ 45 54
+ 8 96
+ 1205 54
= 1206 0
+ 0 335
= 1154 888
spec 37 0 218
spec 36 54 1210
spec 1209 20 1211
+ 0 1134
+ 8 897
= 1214 11
= 97 765
spec 18 20 218
spec 1216 54 1217
refl 1213
law 1219
subst 1215 1134 335 1218 1220
+ 1205 0
= 1222 1160
spec 26 0 218
spec 25 20 1224
spec 1223 54 1225
subst 1207 1213 1208 1221 1226
subst 1207 1208 1199 1212 1227
s 45
= 0 1206
+ 45 1
s 1231
+ 1205 1
s 1233
= 1234 128
add0 45
law 1236
refl 1232
law 1238
subst 1235 1231 45 1237 1239
addS 45 1
law 1241
subst 1207 1232 1229 1240 1242
refl 1204
law 1244
subst 1230 1204 1229 1243 1245
= 1201 128
spec 1216 0 1217
refl 1200
law 1249
subst 1247 28 45 1248 1250
subst 1203 1229 1204 1246 1251
subst 1203 1204 1199 1228 1252
subst 1202 1200 1199 1253 1250
+ 284 8
= 1255 0
+ 54 830
= 1257 173
refl 1126
law 1259
subst 1258 28 45 1248 1260
= 881 854
spec 890 20 891
spec 1262 0 1263
subst 1256 1126 1199 1261 1264
= 1191 16
= 237 0
= 0 897
= 897 0
= 903 128
refl 1137
law 1271
subst 1270 940 20 942 1272
addS 20 1
law 1274
subst 1269 1137 111 1273 1275
refl 1134
law 1277
subst 1268 1134 111 1276 1278
subst 1267 1134 335 1218 1279
refl 112
law 1281
subst 1266 111 335 1280 1282
subst 1198 1125 1199 1265 1283
subst 1198 1199 1200 1254 1284
subst 1192 28 8 1197 1285
mp 113 1190 1286
intro 1287
mp 1189 218 1288
intro 1289
gen 1290
mp 91 218 1291
intro 1292
dne 1293
intro 1294
gen 1295
gen 1296
mp 119 1185 1297
intro 1298
= 840 20
imp 1300 83
all 1301
imp 1302 83
= 555 96
imp 1304 83
all 1305
imp 1306 83
+ 187 11
= 1308 20
spec 1305 11 218
+ 184 21
= 1311 0
= 0 855
refl 97
law 1314
subst 1313 97 20 218 1315
subst 831 20 97 1316 838
= 1311 16
= 0 187
+ 184 20
= 0 1320
refl 855
law 1322
subst 1321 855 96 218 1323
refl 96
law 1325
subst 1319 96 855 1324 1326
+ 8 187
+ 0 1328
+ 855 0
+ 1320 8
= 0 1331
= 1331 0
+ 1328 0
+ 20 184
+ 1335 8
= 1336 0
+ 8 684
spec 1162 0 1163
spec 35 187 1339
+ 8 840
+ 184 8
+ 20 1342
= 1343 28
spec 557 0 558
refl 1341
law 1346
subst 1344 840 684 1345 1347
+ 1335 0
+ 20 555
= 1349 1350
+ 830 0
= 1352 1159
all 1353
spec 26 8 218
spec 1354 187 1355
spec 1351 0 1356
subst 1337 1341 1338 1348 1357
subst 1337 1338 1329 1340 1358
= 1331 16
spec 557 8 558
refl 1330
law 1362
subst 1360 855 1328 1361 1363
subst 1333 1334 1329 1359 1364
subst 1332 1330 1329 1365 1363
+ 187 16
+ 184 759
= 1368 0
+ 0 855
+ 8 1320
= 1371 11
refl 1370
law 1373
subst 1372 855 1328 1361 1374
spec 661 0 662
spec 869 8 1376
subst 1369 1370 1329 1375 1377
= 1311 555
refl 1308
law 1380
subst 1379 11 16 1121 1381
subst 1312 1367 1329 1378 1382
subst 1312 1329 1330 1366 1383
subst 1318 855 96 1327 1384
subst 1312 97 20 1317 1385
mp 1309 1310 1386
intro 1387
mp 1307 218 1388
intro 1389
gen 1390
mp 100 218 1391
intro 1392
dne 1393
mp 1303 218 1394
intro 1395
gen 1396
mp 100 218 1397
intro 1398
dne 1399
intro 1400
intro 1401
gen 1402
gen 1403
gen 1404
mp 110 1299 1405
intro 1406
= 742 0
spec 90 1 218
= 940 0
subst 1410 8 0 218 1108
mp 1408 1409 1411
intro 1412
intro 1413
gen 1414
gen 1415
mp 95 1407 1416
intro 1417
spec 84 0 218
mp 6 1419 720
intro 1420
gen 1421
mp 87 1418 1422
intro 1423
* 165 8
= 1425 0
* 0 21
* 8 165
= 1428 0
* 0 20
+ 1430 64
* 8 96
* 8 20
+ 1432 1433
= 1434 0
+ 70 64
+ 515 1433
= 1437 517
spec 66 0 218
spec 65 8 1439
refl 1436
law 1441
subst 1438 64 59 1440 1442
+ 0 1433
= 1434 1444
spec 65 20 1439
refl 1431
law 1447
subst 1445 1430 70 1446 1448
subst 1435 1436 77 1443 1449
* 8 97
+ 1432 59
= 1451 1452
spec 74 0 218
spec 73 20 1454
spec 1453 8 1455
subst 1429 1431 77 1450 1456
* 165 0
* 0 165
= 1458 1459
spec 66 21 218
spec 1460 0 1461
subst 1426 1427 77 1457 1462
gen 1463
gen 1464
gen 1465
mp 81 1424 1466
intro 1467
* 20 1089
* 20 128
+ 69 1470
= 1469 1471
imp 72 1472
all 1473
* 8 2
* 8 1
+ 59 1476
= 1475 1477
ind 72
* 20 742
= 1480 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 1484 1485
* 20 1
= 0 1487
mul0 8
law 1489
refl 1476
law 1491
subst 1488 1476 1 1490 1492
refl 1483
law 1494
subst 1486 1 1476 1493 1495
= 0 1484
add0 59
law 1498
subst 1497 1483 59 1499 1495
subst 1482 1483 1477 1496 1500
= 1480 70
refl 1475
law 1503
subst 1502 2 0 362 1504
subst 1481 59 1477 1501 1505
mp 1478 1479 1506
* 96 1102
= 1508 0
* 20 12
s 21
* 96 1511
= 1512 0
+ 68 20
* 96 21
+ 1515 96
= 1516 0
+ 71 20
* 96 20
+ 1519 515
+ 1520 96
= 1521 0
+ 70 20
+ 69 1523
+ 515 96
+ 1519 1525
+ 1519 0
= 1526 1527
* 96 9
= 0 1529
mulS 20 0
law 1531
refl 1470
law 1533
subst 1530 1470 1523 1532 1534
refl 1524
law 1536
subst 1528 1523 1470 1535 1537
+ 1520 0
+ 1519 517
= 1539 1540
* 187 96
+ 1542 8
+ 1543 0
+ 1542 11
= 1544 1545
all 1546
spec 26 69 218
spec 1547 70 1548
spec 1541 20 1549
subst 1522 1524 1471 1538 1550
= 1516 765
refl 1514
law 1553
subst 1552 68 71 218 1554
subst 1517 1518 1471 1551 1555
mulS 20 11
law 1557
subst 1513 1514 1471 1556 1558
* 96 0
= 1508 1560
addS 8 0
law 1562
refl 1469
law 1564
subst 1561 1089 12 1563 1565
subst 1509 1510 1471 1559 1566
intro 1567
gen 1568
mp 1474 1507 1569
gen 1570
gen 1571
mp 75 1468 1572
intro 1573
* 8 128
* 128 8
= 1575 1576
imp 65 1577
all 1578
* 0 1
= 1580 51
ind 65
= 1476 0
= 0 327
spec 52 0 218
refl 51
law 1586
subst 1584 51 1 1585 1587
mul0 0
law 1589
subst 1583 1 51 1588 1590
mp 1581 1582 1591
* 20 9
= 1593 0
+ 59 8
+ 69 20
= 1596 0
+ 64 8
* 9 20
= 0 1599
spec 62 0 218
spec 61 8 1601
refl 1576
law 1603
subst 1600 1576 1598 1602 1604
= 1596 45
refl 1595
law 1607
subst 1606 59 64 218 1608
subst 1597 1598 1576 1605 1609
mulS 8 0
law 1611
subst 1594 1595 1576 1610 1612
intro 1613
gen 1614
mp 1579 1592 1615
gen 1616
mp 67 1574 1617
intro 1618
* 9 128
+ 1575 128
= 1620 1621
imp 61 1622
all 1623
* 128 1
+ 1580 1
= 1625 1626
ind 61
* 9 1
= 1629 0
+ 1476 1
= 0 1631
add0 1580
law 1633
refl 1626
law 1635
subst 1632 1626 1580 1634 1636
= 0 1476
refl 1580
law 1639
subst 1638 1580 1 1590 1640
subst 433 1580 1626 1637 1641
mul0 128
law 1643
subst 1630 1 1626 1642 1644
mp 1627 1628 1645
* 111 9
= 1647 0
+ 58 9
* 111 8
+ 1650 111
= 1651 0
+ 60 9
+ 69 8
+ 1654 111
= 1655 0
+ 60 8
s 1657
+ 1654 20
s 1659
= 1660 0
+ 1595 0
s 1662
+ 1596 8
s 1664
= 1665 0
+ 1595 128
+ 1596 9
= 1668 1091
= 0 1593
refl 1575
law 1671
subst 1670 1575 1595 1612 1672
refl 1667
law 1674
subst 1669 1595 1575 1673 1675
= 0 1668
addS 1595 0
law 1678
subst 1677 1667 1663 1679 1675
subst 1666 1667 1621 1676 1680
= 1660 128
+ 1654 0
+ 1485 8
= 1683 1684
+ 1519 8
+ 1686 0
+ 1527 8
= 1687 1688
all 1689
spec 32 59 218
spec 1690 0 1691
spec 1685 8 1692
refl 1658
law 1694
subst 1682 1657 1662 1693 1695
subst 1661 1663 1621 1681 1696
addS 60 8
law 1698
subst 1656 1658 1621 1697 1699
= 1651 1095
refl 1649
law 1702
subst 1701 58 60 218 1703
subst 1652 1653 1621 1700 1704
mulS 9 0
law 1706
subst 1648 1649 1621 1705 1707
intro 1708
gen 1709
mp 1624 1646 1710
gen 1711
mp 63 1619 1712
intro 1713
* 54 128
= 1715 128
imp 56 1716
all 1717
* 54 1
= 1719 1
ind 56
mul0 54
law 1722
mp 1720 1721 1723
* 54 9
= 1725 0
= 431 0
s 263
s 358
= 1729 0
s 55
s 357
= 1732 128
refl 1731
law 1734
subst 1733 55 0 218 1735
= 1729 128
add0 55
law 1738
refl 1728
law 1740
subst 1737 263 55 1739 1741
subst 1730 1731 128 1736 1742
addS 55 1
law 1744
subst 1727 1728 128 1743 1745
mulS 54 0
law 1747
subst 1726 258 128 1746 1748
intro 1749
gen 1750
mp 1718 1724 1751
mp 57 1714 1752
intro 1753
* 1 128
= 1755 1
imp 52 1756
all 1757
* 1 1
= 1759 1
ind 52
mul0 1
law 1762
mp 1760 1761 1763
* 1 9
= 1765 0
+ 327 1
= 1767 0
add0 51
law 1769
subst 1768 51 1 218 1770
mulS 1 0
law 1772
subst 1766 377 1 1771 1773
intro 1774
gen 1775
mp 1758 1764 1776
mp 53 1754 1777
intro 1778
= 97 28
= 96 20
imp 1780 1781
= 840 11
= 187 8
imp 1783 1784
all 1785
spec 43 20 218
spec 1786 8 1787
spec 1782 0 1788
= 830 0
= 1205 0
spec 17 8 736
subst 1791 16 11 1792 218
subst 1790 45 11 1793 1248
mp 39 1789 1794
intro 1795
gen 1796
gen 1797
gen 1798
mp 50 1779 1799
intro 1800
+ 20 128
= 1802 1089
imp 1803 40
imp 41 1804
all 1805
= 742 2
imp 1807 88
ind 41
subst 1410 2 0 362 218
subst 164 742 0 1810 1111
intro 1811
mp 1808 1809 1812
= 1200 12
inj 28 11
law 1815
+ 96 9
= 1817 0
subst 1818 1089 12 1563 218
= 0 1817
addS 20 0
law 1821
refl 1802
law 1823
subst 1820 1802 1200 1822 1824
subst 1203 1802 12 1819 1825
mp 1814 1816 1826
mp 39 218 1827
intro 1828
intro 1829
gen 1830
mp 1806 1813 1831
gen 1832
gen 1833
mp 44 1801 1834
intro 1835
+ 96 21
= 1837 0
+ 165 8
= 1839 0
+ 759 0
+ 760 0
+ 20 97
= 1842 1843
spec 1354 20 1355
spec 1844 0 1845
= 1839 16
spec 1216 8 1217
refl 22
law 1849
subst 1847 21 759 1848 1850
subst 1840 1841 34 1846 1851
= 0 1839
+ 165 0
+ 96 28
= 1854 1855
= 1330 1308
all 1857
spec 26 20 218
spec 1858 8 1859
spec 1856 0 1860
subst 1853 22 23 1861 1850
subst 1838 22 34 1852 1862
gen 1863
gen 1864
gen 1865
mp 38 1836 1866
intro 1867
+ 20 16
+ 830 20
= 0 1870
spec 1858 0 1859
spec 1353 8 1872
refl 29
law 1874
subst 1871 29 1869 1873 1875
= 1837 97
refl 23
law 1878
subst 1877 11 16 1121 1879
subst 1838 1869 29 1876 1880
subst 1840 23 29 1881 1861
gen 1882
gen 1883
gen 1884
mp 33 1868 1885
intro 1886
+ 21 128
+ 20 1089
= 1888 1889
imp 24 1890
all 1891
+ 11 1
+ 8 2
= 1893 1894
ind 24
+ 21 1
= 1897 0
= 21 28
= 0 742
refl 2
law 1901
subst 1900 2 0 362 1902
refl 11
law 1904
subst 1899 0 2 1903 1905
add0 11
law 1907
subst 1898 11 1894 1906 1908
mp 1895 1896 1909
+ 165 9
= 1911 0
s 22
s 1839
= 1914 0
s 23
s 1837
= 1917 0
+ 20 12
+ 96 1511
= 1920 97
= 0 1102
subst 1922 1089 12 1563 1169
refl 1919
law 1924
subst 1921 12 1089 1923 1925
= 0 1920
addS 20 11
law 1928
subst 1927 1919 1916 1929 1925
subst 1918 1919 1889 1926 1930
= 1914 128
refl 1913
law 1933
subst 1932 22 23 218 1934
subst 1915 1916 1889 1931 1935
addS 21 0
law 1937
subst 1912 1913 1889 1936 1938
intro 1939
gen 1940
mp 1892 1910 1941
gen 1942
gen 1943
mp 27 1887 1944
intro 1945
+ 128 8
= 1089 1947
imp 17 1948
all 1949
= 2 5
ind 17
+ 1 8
= 0 1953
refl 5
law 1955
subst 1954 5 0 720 1956
subst 1408 0 5 1957 362
mp 1951 1952 1958
= 1511 0
s 16
+ 9 20
= 0 1962
spec 14 0 218
spec 13 8 1964
refl 1947
law 1966
subst 1963 1947 1961 1965 1967
= 1511 128
refl 12
law 1970
subst 1969 11 16 218 1971
subst 1960 1961 1947 1968 1972
subst 1103 12 1947 1973 1563
intro 1974
gen 1975
mp 1950 1959 1976
gen 1977
mp 19 1946 1978
intro 1979
+ 9 128
s 1089
= 1981 1982
imp 13 1983
all 1984
= 253 741
ind 13
subst 1058 0 2 1903 375
add0 128
law 1989
subst 257 128 741 1988 1990
mp 1986 1987 1991
+ 111 9
= 1993 0
s 10
s 1104
= 1996 0
s 12
s 1511
= 1999 128
refl 1998
law 2001
subst 2000 12 1089 1923 2002
= 1996 128
refl 1995
law 2005
subst 2004 10 12 218 2006
subst 1997 1998 1982 2003 2007
addS 9 0
law 2009
subst 1994 1995 1982 2008 2010
intro 2011
gen 2012
mp 1985 1992 2013
gen 2014
mp 15 1980 2015
intro 2016
+ 1 128
= 2018 128
imp 6 2019
all 2020
+ 1 1
= 2022 1
ind 6
add0 1
law 2025
mp 2023 2024 2026
+ 1 9
= 2028 0
s 5
s 1953
= 2031 128
refl 2030
law 2033
subst 2032 5 0 218 2034
addS 1 0
law 2036
subst 2029 2030 128 2035 2037
intro 2038
gen 2039
mp 2021 2027 2040
mp 7 2017 2041
intro 2042
gen 362
mp 4 2043 2044"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 5
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 5 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n0) → False)) → False) → (n1 = n0)) → ((((∀ n2 : Nat, (((n0 + n2) = n0) → False)) → False) → (n1 = (Nat.succ n0))) → False)) → False) → (n1 = (Nat.succ n0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ n0) + n2) = n0)) → (n1 = n0)) ∧ ((∃ n2 : Nat, ((n0 + n2) = n0)) → (n1 = (Nat.succ n0)))) → (n1 = (Nat.succ n0))))) :=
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
