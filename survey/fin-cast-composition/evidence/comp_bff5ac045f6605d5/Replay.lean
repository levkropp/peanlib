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
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
z
s 11
+ 10 12
v n2
= 13 14
imp 9 15
+ 4 2
= 17 0
imp 18 6
all 19
imp 20 6
= 10 14
imp 21 22
imp 23 6
imp 16 24
imp 25 6
s 1
+ 27 2
s 4
= 28 29
imp 30 6
all 31
imp 32 6
+ 2 12
s 14
= 34 35
imp 33 36
+ 29 2
= 38 1
imp 39 6
all 40
imp 41 6
= 2 35
imp 42 43
imp 44 6
imp 37 45
imp 46 6
s 10
= 2 48
imp 47 49
imp 26 50
all 51
all 52
all 53
all 54"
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
s 111
+ 228 0
= 229 96
imp 230 83
all 231
imp 232 83
+ 8 54
= 234 20
imp 233 235
= 97 111
imp 237 83
all 238
imp 239 83
= 8 20
imp 240 241
s 228
+ 243 0
s 96
= 244 245
imp 246 83
all 247
imp 248 83
+ 0 54
= 250 130
imp 249 251
+ 245 0
= 253 228
imp 254 83
all 255
imp 256 83
= 0 130
imp 257 258
imp 233 83
= 0 9
hyp
= 20 96
= 0 245
imp 264 258
imp 263 265
= 8 111
= 0 228
imp 268 261
imp 267 269
all 270
imp 258 261
imp 241 272
all 273
all 274
= 11 130
imp 276 83
all 277
imp 278 83
spec 173 0 262
spec 172 9 280
s 130
+ 282 0
= 283 8
imp 284 83
all 285
imp 286 83
imp 287 83
s 245
+ 289 0
= 290 8
imp 291 83
all 292
imp 293 83
imp 294 83
= 11 245
imp 296 83
all 297
imp 298 83
imp 295 299
spec 184 9 262
spec 300 0 301
+ 20 245
+ 303 8
s 304
+ 305 0
= 306 304
imp 307 83
all 308
imp 309 83
+ 8 130
+ 311 0
spec 143 312 262
+ 119 282
+ 314 0
= 315 304
imp 316 83
all 317
imp 318 83
= 306 314
imp 320 83
all 321
imp 322 83
+ 96 228
+ 324 20
s 325
+ 326 0
+ 117 289
= 327 328
imp 329 83
all 330
imp 331 83
+ 328 0
= 333 8
imp 334 83
all 335
imp 336 83
= 327 8
imp 338 83
all 339
imp 340 83
imp 337 341
imp 332 342
s 207
+ 111 344
+ 345 96
s 346
+ 347 0
= 348 20
imp 349 83
all 350
imp 351 83
= 348 8
imp 353 83
all 354
imp 355 83
imp 92 356
imp 352 357
all 358
s 9
+ 28 360
s 312
spec 109 362 262
spec 359 361 363
spec 343 312 364
+ 362 1
= 366 361
spec 321 1 262
+ 305 1
= 369 0
* 54 8
* 54 20
s 54
+ 372 373
+ 371 374
+ 55 375
= 0 314
= 314 0
* 1 8
+ 372 1
+ 379 380
+ 55 381
+ 199 373
+ 371 383
+ 51 384
+ 382 385
+ 381 384
= 387 375
+ 54 1
= 389 54
* 54 96
+ 391 1
+ 199 392
* 1 96
+ 394 373
+ 372 395
+ 393 396
+ 391 373
+ 372 398
= 397 399
+ 55 393
+ 51 396
+ 401 402
+ 55 399
= 403 404
imp 400 405
imp 390 406
* 54 111
+ 408 1
+ 394 409
* 1 111
+ 411 373
+ 391 412
+ 410 413
= 414 8
+ 55 410
+ 51 413
+ 416 417
+ 55 8
= 418 419
imp 415 420
imp 390 421
all 422
= 389 20
* 54 207
+ 425 1
+ 411 426
* 1 207
+ 428 373
+ 408 429
+ 427 430
= 431 8
+ 55 427
+ 51 430
+ 433 434
= 435 217
imp 432 436
imp 424 437
all 438
all 439
* 54 206
+ 441 1
+ 428 442
+ 443 96
= 444 8
+ 55 443
+ 51 96
+ 446 447
= 448 217
imp 445 449
imp 424 450
all 451
all 452
all 453
+ 55 111
+ 455 447
= 456 217
imp 211 457
imp 424 458
all 459
all 460
all 461
all 462
+ 54 207
= 464 20
+ 455 215
= 466 217
imp 211 467
imp 465 468
all 469
all 470
all 471
all 472
all 473
spec 226 54 262
spec 474 1 475
spec 463 381 476
spec 454 384 477
spec 440 54 478
spec 423 375 479
spec 407 0 480
spec 3 54 262
mp 390 481 482
+ 380 383
= 484 374
+ 1 54
= 486 54
+ 392 395
= 488 398
+ 51 392
+ 55 395
+ 490 491
+ 55 398
= 492 493
imp 489 494
imp 487 495
+ 409 412
= 497 8
+ 51 409
+ 55 412
+ 499 500
= 501 419
imp 498 502
imp 487 503
all 504
= 486 20
+ 426 429
= 507 8
+ 51 426
+ 55 429
+ 509 510
= 511 217
imp 508 512
imp 506 513
all 514
all 515
+ 442 96
= 517 8
+ 51 442
+ 55 96
+ 519 520
= 521 217
imp 518 522
imp 506 523
all 524
all 525
all 526
+ 51 111
+ 528 520
= 529 217
imp 211 530
imp 506 531
all 532
all 533
all 534
all 535
+ 1 207
= 537 20
+ 528 215
= 539 217
imp 211 540
imp 538 541
all 542
all 543
all 544
all 545
all 546
spec 226 1 262
spec 547 54 548
spec 536 380 549
spec 527 383 550
spec 516 54 551
spec 505 374 552
spec 496 8 553
spec 6 54 262
mp 487 554 555
+ 1 373
= 557 373
+ 55 1
+ 51 373
+ 559 560
+ 55 373
= 561 562
imp 558 563
imp 390 564
= 557 8
= 561 419
imp 566 567
imp 390 568
all 569
= 561 217
imp 566 571
imp 424 572
all 573
all 574
+ 1 96
= 576 8
+ 559 447
= 578 217
imp 577 579
imp 424 580
all 581
all 582
all 583
spec 463 1 476
spec 584 373 585
spec 575 54 586
spec 570 373 587
spec 565 20 588
mp 390 589 482
spec 6 373 262
mp 558 590 591
mp 485 556 592
mp 388 483 593
= 360 385
= 28 382
+ 371 393
= 119 597
= 282 0
+ 597 0
= 314 600
imp 599 601
imp 598 602
= 117 8
= 289 0
= 328 11
imp 605 606
imp 604 607
all 608
+ 207 96
= 610 8
+ 610 20
= 612 11
imp 187 613
imp 611 614
all 615
all 616
spec 194 28 262
spec 617 360 618
spec 609 382 619
spec 603 385 620
= 119 0
+ 51 381
+ 199 1
+ 379 624
+ 55 625
+ 623 626
+ 381 625
= 628 381
+ 394 1
+ 199 630
+ 393 631
= 632 393
+ 51 393
+ 55 631
+ 634 635
= 636 401
imp 633 637
imp 487 638
+ 411 1
+ 394 640
+ 410 641
= 642 8
+ 51 410
+ 55 641
+ 644 645
= 646 419
imp 643 647
imp 487 648
all 649
+ 428 1
+ 411 651
+ 427 652
= 653 8
+ 51 427
+ 55 652
+ 655 656
= 657 217
imp 654 658
imp 506 659
all 660
all 661
+ 51 443
+ 663 520
= 664 217
imp 445 665
imp 506 666
all 667
all 668
all 669
spec 536 381 549
spec 670 625 671
spec 662 54 672
spec 650 381 673
spec 639 0 674
mp 487 675 555
+ 380 624
= 677 380
+ 1 1
= 679 1
+ 392 630
= 681 392
+ 51 630
+ 490 683
= 684 490
imp 682 685
imp 680 686
+ 409 640
= 688 8
+ 51 640
+ 499 690
+ 51 8
= 691 692
imp 689 693
imp 680 694
all 695
= 679 20
+ 426 651
= 698 8
+ 51 651
+ 509 700
= 701 217
imp 699 702
imp 697 703
all 704
all 705
+ 519 447
= 707 217
imp 518 708
imp 697 709
all 710
all 711
all 712
+ 528 447
= 714 217
imp 211 715
imp 697 716
all 717
all 718
all 719
all 720
spec 547 1 548
spec 721 380 722
spec 713 624 723
spec 706 1 724
spec 696 380 725
spec 687 8 726
spec 3 1 262
mp 680 727 728
+ 51 1
+ 559 730
= 731 559
imp 680 732
imp 390 733
= 679 8
= 731 419
imp 735 736
imp 390 737
all 738
= 731 217
imp 735 740
imp 424 741
all 742
all 743
spec 584 1 585
spec 744 54 745
spec 739 1 746
spec 734 20 747
mp 390 748 482
mp 680 749 728
mp 678 729 750
mp 629 676 751
= 0 626
= 20 623
+ 379 393
= 96 755
+ 755 0
= 119 757
imp 88 758
imp 756 759
= 111 8
= 117 11
imp 187 762
imp 761 763
all 764
= 207 8
+ 207 20
= 767 11
imp 187 768
imp 766 769
all 770
all 771
spec 194 20 262
spec 772 0 773
spec 765 623 774
spec 760 626 775
= 0 755
= 755 0
+ 1 20
spec 6 20 262
+ 1 381
+ 1 393
= 782 5
= 393 0
+ 1 380
+ 1 392
= 786 5
= 392 0
+ 20 1
add0 20
law 790
= 392 2
spec 56 20 262
refl 380
law 794
subst 792 372 20 793 795
subst 788 789 20 791 796
refl 785
law 798
subst 787 380 20 797 799
+ 0 392
= 393 801
spec 52 8 262
refl 381
law 804
subst 802 379 1 803 805
subst 784 785 779 800 806
subst 784 779 20 780 807
refl 781
law 809
subst 783 381 20 808 810
+ 0 393
= 755 812
spec 52 0 262
refl 623
law 815
subst 813 51 1 814 816
subst 778 781 779 811 817
subst 778 779 20 780 818
subst 777 623 20 819 816
mp 754 776 820
+ 371 631
= 0 822
= 822 0
add0 0
law 825
+ 0 625
+ 8 631
= 828 11
= 631 0
add0 1
law 831
+ 1 624
+ 1 630
= 834 5
= 630 0
= 630 2
spec 52 20 262
refl 624
law 839
subst 837 199 1 838 840
subst 836 679 1 832 841
refl 833
law 843
subst 835 624 1 842 844
+ 0 630
= 631 846
refl 625
law 848
subst 847 379 1 803 849
subst 830 833 679 845 850
subst 830 679 1 832 851
refl 827
law 853
subst 829 625 1 852 854
+ 0 631
= 822 856
spec 56 0 262
refl 626
law 859
subst 857 55 0 858 860
subst 824 827 2 855 861
subst 824 2 0 826 862
subst 823 626 0 863 860
mp 753 821 864
subst 622 627 382 752 865
mp 596 621 866
+ 54 9
+ 54 130
= 869 0
+ 199 54
+ 379 871
+ 51 872
+ 371 871
+ 51 874
+ 873 875
+ 872 874
= 877 384
+ 394 54
+ 199 879
+ 372 879
+ 880 881
= 882 396
+ 51 880
+ 51 881
+ 884 885
= 886 402
imp 883 887
imp 680 888
+ 411 54
+ 394 890
+ 391 890
+ 891 892
= 893 8
+ 51 891
+ 51 892
+ 895 896
= 897 692
imp 894 898
imp 680 899
all 900
+ 428 54
+ 411 902
+ 408 902
+ 903 904
= 905 8
+ 51 903
+ 51 904
+ 907 908
= 909 217
imp 906 910
imp 697 911
all 912
all 913
* 1 206
+ 915 54
+ 428 916
+ 917 96
= 918 8
+ 51 917
+ 920 447
= 921 217
imp 919 922
imp 697 923
all 924
all 925
all 926
spec 721 872 722
spec 927 874 928
spec 914 1 929
spec 901 384 930
spec 889 0 931
mp 680 932 728
+ 871 871
= 934 383
+ 879 879
= 936 395
+ 51 879
+ 55 879
+ 938 939
= 940 491
imp 937 941
imp 487 942
+ 890 890
= 944 8
+ 51 890
+ 55 890
+ 946 947
= 948 419
imp 945 949
imp 487 950
all 951
+ 902 902
= 953 8
+ 51 902
+ 55 902
+ 955 956
= 957 217
imp 954 958
imp 506 959
all 960
all 961
+ 916 96
= 963 8
+ 51 916
+ 965 520
= 966 217
imp 964 967
imp 506 968
all 969
all 970
all 971
spec 536 871 549
spec 972 871 973
spec 962 54 974
spec 952 383 975
spec 943 8 976
mp 487 977 555
+ 54 54
= 979 373
+ 51 54
+ 981 981
= 982 560
imp 980 983
imp 680 984
= 979 8
= 982 692
imp 986 987
imp 680 988
all 989
= 982 217
imp 986 991
imp 697 992
all 993
all 994
+ 54 96
= 996 8
+ 981 447
= 998 217
imp 997 999
imp 697 1000
all 1001
all 1002
all 1003
spec 721 54 722
spec 1004 54 1005
spec 995 1 1006
spec 990 373 1007
spec 985 20 1008
mp 680 1009 728
= 979 0
s 389
= 1012 147
refl 1012
law 1014
subst 1013 389 54 482 1015
addS 54 1
law 1017
subst 1011 1012 373 1016 1018
mp 980 1010 1019
mp 935 978 1020
mp 878 933 1021
= 9 875
= 54 873
+ 379 880
= 54 1025
= 130 0
+ 1025 0
= 869 1028
imp 1027 1029
imp 1026 1030
= 54 8
= 245 0
+ 54 245
= 1034 11
imp 1033 1035
imp 1032 1036
all 1037
+ 54 20
= 1039 11
imp 187 1040
imp 1032 1041
all 1042
all 1043
spec 194 54 262
spec 1044 9 1045
spec 1038 873 1046
spec 1031 875 1047
= 54 872
= 54 0
+ 379 0
= 54 1051
imp 1050 1052
spec 204 0 262
spec 203 54 1054
spec 1053 872 1055
= 54 871
= 54 200
imp 1050 1058
+ 394 0
= 8 1060
imp 88 1061
all 1062
spec 204 8 262
spec 1063 54 1064
spec 1059 871 1065
= 54 54
= 54 1060
imp 1050 1068
+ 411 0
= 8 1070
imp 88 1071
all 1072
spec 204 20 262
spec 1073 54 1074
spec 1069 54 1075
refl 54
law 1077
mp 1067 1076 1078
mp 1057 1066 1079
mp 1049 1056 1080
mp 1024 1048 1081
+ 54 8
= 1039 0
+ 371 624
+ 51 1085
+ 873 1086
+ 872 1085
= 1088 874
+ 372 630
+ 880 1090
= 1091 881
+ 51 1090
+ 884 1093
= 1094 885
imp 1092 1095
imp 680 1096
+ 391 640
+ 891 1098
= 1099 8
+ 51 1098
+ 895 1101
= 1102 692
imp 1100 1103
imp 680 1104
all 1105
+ 408 651
+ 903 1107
= 1108 8
+ 51 1107
+ 907 1110
= 1111 217
imp 1109 1112
imp 697 1113
all 1114
all 1115
spec 927 1085 928
spec 1116 1 1117
spec 1106 874 1118
spec 1097 0 1119
mp 680 1120 728
+ 871 624
= 1122 871
+ 879 630
= 1124 879
+ 55 630
+ 938 1126
= 1127 939
imp 1125 1128
imp 487 1129
+ 890 640
= 1131 8
+ 55 640
+ 946 1133
= 1134 419
imp 1132 1135
imp 487 1136
all 1137
+ 902 651
= 1139 8
+ 55 651
+ 955 1141
= 1142 217
imp 1140 1143
imp 506 1144
all 1145
all 1146
spec 972 624 973
spec 1147 54 1148
spec 1138 871 1149
spec 1130 8 1150
mp 487 1151 555
+ 981 730
= 1153 981
imp 390 1154
imp 680 1155
= 389 8
= 1153 692
imp 1157 1158
imp 680 1159
all 1160
= 1153 217
imp 1157 1162
imp 697 1163
all 1164
all 1165
spec 1004 1 1005
spec 1166 1 1167
spec 1161 54 1168
spec 1156 20 1169
mp 680 1170 728
mp 390 1171 482
mp 1123 1152 1172
mp 1089 1121 1173
= 8 1086
= 1039 1028
imp 187 1176
imp 1026 1177
= 96 0
= 996 11
imp 1179 1180
imp 1032 1181
all 1182
spec 1044 8 1045
spec 1183 873 1184
spec 1178 1086 1185
mp 1024 1186 1081
+ 379 1090
= 0 1188
= 1188 0
+ 1 8
spec 6 8 262
+ 1 1085
+ 1 1090
= 1194 5
= 1090 0
+ 8 1
add0 8
law 1198
+ 8 624
+ 20 630
= 1201 28
refl 1200
law 1203
subst 1202 624 1 842 1204
= 1090 846
spec 56 8 262
refl 1085
law 1208
subst 1206 371 8 1207 1209
subst 1196 1200 1197 1205 1210
subst 1196 1197 8 1199 1211
refl 1193
law 1213
subst 1195 1085 8 1212 1214
+ 0 1090
= 1188 1216
refl 1086
law 1218
subst 1217 51 1 814 1219
subst 1190 1193 1191 1215 1220
subst 1190 1191 8 1192 1221
subst 1189 1086 8 1222 1219
mp 1175 1187 1223
subst 1084 1087 875 1174 1224
spec 197 8 262
subst 1027 1083 875 1225 1226
mp 1023 1082 1227
subst 870 876 385 1022 1228
spec 197 9 262
subst 599 868 385 1229 1230
mp 595 867 1231
subst 378 386 376 594 1232
refl 361
law 1234
subst 377 361 376 1233 1235
+ 51 625
+ 376 1237
+ 375 625
= 1239 375
+ 399 631
= 1241 399
+ 51 631
+ 404 1243
= 1244 404
imp 1242 1245
imp 390 1246
+ 408 373
+ 391 1248
+ 1249 641
= 1250 8
+ 55 1249
+ 51 641
+ 1252 1253
= 1254 419
imp 1251 1255
imp 390 1256
all 1257
+ 425 373
+ 408 1259
+ 1260 652
= 1261 8
+ 55 1260
+ 51 652
+ 1263 1264
= 1265 217
imp 1262 1266
imp 424 1267
all 1268
all 1269
+ 441 373
+ 425 1271
+ 1272 96
= 1273 8
+ 55 1272
+ 1275 447
= 1276 217
imp 1274 1277
imp 424 1278
all 1279
all 1280
all 1281
spec 463 375 476
spec 1282 625 1283
spec 1270 54 1284
spec 1258 375 1285
spec 1247 0 1286
mp 390 1287 482
+ 374 624
= 1289 374
+ 398 630
= 1291 398
+ 493 683
= 1293 493
imp 1292 1294
imp 390 1295
+ 1248 640
= 1297 8
+ 55 1248
+ 1299 690
= 1300 419
imp 1298 1301
imp 390 1302
all 1303
+ 1259 651
= 1305 8
+ 55 1259
+ 1307 700
= 1308 217
imp 1306 1309
imp 424 1310
all 1311
all 1312
+ 1271 96
= 1314 8
+ 55 1271
+ 1316 447
= 1317 217
imp 1315 1318
imp 424 1319
all 1320
all 1321
all 1322
spec 463 374 476
spec 1323 624 1324
spec 1313 54 1325
spec 1304 374 1326
spec 1296 8 1327
mp 390 1328 482
+ 373 1
= 1330 373
+ 562 730
= 1332 562
imp 1331 1333
imp 390 1334
= 1330 8
= 1332 419
imp 1336 1337
imp 390 1338
all 1339
= 1332 217
imp 1336 1341
imp 424 1342
all 1343
all 1344
+ 373 96
= 1346 8
+ 562 447
= 1348 217
imp 1347 1349
imp 424 1350
all 1351
all 1352
all 1353
spec 463 373 476
spec 1354 1 1355
spec 1345 54 1356
spec 1340 373 1357
spec 1335 20 1358
mp 390 1359 482
spec 3 373 262
mp 1331 1360 1361
mp 1290 1329 1362
mp 1240 1288 1363
= 1 1237
= 362 376
+ 371 399
= 305 1367
= 1 0
+ 1367 0
= 369 1370
imp 1369 1371
imp 1368 1372
= 326 8
+ 326 1
= 1375 11
imp 1369 1376
imp 1374 1377
all 1378
= 347 8
+ 347 20
= 1381 11
imp 187 1382
imp 1380 1383
all 1384
all 1385
spec 194 362 262
spec 1386 1 1387
spec 1379 376 1388
spec 1373 1237 1389
= 305 0
+ 54 312
+ 54 304
= 1393 0
+ 372 54
+ 371 1395
+ 55 1396
+ 873 1397
+ 872 1396
= 1399 375
+ 391 54
+ 372 1401
+ 880 1402
= 1403 399
+ 55 1402
+ 884 1405
= 1406 404
imp 1404 1407
imp 487 1408
+ 408 54
+ 391 1410
+ 891 1411
= 1412 8
+ 55 1411
+ 895 1414
= 1415 419
imp 1413 1416
imp 487 1417
all 1418
+ 425 54
+ 408 1420
+ 903 1421
= 1422 8
+ 55 1421
+ 907 1424
= 1425 217
imp 1423 1426
imp 506 1427
all 1428
all 1429
+ 920 520
= 1431 217
imp 919 1432
imp 506 1433
all 1434
all 1435
all 1436
spec 536 872 549
spec 1437 1396 1438
spec 1430 54 1439
spec 1419 375 1440
spec 1409 0 1441
mp 487 1442 555
+ 871 1395
= 1444 374
+ 879 1401
= 1446 398
+ 55 1401
+ 938 1448
= 1449 493
imp 1447 1450
imp 487 1451
+ 890 1410
= 1453 8
+ 55 1410
+ 946 1455
= 1456 419
imp 1454 1457
imp 487 1458
all 1459
+ 902 1420
= 1461 8
+ 55 1420
+ 955 1463
= 1464 217
imp 1462 1465
imp 506 1466
all 1467
all 1468
spec 972 1395 973
spec 1469 54 1470
spec 1460 374 1471
spec 1452 8 1472
mp 487 1473 555
+ 55 54
+ 981 1475
= 1476 562
imp 980 1477
imp 487 1478
= 1476 419
imp 986 1480
imp 487 1481
all 1482
= 1476 217
imp 986 1484
imp 506 1485
all 1486
all 1487
+ 981 520
= 1489 217
imp 997 1490
imp 506 1491
all 1492
all 1493
all 1494
spec 536 54 549
spec 1495 54 1496
spec 1488 54 1497
spec 1483 373 1498
spec 1479 20 1499
mp 487 1500 555
mp 980 1501 1019
mp 1445 1474 1502
mp 1400 1443 1503
= 312 1397
= 304 0
= 1393 1028
imp 1506 1507
imp 1026 1508
= 325 0
+ 54 325
= 1511 11
imp 1510 1512
imp 1032 1513
all 1514
spec 1044 312 1045
spec 1515 873 1516
spec 1509 1397 1517
mp 1024 1518 1081
+ 51 1396
+ 1520 626
+ 1396 625
= 1522 1396
+ 1402 631
= 1524 1402
+ 51 1402
+ 1526 635
= 1527 1405
imp 1525 1528
imp 487 1529
+ 1411 641
= 1531 8
+ 51 1411
+ 1533 645
= 1534 419
imp 1532 1535
imp 487 1536
all 1537
+ 1421 652
= 1539 8
+ 51 1421
+ 1541 656
= 1542 217
imp 1540 1543
imp 506 1544
all 1545
all 1546
+ 441 54
+ 425 1548
+ 1549 96
= 1550 8
+ 51 1549
+ 1552 520
= 1553 217
imp 1551 1554
imp 506 1555
all 1556
all 1557
all 1558
spec 536 1396 549
spec 1559 625 1560
spec 1547 54 1561
spec 1538 1396 1562
spec 1530 0 1563
mp 487 1564 555
+ 1395 624
= 1566 1395
+ 1401 630
= 1568 1401
+ 1448 683
= 1570 1448
imp 1569 1571
imp 390 1572
+ 1410 640
= 1574 8
+ 1455 690
= 1576 419
imp 1575 1577
imp 390 1578
all 1579
+ 1420 651
= 1581 8
+ 1463 700
= 1583 217
imp 1582 1584
imp 424 1585
all 1586
all 1587
+ 1548 96
= 1589 8
+ 55 1548
+ 1591 447
= 1592 217
imp 1590 1593
imp 424 1594
all 1595
all 1596
all 1597
spec 463 1395 476
spec 1598 624 1599
spec 1588 54 1600
spec 1580 1395 1601
spec 1573 8 1602
mp 390 1603 482
+ 1475 730
= 1605 1475
imp 390 1606
imp 390 1607
= 1605 419
imp 1157 1609
imp 390 1610
all 1611
= 1605 217
imp 1157 1613
imp 424 1614
all 1615
all 1616
+ 1475 447
= 1618 217
imp 997 1619
imp 424 1620
all 1621
all 1622
all 1623
spec 463 54 476
spec 1624 1 1625
spec 1617 54 1626
spec 1612 54 1627
spec 1608 20 1628
mp 390 1629 482
mp 390 1630 482
mp 1567 1604 1631
mp 1523 1565 1632
= 311 1520
+ 379 1402
= 303 1635
+ 1635 0
= 304 1637
imp 88 1638
imp 1636 1639
= 324 8
= 325 11
imp 187 1642
imp 1641 1643
all 1644
= 345 8
+ 345 20
= 1647 11
imp 187 1648
imp 1646 1649
all 1650
all 1651
spec 194 311 262
spec 1652 0 1653
spec 1645 1520 1654
spec 1640 626 1655
= 303 0
+ 379 1395
+ 51 1658
+ 1086 1659
+ 1085 1658
= 1661 1396
+ 199 1401
+ 1090 1663
= 1664 1402
+ 51 1663
+ 1093 1666
= 1667 1526
imp 1665 1668
imp 680 1669
+ 394 1410
+ 1098 1671
= 1672 8
+ 51 1671
+ 1101 1674
= 1675 692
imp 1673 1676
imp 680 1677
all 1678
+ 411 1420
+ 1107 1680
= 1681 8
+ 51 1680
+ 1110 1683
= 1684 217
imp 1682 1685
imp 697 1686
all 1687
all 1688
+ 915 1
+ 425 1690
+ 1691 96
= 1692 8
+ 51 1691
+ 1694 447
= 1695 217
imp 1693 1696
imp 697 1697
all 1698
all 1699
all 1700
spec 721 1085 722
spec 1701 1658 1702
spec 1689 1 1703
spec 1679 1396 1704
spec 1670 0 1705
mp 680 1706 728
+ 624 1395
= 1708 1395
+ 630 1401
= 1710 1401
+ 51 1401
+ 1126 1712
= 1713 1448
imp 1711 1714
imp 390 1715
+ 640 1410
= 1717 8
+ 51 1410
+ 1133 1719
= 1720 419
imp 1718 1721
imp 390 1722
all 1723
+ 651 1420
= 1725 8
+ 51 1420
+ 1141 1727
= 1728 217
imp 1726 1729
imp 424 1730
all 1731
all 1732
+ 1690 96
= 1734 8
+ 55 1690
+ 1736 447
= 1737 217
imp 1735 1738
imp 424 1739
all 1740
all 1741
all 1742
spec 463 624 476
spec 1743 1395 1744
spec 1733 54 1745
spec 1724 1395 1746
spec 1716 8 1747
mp 390 1748 482
+ 730 1475
= 1750 1475
imp 487 1751
imp 487 1752
= 486 8
= 1750 419
imp 1754 1755
imp 487 1756
all 1757
= 1750 217
imp 1754 1759
imp 506 1760
all 1761
all 1762
+ 730 520
= 1764 217
imp 577 1765
imp 506 1766
all 1767
all 1768
all 1769
spec 536 1 549
spec 1770 54 1771
spec 1763 54 1772
spec 1758 54 1773
spec 1753 20 1774
mp 487 1775 555
mp 487 1776 555
mp 1709 1749 1777
mp 1662 1707 1778
= 130 1659
= 20 1188
+ 1188 0
= 303 1782
imp 1033 1783
imp 1781 1784
= 228 0
= 324 11
imp 1786 1787
imp 186 1788
all 1789
all 765
spec 194 8 262
spec 1791 130 1792
spec 1790 1086 1793
spec 1785 1659 1794
mp 1175 1795 1223
= 996 0
+ 873 623
+ 872 381
= 1799 1658
+ 880 393
= 1801 1663
+ 884 634
= 1803 1666
imp 1802 1804
imp 680 1805
+ 891 410
= 1807 8
+ 895 644
= 1809 692
imp 1808 1810
imp 680 1811
all 1812
+ 903 427
= 1814 8
+ 907 655
= 1816 217
imp 1815 1817
imp 697 1818
all 1819
all 1820
spec 927 381 928
spec 1821 1 1822
spec 1813 1658 1823
spec 1806 0 1824
mp 680 1825 728
+ 871 380
= 1827 1395
+ 879 392
= 1829 1401
+ 938 490
= 1831 1712
imp 1830 1832
imp 680 1833
+ 890 409
= 1835 8
+ 946 499
= 1837 692
imp 1836 1838
imp 680 1839
all 1840
+ 902 426
= 1842 8
+ 955 509
= 1844 217
imp 1843 1845
imp 697 1846
all 1847
all 1848
+ 965 447
= 1850 217
imp 964 1851
imp 697 1852
all 1853
all 1854
all 1855
spec 721 871 722
spec 1856 380 1857
spec 1849 1 1858
spec 1841 1395 1859
spec 1834 8 1860
mp 680 1861 728
+ 981 559
= 1863 1475
imp 390 1864
imp 487 1865
= 1863 419
imp 1157 1867
imp 487 1868
all 1869
= 1863 217
imp 1157 1871
imp 506 1872
all 1873
all 1874
spec 1495 1 1496
spec 1875 54 1876
spec 1870 54 1877
spec 1866 20 1878
mp 487 1879 555
mp 390 1880 482
mp 1828 1862 1881
mp 1800 1826 1882
= 996 1028
imp 1179 1884
imp 1026 1885
= 111 0
+ 54 111
= 1888 11
imp 1887 1889
imp 1032 1890
all 1891
spec 1044 20 1045
spec 1892 873 1893
spec 1886 623 1894
mp 1024 1895 1081
mp 754 1896 820
subst 1797 1798 1659 1883 1897
spec 197 20 262
subst 1033 1039 1659 1898 1899
mp 1780 1796 1900
subst 1657 1660 1520 1779 1901
mp 1634 1656 1902
mp 753 1903 864
subst 1506 1521 1397 1633 1904
mp 1505 1519 1905
subst 1394 1398 376 1504 1906
spec 197 312 262
subst 1391 1392 376 1907 1908
mp 1366 1390 1909
= 1 625
= 1 1051
imp 1369 1912
spec 203 1 1054
spec 1913 625 1914
= 1 624
= 1 200
imp 1369 1917
spec 1063 1 1064
spec 1918 624 1919
= 1 1
= 1 1060
imp 1369 1922
spec 1073 1 1074
spec 1923 1 1924
refl 1
law 1926
mp 1921 1925 1927
mp 1916 1920 1928
mp 1911 1915 1929
mp 1365 1910 1930
subst 370 1238 376 1364 1931
subst 370 376 361 1236 1932
mp 367 368 1933
intro 1934
mp 323 365 1935
+ 119 0
= 1937 303
imp 1938 83
all 1939
imp 1940 83
= 118 324
imp 1942 83
all 1943
imp 1944 83
+ 324 8
= 333 1946
imp 1947 83
all 1948
imp 1949 83
imp 294 1950
imp 1945 1951
+ 610 0
= 1953 345
imp 1954 83
all 1955
imp 1956 83
+ 612 0
+ 345 8
= 1958 1959
imp 1960 83
all 1961
imp 1962 83
imp 92 1963
imp 1957 1964
all 1965
+ 206 111
+ 1967 0
= 1968 96
imp 1969 83
all 1970
imp 1971 83
+ 1967 20
+ 1973 0
= 1974 119
imp 1975 83
all 1976
imp 1977 83
imp 92 1978
imp 1972 1979
all 1980
all 1981
spec 128 28 262
spec 1982 311 1983
spec 1966 360 1984
spec 1952 0 1985
+ 207 0
= 1987 111
imp 1988 83
all 1989
imp 1990 83
+ 767 0
+ 111 8
= 1992 1993
imp 1994 83
all 1995
imp 1996 83
imp 92 1997
imp 1991 1998
all 1999
+ 206 0
= 2001 96
imp 2002 83
all 2003
imp 2004 83
+ 206 20
+ 2006 0
= 2007 119
imp 2008 83
all 2009
imp 2010 83
imp 92 2011
imp 2005 2012
all 2013
all 2014
spec 128 20 262
spec 2015 8 2016
spec 2000 0 2017
spec 125 130 2018
= 112 8
imp 2020 83
all 2021
imp 2022 83
imp 1179 2023
spec 94 20 262
spec 2024 8 2025
= 0 20
refl 8
law 2028
subst 2027 8 20 262 2029
mp 40 2026 2030
mp 101 2019 2031
spec 94 0 262
spec 93 130 2033
mp 258 2034 262
mp 299 2032 2035
mp 1941 1986 2036
mp 287 2037 262
mp 319 1936 2038
mp 310 313 2039
intro 2040
mp 288 302 2041
mp 279 281 2042
= 10 130
imp 2044 83
all 2045
imp 2046 83
imp 2047 83
spec 184 0 262
spec 183 9 2049
+ 119 130
s 2051
+ 2052 0
= 2053 2051
imp 2054 83
all 2055
imp 2056 83
+ 28 9
spec 143 2058 262
+ 303 9
+ 2060 0
= 2061 2051
imp 2062 83
all 2063
imp 2064 83
= 2053 2060
imp 2066 83
all 2067
imp 2068 83
+ 117 245
s 2070
+ 2071 0
+ 324 130
= 2072 2073
imp 2074 83
all 2075
imp 2076 83
+ 2073 0
= 2078 8
imp 2079 83
all 2080
imp 2081 83
= 2072 8
imp 2083 83
all 2084
imp 2085 83
imp 2082 2086
imp 2077 2087
+ 610 228
s 2089
+ 2090 0
= 2091 20
imp 2092 83
all 2093
imp 2094 83
= 2091 8
imp 2096 83
all 2097
imp 2098 83
imp 92 2099
imp 2095 2100
all 2101
+ 311 147
s 2058
spec 109 2104 262
spec 2102 2103 2105
spec 2088 2058 2106
+ 2104 1
= 2108 2103
spec 2067 1 262
+ 2052 1
= 2111 0
= 0 2060
= 2060 0
+ 55 872
+ 1520 2115
+ 1396 872
= 2117 375
+ 1402 880
= 2119 399
+ 55 880
+ 1526 2121
= 2122 404
imp 2120 2123
imp 487 2124
+ 1411 891
= 2126 8
+ 55 891
+ 1533 2128
= 2129 419
imp 2127 2130
imp 487 2131
all 2132
+ 1421 903
= 2134 8
+ 55 903
+ 1541 2136
= 2137 217
imp 2135 2138
imp 506 2139
all 2140
all 2141
spec 1559 872 1560
spec 2142 54 2143
spec 2133 375 2144
spec 2125 0 2145
mp 487 2146 555
+ 1395 871
= 2148 374
+ 1401 879
= 2150 398
+ 1448 938
= 2152 493
imp 2151 2153
imp 390 2154
+ 1410 890
= 2156 8
+ 1455 946
= 2158 419
imp 2157 2159
imp 390 2160
all 2161
+ 1420 902
= 2163 8
+ 1463 955
= 2165 217
imp 2164 2166
imp 424 2167
all 2168
all 2169
spec 1598 871 1599
spec 2170 54 2171
spec 2162 374 2172
spec 2155 8 2173
mp 390 2174 482
+ 1475 981
= 2176 562
imp 980 2177
imp 390 2178
= 2176 419
imp 986 2180
imp 390 2181
all 2182
= 2176 217
imp 986 2184
imp 424 2185
all 2186
all 2187
spec 1624 54 1625
spec 2188 54 2189
spec 2183 373 2190
spec 2179 20 2191
mp 390 2192 482
mp 980 2193 1019
mp 2149 2175 2194
mp 2118 2147 2195
= 147 2115
= 9 0
= 2060 1637
imp 2198 2199
imp 1636 2200
= 2073 11
imp 1027 2202
imp 1641 2203
all 2204
spec 1652 147 1653
spec 2205 1520 2206
spec 2201 2115 2207
mp 1634 2208 1902
= 1083 0
+ 873 626
+ 872 625
= 2212 872
+ 880 631
= 2214 880
+ 884 635
= 2216 2121
imp 2215 2217
imp 487 2218
+ 891 641
= 2220 8
+ 895 645
= 2222 419
imp 2221 2223
imp 487 2224
all 2225
+ 903 652
= 2227 8
+ 907 656
= 2229 217
imp 2228 2230
imp 506 2231
all 2232
all 2233
spec 1437 625 1438
spec 2234 54 2235
spec 2226 872 2236
spec 2219 0 2237
mp 487 2238 555
+ 938 683
= 2240 938
imp 1125 2241
imp 680 2242
+ 946 690
= 2244 692
imp 1132 2245
imp 680 2246
all 2247
+ 955 700
= 2249 217
imp 1140 2250
imp 697 2251
all 2252
all 2253
spec 1856 624 1857
spec 2254 1 2255
spec 2248 871 2256
spec 2243 8 2257
mp 680 2258 728
mp 1123 2259 1172
mp 2213 2239 2260
= 1083 1028
imp 88 2262
imp 1026 2263
spec 1044 0 1045
spec 1043 873 2265
spec 2264 626 2266
mp 1024 2267 1081
mp 753 2268 864
subst 2210 2211 2115 2261 2269
spec 197 0 262
subst 2198 196 2115 2270 2271
mp 2197 2209 2272
subst 2114 2116 376 2196 2273
refl 2103
law 2275
subst 2113 2103 376 2274 2276
= 2104 376
= 2052 1367
= 2111 1370
imp 1369 2280
imp 2279 2281
= 2071 8
+ 2071 1
= 2284 11
imp 1369 2285
imp 2283 2286
all 2287
= 2090 8
+ 2090 20
= 2290 11
imp 187 2291
imp 2289 2292
all 2293
all 2294
spec 194 2104 262
spec 2295 1 2296
spec 2288 376 2297
spec 2282 1237 2298
= 2052 0
+ 54 2058
+ 54 2051
= 2302 0
= 2058 1397
= 2051 0
= 2302 1028
imp 2305 2306
imp 1026 2307
= 2070 0
+ 54 2070
= 2310 11
imp 2309 2311
imp 1032 2312
all 2313
spec 1044 2058 1045
spec 2314 873 2315
spec 2308 1397 2316
mp 1024 2317 1081
+ 382 875
+ 381 874
= 2320 1396
+ 393 881
= 2322 1402
+ 401 885
= 2324 1405
imp 2323 2325
imp 390 2326
+ 410 892
= 2328 8
+ 416 896
= 2330 419
imp 2329 2331
imp 390 2332
all 2333
+ 427 904
= 2335 8
+ 433 908
= 2337 217
imp 2336 2338
imp 424 2339
all 2340
all 2341
spec 454 874 477
spec 2342 54 2343
spec 2334 1396 2344
spec 2327 0 2345
mp 390 2346 482
+ 380 871
= 2348 1395
+ 392 879
= 2350 1401
+ 490 939
= 2352 1448
imp 2351 2353
imp 487 2354
+ 409 890
= 2356 8
+ 499 947
= 2358 419
imp 2357 2359
imp 487 2360
all 2361
+ 426 902
= 2363 8
+ 509 956
= 2365 217
imp 2364 2366
imp 506 2367
all 2368
all 2369
spec 527 871 550
spec 2370 54 2371
spec 2362 1395 2372
spec 2355 8 2373
mp 487 2374 555
+ 559 981
= 2376 1475
imp 487 2377
imp 390 2378
= 2376 419
imp 1754 2380
imp 390 2381
all 2382
= 2376 217
imp 1754 2384
imp 424 2385
all 2386
all 2387
spec 584 54 585
spec 2388 54 2389
spec 2383 54 2390
spec 2379 20 2391
mp 390 2392 482
mp 487 2393 555
mp 2349 2375 2394
mp 2321 2347 2395
= 2051 600
imp 1027 2397
imp 598 2398
= 2070 11
imp 1033 2400
imp 604 2401
all 2402
spec 617 9 618
spec 2403 382 2404
spec 2399 875 2405
mp 596 2406 866
mp 1023 2407 1227
subst 2305 2319 1397 2396 2408
mp 2304 2318 2409
subst 2303 1398 376 1504 2410
spec 197 2058 262
subst 2300 2301 376 2411 2412
mp 2278 2299 2413
mp 1365 2414 1930
subst 2112 1238 376 1364 2415
subst 2112 376 2103 2277 2416
mp 2109 2110 2417
intro 2418
mp 2069 2107 2419
+ 303 0
= 2421 119
imp 2422 83
all 2423
imp 2424 83
+ 324 0
= 2426 117
imp 2427 83
all 2428
imp 2429 83
+ 117 8
= 2078 2431
imp 2432 83
all 2433
imp 2434 83
imp 166 2435
imp 2430 2436
+ 345 0
= 2438 610
imp 2439 83
all 2440
imp 2441 83
+ 1647 0
+ 610 8
= 2443 2444
imp 2445 83
all 2446
imp 2447 83
imp 92 2448
imp 2442 2449
all 2450
s 206
+ 207 2452
+ 2453 0
= 2454 96
imp 2455 83
all 2456
imp 2457 83
+ 2453 20
+ 2459 0
= 2460 119
imp 2461 83
all 2462
imp 2463 83
imp 92 2464
imp 2458 2465
all 2466
all 2467
spec 128 311 262
spec 2468 28 2469
spec 2451 147 2470
spec 2437 9 2471
= 253 8
imp 2473 83
all 2474
imp 2475 83
= 28 96
imp 2477 83
all 2478
imp 2479 83
= 229 8
imp 2481 83
all 2482
imp 2483 83
= 2426 1993
imp 2485 83
all 2486
imp 2487 83
imp 2484 2488
imp 240 2489
= 112 207
imp 2491 83
all 2492
imp 2493 83
+ 207 8
= 118 2495
imp 2496 83
all 2497
imp 2498 83
imp 92 2499
imp 2494 2500
all 2501
= 1987 96
imp 2503 83
all 2504
imp 2505 83
= 1992 119
imp 2507 83
all 2508
imp 2509 83
imp 92 2510
imp 2506 2511
all 2512
all 2513
spec 128 8 262
spec 2514 20 2515
spec 2502 130 2516
spec 2490 0 2517
imp 187 105
spec 94 8 262
spec 2519 20 2520
mp 241 2521 262
mp 2480 2518 2522
imp 1033 2484
spec 94 130 262
spec 2524 0 2525
= 0 8
refl 0
law 2528
subst 2527 0 130 262 2529
mp 1027 2526 2530
mp 2476 2523 2531
mp 2425 2472 2532
mp 2047 2533 262
mp 2065 2420 2534
mp 2057 2059 2535
intro 2536
mp 2048 2050 2537
mp 166 2043 2538
intro 2539
intro 2540
gen 2541
gen 2542
gen 2543
spec 275 20 2544
spec 271 8 2545
spec 266 0 2546
mp 241 2547 262
mp 258 2548 262
intro 2549
= 11 207
imp 2551 83
all 2552
imp 2553 83
= 10 344
imp 2555 83
all 2556
imp 2557 83
imp 2554 2558
imp 158 2047
all 2560
= 283 9
imp 2562 83
all 2563
imp 2564 83
imp 2565 83
spec 300 147 301
+ 20 9
s 2568
+ 2569 0
= 2570 2568
imp 2571 83
all 2572
imp 2573 83
+ 8 147
spec 143 2575 262
+ 8 282
+ 2577 0
= 2578 2568
imp 2579 83
all 2580
imp 2581 83
= 2570 2577
imp 2583 83
all 2584
imp 2585 83
+ 96 130
s 2587
+ 2588 0
+ 20 289
= 2589 2590
imp 2591 83
all 2592
imp 2593 83
+ 2590 0
= 2595 8
imp 2596 83
all 2597
imp 2598 83
= 2589 8
imp 2600 83
all 2601
imp 2602 83
imp 2599 2603
imp 2594 2604
+ 111 245
s 2606
+ 2607 0
= 2608 20
imp 2609 83
all 2610
imp 2611 83
= 2608 8
imp 2613 83
all 2614
imp 2615 83
imp 92 2616
imp 2612 2617
all 2618
+ 0 360
s 2575
spec 109 2621 262
spec 2619 2620 2622
spec 2605 2575 2623
+ 2621 1
= 2625 2620
spec 2584 1 262
+ 2569 1
= 2628 0
+ 371 373
+ 55 2630
= 0 2577
= 2577 0
+ 379 1
+ 55 2634
+ 51 2630
+ 2635 2636
+ 2634 2630
= 2638 2630
+ 624 374
= 2640 374
+ 55 624
+ 51 374
+ 2642 2643
+ 55 374
= 2644 2645
imp 2641 2646
imp 390 2647
+ 630 398
= 2649 8
+ 51 398
+ 1126 2651
= 2652 419
imp 2650 2653
imp 390 2654
all 2655
+ 640 1248
= 2657 8
+ 51 1248
+ 1133 2659
= 2660 217
imp 2658 2661
imp 424 2662
all 2663
all 2664
+ 651 96
= 2666 8
+ 1141 447
= 2668 217
imp 2667 2669
imp 424 2670
all 2671
all 2672
all 2673
spec 463 2634 476
spec 2674 2630 2675
spec 2665 54 2676
spec 2656 2630 2677
spec 2648 0 2678
mp 390 2679 482
+ 730 562
= 2681 562
imp 558 2682
imp 487 2683
= 2681 419
imp 566 2685
imp 487 2686
all 2687
= 2681 217
imp 566 2689
imp 506 2690
all 2691
all 2692
spec 1770 373 1771
spec 2693 54 2694
spec 2688 373 2695
spec 2684 8 2696
mp 487 2697 555
mp 558 2698 591
mp 2639 2680 2699
= 360 2636
= 0 2635
= 8 1085
+ 1085 0
= 2577 2704
imp 599 2705
imp 2703 2706
= 2590 11
imp 605 2708
imp 40 2709
all 2710
spec 194 0 262
spec 193 360 2712
spec 2711 2635 2713
spec 2707 2636 2714
= 0 1085
= 1085 0
+ 0 2634
= 1200 11
= 624 0
= 624 2
refl 2634
law 2722
subst 2721 379 1 803 2723
subst 2720 679 1 832 2724
refl 2718
law 2726
subst 2719 2634 1 2725 2727
+ 0 624
= 1085 2729
refl 2635
law 2731
subst 2730 55 0 858 2732
subst 2717 2718 2 2728 2733
subst 2717 2 0 826 2734
subst 2716 2635 0 2735 2732
mp 2702 2715 2736
+ 379 54
+ 51 2738
+ 371 54
+ 51 2740
+ 2739 2741
+ 2738 2740
= 2743 2630
+ 51 871
+ 51 1395
+ 2745 2746
= 2747 2643
imp 1445 2748
imp 680 2749
= 1446 8
+ 938 1712
= 2752 692
imp 2751 2753
imp 680 2754
all 2755
+ 946 1719
= 2757 217
imp 1454 2758
imp 697 2759
all 2760
all 2761
+ 902 96
= 2763 8
+ 955 447
= 2765 217
imp 2764 2766
imp 697 2767
all 2768
all 2769
all 2770
spec 721 2738 722
spec 2771 2740 2772
spec 2762 1 2773
spec 2756 2630 2774
spec 2750 0 2775
mp 680 2776 728
spec 1479 8 1499
mp 487 2778 555
mp 980 2779 1019
mp 2744 2777 2780
= 9 2741
= 54 2739
+ 872 0
= 869 2784
imp 1027 2785
imp 1049 2786
spec 1038 2739 1046
spec 2787 2741 2788
= 54 2738
spec 1053 2738 1055
spec 1059 54 1065
mp 1067 2792 1078
mp 2790 2791 2793
mp 2783 2789 2794
+ 371 1
+ 51 2796
+ 2739 2797
+ 2738 2796
= 2799 2740
+ 51 380
+ 2745 2801
= 2802 2746
imp 1828 2803
imp 680 2804
= 1829 8
= 1831 692
imp 2806 2807
imp 680 2808
all 2809
= 1837 217
imp 1836 2811
imp 697 2812
all 2813
all 2814
spec 2771 2796 2772
spec 2815 1 2816
spec 2810 2740 2817
spec 2805 0 2818
mp 680 2819 728
spec 1866 8 1878
mp 487 2821 555
mp 390 2822 482
mp 2800 2820 2823
= 8 2797
= 1039 2784
imp 187 2826
imp 1049 2827
spec 1183 2739 1184
spec 2828 2797 2829
mp 2783 2830 2794
= 0 381
= 381 0
+ 1 2796
= 785 5
= 380 0
= 380 2
refl 2796
law 2838
subst 2837 371 8 1207 2839
subst 2836 1197 8 1199 2840
refl 2834
law 2842
subst 2835 2796 8 2841 2843
+ 0 380
= 381 2845
refl 2797
law 2847
subst 2846 51 1 814 2848
subst 2833 2834 1191 2844 2849
subst 2833 1191 8 1192 2850
subst 2832 2797 8 2851 2848
mp 2825 2831 2852
subst 1084 2798 2741 2824 2853
subst 1027 1083 2741 2854 1226
mp 2782 2795 2855
subst 870 2742 2636 2781 2856
subst 599 868 2636 2857 1230
mp 2701 2737 2858
subst 2633 2637 2631 2700 2859
refl 2620
law 2861
subst 2632 2620 2631 2860 2862
+ 51 2634
+ 2631 2864
+ 2630 2634
= 2866 2630
+ 51 624
+ 2645 2868
= 2869 2645
imp 1290 2870
imp 390 2871
= 1291 8
= 1293 419
imp 2873 2874
imp 390 2875
all 2876
= 1300 217
imp 1298 2878
imp 424 2879
all 2880
all 2881
+ 1259 96
= 2883 8
+ 1307 447
= 2885 217
imp 2884 2886
imp 424 2887
all 2888
all 2889
all 2890
spec 463 2630 476
spec 2891 2634 2892
spec 2882 54 2893
spec 2877 2630 2894
spec 2872 0 2895
mp 390 2896 482
spec 1335 8 1358
mp 390 2898 482
mp 1331 2899 1361
mp 2867 2897 2900
= 1 2864
= 2621 2631
= 2569 375
+ 375 0
= 2628 2905
imp 1369 2906
imp 2904 2907
= 2588 8
+ 2588 1
= 2910 11
imp 1369 2911
imp 2909 2912
all 2913
= 2607 8
+ 2607 20
= 2916 11
imp 187 2917
imp 2915 2918
all 2919
all 2920
spec 194 2621 262
spec 2921 1 2922
spec 2914 2631 2923
spec 2908 2864 2924
= 2569 0
+ 54 2575
+ 54 2568
= 2928 0
+ 55 2740
+ 2739 2930
+ 55 1395
+ 2745 2932
= 2933 2645
imp 1445 2934
imp 487 2935
= 1449 419
imp 2751 2937
imp 487 2938
all 2939
= 1456 217
imp 1454 2941
imp 506 2942
all 2943
all 2944
+ 955 520
= 2946 217
imp 2764 2947
imp 506 2948
all 2949
all 2950
all 2951
spec 536 2738 549
spec 2952 2740 2953
spec 2945 54 2954
spec 2940 2630 2955
spec 2936 0 2956
mp 487 2957 555
mp 2744 2958 2780
= 2575 2930
= 2568 0
= 2928 2784
imp 2961 2962
imp 1049 2963
= 2587 0
+ 54 2587
= 2966 11
imp 2965 2967
imp 1032 2968
all 2969
spec 1044 2575 1045
spec 2970 2739 2971
spec 2964 2930 2972
mp 2783 2973 2794
+ 55 2738
+ 2797 2975
+ 2796 2738
= 2977 2740
+ 55 871
+ 2801 2979
= 2980 2932
imp 2349 2981
imp 487 2982
= 2350 8
= 2352 419
imp 2984 2985
imp 487 2986
all 2987
= 2358 217
imp 2357 2989
imp 506 2990
all 2991
all 2992
+ 426 96
= 2994 8
+ 509 520
= 2996 217
imp 2995 2997
imp 506 2998
all 2999
all 3000
all 3001
spec 536 2796 549
spec 3002 2738 3003
spec 2993 54 3004
spec 2988 2740 3005
spec 2983 0 3006
mp 487 3007 555
spec 2379 8 2391
mp 390 3009 482
mp 487 3010 555
mp 2978 3008 3011
= 147 2975
= 20 381
+ 381 0
= 2568 3015
imp 2198 3016
imp 3014 3017
= 2587 11
imp 1027 3019
imp 186 3020
all 3021
spec 1791 147 1792
spec 3022 2797 3023
spec 3018 2975 3024
mp 2825 3025 2852
+ 2739 2635
+ 2738 2634
= 3028 2738
+ 2745 2642
= 3030 2979
imp 1123 3031
imp 487 3032
= 1124 8
= 1127 419
imp 3034 3035
imp 487 3036
all 3037
= 1134 217
imp 1132 3039
imp 506 3040
all 3041
all 3042
spec 2952 2634 2953
spec 3043 54 3044
spec 3038 2738 3045
spec 3033 0 3046
mp 487 3047 555
spec 1156 8 1169
mp 680 3049 728
mp 390 3050 482
mp 3029 3048 3051
= 1083 2784
imp 88 3053
imp 1049 3054
spec 1043 2739 2265
spec 3055 2635 3056
mp 2783 3057 2794
mp 2702 3058 2736
subst 2210 3027 2975 3052 3059
subst 2198 196 2975 3060 2271
mp 3013 3026 3061
subst 2961 2976 2930 3012 3062
mp 2960 2974 3063
subst 2929 2931 2631 2959 3064
spec 197 2575 262
subst 2926 2927 2631 3065 3066
mp 2903 2925 3067
= 1 2634
spec 1913 2634 1914
spec 1918 1 1919
mp 1921 3071 1927
mp 3069 3070 3072
mp 2902 3068 3073
subst 2629 2865 2631 2901 3074
subst 2629 2631 2620 2863 3075
mp 2626 2627 3076
intro 3077
mp 2586 2624 3078
= 2595 119
imp 3080 83
all 3081
imp 3082 83
imp 294 3083
imp 2480 3084
+ 188 0
= 3086 1993
imp 3087 83
all 3088
imp 3089 83
imp 92 3090
imp 240 3091
all 3092
spec 128 0 262
spec 127 8 3094
spec 3093 360 3095
spec 3085 147 3096
mp 158 3097 262
mp 2565 3098 262
mp 2582 3079 3099
mp 2574 2576 3100
intro 3101
mp 2566 2567 3102
intro 3103
gen 3104
gen 3105
spec 2561 96 3106
spec 2559 20 3107
mp 240 3108 262
mp 257 262 3109
mp 258 2550 3110
intro 3111
mp 240 262 262
mp 241 3112 3113
intro 3114
+ 344 0
= 3116 8
imp 3117 83
all 3118
imp 3119 83
imp 3120 83
imp 3121 2554
spec 184 96 262
spec 3122 20 3123
mp 260 3124 262
mp 240 3115 3125
mp 261 262 3126
intro 3127
+ 20 54
= 3129 96
= 250 245
imp 3131 258
imp 3130 3132
= 234 111
= 250 228
imp 3135 261
imp 3134 3136
all 3137
imp 251 261
imp 235 3139
all 3140
all 3141
+ 3129 245
+ 3143 8
s 3144
+ 3145 0
= 3146 3144
imp 3147 83
all 3148
imp 3149 83
+ 234 130
+ 3151 0
spec 143 3152 262
+ 96 234
+ 3154 282
+ 3155 0
= 3156 3144
imp 3157 83
all 3158
imp 3159 83
= 3146 3155
imp 3161 83
all 3162
imp 3163 83
+ 96 54
+ 3165 228
+ 3166 20
s 3167
+ 3168 0
+ 111 3129
+ 3170 289
= 3169 3171
imp 3172 83
all 3173
imp 3174 83
+ 3171 0
= 3176 8
imp 3177 83
all 3178
imp 3179 83
= 3169 8
imp 3181 83
all 3182
imp 3183 83
imp 3180 3184
imp 3175 3185
+ 111 54
+ 3187 344
+ 3188 96
s 3189
+ 3190 0
= 3191 20
imp 3192 83
all 3193
imp 3194 83
= 3191 8
imp 3196 83
all 3197
imp 3198 83
imp 92 3199
imp 3195 3200
all 3201
+ 20 250
+ 3203 360
s 3152
spec 109 3205 262
spec 3202 3204 3206
spec 3186 3152 3207
+ 3205 1
= 3209 3204
spec 3162 1 262
+ 3145 1
= 3212 0
s 373
+ 372 3214
+ 371 3215
+ 55 3216
= 0 3155
= 3155 0
+ 55 1658
+ 3220 385
+ 1658 384
= 3222 3216
+ 1663 396
+ 391 3214
+ 372 3225
= 3224 3226
+ 55 1663
+ 3228 402
+ 55 3226
= 3229 3230
imp 3227 3231
imp 390 3232
+ 1671 413
= 3234 8
+ 55 1671
+ 3236 417
= 3237 419
imp 3235 3238
imp 390 3239
all 3240
+ 1680 430
= 3242 8
+ 55 1680
+ 3244 434
= 3245 217
imp 3243 3246
imp 424 3247
all 3248
all 3249
+ 428 1548
+ 3251 96
= 3252 8
+ 55 3251
+ 3254 447
= 3255 217
imp 3253 3256
imp 424 3257
all 3258
all 3259
all 3260
spec 463 1658 476
spec 3261 384 3262
spec 3250 54 3263
spec 3241 3216 3264
spec 3233 0 3265
mp 390 3266 482
+ 1395 383
= 3268 3215
+ 1401 395
= 3270 3225
+ 1712 491
+ 55 3225
= 3272 3273
imp 3271 3274
imp 487 3275
+ 1410 412
= 3277 8
+ 1719 500
= 3279 419
imp 3278 3280
imp 487 3281
all 3282
+ 1420 429
= 3284 8
+ 1727 510
= 3286 217
imp 3285 3287
imp 506 3288
all 3289
all 3290
+ 51 1548
+ 3292 520
= 3293 217
imp 1590 3294
imp 506 3295
all 3296
all 3297
all 3298
spec 536 1395 549
spec 3299 383 3300
spec 3291 54 3301
spec 3283 3215 3302
spec 3276 8 3303
mp 487 3304 555
+ 54 373
= 3306 3214
+ 1475 560
+ 55 3214
= 3308 3309
imp 3307 3310
imp 390 3311
= 3306 8
= 3308 419
imp 3313 3314
imp 390 3315
all 3316
= 3308 217
imp 3313 3318
imp 424 3319
all 3320
all 3321
spec 1624 373 1625
spec 3322 54 3323
spec 3317 3214 3324
spec 3312 20 3325
mp 390 3326 482
= 3306 0
+ 373 54
= 3329 0
s 1330
= 3331 147
refl 3331
law 3333
subst 3332 1330 373 1361 3334
addS 373 1
law 3336
subst 3330 3331 3214 3335 3337
= 196 250
spec 18 54 262
spec 3339 373 3340
subst 3328 3329 3214 3338 3341
mp 3307 3327 3342
mp 3269 3305 3343
mp 3223 3267 3344
= 3203 3220
+ 371 1663
= 3154 3347
+ 3347 0
= 3155 3349
imp 599 3350
imp 3348 3351
= 3170 8
= 3171 11
imp 605 3354
imp 3353 3355
all 3356
+ 207 3165
= 3358 8
+ 3358 20
= 3360 11
imp 187 3361
imp 3359 3362
all 3363
all 3364
spec 194 3203 262
spec 3365 360 3366
spec 3357 3220 3367
spec 3352 385 3368
= 3154 0
+ 623 2115
+ 381 872
= 3372 1658
+ 393 880
= 3374 1663
+ 634 2121
= 3376 3228
imp 3375 3377
imp 487 3378
+ 410 891
= 3380 8
+ 644 2128
= 3382 419
imp 3381 3383
imp 487 3384
all 3385
+ 427 903
= 3387 8
+ 655 2136
= 3389 217
imp 3388 3390
imp 506 3391
all 3392
all 3393
spec 670 872 671
spec 3394 54 3395
spec 3386 1658 3396
spec 3379 0 3397
mp 487 3398 555
+ 490 938
= 3400 1712
imp 2351 3401
imp 680 3402
+ 499 946
= 3404 692
imp 2357 3405
imp 680 3406
all 3407
+ 509 955
= 3409 217
imp 2364 3410
imp 697 3411
all 3412
all 3413
spec 713 871 723
spec 3414 1 3415
spec 3408 1395 3416
spec 3403 8 3417
mp 680 3418 728
mp 2349 3419 2394
mp 3373 3399 3420
= 250 2115
= 234 0
= 3154 757
imp 3423 3424
imp 756 3425
= 3129 0
= 3170 11
imp 3427 3428
imp 761 3429
all 3430
spec 772 250 773
spec 3431 623 3432
spec 3426 2115 3433
mp 754 3434 820
+ 626 873
+ 625 872
= 3437 872
+ 631 880
= 3439 880
+ 635 884
= 3441 2121
imp 3440 3442
imp 390 3443
+ 641 891
= 3445 8
+ 645 895
= 3447 419
imp 3446 3448
imp 390 3449
all 3450
+ 652 903
= 3452 8
+ 656 907
= 3454 217
imp 3453 3455
imp 424 3456
all 3457
all 3458
+ 428 1690
+ 3460 96
= 3461 8
+ 55 3460
+ 3463 447
= 3464 217
imp 3462 3465
imp 424 3466
all 3467
all 3468
all 3469
spec 463 625 476
spec 3470 872 3471
spec 3459 54 3472
spec 3451 872 3473
spec 3444 0 3474
mp 390 3475 482
+ 624 871
= 3477 871
+ 630 879
= 3479 879
+ 683 938
= 3481 938
imp 3480 3482
imp 680 3483
+ 640 890
= 3485 8
+ 690 946
= 3487 692
imp 3486 3488
imp 680 3489
all 3490
+ 651 902
= 3492 8
+ 700 955
= 3494 217
imp 3493 3495
imp 697 3496
all 3497
all 3498
+ 51 1690
+ 3500 447
= 3501 217
imp 1735 3502
imp 697 3503
all 3504
all 3505
all 3506
spec 721 624 722
spec 3507 871 3508
spec 3499 1 3509
spec 3491 871 3510
spec 3484 8 3511
mp 680 3512 728
+ 730 981
= 3514 981
imp 487 3515
imp 680 3516
= 3514 692
imp 1754 3518
imp 680 3519
all 3520
= 3514 217
imp 1754 3522
imp 697 3523
all 3524
all 3525
+ 730 447
= 3527 217
imp 577 3528
imp 697 3529
all 3530
all 3531
all 3532
spec 721 1 722
spec 3533 54 3534
spec 3526 1 3535
spec 3521 54 3536
spec 3517 20 3537
mp 680 3538 728
mp 487 3539 555
mp 3478 3513 3540
mp 3438 3476 3541
= 8 822
+ 822 0
= 234 3544
imp 1050 3545
imp 3543 3546
= 3129 11
imp 1050 3548
imp 40 3549
all 3550
spec 193 54 2712
spec 3551 626 3552
spec 3547 873 3553
mp 753 3554 864
mp 1024 3555 1081
subst 3423 3436 2115 3542 3556
mp 3422 3435 3557
subst 3370 3371 3220 3421 3558
mp 3346 3369 3559
mp 595 3560 1231
subst 3219 3221 3217 3345 3561
refl 3204
law 3563
subst 3218 3204 3217 3562 3564
+ 3217 1237
+ 3216 625
= 3567 3216
+ 3226 631
= 3569 3226
+ 3230 1243
= 3571 3230
imp 3570 3572
imp 390 3573
+ 408 3214
+ 391 3575
+ 3576 641
= 3577 8
+ 55 3576
+ 3579 1253
= 3580 419
imp 3578 3581
imp 390 3582
all 3583
+ 425 3214
+ 408 3585
+ 3586 652
= 3587 8
+ 55 3586
+ 3589 1264
= 3590 217
imp 3588 3591
imp 424 3592
all 3593
all 3594
+ 441 3214
+ 425 3596
+ 3597 96
= 3598 8
+ 55 3597
+ 3600 447
= 3601 217
imp 3599 3602
imp 424 3603
all 3604
all 3605
all 3606
spec 463 3216 476
spec 3607 625 3608
spec 3595 54 3609
spec 3584 3216 3610
spec 3574 0 3611
mp 390 3612 482
+ 3215 624
= 3614 3215
+ 3225 630
= 3616 3225
+ 3273 683
= 3618 3273
imp 3617 3619
imp 390 3620
+ 3575 640
= 3622 8
+ 55 3575
+ 3624 690
= 3625 419
imp 3623 3626
imp 390 3627
all 3628
+ 3585 651
= 3630 8
+ 55 3585
+ 3632 700
= 3633 217
imp 3631 3634
imp 424 3635
all 3636
all 3637
+ 3596 96
= 3639 8
+ 55 3596
+ 3641 447
= 3642 217
imp 3640 3643
imp 424 3644
all 3645
all 3646
all 3647
spec 463 3215 476
spec 3648 624 3649
spec 3638 54 3650
spec 3629 3215 3651
spec 3621 8 3652
mp 390 3653 482
+ 3214 1
= 3655 3214
+ 3309 730
= 3657 3309
imp 3656 3658
imp 390 3659
= 3655 8
= 3657 419
imp 3661 3662
imp 390 3663
all 3664
= 3657 217
imp 3661 3666
imp 424 3667
all 3668
all 3669
+ 3214 96
= 3671 8
+ 3309 447
= 3673 217
imp 3672 3674
imp 424 3675
all 3676
all 3677
all 3678
spec 463 3214 476
spec 3679 1 3680
spec 3670 54 3681
spec 3665 3214 3682
spec 3660 20 3683
mp 390 3684 482
spec 3 3214 262
mp 3656 3685 3686
mp 3615 3654 3687
mp 3568 3613 3688
= 3205 3217
+ 371 3226
= 3145 3691
+ 3691 0
= 3212 3693
imp 1369 3694
imp 3692 3695
= 3168 8
+ 3168 1
= 3698 11
imp 1369 3699
imp 3697 3700
all 3701
= 3190 8
+ 3190 20
= 3704 11
imp 187 3705
imp 3703 3706
all 3707
all 3708
spec 194 3205 262
spec 3709 1 3710
spec 3702 3217 3711
spec 3696 1237 3712
= 3145 0
+ 54 3152
+ 54 3144
= 3716 0
+ 873 376
+ 872 375
= 3719 3216
+ 880 399
= 3721 3226
+ 884 404
= 3723 3230
imp 3722 3724
imp 487 3725
+ 891 1249
= 3727 8
+ 895 1252
= 3729 419
imp 3728 3730
imp 487 3731
all 3732
+ 903 1260
= 3734 8
+ 907 1263
= 3736 217
imp 3735 3737
imp 506 3738
all 3739
all 3740
spec 1437 375 1438
spec 3741 54 3742
spec 3733 3216 3743
spec 3726 0 3744
mp 487 3745 555
+ 871 374
= 3747 3215
+ 879 398
= 3749 3225
+ 938 493
= 3751 3273
imp 3750 3752
imp 487 3753
+ 890 1248
= 3755 8
+ 946 1299
= 3757 419
imp 3756 3758
imp 487 3759
all 3760
+ 902 1259
= 3762 8
+ 955 1307
= 3764 217
imp 3763 3765
imp 506 3766
all 3767
all 3768
spec 972 374 973
spec 3769 54 3770
spec 3761 3215 3771
spec 3754 8 3772
mp 487 3773 555
+ 981 562
= 3775 3309
imp 3307 3776
imp 487 3777
= 3775 419
imp 3313 3779
imp 487 3780
all 3781
= 3775 217
imp 3313 3783
imp 506 3784
all 3785
all 3786
spec 1495 373 1496
spec 3787 54 3788
spec 3782 3214 3789
spec 3778 20 3790
mp 487 3791 555
mp 3307 3792 3342
mp 3748 3774 3793
mp 3720 3746 3794
= 3152 376
= 3144 0
= 3716 1028
imp 3797 3798
imp 1026 3799
= 3167 0
+ 54 3167
= 3802 11
imp 3801 3803
imp 1032 3804
all 3805
spec 1044 3152 1045
spec 3806 873 3807
spec 3800 376 3808
mp 1024 3809 1081
+ 51 375
+ 3811 626
+ 51 399
+ 3813 635
= 3814 404
imp 1242 3815
imp 487 3816
+ 51 1249
+ 3818 645
= 3819 419
imp 1251 3820
imp 487 3821
all 3822
+ 51 1260
+ 3824 656
= 3825 217
imp 1262 3826
imp 506 3827
all 3828
all 3829
+ 51 1272
+ 3831 520
= 3832 217
imp 1274 3833
imp 506 3834
all 3835
all 3836
all 3837
spec 536 375 549
spec 3838 625 3839
spec 3830 54 3840
spec 3823 375 3841
spec 3817 0 3842
mp 487 3843 555
mp 1240 3844 1363
= 3151 3811
+ 379 399
= 3143 3847
+ 3847 0
= 3144 3849
imp 88 3850
imp 3848 3851
= 3166 8
= 3167 11
imp 187 3854
imp 3853 3855
all 3856
= 3188 8
+ 3188 20
= 3859 11
imp 187 3860
imp 3858 3861
all 3862
all 3863
spec 194 3151 262
spec 3864 0 3865
spec 3857 3811 3866
spec 3852 626 3867
= 3143 0
+ 875 1659
+ 874 1658
= 3871 375
+ 881 1663
= 3873 399
+ 885 1666
= 3875 3813
imp 3874 3876
imp 680 3877
+ 892 1671
= 3879 8
+ 896 1674
= 3881 692
imp 3880 3882
imp 680 3883
all 3884
+ 904 1680
= 3886 8
+ 908 1683
= 3888 217
imp 3887 3889
imp 697 3890
all 3891
all 3892
+ 425 916
+ 3894 96
= 3895 8
+ 51 3894
+ 3897 447
= 3898 217
imp 3896 3899
imp 697 3900
all 3901
all 3902
all 3903
spec 721 874 722
spec 3904 1658 3905
spec 3893 1 3906
spec 3885 375 3907
spec 3878 0 3908
mp 680 3909 728
+ 939 1712
= 3911 493
imp 1447 3912
imp 390 3913
+ 947 1719
= 3915 419
imp 1454 3916
imp 390 3917
all 3918
+ 956 1727
= 3920 217
imp 1462 3921
imp 424 3922
all 3923
all 3924
+ 55 916
+ 3926 447
= 3927 217
imp 964 3928
imp 424 3929
all 3930
all 3931
all 3932
spec 463 871 476
spec 3933 1395 3934
spec 3925 54 3935
spec 3919 374 3936
spec 3914 8 3937
mp 390 3938 482
mp 1445 3939 1502
mp 3872 3910 3940
= 234 875
+ 379 881
= 3129 3943
+ 3943 0
= 3143 3945
imp 1033 3946
imp 3944 3947
= 3165 8
= 3166 11
imp 1786 3950
imp 3949 3951
all 3952
= 3187 8
+ 3187 20
= 3955 11
imp 187 3956
imp 3954 3957
all 3958
all 3959
spec 194 234 262
spec 3960 130 3961
spec 3953 875 3962
spec 3948 1659 3963
+ 1086 873
+ 1085 872
= 3966 874
+ 1090 880
= 3968 881
+ 1093 884
= 3970 885
imp 3969 3971
imp 680 3972
+ 1098 891
= 3974 8
+ 1101 895
= 3976 692
imp 3975 3977
imp 680 3978
all 3979
+ 1107 903
= 3981 8
+ 1110 907
= 3983 217
imp 3982 3984
imp 697 3985
all 3986
all 3987
spec 1701 872 1702
spec 3988 1 3989
spec 3980 874 3990
spec 3973 0 3991
mp 680 3992 728
+ 1126 938
= 3994 939
imp 3480 3995
imp 390 3996
+ 1133 946
= 3998 419
imp 3486 3999
imp 390 4000
all 4001
+ 1141 955
= 4003 217
imp 3493 4004
imp 424 4005
all 4006
all 4007
spec 1743 871 1744
spec 4008 54 4009
spec 4002 871 4010
spec 3997 8 4011
mp 390 4012 482
mp 3478 4013 3540
mp 3967 3993 4014
= 3129 1782
imp 1050 4016
imp 1781 4017
= 3165 11
imp 1050 4019
imp 186 4020
all 4021
spec 1791 54 1792
spec 4022 1086 4023
spec 4018 873 4024
mp 1175 4025 1223
mp 1024 4026 1081
subst 3427 3965 875 4015 4027
mp 3942 3964 4028
mp 1780 4029 1900
subst 3869 3870 3811 3941 4030
mp 3846 3868 4031
mp 753 4032 864
subst 3797 3812 376 3845 4033
mp 3796 3810 4034
subst 3717 3718 3217 3795 4035
spec 197 3152 262
subst 3714 3715 3217 4036 4037
mp 3690 3713 4038
mp 1365 4039 1930
subst 3213 3566 3217 3689 4040
subst 3213 3217 3204 3565 4041
mp 3210 3211 4042
intro 4043
mp 3164 3208 4044
+ 3154 0
= 4046 3143
imp 4047 83
all 4048
imp 4049 83
+ 3170 0
= 4051 3166
imp 4052 83
all 4053
imp 4054 83
+ 3166 8
= 3176 4056
imp 4057 83
all 4058
imp 4059 83
imp 294 4060
imp 4055 4061
+ 3358 0
= 4063 3188
imp 4064 83
all 4065
imp 4066 83
+ 3360 0
+ 3188 8
= 4068 4069
imp 4070 83
all 4071
imp 4072 83
imp 92 4073
imp 4067 4074
all 4075
+ 206 3187
+ 4077 0
= 4078 96
imp 4079 83
all 4080
imp 4081 83
+ 4077 20
+ 4083 0
= 4084 119
imp 4085 83
all 4086
imp 4087 83
imp 92 4088
imp 4082 4089
all 4090
all 4091
spec 128 3203 262
spec 4092 3151 4093
spec 4076 360 4094
spec 4062 0 4095
+ 234 0
= 4097 245
imp 4098 83
all 4099
imp 4100 83
= 97 3129
imp 4102 83
all 4103
imp 4104 83
= 112 3165
imp 4106 83
all 4107
imp 4108 83
+ 3129 0
= 4110 8
imp 4111 83
all 4112
imp 4113 83
+ 3165 8
= 4051 4115
imp 4116 83
all 4117
imp 4118 83
imp 4114 4119
imp 4109 4120
= 1987 3187
imp 4122 83
all 4123
imp 4124 83
+ 3187 8
= 1992 4126
imp 4127 83
all 4128
imp 4129 83
imp 92 4130
imp 4125 4131
all 4132
spec 2015 234 2016
spec 4133 250 4134
spec 4121 130 4135
= 20 234
spec 2024 234 2025
= 0 3129
refl 234
law 4140
subst 4139 234 20 262 4141
mp 4137 4138 4142
mp 4105 4136 4143
imp 3423 4114
spec 94 250 262
spec 4145 130 4146
mp 251 4147 262
mp 4101 4144 4148
mp 4050 4096 4149
mp 287 4150 262
mp 3160 4045 4151
mp 3150 3153 4152
intro 4153
mp 288 302 4154
mp 279 281 4155
+ 3154 130
s 4157
+ 4158 0
= 4159 4157
imp 4160 83
all 4161
imp 4162 83
+ 3203 9
spec 143 4164 262
+ 3143 9
+ 4166 0
= 4167 4157
imp 4168 83
all 4169
imp 4170 83
= 4159 4166
imp 4172 83
all 4173
imp 4174 83
+ 3170 245
s 4176
+ 4177 0
+ 3166 130
= 4178 4179
imp 4180 83
all 4181
imp 4182 83
+ 4179 0
= 4184 8
imp 4185 83
all 4186
imp 4187 83
= 4178 8
imp 4189 83
all 4190
imp 4191 83
imp 4188 4192
imp 4183 4193
+ 3358 228
s 4195
+ 4196 0
= 4197 20
imp 4198 83
all 4199
imp 4200 83
= 4197 8
imp 4202 83
all 4203
imp 4204 83
imp 92 4205
imp 4201 4206
all 4207
+ 3151 147
s 4164
spec 109 4210 262
spec 4208 4209 4211
spec 4194 4164 4212
+ 4210 1
= 4214 4209
spec 4173 1 262
+ 4158 1
= 4217 0
= 0 4166
= 4166 0
+ 3811 2115
+ 375 872
= 4222 3216
+ 399 880
= 4224 3226
+ 3813 2121
= 4226 3230
imp 4225 4227
imp 487 4228
+ 1249 891
= 4230 8
+ 3818 2128
= 4232 419
imp 4231 4233
imp 487 4234
all 4235
+ 1260 903
= 4237 8
+ 3824 2136
= 4239 217
imp 4238 4240
imp 506 4241
all 4242
all 4243
spec 3838 872 3839
spec 4244 54 4245
spec 4236 3216 4246
spec 4229 0 4247
mp 487 4248 555
+ 374 871
= 4250 3215
+ 398 879
= 4252 3225
+ 493 938
= 4254 3273
imp 4253 4255
imp 390 4256
+ 1248 890
= 4258 8
+ 1299 946
= 4260 419
imp 4259 4261
imp 390 4262
all 4263
+ 1259 902
= 4265 8
+ 1307 955
= 4267 217
imp 4266 4268
imp 424 4269
all 4270
all 4271
spec 1323 871 1324
spec 4272 54 4273
spec 4264 3215 4274
spec 4257 8 4275
mp 390 4276 482
= 3329 3214
+ 562 981
= 4279 3309
imp 4278 4280
imp 390 4281
= 3329 8
= 4279 419
imp 4283 4284
imp 390 4285
all 4286
= 4279 217
imp 4283 4288
imp 424 4289
all 4290
all 4291
spec 1354 54 1355
spec 4292 54 4293
spec 4287 3214 4294
spec 4282 20 4295
mp 390 4296 482
mp 4278 4297 3338
mp 4251 4277 4298
mp 4223 4249 4299
= 4166 3849
imp 2198 4301
imp 3848 4302
= 4179 11
imp 1027 4304
imp 3853 4305
all 4306
spec 3864 147 3865
spec 4307 3811 4308
spec 4303 2115 4309
mp 3846 4310 4031
mp 2197 4311 2272
subst 4220 4221 3217 4300 4312
refl 4209
law 4314
subst 4219 4209 3217 4313 4315
= 4210 3217
= 4158 3691
= 4217 3693
imp 1369 4319
imp 4318 4320
= 4177 8
+ 4177 1
= 4323 11
imp 1369 4324
imp 4322 4325
all 4326
= 4196 8
+ 4196 20
= 4329 11
imp 187 4330
imp 4328 4331
all 4332
all 4333
spec 194 4210 262
spec 4334 1 4335
spec 4327 3217 4336
spec 4321 1237 4337
= 4158 0
+ 54 4164
+ 54 4157
= 4341 0
= 4164 376
= 4157 0
= 4341 1028
imp 4344 4345
imp 1026 4346
= 4176 0
+ 54 4176
= 4349 11
imp 4348 4350
imp 1032 4351
all 4352
spec 1044 4164 1045
spec 4353 873 4354
spec 4347 376 4355
mp 1024 4356 1081
+ 3220 875
+ 1658 874
= 4359 375
+ 1663 881
= 4361 399
+ 3228 885
= 4363 404
imp 4362 4364
imp 390 4365
+ 1671 892
= 4367 8
+ 3236 896
= 4369 419
imp 4368 4370
imp 390 4371
all 4372
+ 1680 904
= 4374 8
+ 3244 908
= 4376 217
imp 4375 4377
imp 424 4378
all 4379
all 4380
spec 3261 874 3262
spec 4381 54 4382
spec 4373 375 4383
spec 4366 0 4384
mp 390 4385 482
+ 1712 939
= 4387 493
imp 2151 4388
imp 487 4389
+ 1719 947
= 4391 419
imp 2157 4392
imp 487 4393
all 4394
+ 1727 956
= 4396 217
imp 2164 4397
imp 506 4398
all 4399
all 4400
spec 3299 871 3300
spec 4401 54 4402
spec 4395 374 4403
spec 4390 8 4404
mp 487 4405 555
mp 2149 4406 2194
mp 4360 4386 4407
= 4157 3349
imp 1027 4409
imp 3348 4410
= 4176 11
imp 1033 4412
imp 3353 4413
all 4414
spec 3365 9 3366
spec 4415 3220 4416
spec 4411 875 4417
mp 3346 4418 3559
mp 1023 4419 1227
subst 4344 4358 376 4408 4420
mp 4343 4357 4421
subst 4342 3718 3217 3795 4422
spec 197 4164 262
subst 4339 4340 3217 4423 4424
mp 4317 4338 4425
mp 1365 4426 1930
subst 4218 3566 3217 3689 4427
subst 4218 3217 4209 4316 4428
mp 4215 4216 4429
intro 4430
mp 4175 4213 4431
+ 3143 0
= 4433 3154
imp 4434 83
all 4435
imp 4436 83
+ 3166 0
= 4438 3170
imp 4439 83
all 4440
imp 4441 83
+ 3170 8
= 4184 4443
imp 4444 83
all 4445
imp 4446 83
imp 166 4447
imp 4442 4448
+ 3188 0
= 4450 3358
imp 4451 83
all 4452
imp 4453 83
+ 3859 0
+ 3358 8
= 4455 4456
imp 4457 83
all 4458
imp 4459 83
imp 92 4460
imp 4454 4461
all 4462
+ 207 54
+ 4464 2452
+ 4465 0
= 4466 96
imp 4467 83
all 4468
imp 4469 83
+ 4465 20
+ 4471 0
= 4472 119
imp 4473 83
all 4474
imp 4475 83
imp 92 4476
imp 4470 4477
all 4478
all 4479
spec 128 3151 262
spec 4480 3203 4481
spec 4463 147 4482
spec 4449 9 4483
= 253 234
imp 4485 83
all 4486
imp 4487 83
= 4110 96
imp 4489 83
all 4490
imp 4491 83
+ 3165 0
= 4493 111
imp 4494 83
all 4495
imp 4496 83
= 4438 1993
imp 4498 83
all 4499
imp 4500 83
imp 2484 4501
imp 4497 4502
+ 3187 0
= 4504 207
imp 4505 83
all 4506
imp 4507 83
+ 3955 0
= 4509 2495
imp 4510 83
all 4511
imp 4512 83
imp 92 4513
imp 4508 4514
all 4515
+ 4464 0
= 4517 96
imp 4518 83
all 4519
imp 4520 83
+ 4464 20
+ 4522 0
= 4523 119
imp 4524 83
all 4525
imp 4526 83
imp 92 4527
imp 4521 4528
all 4529
all 4530
spec 128 234 262
spec 4531 20 4532
spec 4516 130 4533
spec 4503 250 4534
= 4493 8
imp 4536 83
all 4537
imp 4538 83
imp 3427 4539
spec 94 234 262
spec 4540 20 4541
mp 235 4542 262
mp 4492 4535 4543
= 130 250
spec 2524 250 2525
= 0 234
refl 250
law 4548
subst 4547 250 130 262 4549
mp 4545 4546 4550
mp 4488 4544 4551
mp 4437 4484 4552
mp 2047 4553 262
mp 4171 4432 4554
mp 4163 4165 4555
intro 4556
mp 2048 2050 4557
mp 166 4156 4558
intro 4559
intro 4560
gen 4561
gen 4562
gen 4563
spec 3142 20 4564
spec 3138 8 4565
spec 3133 0 4566
mp 235 4567 262
mp 251 4568 262
intro 4569
s 344
+ 4571 0
= 4572 9
imp 4573 83
all 4574
imp 4575 83
imp 3120 4576
imp 166 2565
all 4578
imp 182 2047
spec 180 147 262
spec 4580 9 4581
s 311
+ 4583 0
= 4584 311
imp 4585 83
all 4586
imp 4587 83
+ 0 9
spec 143 4589 262
+ 130 9
+ 4591 0
= 4592 311
imp 4593 83
all 4594
imp 4595 83
= 4584 4591
imp 4597 83
all 4598
imp 4599 83
s 303
+ 4601 0
+ 245 130
= 4602 4603
imp 4604 83
all 4605
imp 4606 83
+ 4603 0
= 4608 8
imp 4609 83
all 4610
imp 4611 83
= 4602 8
imp 4613 83
all 4614
imp 4615 83
imp 4612 4616
imp 4607 4617
s 324
+ 4619 0
= 4620 20
imp 4621 83
all 4622
imp 4623 83
= 4620 8
imp 4625 83
all 4626
imp 4627 83
imp 92 4628
imp 4624 4629
all 4630
+ 9 147
s 4589
spec 109 4633 262
spec 4631 4632 4634
spec 4618 4589 4635
+ 4633 1
= 4637 4632
spec 4598 1 262
+ 4583 1
= 4640 0
= 0 4591
= 4591 0
+ 2741 2975
+ 2740 2738
= 4645 2630
+ 2746 2979
= 4647 2645
imp 2149 4648
imp 487 4649
= 2150 8
= 4387 419
imp 4651 4652
imp 487 4653
all 4654
= 4391 217
imp 2157 4656
imp 506 4657
all 4658
all 4659
+ 1420 96
= 4661 8
+ 1727 520
= 4663 217
imp 4662 4664
imp 506 4665
all 4666
all 4667
all 4668
spec 536 2740 549
spec 4669 2738 4670
spec 4660 54 4671
spec 4655 2630 4672
spec 4650 0 4673
mp 487 4674 555
spec 2179 8 2191
mp 390 4676 482
mp 980 4677 1019
mp 4646 4675 4678
= 130 1658
+ 1658 0
= 4591 4681
imp 2198 4682
imp 4680 4683
= 245 8
= 4603 11
imp 1027 4686
imp 4685 4687
all 4688
= 228 8
+ 228 20
= 4691 11
imp 187 4692
imp 4690 4693
all 4694
all 4695
spec 194 9 262
spec 4696 147 4697
spec 4689 2741 4698
spec 4684 2975 4699
mp 2782 4700 2855
mp 3013 4701 3061
subst 4643 4644 2631 4679 4702
refl 4632
law 4704
subst 4642 4632 2631 4703 4705
= 4633 2631
= 4583 375
= 4640 2905
imp 1369 4709
imp 4708 4710
= 4601 8
+ 4601 1
= 4713 11
imp 1369 4714
imp 4712 4715
all 4716
= 4619 8
+ 4619 20
= 4719 11
imp 187 4720
imp 4718 4721
all 4722
all 4723
spec 194 4633 262
spec 4724 1 4725
spec 4717 2631 4726
spec 4711 2864 4727
= 4583 0
+ 54 4589
+ 54 311
= 4731 0
= 4589 2930
= 311 0
= 4731 2784
imp 4734 4735
imp 1049 4736
+ 54 303
= 4738 11
imp 1657 4739
imp 1032 4740
all 4741
spec 1044 4589 1045
spec 4742 2739 4743
spec 4737 2930 4744
mp 2783 4745 2794
+ 2635 2741
+ 2634 2740
= 4748 2740
+ 2642 2746
= 4750 2932
imp 1709 4751
imp 390 4752
= 1710 8
= 1713 419
imp 4754 4755
imp 390 4756
all 4757
= 1720 217
imp 1718 4759
imp 424 4760
all 4761
all 4762
spec 2674 2740 2675
spec 4763 54 4764
spec 4758 2740 4765
spec 4753 0 4766
mp 390 4767 482
spec 1753 8 1774
mp 487 4769 555
mp 487 4770 555
mp 4749 4768 4771
= 311 2704
imp 1027 4773
imp 2703 4774
= 303 11
imp 1033 4776
imp 40 4777
all 4778
spec 193 9 2712
spec 4779 2635 4780
spec 4775 2741 4781
mp 2702 4782 2736
mp 2782 4783 2855
subst 4734 4747 2930 4772 4784
mp 4733 4746 4785
subst 4732 2931 2631 2959 4786
spec 197 4589 262
subst 4729 4730 2631 4787 4788
mp 4707 4728 4789
mp 2902 4790 3073
subst 4641 2865 2631 2901 4791
subst 4641 2631 4632 4706 4792
mp 4638 4639 4793
intro 4794
mp 4600 4636 4795
= 253 20
imp 4797 83
all 4798
imp 4799 83
= 4608 21
imp 4801 83
all 4802
imp 4803 83
imp 166 4804
imp 4800 4805
+ 4691 0
= 4807 119
imp 4808 83
all 4809
imp 4810 83
imp 92 4811
imp 233 4812
all 4813
= 3116 96
imp 4815 83
all 4816
imp 4817 83
+ 344 20
+ 4819 0
= 4820 119
imp 4821 83
all 4822
imp 4823 83
imp 92 4824
imp 4818 4825
all 4826
all 4827
spec 128 9 262
spec 4828 0 4829
spec 4814 147 4830
spec 4806 9 4831
mp 166 4832 262
mp 2047 4833 262
mp 4596 4796 4834
mp 4588 4590 4835
intro 4836
mp 2048 4582 4837
intro 4838
gen 4839
gen 4840
spec 4579 96 4841
spec 4577 20 4842
mp 233 4843 262
mp 249 262 4844
mp 251 4570 4845
intro 4846
mp 233 262 262
mp 235 4847 4848
mp 261 262 4849
intro 4850
mp 260 3128 4851
intro 4852
dne 4853
intro 4854
imp 259 83
imp 252 4856
mp 259 262 262
intro 4858
intro 4859
mp 4857 262 4860
intro 4861
dne 4862
mp 259 4855 4863
intro 4864
mp 252 262 262
intro 4866
intro 4867
mp 4857 262 4868
intro 4869
dne 4870
mp 252 4865 4871
intro 4872
imp 242 83
imp 236 4874
mp 242 262 262
intro 4876
intro 4877
mp 4875 262 4878
intro 4879
dne 4880
mp 242 4873 4881
intro 4882
mp 236 262 262
intro 4884
intro 4885
mp 4875 262 4886
intro 4887
dne 4888
mp 236 4883 4889
intro 4890
intro 4891
gen 4892
gen 4893
gen 4894
gen 4895
intro 4896
v n7
* 4898 8
+ 4899 207
* 206 8
+ 4901 111
+ 4900 4902
= 4903 0
* 208 0
+ 4905 210
+ 4898 206
* 4907 8
+ 207 111
+ 4908 4909
= 4910 0
+ 70 210
* 96 8
+ 4913 4909
+ 4913 0
= 4914 4915
refl 4912
law 4917
subst 4916 210 8 262 4918
+ 64 4909
= 4910 4920
refl 4906
law 4922
subst 4921 208 20 262 4923
subst 4911 4912 217 4919 4924
* 0 207
* 0 206
+ 96 111
+ 4927 4928
+ 4926 4929
= 0 4910
+ 4926 4927
+ 4932 4928
* 8 206
* 8 4898
+ 4934 4935
+ 4936 0
+ 4935 0
+ 4934 4938
= 4937 4939
* 20 4898
+ 4941 8
+ 4942 0
+ 4941 11
= 4943 4944
all 4945
spec 26 4926 262
spec 4946 4927 4947
spec 4940 4928 4948
+ 4932 210
+ 4936 4909
= 4951 4937
+ 0 207
= 1987 4953
spec 18 111 262
spec 4954 96 4955
refl 4950
law 4957
subst 4952 210 4928 4956 4958
+ 0 4909
= 4910 4960
= 4908 0
+ 207 206
* 4963 0
+ 206 4898
* 4965 8
= 4966 0
+ 214 212
+ 4901 4899
= 4969 0
+ 4926 212
+ 4934 4899
+ 4934 0
= 4972 4973
* 4898 0
* 0 4898
= 4975 4976
spec 66 206 262
spec 4977 0 4978
refl 4971
law 4980
subst 4974 212 4927 4979 4981
+ 0 4899
= 4969 4983
= 212 4927
spec 66 207 262
spec 4985 0 4986
refl 4968
law 4988
subst 4984 214 4926 4987 4989
subst 4970 4971 4932 4982 4990
* 4965 0
+ 212 4975
= 4992 4993
+ 4898 8
* 4995 0
+ 4975 59
= 4996 4997
all 4998
spec 80 207 262
spec 4999 206 5000
spec 4994 0 5001
subst 4967 4968 4932 4991 5002
= 4908 64
+ 4898 0
+ 0 4898
= 5005 5006
spec 18 206 262
spec 5007 207 5008
refl 4905
law 5010
subst 5004 208 4963 5009 5011
subst 4962 4964 4932 5003 5012
subst 4961 4905 4932 5013 4923
subst 4911 4950 4933 4959 5014
subst 4911 4933 4930 4949 5015
subst 4931 4906 4930 5016 4923
+ 4927 111
+ 4926 96
+ 5018 5019
+ 4935 207
+ 4934 111
+ 5021 5022
= 5023 0
+ 4926 4928
+ 4927 5025
+ 4935 4973
= 5027 4939
v n8
* 20 5029
+ 5030 11
+ 5030 0
+ 8 5032
= 5031 5033
all 5034
spec 37 4927 262
spec 5035 4926 5036
spec 5028 4928 5037
+ 111 5019
+ 4927 5039
+ 207 5022
+ 4935 5041
= 5042 4938
= 5041 0
+ 4926 210
+ 4934 4909
= 5046 4973
refl 5045
law 5048
subst 5047 210 4928 4956 5049
+ 207 4973
+ 4934 1987
= 5051 5052
+ 206 11
+ 8 2001
= 5054 5055
all 5056
spec 37 111 262
spec 5057 4926 5058
spec 5053 96 5059
subst 5044 5045 5025 5050 5060
refl 5040
law 5062
subst 5043 5039 5025 5061 5063
+ 5021 0
+ 4935 1987
= 5065 5066
+ 5030 8
+ 5068 0
= 5069 5031
all 5070
spec 26 4927 262
spec 5071 111 5072
spec 5067 5019 5073
subst 5024 5040 5026 5064 5074
subst 5024 5026 4930 5038 5075
+ 5018 215
+ 5021 4902
= 5078 5065
+ 0 111
= 4902 5080
refl 215
law 5082
subst 5081 214 4926 4987 5083
refl 5077
law 5085
subst 5079 215 5019 5084 5086
+ 0 4902
= 4903 5088
= 4900 4953
refl 213
law 5091
subst 5090 212 4927 4979 5092
refl 216
law 5094
subst 5089 213 5018 5093 5095
subst 4904 5077 5020 5087 5096
subst 4904 5020 4930 5076 5097
subst 4904 4930 4906 5017 5098
subst 4904 4906 217 4925 5099
intro 5100
intro 5101
gen 5102
gen 5103
gen 5104
gen 5105
gen 5106
gen 5107
gen 5108
mp 227 4897 5109
intro 5110
+ 394 8
= 0 5112
= 5112 0
spec 6 0 262
= 5112 16
refl 200
law 5117
subst 5116 199 1 838 5118
subst 5114 5 0 5115 5119
subst 5113 200 0 5120 5118
subst 187 0 200 5121 262
intro 5122
gen 5123
gen 5124
gen 5125
mp 205 5111 5126
intro 5127
spec 18 0 262
spec 17 54 5129
s 2
s 1197
= 5132 147
refl 5131
law 5134
subst 5133 2 0 826 5135
addS 0 1
law 5137
subst 3423 5131 147 5136 5138
subst 4547 250 147 5139 4549
subst 2198 250 196 5130 5140
gen 5141
mp 198 5128 5142
intro 5143
= 210 0
+ 8 20
+ 20 96
= 5147 28
refl 5146
law 5149
subst 5148 20 0 262 5150
+ 0 96
= 210 5152
refl 188
law 5154
subst 5153 96 8 262 5155
subst 5145 5146 11 5151 5156
intro 5157
intro 5158
gen 5159
gen 5160
gen 5161
gen 5162
mp 195 5144 5163
intro 5164
imp 158 83
spec 180 0 262
spec 179 8 5167
mp 5166 5168 262
mp 166 262 5169
intro 5170
dne 5171
intro 5172
gen 5173
gen 5174
mp 185 5165 5175
intro 5176
imp 2527 83
spec 169 0 262
spec 168 8 5179
imp 105 83
= 11 96
imp 5182 83
all 5183
imp 5184 83
imp 5181 5185
spec 160 8 262
spec 5186 0 5187
mp 154 5188 262
mp 158 5180 5189
spec 2519 0 2520
subst 2527 0 8 262 2529
mp 88 5191 5192
mp 92 262 5193
intro 5194
mp 5178 5190 5195
intro 5196
gen 5197
gen 5198
mp 181 5177 5199
intro 5200
= 131 20
imp 5202 83
all 5203
imp 5204 83
spec 143 8 262
imp 92 2476
imp 4800 5207
= 229 20
imp 5209 83
all 5210
imp 5211 83
imp 92 2484
imp 5212 5213
all 5214
spec 109 9 262
spec 5215 0 5216
spec 5208 8 5217
imp 187 83
imp 5219 2476
imp 105 5220
spec 169 8 262
spec 5221 0 5222
mp 92 5223 262
mp 162 5224 262
mp 166 5218 5225
mp 158 5226 262
mp 5205 5206 5227
intro 5228
dne 5229
intro 5230
intro 5231
gen 5232
gen 5233
mp 174 5201 5234
intro 5235
spec 152 0 262
mp 146 5237 262
spec 231 0 262
+ 228 8
= 5240 0
= 0 96
= 0 117
refl 119
law 5244
subst 5243 119 20 262 5245
refl 20
law 5247
subst 5242 20 119 5246 5248
= 5240 112
subst 2027 8 147 262 2029
+ 54 5152
+ 96 147
+ 111 9
= 0 5254
= 5254 0
+ 96 196
+ 111 1083
= 5258 0
+ 54 97
+ 54 1993
= 5261 196
= 112 5080
spec 18 96 262
spec 5263 0 5264
refl 5260
law 5266
subst 5262 97 5152 5265 5267
+ 111 196
+ 54 112
= 5269 5270
+ 207 11
+ 8 1987
= 5272 5273
all 5274
spec 37 96 262
spec 5275 54 5276
spec 5271 0 5277
subst 5259 5260 5252 5268 5278
= 5254 112
refl 5253
law 5281
subst 5280 147 196 5141 5282
subst 5256 5257 5252 5279 5283
subst 5255 5253 5252 5284 5282
+ 996 0
+ 1888 8
= 5287 0
+ 1888 0
= 5289 5270
+ 1083 0
+ 54 11
= 5291 5292
all 5293
spec 26 54 262
spec 5294 96 5295
spec 5290 0 5296
subst 5288 5260 5252 5268 5297
= 5240 16
spec 5263 54 5264
= 0 3187
= 3187 0
+ 96 1
s 5303
+ 111 1
s 5305
= 5306 147
add0 96
law 5308
refl 5304
law 5310
subst 5307 5303 96 5309 5311
addS 96 1
law 5313
subst 5302 5304 245 5312 5314
refl 3165
law 5316
subst 5301 3165 245 5315 5317
subst 1786 3165 996 5300 5318
refl 253
law 5320
subst 5299 245 996 5319 5321
subst 5241 5286 5252 5298 5322
subst 5241 5252 5253 5285 5323
subst 5250 147 8 5251 5324
subst 5241 119 20 5249 5325
mp 4797 5239 5326
intro 5327
mp 233 262 5328
intro 5329
gen 5330
mp 150 5238 5331
intro 5332
dne 5333
mp 4800 262 5334
intro 5335
= 96 97
subst 2527 0 1 262 2529
= 0 5303
refl 789
law 5340
subst 5339 789 20 791 5341
subst 5337 1 0 5338 5342
subst 1179 28 8 262 5343
mp 40 262 5344
intro 5345
dne 5346
mp 4800 262 5347
intro 5348
mp 146 5336 5349
intro 5350
dne 5351
mp 4800 262 5352
intro 5353
gen 5354
mp 91 262 5355
intro 5356
dne 5357
intro 5358
intro 5359
gen 5360
gen 5361
mp 170 5236 5362
intro 5363
imp 182 279
all 5365
imp 160 5366
all 5367
imp 86 83
= 11 1
imp 5370 83
all 5371
imp 5372 83
imp 5369 5373
all 5374
ind 160
spec 86 0 262
mp 86 262 5377
intro 5378
dne 5379
intro 5380
gen 5381
mp 5375 5376 5382
= 28 245
imp 5384 83
all 5385
imp 5386 83
= 11 228
imp 5388 83
all 5389
imp 5390 83
spec 137 0 262
spec 136 20 5392
imp 2023 83
= 11 111
imp 5395 83
all 5396
imp 5397 83
imp 5394 5398
spec 5399 0 262
= 229 9
imp 5401 83
all 5402
imp 5403 83
imp 2023 5404
spec 137 20 262
spec 5405 0 5406
mp 105 5407 262
subst 2484 147 8 5251 5408
mp 4800 262 5409
intro 5410
mp 5181 5400 5411
mp 5185 5393 5412
subst 5391 147 8 5251 5413
mp 5387 262 5414
intro 5415
gen 5416
mp 150 5238 5417
intro 5418
dne 5419
mp 279 262 5420
intro 5421
spec 86 9 262
subst 299 1 0 5338 5423
mp 279 262 5424
intro 5425
mp 146 5422 5426
intro 5427
dne 5428
intro 5429
gen 5430
intro 5431
gen 5432
mp 5368 5383 5433
mp 161 5364 5434
intro 5435
= 147 1
imp 5437 83
= 9 147
imp 5439 83
all 5440
imp 5441 83
imp 5438 5442
imp 152 5443
all 5444
imp 1921 83
= 1 147
imp 5447 83
all 5448
imp 5449 83
imp 5446 5450
ind 152
mp 1921 262 1927
intro 5453
dne 5454
intro 5455
mp 5451 5452 5456
= 147 147
spec 5440 0 262
refl 147
law 5460
mp 5458 5459 5461
intro 5462
intro 5463
intro 5464
gen 5465
mp 5445 5457 5466
mp 153 5436 5467
intro 5468
nz 0
law 5470
= 2575 1197
= 4589 2
= 9 1
imp 5473 5474
+ 0 130
= 5476 16
= 130 8
imp 5477 5478
all 5479
spec 49 147 262
spec 5480 1 5481
spec 5475 8 5482
+ 130 8
= 5484 0
= 0 789
refl 1197
law 5487
subst 5486 1197 8 1199 5488
subst 5485 8 1197 5489 262
+ 54 16
= 0 5484
+ 1039 8
= 5493 0
+ 54 21
= 5495 196
= 28 45
spec 18 8 262
spec 5497 0 5498
refl 5292
law 5500
subst 5496 11 16 5499 5501
+ 1039 0
+ 54 28
= 5503 5504
spec 5294 8 5295
spec 5505 0 5506
subst 5494 5292 5491 5502 5507
= 5484 16
spec 5497 54 5498
s 789
= 5511 147
refl 5132
law 5513
subst 5512 1197 8 1199 5514
addS 8 1
law 5516
subst 3427 5132 9 5515 5517
subst 4139 234 9 5518 4141
subst 1027 234 1083 5510 5519
refl 10
law 5521
subst 5509 9 1083 5520 5522
subst 5485 5291 5491 5508 5523
subst 5492 10 5491 5524 5522
+ 8 196
+ 20 1083
= 5527 0
+ 20 196
= 5529 5504
+ 96 11
+ 8 97
= 5531 5532
all 5533
spec 37 8 262
spec 5534 54 5535
spec 5530 0 5536
subst 5528 5292 5491 5502 5537
= 2568 28
refl 2575
law 5540
subst 5539 147 196 5141 5541
subst 2961 5526 5491 5538 5542
subst 2961 5491 10 5525 5543
subst 2961 10 1197 5490 5544
mp 5472 5483 5545
mp 5437 5471 5546
mp 83 262 5547
intro 5548
gen 5549
mp 141 262 5550
intro 5551
dne 5552
intro 5553
gen 5554
mp 144 5469 5555
intro 5556
= 253 130
imp 5558 83
all 5559
imp 5560 83
spec 5559 0 262
+ 245 8
= 5563 147
= 0 119
refl 28
law 5566
subst 5565 28 8 262 5567
subst 2027 8 28 5568 2029
= 5563 0
+ 54 45
s 28
s 119
= 0 5573
= 5573 0
+ 45 54
+ 8 96
+ 5577 54
= 5578 0
+ 0 1039
= 5526 5292
spec 37 0 262
spec 36 54 5582
spec 5581 20 5583
+ 0 3129
+ 8 3165
= 5586 11
= 97 5152
spec 18 20 262
spec 5588 54 5589
refl 5585
law 5591
subst 5587 3129 1039 5590 5592
+ 5577 0
= 5594 5532
spec 26 0 262
spec 25 20 5596
spec 5595 54 5597
subst 5579 5585 5580 5593 5598
subst 5579 5580 5571 5584 5599
s 45
= 0 5578
+ 45 1
s 5603
+ 5577 1
s 5605
= 5606 147
add0 45
law 5608
refl 5604
law 5610
subst 5607 5603 45 5609 5611
addS 45 1
law 5613
subst 5579 5604 5601 5612 5614
refl 5576
law 5616
subst 5602 5576 5601 5615 5617
= 5573 147
spec 5588 0 5589
refl 5572
law 5621
subst 5619 28 45 5620 5622
subst 5575 5601 5576 5618 5623
subst 5575 5576 5571 5600 5624
subst 5574 5572 5571 5625 5622
+ 996 8
= 5627 0
+ 54 119
= 5629 196
refl 5504
law 5631
subst 5630 28 45 5620 5632
= 5286 5260
spec 5294 20 5295
spec 5634 0 5635
subst 5628 5504 5571 5633 5636
= 5563 16
= 0 3165
= 3165 0
= 5304 147
refl 5511
law 5642
subst 5641 789 20 791 5643
addS 20 1
law 5645
subst 5640 5511 130 5644 5646
refl 3129
law 5648
subst 5639 3129 130 5647 5649
subst 1033 3129 1039 5590 5650
refl 131
law 5652
subst 5638 130 1039 5651 5653
subst 5570 5503 5571 5637 5654
subst 5570 5571 5572 5626 5655
subst 5564 28 8 5569 5656
mp 132 5562 5657
intro 5658
mp 5561 262 5659
intro 5660
gen 5661
mp 91 262 5662
intro 5663
dne 5664
intro 5665
gen 5666
gen 5667
mp 138 5557 5668
intro 5669
= 1953 117
imp 5671 83
all 5672
imp 5673 83
= 1968 610
imp 5675 83
all 5676
imp 5677 83
+ 610 11
= 5679 117
spec 5676 11 262
+ 1967 21
= 5682 5152
= 0 207
= 0 2006
refl 2495
law 5686
subst 5685 2495 111 262 5687
refl 111
law 5689
subst 5684 111 2495 5688 5690
= 5682 2007
= 0 1993
refl 97
law 5694
subst 5693 97 20 262 5695
subst 5242 20 97 5696 5248
= 5682 0
+ 96 207
+ 8 5699
+ 0 5700
+ 2495 97
+ 2006 1993
= 0 5703
= 5703 0
+ 8 207
+ 5706 5152
+ 20 206
+ 8 111
+ 5708 5709
= 5710 0
+ 0 5699
+ 8 5712
spec 5534 0 5535
spec 35 5699 5714
+ 207 5152
+ 8 5716
+ 206 5709
+ 20 5718
= 5719 28
= 5718 0
+ 0 610
+ 8 1967
= 5723 11
+ 0 206
= 2001 5725
spec 18 207 262
spec 5726 96 5727
refl 5722
law 5729
subst 5724 610 5699 5728 5730
+ 4898 11
+ 8 5005
= 5732 5733
all 5734
spec 37 207 262
spec 5735 0 5736
spec 5056 96 5737
subst 5721 5722 5712 5731 5738
refl 5717
law 5740
subst 5720 5716 5712 5739 5741
+ 5708 0
+ 20 2001
= 5743 5744
= 1937 5531
all 5746
spec 26 8 262
spec 5747 207 5748
spec 5745 5152 5749
subst 5711 5717 5713 5742 5750
subst 5711 5713 5701 5715 5751
+ 5706 97
+ 5708 1993
= 5754 5743
refl 5753
law 5756
subst 5755 97 5152 5265 5757
+ 0 1993
= 5703 5759
spec 5726 8 5727
refl 5702
law 5762
subst 5760 2495 5706 5761 5763
subst 5705 5753 5707 5758 5764
subst 5705 5707 5701 5752 5765
subst 5704 5702 5701 5766 5763
+ 5699 16
+ 111 206
+ 5769 5146
= 5770 0
+ 0 5706
+ 96 5772
+ 8 5708
+ 111 5774
= 5775 0
+ 96 5706
+ 0 5777
+ 111 5708
+ 8 5779
= 5780 11
+ 111 28
+ 20 112
= 5782 5783
spec 5275 8 5276
spec 5784 207 5785
refl 5778
law 5787
subst 5781 5777 5700 5786 5788
+ 111 11
+ 8 112
= 5790 5791
spec 5275 0 5276
spec 5792 5706 5793
subst 5776 5778 5701 5789 5794
+ 207 16
+ 96 5796
+ 206 5146
+ 111 5798
= 5799 112
= 5798 0
+ 0 2495
+ 8 2006
= 5803 11
refl 5802
law 5805
subst 5804 2495 5706 5761 5806
spec 5056 8 5737
subst 5801 5802 5772 5807 5808
refl 5797
law 5810
subst 5800 5796 5772 5809 5811
+ 5769 0
+ 111 2001
= 5813 5814
+ 2495 0
= 5816 5272
all 5817
spec 26 96 262
spec 5818 207 5819
spec 5815 16 5820
subst 5771 5797 5773 5812 5821
subst 5771 5773 5701 5795 5822
+ 5699 11
+ 5769 21
= 5825 5813
refl 5824
law 5827
subst 5826 11 16 5499 5828
+ 0 21
= 5682 5830
refl 5679
law 5832
subst 5831 610 5699 5728 5833
subst 5698 5824 5768 5829 5834
subst 5698 5768 5701 5823 5835
subst 5698 5701 5702 5767 5836
subst 5692 97 20 5697 5837
subst 5683 2495 111 5691 5838
mp 5680 5681 5839
intro 5840
mp 5678 262 5841
intro 5842
gen 5843
mp 100 262 5844
intro 5845
dne 5846
mp 5674 262 5847
intro 5848
gen 5849
mp 115 262 5850
intro 5851
dne 5852
intro 5853
intro 5854
gen 5855
gen 5856
gen 5857
gen 5858
mp 129 5670 5859
intro 5860
= 112 20
imp 5862 83
all 5863
imp 5864 83
= 5790 20
spec 2504 11 262
+ 207 21
= 5868 0
= 5868 16
= 0 111
= 0 767
refl 1993
law 5873
subst 5872 1993 96 262 5874
refl 96
law 5876
subst 5871 96 1993 5875 5877
+ 0 5709
+ 1993 0
+ 767 8
= 0 5881
= 5881 0
+ 5709 0
+ 20 207
+ 5885 8
= 5886 0
+ 8 5080
spec 35 111 5714
+ 20 2495
= 5890 28
spec 4954 0 4955
refl 5791
law 5893
subst 5891 112 5080 5892 5894
+ 5885 0
+ 20 1987
= 5896 5897
spec 5747 111 5748
spec 5898 0 5899
subst 5887 5791 5888 5895 5900
subst 5887 5888 5879 5889 5901
= 5881 16
spec 4954 8 4955
refl 5880
law 5905
subst 5903 1993 5709 5904 5906
subst 5883 5884 5879 5902 5907
subst 5882 5880 5879 5908 5906
+ 111 16
+ 207 5146
= 5911 0
+ 8 767
= 5913 11
refl 5759
law 5915
subst 5914 1993 5709 5904 5916
spec 5057 0 5058
spec 5274 8 5918
subst 5912 5759 5879 5917 5919
= 5868 1987
refl 5790
law 5922
subst 5921 11 16 5499 5923
subst 5869 5910 5879 5920 5924
subst 5869 5879 5880 5909 5925
subst 5870 1993 96 5878 5926
subst 5869 97 20 5697 5927
mp 5866 5867 5928
intro 5929
mp 2506 262 5930
intro 5931
gen 5932
mp 100 262 5933
intro 5934
dne 5935
mp 5865 262 5936
intro 5937
gen 5938
mp 100 262 5939
intro 5940
dne 5941
intro 5942
intro 5943
gen 5944
gen 5945
gen 5946
mp 110 5861 5947
intro 5948
= 1197 0
spec 90 1 262
= 789 0
subst 5952 8 0 262 1199
mp 5950 5951 5953
intro 5954
intro 5955
gen 5956
gen 5957
mp 95 5949 5958
intro 5959
spec 84 0 262
mp 6 5961 5115
intro 5962
gen 5963
mp 87 5960 5964
intro 5965
* 188 8
= 5967 0
* 0 21
* 8 188
= 5970 0
* 0 20
+ 5972 64
* 8 96
* 8 20
+ 5974 5975
= 5976 0
+ 70 64
+ 4913 5975
= 5979 4915
spec 66 0 262
spec 65 8 5981
refl 5978
law 5983
subst 5980 64 59 5982 5984
+ 0 5975
= 5976 5986
spec 65 20 5981
refl 5973
law 5989
subst 5987 5972 70 5988 5990
subst 5977 5978 77 5985 5991
* 8 97
+ 5974 59
= 5993 5994
spec 74 0 262
spec 73 20 5996
spec 5995 8 5997
subst 5971 5973 77 5992 5998
* 188 0
* 0 188
= 6000 6001
spec 66 21 262
spec 6002 0 6003
subst 5968 5969 77 5999 6004
gen 6005
gen 6006
gen 6007
mp 81 5966 6008
intro 6009
* 20 2575
* 20 147
+ 69 6012
= 6011 6013
imp 72 6014
all 6015
* 8 2
* 8 1
+ 59 6018
= 6017 6019
ind 72
* 20 1197
= 6022 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 6026 6027
* 20 1
= 0 6029
mul0 8
law 6031
refl 6018
law 6033
subst 6030 6018 1 6032 6034
refl 6025
law 6036
subst 6028 1 6018 6035 6037
= 0 6026
add0 59
law 6040
subst 6039 6025 59 6041 6037
subst 6024 6025 6019 6038 6042
= 6022 70
refl 6017
law 6045
subst 6044 2 0 826 6046
subst 6023 59 6019 6043 6047
mp 6020 6021 6048
* 96 2568
= 6050 0
* 20 12
s 21
* 96 6053
= 6054 0
+ 68 20
* 96 21
+ 6057 96
= 6058 0
+ 71 20
* 96 20
+ 6061 4913
+ 6062 96
= 6063 0
+ 70 20
+ 69 6065
+ 4913 96
+ 6061 6067
+ 6061 0
= 6068 6069
* 96 9
= 0 6071
mulS 20 0
law 6073
refl 6012
law 6075
subst 6072 6012 6065 6074 6076
refl 6066
law 6078
subst 6070 6065 6012 6077 6079
+ 6062 0
+ 6061 4915
= 6081 6082
* 111 96
+ 6084 8
+ 6085 0
+ 6084 11
= 6086 6087
all 6088
spec 26 69 262
spec 6089 70 6090
spec 6083 20 6091
subst 6064 6066 6013 6080 6092
= 6058 5152
refl 6056
law 6095
subst 6094 68 71 262 6096
subst 6059 6060 6013 6093 6097
mulS 20 11
law 6099
subst 6055 6056 6013 6098 6100
* 96 0
= 6050 6102
addS 8 0
law 6104
refl 6011
law 6106
subst 6103 2575 12 6105 6107
subst 6051 6052 6013 6101 6108
intro 6109
gen 6110
mp 6016 6049 6111
gen 6112
gen 6113
mp 75 6010 6114
intro 6115
* 8 147
* 147 8
= 6117 6118
imp 65 6119
all 6120
* 0 1
= 6122 51
ind 65
= 6018 0
= 0 379
refl 51
law 6127
subst 6126 51 1 814 6128
mul0 0
law 6130
subst 6125 1 51 6129 6131
mp 6123 6124 6132
* 20 9
= 6134 0
+ 59 8
+ 69 20
= 6137 0
+ 64 8
* 9 20
= 0 6140
spec 62 0 262
spec 61 8 6142
refl 6118
law 6144
subst 6141 6118 6139 6143 6145
= 6137 45
refl 6136
law 6148
subst 6147 59 64 262 6149
subst 6138 6139 6118 6146 6150
mulS 8 0
law 6152
subst 6135 6136 6118 6151 6153
intro 6154
gen 6155
mp 6121 6133 6156
gen 6157
mp 67 6116 6158
intro 6159
* 9 147
+ 6117 147
= 6161 6162
imp 61 6163
all 6164
* 147 1
+ 6122 1
= 6166 6167
ind 61
* 9 1
= 6170 0
+ 6018 1
= 0 6172
add0 6122
law 6174
refl 6167
law 6176
subst 6173 6167 6122 6175 6177
= 0 6018
refl 6122
law 6180
subst 6179 6122 1 6131 6181
subst 1369 6122 6167 6178 6182
mul0 147
law 6184
subst 6171 1 6167 6183 6185
mp 6168 6169 6186
* 130 9
= 6188 0
+ 58 9
* 130 8
+ 6191 130
= 6192 0
+ 60 9
+ 69 8
+ 6195 130
= 6196 0
+ 60 8
s 6198
+ 6195 20
s 6200
= 6201 0
+ 6136 0
s 6203
+ 6137 8
s 6205
= 6206 0
+ 6136 147
+ 6137 9
= 6209 4589
= 0 6134
refl 6117
law 6212
subst 6211 6117 6136 6153 6213
refl 6208
law 6215
subst 6210 6136 6117 6214 6216
= 0 6209
addS 6136 0
law 6219
subst 6218 6208 6204 6220 6216
subst 6207 6208 6162 6217 6221
= 6201 147
+ 6195 0
+ 6027 8
= 6224 6225
+ 6061 8
+ 6227 0
+ 6069 8
= 6228 6229
all 6230
spec 32 59 262
spec 6231 0 6232
spec 6226 8 6233
refl 6199
law 6235
subst 6223 6198 6203 6234 6236
subst 6202 6204 6162 6222 6237
addS 60 8
law 6239
subst 6197 6199 6162 6238 6240
= 6192 5476
refl 6190
law 6243
subst 6242 58 60 262 6244
subst 6193 6194 6162 6241 6245
mulS 9 0
law 6247
subst 6189 6190 6162 6246 6248
intro 6249
gen 6250
mp 6165 6187 6251
gen 6252
mp 63 6160 6253
intro 6254
* 54 147
= 6256 147
imp 56 6257
all 6258
* 54 1
= 6260 1
ind 56
mul0 54
law 6263
mp 6261 6262 6264
* 54 9
= 6266 0
= 2740 0
s 559
s 2796
= 6270 0
s 55
s 371
= 6273 147
refl 6272
law 6275
subst 6274 55 0 262 6276
= 6270 147
add0 55
law 6279
refl 6269
law 6281
subst 6278 559 55 6280 6282
subst 6271 6272 147 6277 6283
addS 55 1
law 6285
subst 6268 6269 147 6284 6286
mulS 54 0
law 6288
subst 6267 1475 147 6287 6289
intro 6290
gen 6291
mp 6259 6265 6292
mp 57 6255 6293
intro 6294
* 1 147
= 6296 1
imp 52 6297
all 6298
* 1 1
= 6300 1
ind 52
mul0 1
law 6303
mp 6301 6302 6304
* 1 9
= 6306 0
= 2634 0
add0 51
law 6309
subst 6308 51 1 262 6310
mulS 1 0
law 6312
subst 6307 730 1 6311 6313
intro 6314
gen 6315
mp 6299 6305 6316
mp 53 6295 6317
intro 6318
= 97 28
= 96 20
imp 6320 6321
= 112 11
imp 6323 761
all 6324
spec 43 20 262
spec 6325 8 6326
spec 6322 0 6327
= 5577 0
spec 17 8 5129
subst 6329 16 11 6330 262
subst 622 45 11 6331 5620
mp 39 6328 6332
intro 6333
gen 6334
gen 6335
gen 6336
mp 50 6319 6337
intro 6338
+ 20 147
= 6340 2575
imp 6341 40
imp 41 6342
all 6343
= 1197 2
imp 6345 88
ind 41
subst 5952 2 0 826 262
subst 187 1197 0 6348 5489
intro 6349
mp 6346 6347 6350
= 5572 12
inj 28 11
law 6353
+ 96 9
= 6355 0
subst 6356 2575 12 6105 262
= 0 6355
addS 20 0
law 6359
refl 6340
law 6361
subst 6358 6340 5572 6360 6362
subst 5575 6340 12 6357 6363
mp 6352 6354 6364
mp 39 262 6365
intro 6366
intro 6367
gen 6368
mp 6344 6351 6369
gen 6370
gen 6371
mp 44 6339 6372
intro 6373
+ 96 21
= 6375 0
+ 188 8
= 6377 0
+ 5146 0
+ 5147 0
+ 20 97
= 6380 6381
spec 5747 20 5748
spec 6382 0 6383
= 6377 16
spec 5588 8 5589
refl 22
law 6387
subst 6385 21 5146 6386 6388
subst 6378 6379 34 6384 6389
= 0 6377
+ 96 28
= 3086 6392
= 5880 5790
all 6394
spec 26 20 262
spec 6395 8 6396
spec 6393 0 6397
subst 6391 22 23 6398 6388
subst 6376 22 34 6390 6399
gen 6400
gen 6401
gen 6402
mp 38 6374 6403
intro 6404
+ 20 16
+ 119 20
= 0 6407
spec 6395 0 6396
spec 5746 8 6409
refl 29
law 6411
subst 6408 29 6406 6410 6412
= 6375 97
refl 23
law 6415
subst 6414 11 16 5499 6416
subst 6376 6406 29 6413 6417
subst 6378 23 29 6418 6398
gen 6419
gen 6420
gen 6421
mp 33 6405 6422
intro 6423
+ 21 147
+ 20 2575
= 6425 6426
imp 24 6427
all 6428
+ 11 1
+ 8 2
= 6430 6431
ind 24
+ 21 1
= 6434 0
= 21 28
= 0 1197
refl 2
law 6438
subst 6437 2 0 826 6439
refl 11
law 6441
subst 6436 0 2 6440 6442
add0 11
law 6444
subst 6435 11 6431 6443 6445
mp 6432 6433 6446
+ 188 9
= 6448 0
s 22
s 6377
= 6451 0
s 23
s 6375
= 6454 0
+ 20 12
+ 96 6053
= 6457 97
= 0 2568
subst 6459 2575 12 6105 5541
refl 6456
law 6461
subst 6458 12 2575 6460 6462
= 0 6457
addS 20 11
law 6465
subst 6464 6456 6453 6466 6462
subst 6455 6456 6426 6463 6467
= 6451 147
refl 6450
law 6470
subst 6469 22 23 262 6471
subst 6452 6453 6426 6468 6472
addS 21 0
law 6474
subst 6449 6450 6426 6473 6475
intro 6476
gen 6477
mp 6429 6447 6478
gen 6479
gen 6480
mp 27 6424 6481
intro 6482
+ 147 8
= 2575 6484
imp 17 6485
all 6486
= 2 5
ind 17
= 0 1191
refl 5
law 6491
subst 6490 5 0 5115 6492
subst 5950 0 5 6493 826
mp 6488 6489 6494
= 6053 0
s 16
+ 9 20
= 0 6498
spec 14 0 262
spec 13 8 6500
refl 6484
law 6502
subst 6499 6484 6497 6501 6503
= 6053 147
refl 12
law 6506
subst 6505 11 16 262 6507
subst 6496 6497 6484 6504 6508
subst 2961 12 6484 6509 6105
intro 6510
gen 6511
mp 6487 6495 6512
gen 6513
mp 19 6483 6514
intro 6515
= 4632 2621
imp 13 6517
all 6518
+ 147 1
= 6520 5131
ind 13
+ 9 1
= 6523 0
subst 5439 0 2 6440 5461
add0 147
law 6526
subst 6524 147 5131 6525 6527
mp 6521 6522 6528
s 10
s 5484
= 6531 0
s 12
s 6053
= 6534 147
refl 6533
law 6536
subst 6535 12 2575 6460 6537
= 6531 147
refl 6530
law 6540
subst 6539 10 12 262 6541
subst 6532 6533 2621 6538 6542
addS 9 0
law 6544
subst 4643 6530 2621 6543 6545
intro 6546
gen 6547
mp 6519 6529 6548
gen 6549
mp 15 6516 6550
intro 6551
+ 1 147
= 6553 147
imp 6 6554
all 6555
ind 6
mp 680 6557 832
+ 1 9
= 6559 0
s 5
s 1191
= 6562 147
refl 6561
law 6564
subst 6563 5 0 262 6565
addS 1 0
law 6567
subst 6560 6561 147 6566 6568
intro 6569
gen 6570
mp 6556 6558 6571
mp 7 6552 6572
intro 6573
gen 826
mp 4 6574 6575"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → ((n2 + (Nat.succ 0)) = n1)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → (n2 = n1)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ n1)) → False)) → False) → ((n3 + (Nat.succ 0)) = (Nat.succ n1))) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) → False)) → False) → (n3 = (Nat.succ n1))) → False)) → False) → (n3 = (Nat.succ n2)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → ((n2 + (Nat.succ 0)) = n1)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (n2 = n1))) → ((((∃ n4 : Nat, (((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ n1))) → ((n3 + (Nat.succ 0)) = (Nat.succ n1))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ n0))) → (n3 = (Nat.succ n1)))) → (n3 = (Nat.succ n2)))))))) :=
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
