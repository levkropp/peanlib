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
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
v n2
= 10 11
imp 9 12
+ 4 2
= 14 0
imp 15 6
all 16
imp 17 6
s 11
= 10 19
imp 18 20
imp 21 6
imp 13 22
imp 23 6
= 2 11
imp 9 25
= 2 19
imp 18 27
imp 28 6
imp 26 29
imp 30 6
= 2 10
imp 31 32
imp 24 33
all 34
all 35
all 36
all 37"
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
s 96
+ 228 0
= 229 111
imp 230 83
all 231
imp 232 83
= 8 20
imp 233 234
= 8 130
imp 116 236
= 0 20
imp 233 238
= 0 130
imp 116 240
imp 233 83
= 0 8
hyp
= 20 228
= 0 228
imp 246 238
imp 245 247
s 111
= 8 249
= 0 249
imp 251 243
imp 250 252
all 253
imp 240 243
imp 236 255
all 256
all 257
spec 173 0 244
spec 172 8 259
= 229 8
imp 261 83
all 262
imp 263 83
imp 264 83
= 11 96
imp 266 83
all 267
imp 268 83
imp 265 269
spec 184 8 244
spec 270 0 271
+ 20 228
+ 273 8
s 274
+ 275 0
= 276 274
imp 277 83
all 278
imp 279 83
+ 8 130
+ 281 0
spec 143 282 244
+ 228 8
+ 284 130
+ 285 0
= 286 274
imp 287 83
all 288
imp 289 83
= 276 285
imp 291 83
all 292
imp 293 83
+ 96 249
+ 295 20
s 296
+ 297 0
+ 249 20
+ 299 228
= 298 300
imp 301 83
all 302
imp 303 83
+ 300 0
= 305 8
imp 306 83
all 307
imp 308 83
= 298 8
imp 310 83
all 311
imp 312 83
imp 309 313
imp 304 314
s 207
+ 111 316
+ 317 96
s 318
+ 319 0
= 320 20
imp 321 83
all 322
imp 323 83
= 320 8
imp 325 83
all 326
imp 327 83
imp 92 328
imp 324 329
all 330
+ 131 9
s 282
spec 109 333 244
spec 331 332 334
spec 315 282 335
+ 333 1
= 337 332
spec 292 1 244
+ 275 1
= 340 0
* 54 8
* 54 20
s 54
+ 343 344
+ 342 345
+ 55 346
= 0 285
= 285 0
* 1 8
+ 343 54
+ 350 351
+ 55 352
+ 199 54
+ 342 354
+ 51 355
+ 353 356
+ 352 355
= 358 346
+ 54 1
= 360 54
* 54 96
+ 362 54
+ 199 363
* 1 96
+ 365 54
+ 343 366
+ 364 367
+ 362 344
+ 343 369
= 368 370
+ 55 364
+ 51 367
+ 372 373
+ 55 370
= 374 375
imp 371 376
imp 361 377
* 54 111
+ 379 54
+ 365 380
* 1 111
+ 382 54
+ 362 383
+ 381 384
= 385 8
+ 55 381
+ 51 384
+ 387 388
+ 55 8
= 389 390
imp 386 391
imp 361 392
all 393
= 360 20
* 54 207
+ 396 54
+ 382 397
* 1 207
+ 399 54
+ 379 400
+ 398 401
= 402 8
+ 55 398
+ 51 401
+ 404 405
= 406 217
imp 403 407
imp 395 408
all 409
all 410
* 54 206
+ 412 54
+ 399 413
+ 414 96
= 415 8
+ 55 414
+ 51 96
+ 417 418
= 419 217
imp 416 420
imp 395 421
all 422
all 423
all 424
+ 55 111
+ 426 418
= 427 217
imp 211 428
imp 395 429
all 430
all 431
all 432
all 433
+ 54 207
= 435 20
+ 426 215
= 437 217
imp 211 438
imp 436 439
all 440
all 441
all 442
all 443
all 444
spec 226 54 244
spec 445 1 446
spec 434 352 447
spec 425 355 448
spec 411 54 449
spec 394 346 450
spec 378 0 451
spec 3 54 244
mp 361 452 453
+ 351 354
= 455 345
+ 1 54
= 457 54
+ 363 366
= 459 369
+ 51 363
+ 55 366
+ 461 462
+ 55 369
= 463 464
imp 460 465
imp 458 466
+ 380 383
= 468 8
+ 51 380
+ 55 383
+ 470 471
= 472 390
imp 469 473
imp 458 474
all 475
= 457 20
+ 397 400
= 478 8
+ 51 397
+ 55 400
+ 480 481
= 482 217
imp 479 483
imp 477 484
all 485
all 486
+ 413 96
= 488 8
+ 51 413
+ 55 96
+ 490 491
= 492 217
imp 489 493
imp 477 494
all 495
all 496
all 497
+ 51 111
+ 499 491
= 500 217
imp 211 501
imp 477 502
all 503
all 504
all 505
all 506
+ 1 207
= 508 20
+ 499 215
= 510 217
imp 211 511
imp 509 512
all 513
all 514
all 515
all 516
all 517
spec 226 1 244
spec 518 54 519
spec 507 351 520
spec 498 354 521
spec 487 54 522
spec 476 345 523
spec 467 8 524
spec 6 54 244
mp 458 525 526
+ 54 54
= 528 344
+ 55 54
+ 51 54
+ 530 531
+ 55 344
= 532 533
imp 529 534
imp 361 535
= 528 8
= 532 390
imp 537 538
imp 361 539
all 540
= 532 217
imp 537 542
imp 395 543
all 544
all 545
+ 54 96
= 547 8
+ 530 418
= 549 217
imp 548 550
imp 395 551
all 552
all 553
all 554
spec 434 54 447
spec 555 54 556
spec 546 54 557
spec 541 344 558
spec 536 20 559
mp 361 560 453
= 528 0
s 360
= 563 147
refl 563
law 565
subst 564 360 54 453 566
addS 54 1
law 568
subst 562 563 344 567 569
mp 529 561 570
mp 456 527 571
mp 359 454 572
= 9 356
= 131 353
+ 342 364
= 284 576
= 130 0
+ 576 0
= 285 579
imp 578 580
imp 577 581
= 299 8
= 228 0
= 300 11
imp 584 585
imp 583 586
all 587
+ 316 96
= 589 8
+ 589 20
= 591 11
imp 187 592
imp 590 593
all 594
all 595
spec 194 131 244
spec 596 9 597
spec 588 353 598
spec 582 356 599
= 284 0
+ 51 352
+ 199 1
+ 350 603
+ 55 604
+ 602 605
+ 352 604
= 607 352
+ 365 1
+ 199 609
+ 364 610
= 611 364
+ 51 364
+ 55 610
+ 613 614
= 615 372
imp 612 616
imp 458 617
+ 382 1
+ 365 619
+ 381 620
= 621 8
+ 51 381
+ 55 620
+ 623 624
= 625 390
imp 622 626
imp 458 627
all 628
+ 399 1
+ 382 630
+ 398 631
= 632 8
+ 51 398
+ 55 631
+ 634 635
= 636 217
imp 633 637
imp 477 638
all 639
all 640
+ 51 414
+ 642 491
= 643 217
imp 416 644
imp 477 645
all 646
all 647
all 648
spec 507 352 520
spec 649 604 650
spec 641 54 651
spec 629 352 652
spec 618 0 653
mp 458 654 526
+ 351 603
= 656 351
+ 1 1
= 658 1
+ 363 609
= 660 363
+ 51 609
+ 461 662
= 663 461
imp 661 664
imp 659 665
+ 380 619
= 667 8
+ 51 619
+ 470 669
+ 51 8
= 670 671
imp 668 672
imp 659 673
all 674
= 658 20
+ 397 630
= 677 8
+ 51 630
+ 480 679
= 680 217
imp 678 681
imp 676 682
all 683
all 684
+ 490 418
= 686 217
imp 489 687
imp 676 688
all 689
all 690
all 691
+ 499 418
= 693 217
imp 211 694
imp 676 695
all 696
all 697
all 698
all 699
spec 518 1 519
spec 700 351 701
spec 692 603 702
spec 685 1 703
spec 675 351 704
spec 666 8 705
spec 3 1 244
mp 659 706 707
+ 51 1
+ 530 709
= 710 530
imp 361 711
imp 361 712
= 360 8
= 710 390
imp 714 715
imp 361 716
all 717
= 710 217
imp 714 719
imp 395 720
all 721
all 722
spec 555 1 556
spec 723 54 724
spec 718 54 725
spec 713 20 726
mp 361 727 453
mp 361 728 453
mp 657 708 729
mp 608 655 730
= 0 605
= 130 602
+ 350 364
= 228 734
+ 734 0
= 284 736
imp 88 737
imp 735 738
= 249 8
= 299 11
imp 187 741
imp 740 742
all 743
= 316 8
+ 316 20
= 746 11
imp 187 747
imp 745 748
all 749
all 750
spec 194 130 244
spec 751 0 752
spec 744 602 753
spec 739 605 754
+ 54 20
= 547 0
+ 350 354
+ 51 758
+ 343 1
+ 350 760
+ 51 761
+ 759 762
+ 758 761
= 764 352
+ 199 366
+ 362 1
+ 199 767
+ 766 768
= 769 364
+ 51 766
+ 51 768
+ 771 772
= 773 613
imp 770 774
imp 659 775
+ 365 383
+ 379 1
+ 365 778
+ 777 779
= 780 8
+ 51 777
+ 51 779
+ 782 783
= 784 671
imp 781 785
imp 659 786
all 787
+ 382 400
+ 396 1
+ 382 790
+ 789 791
= 792 8
+ 51 789
+ 51 791
+ 794 795
= 796 217
imp 793 797
imp 676 798
all 799
all 800
* 1 206
+ 802 54
+ 399 803
+ 804 96
= 805 8
+ 51 804
+ 807 418
= 808 217
imp 806 809
imp 676 810
all 811
all 812
all 813
spec 700 758 701
spec 814 761 815
spec 801 1 816
spec 788 352 817
spec 776 0 818
mp 659 819 707
+ 354 760
= 821 351
+ 366 767
= 823 363
+ 51 366
+ 51 767
+ 825 826
= 827 461
imp 824 828
imp 659 829
+ 383 778
= 831 8
+ 51 383
+ 51 778
+ 833 834
= 835 671
imp 832 836
imp 659 837
all 838
+ 400 790
= 840 8
+ 51 400
+ 51 790
+ 842 843
= 844 217
imp 841 845
imp 676 846
all 847
all 848
+ 803 96
= 850 8
+ 51 803
+ 852 418
= 853 217
imp 851 854
imp 676 855
all 856
all 857
all 858
spec 700 354 701
spec 859 760 860
spec 849 1 861
spec 839 351 862
spec 830 8 863
mp 659 864 707
+ 55 1
+ 531 866
= 867 530
imp 361 868
imp 458 869
= 867 390
imp 714 871
imp 458 872
all 873
= 867 217
imp 714 875
imp 477 876
all 877
all 878
+ 531 491
= 880 217
imp 548 881
imp 477 882
all 883
all 884
all 885
spec 507 54 520
spec 886 1 887
spec 879 54 888
spec 874 54 889
spec 870 20 890
mp 458 891 526
mp 361 892 453
mp 822 865 893
mp 765 820 894
= 20 762
= 54 759
+ 350 766
= 54 898
= 96 0
+ 898 0
= 547 901
imp 900 902
imp 899 903
= 54 8
= 111 0
+ 54 111
= 907 11
imp 906 908
imp 905 909
all 910
= 756 11
imp 187 912
imp 905 913
all 914
all 915
spec 194 54 244
spec 916 20 917
spec 911 759 918
spec 904 762 919
= 54 758
= 54 0
+ 350 0
= 54 923
imp 922 924
spec 204 0 244
spec 203 54 926
spec 925 758 927
= 54 354
= 54 200
imp 922 930
+ 365 0
= 8 932
imp 88 933
all 934
spec 204 8 244
spec 935 54 936
spec 931 354 937
= 54 54
= 54 932
imp 922 940
+ 382 0
= 8 942
imp 88 943
all 944
spec 204 20 244
spec 945 54 946
spec 941 54 947
refl 54
law 949
mp 939 948 950
mp 929 938 951
mp 921 928 952
mp 897 920 953
+ 350 768
= 0 955
= 955 0
+ 1 20
spec 6 20 244
+ 1 761
+ 1 768
= 961 5
= 768 0
+ 1 760
+ 1 767
= 965 5
= 767 0
+ 20 1
add0 20
law 969
= 767 2
spec 56 20 244
refl 760
law 973
subst 971 343 20 972 974
subst 967 968 20 970 975
refl 964
law 977
subst 966 760 20 976 978
+ 0 767
= 768 980
spec 52 8 244
refl 761
law 983
subst 981 350 1 982 984
subst 963 964 958 979 985
subst 963 958 20 959 986
refl 960
law 988
subst 962 761 20 987 989
+ 0 768
= 955 991
spec 52 0 244
refl 762
law 994
subst 992 51 1 993 995
subst 957 960 958 990 996
subst 957 958 20 959 997
subst 956 762 20 998 995
mp 896 954 999
subst 757 763 602 895 1000
spec 197 20 244
subst 584 756 602 1001 1002
mp 733 755 1003
+ 342 610
= 0 1005
= 1005 0
add0 0
law 1008
+ 0 604
+ 8 610
= 1011 11
= 610 0
add0 1
law 1014
+ 1 603
+ 1 609
= 1017 5
= 609 0
= 609 2
spec 52 20 244
refl 603
law 1022
subst 1020 199 1 1021 1023
subst 1019 658 1 1015 1024
refl 1016
law 1026
subst 1018 603 1 1025 1027
+ 0 609
= 610 1029
refl 604
law 1031
subst 1030 350 1 982 1032
subst 1013 1016 658 1028 1033
subst 1013 658 1 1015 1034
refl 1010
law 1036
subst 1012 604 1 1035 1037
+ 0 610
= 1005 1039
spec 56 0 244
refl 605
law 1042
subst 1040 55 0 1041 1043
subst 1007 1010 2 1038 1044
subst 1007 2 0 1009 1045
subst 1006 605 0 1046 1043
mp 732 1004 1047
subst 601 606 353 731 1048
mp 575 600 1049
+ 54 8
= 756 0
+ 342 603
+ 51 1053
+ 759 1054
+ 758 1053
= 1056 355
+ 343 609
+ 766 1058
= 1059 367
+ 51 1058
+ 771 1061
= 1062 373
imp 1060 1063
imp 659 1064
+ 362 619
+ 777 1066
= 1067 8
+ 51 1066
+ 782 1069
= 1070 671
imp 1068 1071
imp 659 1072
all 1073
+ 379 630
+ 789 1075
= 1076 8
+ 51 1075
+ 794 1078
= 1079 217
imp 1077 1080
imp 676 1081
all 1082
all 1083
spec 814 1053 815
spec 1084 1 1085
spec 1074 355 1086
spec 1065 0 1087
mp 659 1088 707
+ 354 603
= 1090 354
+ 366 609
= 1092 366
+ 55 609
+ 825 1094
= 1095 462
imp 1093 1096
imp 458 1097
+ 383 619
= 1099 8
+ 55 619
+ 833 1101
= 1102 390
imp 1100 1103
imp 458 1104
all 1105
+ 400 630
= 1107 8
+ 55 630
+ 842 1109
= 1110 217
imp 1108 1111
imp 477 1112
all 1113
all 1114
+ 852 491
= 1116 217
imp 851 1117
imp 477 1118
all 1119
all 1120
all 1121
spec 507 354 520
spec 1122 603 1123
spec 1115 54 1124
spec 1106 354 1125
spec 1098 8 1126
mp 458 1127 526
+ 531 709
= 1129 531
imp 361 1130
imp 659 1131
= 1129 671
imp 714 1133
imp 659 1134
all 1135
= 1129 217
imp 714 1137
imp 676 1138
all 1139
all 1140
+ 531 418
= 1142 217
imp 548 1143
imp 676 1144
all 1145
all 1146
all 1147
spec 700 54 701
spec 1148 1 1149
spec 1141 1 1150
spec 1136 54 1151
spec 1132 20 1152
mp 659 1153 707
mp 361 1154 453
mp 1091 1128 1155
mp 1057 1089 1156
= 8 1054
= 756 901
imp 187 1159
imp 899 1160
= 547 11
imp 900 1162
imp 905 1163
all 1164
spec 916 8 917
spec 1165 759 1166
spec 1161 1054 1167
mp 897 1168 953
+ 350 1058
= 0 1170
= 1170 0
+ 1 8
spec 6 8 244
+ 1 1053
+ 1 1058
= 1176 5
= 1058 0
+ 8 1
add0 8
law 1180
+ 8 603
+ 20 609
= 1183 28
refl 1182
law 1185
subst 1184 603 1 1025 1186
= 1058 1029
spec 56 8 244
refl 1053
law 1190
subst 1188 342 8 1189 1191
subst 1178 1182 1179 1187 1192
subst 1178 1179 8 1181 1193
refl 1175
law 1195
subst 1177 1053 8 1194 1196
+ 0 1058
= 1170 1198
refl 1054
law 1200
subst 1199 51 1 993 1201
subst 1172 1175 1173 1197 1202
subst 1172 1173 8 1174 1203
subst 1171 1054 8 1204 1201
mp 1158 1169 1205
subst 1052 1055 356 1157 1206
spec 197 8 244
subst 578 1051 356 1207 1208
mp 574 1050 1209
subst 349 357 347 573 1210
refl 332
law 1212
subst 348 332 347 1211 1213
+ 51 604
+ 347 1215
+ 346 604
= 1217 346
+ 370 610
= 1219 370
+ 51 610
+ 375 1221
= 1222 375
imp 1220 1223
imp 361 1224
+ 379 344
+ 362 1226
+ 1227 620
= 1228 8
+ 55 1227
+ 51 620
+ 1230 1231
= 1232 390
imp 1229 1233
imp 361 1234
all 1235
+ 396 344
+ 379 1237
+ 1238 631
= 1239 8
+ 55 1238
+ 51 631
+ 1241 1242
= 1243 217
imp 1240 1244
imp 395 1245
all 1246
all 1247
+ 412 344
+ 396 1249
+ 1250 96
= 1251 8
+ 55 1250
+ 1253 418
= 1254 217
imp 1252 1255
imp 395 1256
all 1257
all 1258
all 1259
spec 434 346 447
spec 1260 604 1261
spec 1248 54 1262
spec 1236 346 1263
spec 1225 0 1264
mp 361 1265 453
+ 345 603
= 1267 345
+ 369 609
= 1269 369
+ 464 662
= 1271 464
imp 1270 1272
imp 361 1273
+ 1226 619
= 1275 8
+ 55 1226
+ 1277 669
= 1278 390
imp 1276 1279
imp 361 1280
all 1281
+ 1237 630
= 1283 8
+ 55 1237
+ 1285 679
= 1286 217
imp 1284 1287
imp 395 1288
all 1289
all 1290
+ 1249 96
= 1292 8
+ 55 1249
+ 1294 418
= 1295 217
imp 1293 1296
imp 395 1297
all 1298
all 1299
all 1300
spec 434 345 447
spec 1301 603 1302
spec 1291 54 1303
spec 1282 345 1304
spec 1274 8 1305
mp 361 1306 453
+ 344 1
= 1308 344
+ 533 709
= 1310 533
imp 1309 1311
imp 361 1312
= 1308 8
= 1310 390
imp 1314 1315
imp 361 1316
all 1317
= 1310 217
imp 1314 1319
imp 395 1320
all 1321
all 1322
+ 344 96
= 1324 8
+ 533 418
= 1326 217
imp 1325 1327
imp 395 1328
all 1329
all 1330
all 1331
spec 434 344 447
spec 1332 1 1333
spec 1323 54 1334
spec 1318 344 1335
spec 1313 20 1336
mp 361 1337 453
spec 3 344 244
mp 1309 1338 1339
mp 1268 1307 1340
mp 1218 1266 1341
= 1 1215
= 333 347
+ 342 370
= 275 1345
= 1 0
+ 1345 0
= 340 1348
imp 1347 1349
imp 1346 1350
= 297 8
+ 297 1
= 1353 11
imp 1347 1354
imp 1352 1355
all 1356
= 319 8
+ 319 20
= 1359 11
imp 187 1360
imp 1358 1361
all 1362
all 1363
spec 194 333 244
spec 1364 1 1365
spec 1357 347 1366
spec 1351 1215 1367
= 275 0
+ 54 282
+ 54 274
= 1371 0
+ 342 351
+ 55 1373
+ 759 1374
+ 758 1373
= 1376 346
+ 343 363
+ 766 1378
= 1379 370
+ 55 1378
+ 771 1381
= 1382 375
imp 1380 1383
imp 458 1384
+ 362 380
+ 777 1386
= 1387 8
+ 55 1386
+ 782 1389
= 1390 390
imp 1388 1391
imp 458 1392
all 1393
+ 379 397
+ 789 1395
= 1396 8
+ 55 1395
+ 794 1398
= 1399 217
imp 1397 1400
imp 477 1401
all 1402
all 1403
+ 807 491
= 1405 217
imp 806 1406
imp 477 1407
all 1408
all 1409
all 1410
spec 507 758 520
spec 1411 1373 1412
spec 1404 54 1413
spec 1394 346 1414
spec 1385 0 1415
mp 458 1416 526
+ 354 351
= 1418 345
+ 366 363
= 1420 369
+ 55 363
+ 825 1422
= 1423 464
imp 1421 1424
imp 458 1425
+ 383 380
= 1427 8
+ 55 380
+ 833 1429
= 1430 390
imp 1428 1431
imp 458 1432
all 1433
+ 400 397
= 1435 8
+ 55 397
+ 842 1437
= 1438 217
imp 1436 1439
imp 477 1440
all 1441
all 1442
spec 1122 351 1123
spec 1443 54 1444
spec 1434 345 1445
spec 1426 8 1446
mp 458 1447 526
+ 531 530
= 1449 533
imp 529 1450
imp 458 1451
= 1449 390
imp 537 1453
imp 458 1454
all 1455
= 1449 217
imp 537 1457
imp 477 1458
all 1459
all 1460
spec 886 54 887
spec 1461 54 1462
spec 1456 344 1463
spec 1452 20 1464
mp 458 1465 526
mp 529 1466 570
mp 1419 1448 1467
mp 1377 1417 1468
= 282 1374
= 274 0
= 1371 901
imp 1471 1472
imp 899 1473
= 296 0
+ 54 296
= 1476 11
imp 1475 1477
imp 905 1478
all 1479
spec 916 282 917
spec 1480 759 1481
spec 1474 1374 1482
mp 897 1483 953
+ 51 1373
+ 1485 605
+ 1373 604
= 1487 1373
+ 1378 610
= 1489 1378
+ 51 1378
+ 1491 614
= 1492 1381
imp 1490 1493
imp 458 1494
+ 1386 620
= 1496 8
+ 51 1386
+ 1498 624
= 1499 390
imp 1497 1500
imp 458 1501
all 1502
+ 1395 631
= 1504 8
+ 51 1395
+ 1506 635
= 1507 217
imp 1505 1508
imp 477 1509
all 1510
all 1511
+ 396 413
+ 1513 96
= 1514 8
+ 51 1513
+ 1516 491
= 1517 217
imp 1515 1518
imp 477 1519
all 1520
all 1521
all 1522
spec 507 1373 520
spec 1523 604 1524
spec 1512 54 1525
spec 1503 1373 1526
spec 1495 0 1527
mp 458 1528 526
+ 1422 662
= 1530 1422
imp 661 1531
imp 361 1532
+ 1429 669
= 1534 390
imp 668 1535
imp 361 1536
all 1537
+ 1437 679
= 1539 217
imp 678 1540
imp 395 1541
all 1542
all 1543
+ 55 413
+ 1545 418
= 1546 217
imp 489 1547
imp 395 1548
all 1549
all 1550
all 1551
spec 434 351 447
spec 1552 603 1553
spec 1544 54 1554
spec 1538 351 1555
spec 1533 8 1556
mp 361 1557 453
mp 657 1558 729
mp 1488 1529 1559
= 281 1485
+ 350 1378
= 273 1562
+ 1562 0
= 274 1564
imp 88 1565
imp 1563 1566
= 295 8
= 296 11
imp 187 1569
imp 1568 1570
all 1571
= 317 8
+ 317 20
= 1574 11
imp 187 1575
imp 1573 1576
all 1577
all 1578
spec 194 281 244
spec 1579 0 1580
spec 1572 1485 1581
spec 1567 605 1582
= 273 0
+ 1054 602
+ 1053 352
= 1586 1373
+ 1058 364
= 1588 1378
+ 1061 613
= 1590 1491
imp 1589 1591
imp 659 1592
+ 1066 381
= 1594 8
+ 1069 623
= 1596 671
imp 1595 1597
imp 659 1598
all 1599
+ 1075 398
= 1601 8
+ 1078 634
= 1603 217
imp 1602 1604
imp 676 1605
all 1606
all 1607
+ 802 1
+ 396 1609
+ 1610 96
= 1611 8
+ 51 1610
+ 1613 418
= 1614 217
imp 1612 1615
imp 676 1616
all 1617
all 1618
all 1619
spec 700 1053 701
spec 1620 352 1621
spec 1608 1 1622
spec 1600 1373 1623
spec 1593 0 1624
mp 659 1625 707
+ 603 351
= 1627 351
+ 609 363
= 1629 363
+ 1094 461
= 1631 1422
imp 1630 1632
imp 361 1633
+ 619 380
= 1635 8
+ 1101 470
= 1637 390
imp 1636 1638
imp 361 1639
all 1640
+ 630 397
= 1642 8
+ 1109 480
= 1644 217
imp 1643 1645
imp 395 1646
all 1647
all 1648
+ 1609 96
= 1650 8
+ 55 1609
+ 1652 418
= 1653 217
imp 1651 1654
imp 395 1655
all 1656
all 1657
all 1658
spec 434 603 447
spec 1659 351 1660
spec 1649 54 1661
spec 1641 351 1662
spec 1634 8 1663
mp 361 1664 453
+ 709 530
= 1666 530
imp 458 1667
imp 458 1668
= 457 8
= 1666 390
imp 1670 1671
imp 458 1672
all 1673
= 1666 217
imp 1670 1675
imp 477 1676
all 1677
all 1678
+ 1 96
= 1680 8
+ 709 491
= 1682 217
imp 1681 1683
imp 477 1684
all 1685
all 1686
all 1687
spec 507 1 520
spec 1688 54 1689
spec 1679 54 1690
spec 1674 54 1691
spec 1669 20 1692
mp 458 1693 526
mp 458 1694 526
mp 1628 1665 1695
mp 1587 1626 1696
= 20 1170
+ 1170 0
= 273 1699
imp 584 1700
imp 1698 1701
= 249 0
= 295 11
imp 1703 1704
imp 186 1705
all 1706
= 111 8
= 117 11
imp 187 1709
imp 1708 1710
all 1711
all 1712
spec 194 8 244
spec 1713 130 1714
spec 1707 1054 1715
spec 1702 602 1716
mp 1158 1717 1205
mp 733 1718 1003
subst 1584 1585 1485 1697 1719
mp 1561 1583 1720
mp 732 1721 1047
subst 1471 1486 1374 1560 1722
mp 1470 1484 1723
subst 1372 1375 347 1469 1724
spec 197 282 244
subst 1369 1370 347 1725 1726
mp 1344 1368 1727
= 1 604
= 1 923
imp 1347 1730
spec 203 1 926
spec 1731 604 1732
= 1 603
= 1 200
imp 1347 1735
spec 935 1 936
spec 1736 603 1737
= 1 1
= 1 932
imp 1347 1740
spec 945 1 946
spec 1741 1 1742
refl 1
law 1744
mp 1739 1743 1745
mp 1734 1738 1746
mp 1729 1733 1747
mp 1343 1728 1748
subst 341 1216 347 1342 1749
subst 341 347 332 1214 1750
mp 338 339 1751
intro 1752
mp 294 336 1753
+ 284 0
= 1755 273
imp 1756 83
all 1757
imp 1758 83
+ 299 0
= 1760 295
imp 1761 83
all 1762
imp 1763 83
+ 295 8
= 305 1765
imp 1766 83
all 1767
imp 1768 83
imp 264 1769
imp 1764 1770
+ 589 0
= 1772 317
imp 1773 83
all 1774
imp 1775 83
+ 591 0
+ 317 8
= 1777 1778
imp 1779 83
all 1780
imp 1781 83
imp 92 1782
imp 1776 1783
all 1784
s 206
+ 1786 111
+ 1787 0
= 1788 96
imp 1789 83
all 1790
imp 1791 83
+ 1787 20
+ 1793 0
= 1794 119
imp 1795 83
all 1796
imp 1797 83
imp 92 1798
imp 1792 1799
all 1800
all 1801
spec 128 131 244
spec 1802 281 1803
spec 1785 9 1804
spec 1771 0 1805
= 11 228
imp 1807 83
all 1808
imp 1809 83
= 229 20
imp 1811 83
all 1812
imp 1813 83
+ 249 0
= 1815 96
imp 1816 83
all 1817
imp 1818 83
= 1760 119
imp 1820 83
all 1821
imp 1822 83
imp 92 1823
imp 1819 1824
+ 316 0
= 1826 111
imp 1827 83
all 1828
imp 1829 83
+ 746 0
+ 111 8
= 1831 1832
imp 1833 83
all 1834
imp 1835 83
imp 92 1836
imp 1830 1837
all 1838
+ 1786 0
= 1840 96
imp 1841 83
all 1842
imp 1843 83
+ 1786 20
+ 1845 0
= 1846 119
imp 1847 83
all 1848
imp 1849 83
imp 92 1850
imp 1844 1851
all 1852
all 1853
spec 128 130 244
spec 1854 8 1855
spec 1839 0 1856
spec 1825 130 1857
= 130 8
= 1815 8
imp 1860 83
all 1861
imp 1862 83
imp 584 1863
spec 94 130 244
spec 1864 8 1865
refl 8
law 1867
subst 238 8 130 244 1868
mp 1859 1866 1869
mp 1814 1858 1870
spec 94 0 244
spec 93 130 1872
mp 240 1873 244
mp 1810 1871 1874
mp 1759 1806 1875
mp 166 1876 244
mp 290 1754 1877
mp 280 283 1878
intro 1879
mp 182 272 1880
mp 158 260 1881
imp 178 83
spec 184 0 244
spec 183 8 1884
+ 284 20
s 1886
+ 1887 0
= 1888 1886
imp 1889 83
all 1890
imp 1891 83
+ 131 8
spec 143 1893 244
+ 273 9
+ 1895 0
= 1896 1886
imp 1897 83
all 1898
imp 1899 83
= 1888 1895
imp 1901 83
all 1902
imp 1903 83
+ 299 96
s 1905
+ 1906 0
+ 295 130
= 1907 1908
imp 1909 83
all 1910
imp 1911 83
+ 1908 0
= 1913 8
imp 1914 83
all 1915
imp 1916 83
= 1907 8
imp 1918 83
all 1919
imp 1920 83
imp 1917 1921
imp 1912 1922
+ 589 111
s 1924
+ 1925 0
= 1926 20
imp 1927 83
all 1928
imp 1929 83
= 1926 8
imp 1931 83
all 1932
imp 1933 83
imp 92 1934
imp 1930 1935
all 1936
+ 281 147
s 1893
spec 109 1939 244
spec 1937 1938 1940
spec 1923 1893 1941
+ 1939 1
= 1943 1938
spec 1902 1 244
+ 1887 1
= 1946 0
= 0 1895
= 1895 0
+ 55 758
+ 1485 1950
+ 1373 758
= 1952 346
+ 1378 766
= 1954 370
+ 55 766
+ 1491 1956
= 1957 375
imp 1955 1958
imp 458 1959
+ 1386 777
= 1961 8
+ 55 777
+ 1498 1963
= 1964 390
imp 1962 1965
imp 458 1966
all 1967
+ 1395 789
= 1969 8
+ 55 789
+ 1506 1971
= 1972 217
imp 1970 1973
imp 477 1974
all 1975
all 1976
spec 1523 758 1524
spec 1977 54 1978
spec 1968 346 1979
spec 1960 0 1980
mp 458 1981 526
+ 1422 825
= 1983 464
imp 460 1984
imp 361 1985
+ 1429 833
= 1987 390
imp 469 1988
imp 361 1989
all 1990
+ 1437 842
= 1992 217
imp 479 1993
imp 395 1994
all 1995
all 1996
spec 1552 354 1553
spec 1997 54 1998
spec 1991 345 1999
spec 1986 8 2000
mp 361 2001 453
mp 456 2002 571
mp 1953 1982 2003
= 147 1950
= 9 0
= 1895 1564
imp 2006 2007
imp 1563 2008
= 1908 11
imp 578 2010
imp 1568 2011
all 2012
spec 1579 147 1580
spec 2013 1485 2014
spec 2009 1950 2015
mp 1561 2016 1720
= 1051 0
+ 759 605
+ 758 604
= 2020 758
+ 766 610
= 2022 766
+ 771 614
= 2024 1956
imp 2023 2025
imp 458 2026
+ 777 620
= 2028 8
+ 782 624
= 2030 390
imp 2029 2031
imp 458 2032
all 2033
+ 789 631
= 2035 8
+ 794 635
= 2037 217
imp 2036 2038
imp 477 2039
all 2040
all 2041
spec 1411 604 1412
spec 2042 54 2043
spec 2034 758 2044
spec 2027 0 2045
mp 458 2046 526
+ 825 662
= 2048 825
imp 1093 2049
imp 659 2050
+ 833 669
= 2052 671
imp 1100 2053
imp 659 2054
all 2055
+ 842 679
= 2057 217
imp 1108 2058
imp 676 2059
all 2060
all 2061
spec 859 603 860
spec 2062 1 2063
spec 2056 354 2064
spec 2051 8 2065
mp 659 2066 707
mp 1091 2067 1155
mp 2021 2047 2068
= 1051 901
imp 88 2070
imp 899 2071
spec 916 0 917
spec 915 759 2073
spec 2072 605 2074
mp 897 2075 953
mp 732 2076 1047
subst 2018 2019 1950 2069 2077
spec 197 0 244
subst 2006 196 1950 2078 2079
mp 2005 2017 2080
subst 1949 1951 347 2004 2081
refl 1938
law 2083
subst 1948 1938 347 2082 2084
= 1939 347
= 1887 1345
= 1946 1348
imp 1347 2088
imp 2087 2089
= 1906 8
+ 1906 1
= 2092 11
imp 1347 2093
imp 2091 2094
all 2095
= 1925 8
+ 1925 20
= 2098 11
imp 187 2099
imp 2097 2100
all 2101
all 2102
spec 194 1939 244
spec 2103 1 2104
spec 2096 347 2105
spec 2090 1215 2106
= 1887 0
+ 54 1893
+ 54 1886
= 2110 0
= 1893 1374
= 1886 0
= 2110 901
imp 2113 2114
imp 899 2115
= 1905 0
+ 54 1905
= 2118 11
imp 2117 2119
imp 905 2120
all 2121
spec 916 1893 917
spec 2122 759 2123
spec 2116 1374 2124
mp 897 2125 953
+ 353 1054
+ 352 1053
= 2128 1373
+ 364 1058
= 2130 1378
+ 372 1061
= 2132 1381
imp 2131 2133
imp 361 2134
+ 381 1066
= 2136 8
+ 387 1069
= 2138 390
imp 2137 2139
imp 361 2140
all 2141
+ 398 1075
= 2143 8
+ 404 1078
= 2145 217
imp 2144 2146
imp 395 2147
all 2148
all 2149
spec 425 1053 448
spec 2150 54 2151
spec 2142 1373 2152
spec 2135 0 2153
mp 361 2154 453
+ 461 1094
= 2156 1422
imp 661 2157
imp 458 2158
+ 470 1101
= 2160 390
imp 668 2161
imp 458 2162
all 2163
+ 480 1109
= 2165 217
imp 678 2166
imp 477 2167
all 2168
all 2169
spec 498 603 521
spec 2170 54 2171
spec 2164 351 2172
spec 2159 8 2173
mp 458 2174 526
mp 657 2175 729
mp 2129 2155 2176
= 1886 579
imp 187 2178
imp 577 2179
= 1905 11
imp 900 2181
imp 583 2182
all 2183
spec 596 8 597
spec 2184 353 2185
spec 2180 1054 2186
mp 575 2187 1049
mp 1158 2188 1205
subst 2113 2127 1374 2177 2189
mp 2112 2126 2190
subst 2111 1375 347 1469 2191
spec 197 1893 244
subst 2108 2109 347 2192 2193
mp 2086 2107 2194
mp 1343 2195 1748
subst 1947 1216 347 1342 2196
subst 1947 347 1938 2085 2197
mp 1944 1945 2198
intro 2199
mp 1904 1942 2200
+ 273 0
= 2202 284
imp 2203 83
all 2204
imp 2205 83
+ 295 0
= 2207 299
imp 2208 83
all 2209
imp 2210 83
+ 299 8
= 1913 2212
imp 2213 83
all 2214
imp 2215 83
imp 166 2216
imp 2211 2217
+ 317 0
= 2219 589
imp 2220 83
all 2221
imp 2222 83
+ 1574 0
+ 589 8
= 2224 2225
imp 2226 83
all 2227
imp 2228 83
imp 92 2229
imp 2223 2230
all 2231
+ 207 1786
+ 2233 0
= 2234 96
imp 2235 83
all 2236
imp 2237 83
+ 2233 20
+ 2239 0
= 2240 119
imp 2241 83
all 2242
imp 2243 83
imp 92 2244
imp 2238 2245
all 2246
all 2247
spec 128 281 244
spec 2248 131 2249
spec 2232 147 2250
spec 2218 8 2251
= 28 228
imp 2253 83
all 2254
imp 2255 83
= 97 249
imp 2257 83
all 2258
imp 2259 83
+ 249 8
= 2207 2261
imp 2262 83
all 2263
imp 2264 83
imp 1863 2265
imp 2260 2266
= 112 316
imp 2268 83
all 2269
imp 2270 83
+ 316 8
= 118 2272
imp 2273 83
all 2274
imp 2275 83
imp 92 2276
imp 2271 2277
all 2278
+ 207 0
= 2280 96
imp 2281 83
all 2282
imp 2283 83
+ 207 20
+ 2285 0
= 2286 119
imp 2287 83
all 2288
imp 2289 83
imp 92 2290
imp 2284 2291
all 2292
all 2293
spec 128 8 244
spec 2294 130 2295
spec 2279 130 2296
spec 2267 0 2297
imp 187 105
spec 94 8 244
spec 2299 130 2300
mp 236 2301 244
mp 2256 2298 2302
spec 1864 0 1865
refl 0
law 2305
subst 243 0 130 244 2306
mp 578 2304 2307
mp 264 2303 2308
mp 2206 2252 2309
mp 178 2310 244
mp 1900 2201 2311
mp 1892 1894 2312
intro 2313
mp 1883 1885 2314
mp 92 1882 2315
intro 2316
intro 2317
gen 2318
gen 2319
gen 2320
spec 258 20 2321
spec 254 8 2322
spec 248 0 2323
mp 236 2324 244
mp 240 2325 244
intro 2326
mp 116 244 244
mp 240 2327 2328
intro 2329
mp 236 2330 2328
intro 2331
imp 1863 83
= 11 111
imp 2334 83
all 2335
imp 2336 83
imp 2333 2337
spec 184 20 244
spec 2338 96 2339
mp 242 2340 244
mp 116 2332 2341
mp 243 244 2342
intro 2343
= 20 96
= 0 96
imp 2346 238
imp 2345 2347
= 8 111
= 0 111
imp 2350 243
imp 2349 2351
all 2352
imp 238 243
imp 234 2354
all 2355
all 2356
+ 20 96
+ 2358 8
s 2359
+ 2360 0
= 2361 2359
imp 2362 83
all 2363
imp 2364 83
+ 8 20
+ 2366 0
spec 143 2367 244
+ 119 130
+ 2369 0
= 2370 2359
imp 2371 83
all 2372
imp 2373 83
= 2361 2369
imp 2375 83
all 2376
imp 2377 83
+ 96 111
+ 2379 20
s 2380
+ 2381 0
+ 117 228
= 2382 2383
imp 2384 83
all 2385
imp 2386 83
+ 2383 0
= 2388 8
imp 2389 83
all 2390
imp 2391 83
= 2382 8
imp 2393 83
all 2394
imp 2395 83
imp 2392 2396
imp 2387 2397
+ 111 207
+ 2399 96
s 2400
+ 2401 0
= 2402 20
imp 2403 83
all 2404
imp 2405 83
= 2402 8
imp 2407 83
all 2408
imp 2409 83
imp 92 2410
imp 2406 2411
all 2412
+ 28 9
s 2367
spec 109 2415 244
spec 2413 2414 2416
spec 2398 2367 2417
+ 2415 1
= 2419 2414
spec 2376 1 244
+ 2360 1
= 2422 0
= 0 2369
= 2369 0
+ 55 761
+ 2426 356
+ 761 355
= 2428 1373
+ 768 367
= 2430 1378
+ 55 768
+ 2432 373
= 2433 1381
imp 2431 2434
imp 361 2435
+ 779 384
= 2437 8
+ 55 779
+ 2439 388
= 2440 390
imp 2438 2441
imp 361 2442
all 2443
+ 791 401
= 2445 8
+ 55 791
+ 2447 405
= 2448 217
imp 2446 2449
imp 395 2450
all 2451
all 2452
+ 412 1
+ 399 2454
+ 2455 96
= 2456 8
+ 55 2455
+ 2458 418
= 2459 217
imp 2457 2460
imp 395 2461
all 2462
all 2463
all 2464
spec 434 761 447
spec 2465 355 2466
spec 2453 54 2467
spec 2444 1373 2468
spec 2436 0 2469
mp 361 2470 453
+ 760 354
= 2472 351
+ 767 366
= 2474 363
+ 826 462
= 2476 1422
imp 2475 2477
imp 458 2478
+ 778 383
= 2480 8
+ 834 471
= 2482 390
imp 2481 2483
imp 458 2484
all 2485
+ 790 400
= 2487 8
+ 843 481
= 2489 217
imp 2488 2490
imp 477 2491
all 2492
all 2493
+ 2454 96
= 2495 8
+ 51 2454
+ 2497 491
= 2498 217
imp 2496 2499
imp 477 2500
all 2501
all 2502
all 2503
spec 507 760 520
spec 2504 354 2505
spec 2494 54 2506
spec 2486 351 2507
spec 2479 8 2508
mp 458 2509 526
+ 866 531
= 2511 530
imp 458 2512
imp 361 2513
= 2511 390
imp 1670 2515
imp 361 2516
all 2517
= 2511 217
imp 1670 2519
imp 395 2520
all 2521
all 2522
+ 866 418
= 2524 217
imp 1681 2525
imp 395 2526
all 2527
all 2528
all 2529
spec 434 1 447
spec 2530 54 2531
spec 2523 54 2532
spec 2518 54 2533
spec 2514 20 2534
mp 361 2535 453
mp 458 2536 526
mp 2473 2510 2537
mp 2429 2471 2538
= 28 2426
+ 342 768
= 119 2541
+ 2541 0
= 2369 2543
imp 578 2544
imp 2542 2545
= 117 8
= 2383 11
imp 584 2548
imp 2547 2549
all 2550
+ 207 96
= 2552 8
+ 2552 20
= 2554 11
imp 187 2555
imp 2553 2556
all 2557
all 2558
spec 194 28 244
spec 2559 9 2560
spec 2551 2426 2561
spec 2546 356 2562
= 119 0
+ 762 605
+ 761 604
= 2566 761
+ 768 610
= 2568 768
+ 772 614
= 2570 2432
imp 2569 2571
imp 458 2572
+ 779 620
= 2574 8
+ 783 624
= 2576 390
imp 2575 2577
imp 458 2578
all 2579
+ 791 631
= 2581 8
+ 795 635
= 2583 217
imp 2582 2584
imp 477 2585
all 2586
all 2587
+ 51 2455
+ 2589 491
= 2590 217
imp 2457 2591
imp 477 2592
all 2593
all 2594
all 2595
spec 507 761 520
spec 2596 604 2597
spec 2588 54 2598
spec 2580 761 2599
spec 2573 0 2600
mp 458 2601 526
+ 760 603
= 2603 760
+ 767 609
= 2605 767
+ 826 662
= 2607 826
imp 2606 2608
imp 659 2609
+ 778 619
= 2611 8
+ 834 669
= 2613 671
imp 2612 2614
imp 659 2615
all 2616
+ 790 630
= 2618 8
+ 843 679
= 2620 217
imp 2619 2621
imp 676 2622
all 2623
all 2624
+ 2497 418
= 2626 217
imp 2496 2627
imp 676 2628
all 2629
all 2630
all 2631
spec 700 760 701
spec 2632 603 2633
spec 2625 1 2634
spec 2617 760 2635
spec 2610 8 2636
mp 659 2637 707
+ 866 709
= 2639 866
imp 659 2640
imp 361 2641
= 658 8
= 2639 390
imp 2643 2644
imp 361 2645
all 2646
= 2639 217
imp 2643 2648
imp 395 2649
all 2650
all 2651
spec 2530 1 2531
spec 2652 54 2653
spec 2647 1 2654
spec 2642 20 2655
mp 361 2656 453
mp 659 2657 707
mp 2604 2638 2658
mp 2567 2602 2659
= 96 955
+ 955 0
= 119 2662
imp 88 2663
imp 2661 2664
= 207 8
= 2285 11
imp 187 2667
imp 2666 2668
all 2669
all 2670
spec 194 20 244
spec 2671 0 2672
spec 1712 762 2673
spec 2665 605 2674
mp 896 2675 999
mp 732 2676 1047
subst 2564 2565 2426 2660 2677
mp 2540 2563 2678
mp 574 2679 1209
subst 2425 2427 1374 2539 2680
refl 2414
law 2682
subst 2424 2414 1374 2681 2683
+ 1374 1215
+ 1381 1221
= 2686 1381
imp 1490 2687
imp 361 2688
+ 1389 1231
= 2690 390
imp 1497 2691
imp 361 2692
all 2693
+ 1398 1242
= 2695 217
imp 1505 2696
imp 395 2697
all 2698
all 2699
+ 55 1513
+ 2701 418
= 2702 217
imp 1515 2703
imp 395 2704
all 2705
all 2706
all 2707
spec 434 1373 447
spec 2708 604 2709
spec 2700 54 2710
spec 2694 1373 2711
spec 2689 0 2712
mp 361 2713 453
mp 1488 2714 1559
= 2415 1374
+ 342 1378
= 2360 2717
+ 2717 0
= 2422 2719
imp 1347 2720
imp 2718 2721
= 2381 8
+ 2381 1
= 2724 11
imp 1347 2725
imp 2723 2726
all 2727
= 2401 8
+ 2401 20
= 2730 11
imp 187 2731
imp 2729 2732
all 2733
all 2734
spec 194 2415 244
spec 2735 1 2736
spec 2728 1374 2737
spec 2722 1215 2738
= 2360 0
+ 54 2367
+ 54 2359
= 2742 0
+ 342 760
+ 55 2744
+ 759 2745
+ 758 2744
= 2747 1373
+ 343 767
+ 766 2749
= 2750 1378
+ 55 2749
+ 771 2752
= 2753 1381
imp 2751 2754
imp 458 2755
+ 362 778
+ 777 2757
= 2758 8
+ 55 2757
+ 782 2760
= 2761 390
imp 2759 2762
imp 458 2763
all 2764
+ 379 790
+ 789 2766
= 2767 8
+ 55 2766
+ 794 2769
= 2770 217
imp 2768 2771
imp 477 2772
all 2773
all 2774
spec 1411 2744 1412
spec 2775 54 2776
spec 2765 1373 2777
spec 2756 0 2778
mp 458 2779 526
+ 55 767
+ 825 2781
= 2782 1422
imp 824 2783
imp 458 2784
+ 55 778
+ 833 2786
= 2787 390
imp 832 2788
imp 458 2789
all 2790
+ 55 790
+ 842 2792
= 2793 217
imp 841 2794
imp 477 2795
all 2796
all 2797
spec 1122 760 1123
spec 2798 54 2799
spec 2791 351 2800
spec 2785 8 2801
mp 458 2802 526
mp 822 2803 893
mp 2748 2780 2804
= 2367 2745
= 2359 0
= 2742 901
imp 2807 2808
imp 899 2809
= 2380 0
+ 54 2380
= 2812 11
imp 2811 2813
imp 905 2814
all 2815
spec 916 2367 917
spec 2816 759 2817
spec 2810 2745 2818
mp 897 2819 953
+ 51 2744
+ 2821 605
+ 2744 604
= 2823 2744
+ 2749 610
= 2825 2749
+ 51 2749
+ 2827 614
= 2828 2752
imp 2826 2829
imp 458 2830
+ 2757 620
= 2832 8
+ 51 2757
+ 2834 624
= 2835 390
imp 2833 2836
imp 458 2837
all 2838
+ 2766 631
= 2840 8
+ 51 2766
+ 2842 635
= 2843 217
imp 2841 2844
imp 477 2845
all 2846
all 2847
+ 396 2454
+ 2849 96
= 2850 8
+ 51 2849
+ 2852 491
= 2853 217
imp 2851 2854
imp 477 2855
all 2856
all 2857
all 2858
spec 507 2744 520
spec 2859 604 2860
spec 2848 54 2861
spec 2839 2744 2862
spec 2831 0 2863
mp 458 2864 526
+ 2781 662
= 2866 2781
imp 2606 2867
imp 361 2868
+ 2786 669
= 2870 390
imp 2612 2871
imp 361 2872
all 2873
+ 2792 679
= 2875 217
imp 2619 2876
imp 395 2877
all 2878
all 2879
+ 55 2454
+ 2881 418
= 2882 217
imp 2496 2883
imp 395 2884
all 2885
all 2886
all 2887
spec 434 760 447
spec 2888 603 2889
spec 2880 54 2890
spec 2874 760 2891
spec 2869 8 2892
mp 361 2893 453
mp 2604 2894 2658
mp 2824 2865 2895
= 2366 2821
+ 350 2749
= 2358 2898
+ 2898 0
= 2359 2900
imp 88 2901
imp 2899 2902
= 2379 8
= 2380 11
imp 187 2905
imp 2904 2906
all 2907
= 2399 8
+ 2399 20
= 2910 11
imp 187 2911
imp 2909 2912
all 2913
all 2914
spec 194 2366 244
spec 2915 0 2916
spec 2908 2821 2917
spec 2903 605 2918
= 2358 0
+ 1054 762
+ 1053 761
= 2922 2744
+ 1058 768
= 2924 2749
+ 1061 772
= 2926 2827
imp 2925 2927
imp 659 2928
+ 1066 779
= 2930 8
+ 1069 783
= 2932 671
imp 2931 2933
imp 659 2934
all 2935
+ 1075 791
= 2937 8
+ 1078 795
= 2939 217
imp 2938 2940
imp 676 2941
all 2942
all 2943
spec 1620 761 1621
spec 2944 1 2945
spec 2936 2744 2946
spec 2929 0 2947
mp 659 2948 707
+ 603 760
= 2950 760
+ 609 767
= 2952 767
+ 1094 826
= 2954 2781
imp 2953 2955
imp 361 2956
+ 619 778
= 2958 8
+ 1101 834
= 2960 390
imp 2959 2961
imp 361 2962
all 2963
+ 630 790
= 2965 8
+ 1109 843
= 2967 217
imp 2966 2968
imp 395 2969
all 2970
all 2971
spec 1659 760 1660
spec 2972 54 2973
spec 2964 760 2974
spec 2957 8 2975
mp 361 2976 453
+ 709 866
= 2978 866
imp 659 2979
imp 458 2980
= 2978 390
imp 2643 2982
imp 458 2983
all 2984
= 2978 217
imp 2643 2986
imp 477 2987
all 2988
all 2989
spec 1688 1 1689
spec 2990 54 2991
spec 2985 1 2992
spec 2981 20 2993
mp 458 2994 526
mp 659 2995 707
mp 2951 2977 2996
mp 2923 2949 2997
= 2358 1699
imp 900 2999
imp 1698 3000
= 2379 11
imp 906 3002
imp 186 3003
all 3004
spec 1713 20 1714
spec 3005 1054 3006
spec 3001 762 3007
mp 1158 3008 1205
mp 896 3009 999
subst 2920 2921 2821 2998 3010
mp 2897 2919 3011
mp 732 3012 1047
subst 2807 2822 2745 2896 3013
mp 2806 2820 3014
subst 2743 2746 1374 2805 3015
spec 197 2367 244
subst 2740 2741 1374 3016 3017
mp 2716 2739 3018
mp 1343 3019 1748
subst 2423 2685 1374 2715 3020
subst 2423 1374 2414 2684 3021
mp 2420 2421 3022
intro 3023
mp 2378 2418 3024
+ 119 0
= 3026 2358
imp 3027 83
all 3028
imp 3029 83
= 118 2379
imp 3031 83
all 3032
imp 3033 83
+ 2379 8
= 2388 3035
imp 3036 83
all 3037
imp 3038 83
imp 264 3039
imp 3034 3040
+ 2552 0
= 3042 2399
imp 3043 83
all 3044
imp 3045 83
+ 2554 0
+ 2399 8
= 3047 3048
imp 3049 83
all 3050
imp 3051 83
imp 92 3052
imp 3046 3053
all 3054
+ 206 111
+ 3056 0
= 3057 96
imp 3058 83
all 3059
imp 3060 83
+ 3056 20
+ 3062 0
= 3063 119
imp 3064 83
all 3065
imp 3066 83
imp 92 3067
imp 3061 3068
all 3069
all 3070
spec 128 28 244
spec 3071 2366 3072
spec 3055 9 3073
spec 3041 0 3074
= 2280 111
imp 3076 83
all 3077
imp 3078 83
= 2286 1832
imp 3080 83
all 3081
imp 3082 83
imp 92 3083
imp 3079 3084
all 3085
+ 206 0
= 3087 96
imp 3088 83
all 3089
imp 3090 83
+ 206 20
+ 3092 0
= 3093 119
imp 3094 83
all 3095
imp 3096 83
imp 92 3097
imp 3091 3098
all 3099
all 3100
spec 128 20 244
spec 3101 8 3102
spec 3086 0 3103
spec 125 20 3104
= 112 8
imp 3106 83
all 3107
imp 3108 83
imp 900 3109
spec 94 20 244
spec 3110 8 3111
subst 238 8 20 244 1868
mp 40 3112 3113
mp 101 3105 3114
spec 93 20 1872
mp 238 3116 244
mp 269 3115 3117
mp 3030 3075 3118
mp 166 3119 244
mp 2374 3025 3120
mp 2365 2368 3121
intro 3122
mp 182 272 3123
mp 158 260 3124
+ 119 20
s 3126
+ 3127 0
= 3128 3126
imp 3129 83
all 3130
imp 3131 83
spec 143 29 244
+ 2358 9
+ 3134 0
= 3135 3126
imp 3136 83
all 3137
imp 3138 83
= 3128 3134
imp 3140 83
all 3141
imp 3142 83
+ 117 96
s 3144
+ 3145 0
+ 2379 130
= 3146 3147
imp 3148 83
all 3149
imp 3150 83
+ 3147 0
= 3152 8
imp 3153 83
all 3154
imp 3155 83
= 3146 8
imp 3157 83
all 3158
imp 3159 83
imp 3156 3160
imp 3151 3161
+ 2552 111
s 3163
+ 3164 0
= 3165 20
imp 3166 83
all 3167
imp 3168 83
= 3165 8
imp 3170 83
all 3171
imp 3172 83
imp 92 3173
imp 3169 3174
all 3175
+ 2366 147
s 29
spec 109 3178 244
spec 3176 3177 3179
spec 3162 29 3180
+ 3178 1
= 3182 3177
spec 3141 1 244
+ 3127 1
= 3185 0
= 0 3134
= 3134 0
+ 2821 1950
+ 2744 758
= 3190 1373
+ 2749 766
= 3192 1378
+ 2827 1956
= 3194 1381
imp 3193 3195
imp 458 3196
+ 2757 777
= 3198 8
+ 2834 1963
= 3200 390
imp 3199 3201
imp 458 3202
all 3203
+ 2766 789
= 3205 8
+ 2842 1971
= 3207 217
imp 3206 3208
imp 477 3209
all 3210
all 3211
spec 2859 758 2860
spec 3212 54 3213
spec 3204 1373 3214
spec 3197 0 3215
mp 458 3216 526
+ 2781 825
= 3218 1422
imp 2475 3219
imp 361 3220
+ 2786 833
= 3222 390
imp 2481 3223
imp 361 3224
all 3225
+ 2792 842
= 3227 217
imp 2488 3228
imp 395 3229
all 3230
all 3231
spec 2888 354 2889
spec 3232 54 3233
spec 3226 351 3234
spec 3221 8 3235
mp 361 3236 453
mp 2473 3237 2537
mp 3191 3217 3238
= 3134 2900
imp 2006 3240
imp 2899 3241
= 3147 11
imp 578 3243
imp 2904 3244
all 3245
spec 2915 147 2916
spec 3246 2821 3247
spec 3242 1950 3248
mp 2897 3249 3011
mp 2005 3250 2080
subst 3188 3189 1374 3239 3251
refl 3177
law 3253
subst 3187 3177 1374 3252 3254
= 3178 1374
= 3127 2717
= 3185 2719
imp 1347 3258
imp 3257 3259
= 3145 8
+ 3145 1
= 3262 11
imp 1347 3263
imp 3261 3264
all 3265
= 3164 8
+ 3164 20
= 3268 11
imp 187 3269
imp 3267 3270
all 3271
all 3272
spec 194 3178 244
spec 3273 1 3274
spec 3266 1374 3275
spec 3260 1215 3276
= 3127 0
+ 54 29
+ 54 3126
= 3280 0
= 29 2745
= 3126 0
= 3280 901
imp 3283 3284
imp 899 3285
= 3144 0
+ 54 3144
= 3288 11
imp 3287 3289
imp 905 3290
all 3291
spec 916 29 917
spec 3292 759 3293
spec 3286 2745 3294
mp 897 3295 953
+ 2426 1054
+ 761 1053
= 3298 2744
+ 768 1058
= 3300 2749
+ 2432 1061
= 3302 2752
imp 3301 3303
imp 361 3304
+ 779 1066
= 3306 8
+ 2439 1069
= 3308 390
imp 3307 3309
imp 361 3310
all 3311
+ 791 1075
= 3313 8
+ 2447 1078
= 3315 217
imp 3314 3316
imp 395 3317
all 3318
all 3319
spec 2465 1053 2466
spec 3320 54 3321
spec 3312 2744 3322
spec 3305 0 3323
mp 361 3324 453
+ 826 1094
= 3326 2781
imp 2606 3327
imp 458 3328
+ 834 1101
= 3330 390
imp 2612 3331
imp 458 3332
all 3333
+ 843 1109
= 3335 217
imp 2619 3336
imp 477 3337
all 3338
all 3339
spec 2504 603 2505
spec 3340 54 3341
spec 3334 760 3342
spec 3329 8 3343
mp 458 3344 526
mp 2604 3345 2658
mp 3299 3325 3346
= 3126 2543
imp 187 3348
imp 2542 3349
= 3144 11
imp 900 3351
imp 2547 3352
all 3353
spec 2559 8 2560
spec 3354 2426 3355
spec 3350 1054 3356
mp 2540 3357 2678
mp 1158 3358 1205
subst 3283 3297 2745 3347 3359
mp 3282 3296 3360
subst 3281 2746 1374 2805 3361
spec 197 29 244
subst 3278 3279 1374 3362 3363
mp 3256 3277 3364
mp 1343 3365 1748
subst 3186 2685 1374 2715 3366
subst 3186 1374 3177 3255 3367
mp 3183 3184 3368
intro 3369
mp 3143 3181 3370
+ 2358 0
= 3372 119
imp 3373 83
all 3374
imp 3375 83
+ 2379 0
= 3377 117
imp 3378 83
all 3379
imp 3380 83
+ 117 8
= 3152 3382
imp 3383 83
all 3384
imp 3385 83
imp 166 3386
imp 3381 3387
+ 2399 0
= 3389 2552
imp 3390 83
all 3391
imp 3392 83
+ 2910 0
+ 2552 8
= 3394 3395
imp 3396 83
all 3397
imp 3398 83
imp 92 3399
imp 3393 3400
all 3401
+ 207 206
+ 3403 0
= 3404 96
imp 3405 83
all 3406
imp 3407 83
+ 3403 20
+ 3409 0
= 3410 119
imp 3411 83
all 3412
imp 3413 83
imp 92 3414
imp 3408 3415
all 3416
all 3417
spec 128 2366 244
spec 3418 28 3419
spec 3402 147 3420
spec 3388 8 3421
= 28 96
imp 3423 83
all 3424
imp 3425 83
= 97 111
imp 3427 83
all 3428
imp 3429 83
= 3377 1832
imp 3431 83
all 3432
imp 3433 83
imp 3109 3434
imp 3430 3435
= 112 207
imp 3437 83
all 3438
imp 3439 83
+ 207 8
= 118 3441
imp 3442 83
all 3443
imp 3444 83
imp 92 3445
imp 3440 3446
all 3447
spec 2294 20 2295
spec 3448 20 3449
spec 3436 0 3450
spec 2299 20 2300
mp 234 3452 244
mp 3426 3451 3453
spec 3110 0 3111
subst 243 0 20 244 2306
mp 187 3455 3456
mp 105 3454 3457
mp 3376 3422 3458
mp 178 3459 244
mp 3139 3371 3460
mp 3132 3133 3461
intro 3462
mp 1883 1885 3463
mp 92 3125 3464
intro 3465
intro 3466
gen 3467
gen 3468
gen 3469
spec 2357 20 3470
spec 2353 8 3471
spec 2348 0 3472
mp 234 3473 244
mp 238 3474 244
intro 3475
mp 233 244 244
mp 238 3476 3477
intro 3478
mp 234 3479 3477
mp 243 244 3480
intro 3481
mp 242 2344 3482
intro 3483
dne 3484
intro 3485
imp 241 83
imp 239 3487
mp 241 244 244
intro 3489
intro 3490
mp 3488 244 3491
intro 3492
dne 3493
mp 241 3486 3494
intro 3495
mp 239 244 244
intro 3497
intro 3498
mp 3488 244 3499
intro 3500
dne 3501
mp 239 3496 3502
intro 3503
imp 237 83
imp 235 3505
mp 237 244 244
intro 3507
intro 3508
mp 3506 244 3509
intro 3510
dne 3511
mp 237 3504 3512
intro 3513
mp 235 244 244
intro 3515
intro 3516
mp 3506 244 3517
intro 3518
dne 3519
mp 235 3514 3520
intro 3521
intro 3522
gen 3523
gen 3524
gen 3525
gen 3526
intro 3527
v n7
* 3529 8
+ 3530 207
* 206 8
+ 3532 111
+ 3531 3533
= 3534 0
* 208 0
+ 3536 210
+ 3529 206
* 3538 8
+ 207 111
+ 3539 3540
= 3541 0
+ 70 210
* 96 8
+ 3544 3540
+ 3544 0
= 3545 3546
refl 3543
law 3548
subst 3547 210 8 244 3549
+ 64 3540
= 3541 3551
refl 3537
law 3553
subst 3552 208 20 244 3554
subst 3542 3543 217 3550 3555
* 0 207
* 0 206
+ 3558 2379
+ 3557 3559
= 0 3541
+ 3557 3558
+ 3562 2379
* 8 206
* 8 3529
+ 3564 3565
+ 3566 0
+ 3565 0
+ 3564 3568
= 3567 3569
* 20 3529
+ 3571 8
+ 3572 0
+ 3571 11
= 3573 3574
all 3575
spec 26 3557 244
spec 3576 3558 3577
spec 3570 2379 3578
+ 3562 210
+ 3566 3540
= 3581 3567
+ 0 207
= 2280 3583
spec 18 111 244
spec 3584 96 3585
refl 3580
law 3587
subst 3582 210 2379 3586 3588
+ 0 3540
= 3541 3590
= 3539 0
* 3403 0
+ 206 3529
* 3594 8
= 3595 0
+ 214 212
+ 3532 3530
= 3598 0
+ 3557 212
+ 3564 3530
+ 3564 0
= 3601 3602
* 3529 0
* 0 3529
= 3604 3605
spec 66 206 244
spec 3606 0 3607
refl 3600
law 3609
subst 3603 212 3558 3608 3610
+ 0 3530
= 3598 3612
= 212 3558
spec 66 207 244
spec 3614 0 3615
refl 3597
law 3617
subst 3613 214 3557 3616 3618
subst 3599 3600 3562 3611 3619
* 3594 0
+ 212 3604
= 3621 3622
+ 3529 8
* 3624 0
+ 3604 59
= 3625 3626
all 3627
spec 80 207 244
spec 3628 206 3629
spec 3623 0 3630
subst 3596 3597 3562 3620 3631
= 3539 64
+ 3529 0
+ 0 3529
= 3634 3635
spec 18 206 244
spec 3636 207 3637
refl 3536
law 3639
subst 3633 208 3403 3638 3640
subst 3592 3593 3562 3632 3641
subst 3591 3536 3562 3642 3554
subst 3542 3580 3563 3589 3643
subst 3542 3563 3560 3579 3644
subst 3561 3537 3560 3645 3554
+ 3558 111
+ 3557 96
+ 3647 3648
+ 3565 207
+ 3564 111
+ 3650 3651
= 3652 0
+ 3557 2379
+ 3558 3654
+ 3565 3602
= 3656 3569
v n8
* 20 3658
+ 3659 11
+ 3659 0
+ 8 3661
= 3660 3662
all 3663
spec 37 3558 244
spec 3664 3557 3665
spec 3657 2379 3666
+ 111 3648
+ 3558 3668
+ 207 3651
+ 3565 3670
= 3671 3568
= 3670 0
+ 3557 210
+ 3564 3540
= 3675 3602
refl 3674
law 3677
subst 3676 210 2379 3586 3678
+ 207 3602
+ 3564 2280
= 3680 3681
+ 206 11
+ 8 3087
= 3683 3684
all 3685
spec 37 111 244
spec 3686 3557 3687
spec 3682 96 3688
subst 3673 3674 3654 3679 3689
refl 3669
law 3691
subst 3672 3668 3654 3690 3692
+ 3650 0
+ 3565 2280
= 3694 3695
+ 3659 8
+ 3697 0
= 3698 3660
all 3699
spec 26 3558 244
spec 3700 111 3701
spec 3696 3648 3702
subst 3653 3669 3655 3693 3703
subst 3653 3655 3560 3667 3704
+ 3647 215
+ 3650 3533
= 3707 3694
+ 0 111
= 3533 3709
refl 215
law 3711
subst 3710 214 3557 3616 3712
refl 3706
law 3714
subst 3708 215 3648 3713 3715
+ 0 3533
= 3534 3717
= 3531 3583
refl 213
law 3720
subst 3719 212 3558 3608 3721
refl 216
law 3723
subst 3718 213 3647 3722 3724
subst 3535 3706 3649 3716 3725
subst 3535 3649 3560 3705 3726
subst 3535 3560 3537 3646 3727
subst 3535 3537 217 3556 3728
intro 3729
intro 3730
gen 3731
gen 3732
gen 3733
gen 3734
gen 3735
gen 3736
gen 3737
mp 227 3528 3738
intro 3739
+ 365 8
= 0 3741
= 3741 0
spec 6 0 244
= 3741 16
refl 200
law 3746
subst 3745 199 1 1021 3747
subst 3743 5 0 3744 3748
subst 3742 200 0 3749 3747
subst 187 0 200 3750 244
intro 3751
gen 3752
gen 3753
gen 3754
mp 205 3740 3755
intro 3756
+ 0 54
spec 18 0 244
spec 17 54 3759
+ 8 54
= 0 3761
= 3761 0
s 2
s 1179
= 3765 147
refl 3764
law 3767
subst 3766 2 0 1009 3768
addS 0 1
law 3770
subst 3763 3764 147 3769 3771
refl 3758
law 3773
subst 3762 3758 147 3772 3774
subst 2006 3758 196 3760 3775
gen 3776
mp 198 3757 3777
intro 3778
= 210 0
= 2358 28
refl 2366
law 3782
subst 3781 20 0 244 3783
+ 0 96
= 210 3785
refl 188
law 3787
subst 3786 96 8 244 3788
subst 3780 2366 11 3784 3789
intro 3790
intro 3791
gen 3792
gen 3793
gen 3794
gen 3795
mp 195 3779 3796
intro 3797
imp 158 83
spec 180 0 244
spec 179 8 3800
mp 3799 3801 244
mp 166 244 3802
intro 3803
dne 3804
intro 3805
gen 3806
gen 3807
mp 185 3798 3808
intro 3809
imp 243 83
spec 169 0 244
spec 168 8 3812
imp 105 83
imp 3814 269
spec 160 8 244
spec 3815 0 3816
mp 154 3817 244
mp 158 3813 3818
spec 2299 0 2300
subst 243 0 8 244 2306
mp 88 3820 3821
mp 92 244 3822
intro 3823
mp 3811 3819 3824
intro 3825
gen 3826
gen 3827
mp 181 3810 3828
intro 3829
= 131 20
imp 3831 83
all 3832
imp 3833 83
spec 143 8 244
imp 92 264
imp 1814 3836
= 1815 20
imp 3838 83
all 3839
imp 3840 83
imp 92 1863
imp 3841 3842
all 3843
spec 109 9 244
spec 3844 0 3845
spec 3837 8 3846
imp 187 83
imp 3848 264
imp 105 3849
spec 169 8 244
spec 3850 0 3851
mp 92 3852 244
mp 162 3853 244
mp 166 3847 3854
mp 158 3855 244
mp 3834 3835 3856
intro 3857
dne 3858
intro 3859
intro 3860
gen 3861
gen 3862
mp 174 3830 3863
intro 3864
spec 152 0 244
mp 146 3866 244
spec 1817 0 244
= 2261 0
= 0 117
refl 119
law 3871
subst 3870 119 20 244 3872
refl 20
law 3874
subst 2346 20 119 3873 3875
= 2261 112
subst 238 8 147 244 1868
+ 54 3785
+ 96 147
+ 111 9
= 0 3881
= 3881 0
+ 96 196
+ 111 1051
= 3885 0
+ 54 97
+ 54 1832
= 3888 196
= 112 3709
spec 18 96 244
spec 3890 0 3891
refl 3887
law 3893
subst 3889 97 3785 3892 3894
+ 111 196
+ 54 112
= 3896 3897
+ 207 11
+ 8 2280
= 3899 3900
all 3901
spec 37 96 244
spec 3902 54 3903
spec 3898 0 3904
subst 3886 3887 3879 3895 3905
= 3881 112
refl 3880
law 3908
subst 3907 147 196 3776 3909
subst 3883 3884 3879 3906 3910
subst 3882 3880 3879 3911 3909
+ 547 0
+ 907 8
= 3914 0
+ 907 0
= 3916 3897
+ 1051 0
+ 54 11
= 3918 3919
all 3920
spec 26 54 244
spec 3921 96 3922
spec 3917 0 3923
subst 3915 3887 3879 3895 3924
= 2261 16
+ 96 54
spec 3890 54 3891
+ 111 54
= 0 3929
= 3929 0
+ 96 1
s 3932
+ 111 1
s 3934
= 3935 147
add0 96
law 3937
refl 3933
law 3939
subst 3936 3932 96 3938 3940
addS 96 1
law 3942
subst 3931 3933 228 3941 3943
refl 3927
law 3945
subst 3930 3927 228 3944 3946
subst 1703 3927 547 3928 3947
refl 229
law 3949
subst 3926 228 547 3948 3950
subst 3869 3913 3879 3925 3951
subst 3869 3879 3880 3912 3952
subst 3877 147 8 3878 3953
subst 3869 119 20 3876 3954
mp 1811 3868 3955
intro 3956
mp 1819 244 3957
intro 3958
gen 3959
mp 150 3867 3960
intro 3961
dne 3962
mp 1814 244 3963
intro 3964
= 96 97
subst 243 0 1 244 2306
= 0 3932
refl 968
law 3969
subst 3968 968 20 970 3970
subst 3966 1 0 3967 3971
subst 900 28 8 244 3972
mp 40 244 3973
intro 3974
dne 3975
mp 1814 244 3976
intro 3977
mp 146 3965 3978
intro 3979
dne 3980
mp 1814 244 3981
intro 3982
gen 3983
mp 91 244 3984
intro 3985
dne 3986
intro 3987
intro 3988
gen 3989
gen 3990
mp 170 3865 3991
intro 3992
= 11 130
imp 3994 83
all 3995
imp 3996 83
imp 182 3997
all 3998
imp 160 3999
all 4000
imp 86 83
= 11 1
imp 4003 83
all 4004
imp 4005 83
imp 4002 4006
all 4007
ind 160
spec 86 0 244
mp 86 244 4010
intro 4011
dne 4012
intro 4013
gen 4014
mp 4008 4009 4015
= 11 249
imp 4017 83
all 4018
imp 4019 83
spec 137 0 244
spec 136 20 4021
imp 3109 83
imp 4023 2337
spec 4024 0 244
= 1815 9
imp 4026 83
all 4027
imp 4028 83
imp 3109 4029
spec 137 20 244
spec 4030 0 4031
mp 105 4032 244
subst 1863 147 8 3878 4033
mp 1814 244 4034
intro 4035
mp 3814 4025 4036
mp 269 4022 4037
subst 4020 147 8 3878 4038
mp 2256 244 4039
intro 4040
gen 4041
mp 150 3867 4042
intro 4043
dne 4044
mp 3997 244 4045
intro 4046
spec 86 9 244
subst 1810 1 0 3967 4048
mp 3997 244 4049
intro 4050
mp 146 4047 4051
intro 4052
dne 4053
intro 4054
gen 4055
intro 4056
gen 4057
mp 4001 4016 4058
mp 161 3993 4059
intro 4060
= 147 1
imp 4062 83
= 9 147
imp 4064 83
all 4065
imp 4066 83
imp 4063 4067
imp 152 4068
all 4069
imp 1739 83
= 1 147
imp 4072 83
all 4073
imp 4074 83
imp 4071 4075
ind 152
mp 1739 244 1745
intro 4078
dne 4079
intro 4080
mp 4076 4077 4081
= 147 147
spec 4065 0 244
refl 147
law 4085
mp 4083 4084 4086
intro 4087
intro 4088
intro 4089
gen 4090
mp 4070 4082 4091
mp 153 4061 4092
intro 4093
nz 0
law 4095
+ 8 147
= 4097 1179
+ 0 9
= 4099 2
= 9 1
imp 4100 4101
+ 0 130
= 4103 16
imp 4104 1859
all 4105
spec 49 147 244
spec 4106 1 4107
spec 4102 8 4108
+ 20 9
= 4110 0
+ 130 8
= 4112 0
= 0 968
refl 1179
law 4115
subst 4114 1179 8 1181 4116
subst 4113 8 1179 4117 244
+ 54 16
= 0 4112
+ 756 8
= 4121 0
+ 54 21
= 4123 196
= 28 45
spec 18 8 244
spec 4125 0 4126
refl 3919
law 4128
subst 4124 11 16 4127 4129
+ 756 0
+ 54 28
= 4131 4132
spec 3921 8 3922
spec 4133 0 4134
subst 4122 3919 4119 4130 4135
= 4112 16
spec 4125 54 4126
+ 20 54
= 0 4139
= 4139 0
s 968
= 4142 147
refl 3765
law 4144
subst 4143 1179 8 1181 4145
addS 8 1
law 4147
subst 4141 3765 9 4146 4148
refl 3761
law 4150
subst 4140 3761 9 4149 4151
subst 578 3761 1051 4138 4152
refl 10
law 4154
subst 4137 9 1051 4153 4155
subst 4113 3918 4119 4136 4156
subst 4120 10 4119 4157 4155
+ 8 196
+ 20 1051
= 4160 0
+ 20 196
= 4162 4132
+ 96 11
+ 8 97
= 4164 4165
all 4166
spec 37 8 244
spec 4167 54 4168
spec 4163 0 4169
subst 4161 3919 4119 4130 4170
= 4110 28
refl 4097
law 4173
subst 4172 147 196 3776 4174
subst 4111 4159 4119 4171 4175
subst 4111 4119 10 4158 4176
subst 4111 10 1179 4118 4177
mp 4098 4109 4178
mp 4062 4096 4179
mp 83 244 4180
intro 4181
gen 4182
mp 141 244 4183
intro 4184
dne 4185
intro 4186
gen 4187
mp 144 4094 4188
intro 4189
= 229 130
imp 4191 83
all 4192
imp 4193 83
spec 4192 0 244
= 284 147
= 0 119
refl 28
law 4198
subst 4197 28 8 244 4199
subst 238 8 28 4200 1868
+ 54 45
s 28
s 119
= 0 4204
= 4204 0
+ 45 54
+ 8 96
+ 4208 54
= 4209 0
+ 0 756
= 4159 3919
spec 37 0 244
spec 36 54 4213
spec 4212 20 4214
+ 0 4139
+ 8 3927
= 4217 11
= 97 3785
spec 18 20 244
spec 4219 54 4220
refl 4216
law 4222
subst 4218 4139 756 4221 4223
+ 4208 0
= 4225 4165
spec 26 0 244
spec 25 20 4227
spec 4226 54 4228
subst 4210 4216 4211 4224 4229
subst 4210 4211 4202 4215 4230
s 45
= 0 4209
+ 45 1
s 4234
+ 4208 1
s 4236
= 4237 147
add0 45
law 4239
refl 4235
law 4241
subst 4238 4234 45 4240 4242
addS 45 1
law 4244
subst 4210 4235 4232 4243 4245
refl 4207
law 4247
subst 4233 4207 4232 4246 4248
= 4204 147
spec 4219 0 4220
refl 4203
law 4252
subst 4250 28 45 4251 4253
subst 4206 4232 4207 4249 4254
subst 4206 4207 4202 4231 4255
subst 4205 4203 4202 4256 4253
+ 547 8
= 4258 0
+ 54 119
= 4260 196
refl 4132
law 4262
subst 4261 28 45 4251 4263
= 3913 3887
spec 3921 20 3922
spec 4265 0 4266
subst 4259 4132 4202 4264 4267
= 284 16
= 0 3927
= 3927 0
= 3933 147
refl 4142
law 4273
subst 4272 968 20 970 4274
addS 20 1
law 4276
subst 4271 4142 130 4275 4277
refl 4139
law 4279
subst 4270 4139 130 4278 4280
subst 584 4139 756 4221 4281
refl 131
law 4283
subst 4269 130 756 4282 4284
subst 601 4131 4202 4268 4285
subst 601 4202 4203 4257 4286
subst 4196 28 8 4201 4287
mp 132 4195 4288
intro 4289
mp 4194 244 4290
intro 4291
gen 4292
mp 91 244 4293
intro 4294
dne 4295
intro 4296
gen 4297
gen 4298
mp 138 4190 4299
intro 4300
= 3042 117
imp 4302 83
all 4303
imp 4304 83
= 3057 2552
imp 4306 83
all 4307
imp 4308 83
+ 2552 11
= 4310 117
spec 4307 11 244
+ 3056 21
= 4313 3785
= 0 207
= 0 3092
refl 3441
law 4317
subst 4316 3441 111 244 4318
refl 111
law 4320
subst 4315 111 3441 4319 4321
= 4313 3093
= 0 1832
refl 97
law 4325
subst 4324 97 20 244 4326
subst 2346 20 97 4327 3875
= 4313 0
+ 96 207
+ 8 4330
+ 0 4331
+ 3441 97
+ 3092 1832
= 0 4334
= 4334 0
+ 8 207
+ 4337 3785
+ 20 206
+ 8 111
+ 4339 4340
= 4341 0
+ 0 4330
+ 8 4343
spec 4167 0 4168
spec 35 4330 4345
+ 207 3785
+ 8 4347
+ 206 4340
+ 20 4349
= 4350 28
= 4349 0
+ 0 2552
+ 8 3056
= 4354 11
+ 0 206
= 3087 4356
spec 18 207 244
spec 4357 96 4358
refl 4353
law 4360
subst 4355 2552 4330 4359 4361
+ 3529 11
+ 8 3634
= 4363 4364
all 4365
spec 37 207 244
spec 4366 0 4367
spec 3685 96 4368
subst 4352 4353 4343 4362 4369
refl 4348
law 4371
subst 4351 4347 4343 4370 4372
+ 4339 0
+ 20 3087
= 4374 4375
= 3026 4164
all 4377
spec 26 8 244
spec 4378 207 4379
spec 4376 3785 4380
subst 4342 4348 4344 4373 4381
subst 4342 4344 4332 4346 4382
+ 4337 97
+ 4339 1832
= 4385 4374
refl 4384
law 4387
subst 4386 97 3785 3892 4388
+ 0 1832
= 4334 4390
spec 4357 8 4358
refl 4333
law 4393
subst 4391 3441 4337 4392 4394
subst 4336 4384 4338 4389 4395
subst 4336 4338 4332 4383 4396
subst 4335 4333 4332 4397 4394
+ 4330 16
+ 111 206
+ 4400 2366
= 4401 0
+ 0 4337
+ 96 4403
+ 8 4339
+ 111 4405
= 4406 0
+ 96 4337
+ 0 4408
+ 111 4339
+ 8 4410
= 4411 11
+ 111 28
+ 20 112
= 4413 4414
spec 3902 8 3903
spec 4415 207 4416
refl 4409
law 4418
subst 4412 4408 4331 4417 4419
+ 111 11
+ 8 112
= 4421 4422
spec 3902 0 3903
spec 4423 4337 4424
subst 4407 4409 4332 4420 4425
+ 207 16
+ 96 4427
+ 206 2366
+ 111 4429
= 4430 112
= 4429 0
+ 0 3441
+ 8 3092
= 4434 11
refl 4433
law 4436
subst 4435 3441 4337 4392 4437
spec 3685 8 4368
subst 4432 4433 4403 4438 4439
refl 4428
law 4441
subst 4431 4427 4403 4440 4442
+ 4400 0
+ 111 3087
= 4444 4445
+ 3441 0
= 4447 3899
all 4448
spec 26 96 244
spec 4449 207 4450
spec 4446 16 4451
subst 4402 4428 4404 4443 4452
subst 4402 4404 4332 4426 4453
+ 4330 11
+ 4400 21
= 4456 4444
refl 4455
law 4458
subst 4457 11 16 4127 4459
+ 0 21
= 4313 4461
refl 4310
law 4463
subst 4462 2552 4330 4359 4464
subst 4329 4455 4399 4460 4465
subst 4329 4399 4332 4454 4466
subst 4329 4332 4333 4398 4467
subst 4323 97 20 4328 4468
subst 4314 3441 111 4322 4469
mp 4311 4312 4470
intro 4471
mp 4309 244 4472
intro 4473
gen 4474
mp 100 244 4475
intro 4476
dne 4477
mp 4305 244 4478
intro 4479
gen 4480
mp 115 244 4481
intro 4482
dne 4483
intro 4484
intro 4485
gen 4486
gen 4487
gen 4488
gen 4489
mp 129 4301 4490
intro 4491
= 112 20
imp 4493 83
all 4494
imp 4495 83
= 4421 20
spec 2282 11 244
+ 207 21
= 4499 0
= 4499 16
= 0 2285
refl 1832
law 4503
subst 4502 1832 96 244 4504
refl 96
law 4506
subst 2350 96 1832 4505 4507
+ 0 4340
+ 1832 0
+ 2285 8
= 0 4511
= 4511 0
+ 4340 0
+ 20 207
+ 4515 8
= 4516 0
+ 8 3709
spec 35 111 4345
+ 20 3441
= 4520 28
spec 3584 0 3585
refl 4422
law 4523
subst 4521 112 3709 4522 4524
+ 4515 0
+ 20 2280
= 4526 4527
spec 4378 111 4379
spec 4528 0 4529
subst 4517 4422 4518 4525 4530
subst 4517 4518 4509 4519 4531
= 4511 16
spec 3584 8 3585
refl 4510
law 4535
subst 4533 1832 4340 4534 4536
subst 4513 4514 4509 4532 4537
subst 4512 4510 4509 4538 4536
+ 111 16
+ 207 2366
= 4541 0
+ 8 2285
= 4543 11
refl 4390
law 4545
subst 4544 1832 4340 4534 4546
spec 3686 0 3687
spec 3901 8 4548
subst 4542 4390 4509 4547 4549
= 4499 2280
refl 4421
law 4552
subst 4551 11 16 4127 4553
subst 4500 4540 4509 4550 4554
subst 4500 4509 4510 4539 4555
subst 4501 1832 96 4508 4556
subst 4500 97 20 4328 4557
mp 4497 4498 4558
intro 4559
mp 2284 244 4560
intro 4561
gen 4562
mp 100 244 4563
intro 4564
dne 4565
mp 4496 244 4566
intro 4567
gen 4568
mp 100 244 4569
intro 4570
dne 4571
intro 4572
intro 4573
gen 4574
gen 4575
gen 4576
mp 110 4492 4577
intro 4578
= 1179 0
spec 90 1 244
= 968 0
subst 4582 8 0 244 1181
mp 4580 4581 4583
intro 4584
intro 4585
gen 4586
gen 4587
mp 95 4579 4588
intro 4589
spec 84 0 244
mp 6 4591 3744
intro 4592
gen 4593
mp 87 4590 4594
intro 4595
* 188 8
= 4597 0
* 0 21
* 8 188
= 4600 0
* 0 20
+ 4602 64
* 8 96
* 8 20
+ 4604 4605
= 4606 0
+ 70 64
+ 3544 4605
= 4609 3546
spec 66 0 244
spec 65 8 4611
refl 4608
law 4613
subst 4610 64 59 4612 4614
+ 0 4605
= 4606 4616
spec 65 20 4611
refl 4603
law 4619
subst 4617 4602 70 4618 4620
subst 4607 4608 77 4615 4621
* 8 97
+ 4604 59
= 4623 4624
spec 74 0 244
spec 73 20 4626
spec 4625 8 4627
subst 4601 4603 77 4622 4628
* 188 0
* 0 188
= 4630 4631
spec 66 21 244
spec 4632 0 4633
subst 4598 4599 77 4629 4634
gen 4635
gen 4636
gen 4637
mp 81 4596 4638
intro 4639
* 20 4097
* 20 147
+ 69 4642
= 4641 4643
imp 72 4644
all 4645
* 8 2
* 8 1
+ 59 4648
= 4647 4649
ind 72
* 20 1179
= 4652 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 4656 4657
* 20 1
= 0 4659
mul0 8
law 4661
refl 4648
law 4663
subst 4660 4648 1 4662 4664
refl 4655
law 4666
subst 4658 1 4648 4665 4667
= 0 4656
add0 59
law 4670
subst 4669 4655 59 4671 4667
subst 4654 4655 4649 4668 4672
= 4652 70
refl 4647
law 4675
subst 4674 2 0 1009 4676
subst 4653 59 4649 4673 4677
mp 4650 4651 4678
* 96 4110
= 4680 0
* 20 12
s 21
* 96 4683
= 4684 0
+ 68 20
* 96 21
+ 4687 96
= 4688 0
+ 71 20
* 96 20
+ 4691 3544
+ 4692 96
= 4693 0
+ 70 20
+ 69 4695
+ 3544 96
+ 4691 4697
+ 4691 0
= 4698 4699
* 96 9
= 0 4701
mulS 20 0
law 4703
refl 4642
law 4705
subst 4702 4642 4695 4704 4706
refl 4696
law 4708
subst 4700 4695 4642 4707 4709
+ 4692 0
+ 4691 3546
= 4711 4712
* 111 96
+ 4714 8
+ 4715 0
+ 4714 11
= 4716 4717
all 4718
spec 26 69 244
spec 4719 70 4720
spec 4713 20 4721
subst 4694 4696 4643 4710 4722
= 4688 3785
refl 4686
law 4725
subst 4724 68 71 244 4726
subst 4689 4690 4643 4723 4727
mulS 20 11
law 4729
subst 4685 4686 4643 4728 4730
* 96 0
= 4680 4732
addS 8 0
law 4734
refl 4641
law 4736
subst 4733 4097 12 4735 4737
subst 4681 4682 4643 4731 4738
intro 4739
gen 4740
mp 4646 4679 4741
gen 4742
gen 4743
mp 75 4640 4744
intro 4745
* 8 147
* 147 8
= 4747 4748
imp 65 4749
all 4750
* 0 1
= 4752 51
ind 65
= 4648 0
= 0 350
refl 51
law 4757
subst 4756 51 1 993 4758
mul0 0
law 4760
subst 4755 1 51 4759 4761
mp 4753 4754 4762
* 20 9
= 4764 0
+ 59 8
+ 69 20
= 4767 0
+ 64 8
* 9 20
= 0 4770
spec 62 0 244
spec 61 8 4772
refl 4748
law 4774
subst 4771 4748 4769 4773 4775
= 4767 45
refl 4766
law 4778
subst 4777 59 64 244 4779
subst 4768 4769 4748 4776 4780
mulS 8 0
law 4782
subst 4765 4766 4748 4781 4783
intro 4784
gen 4785
mp 4751 4763 4786
gen 4787
mp 67 4746 4788
intro 4789
* 9 147
+ 4747 147
= 4791 4792
imp 61 4793
all 4794
* 147 1
+ 4752 1
= 4796 4797
ind 61
* 9 1
= 4800 0
+ 4648 1
= 0 4802
add0 4752
law 4804
refl 4797
law 4806
subst 4803 4797 4752 4805 4807
= 0 4648
refl 4752
law 4810
subst 4809 4752 1 4761 4811
subst 1347 4752 4797 4808 4812
mul0 147
law 4814
subst 4801 1 4797 4813 4815
mp 4798 4799 4816
* 130 9
= 4818 0
+ 58 9
* 130 8
+ 4821 130
= 4822 0
+ 60 9
+ 69 8
+ 4825 130
= 4826 0
+ 60 8
s 4828
+ 4825 20
s 4830
= 4831 0
+ 4766 0
s 4833
+ 4767 8
s 4835
= 4836 0
+ 4766 147
+ 4767 9
= 4839 4099
= 0 4764
refl 4747
law 4842
subst 4841 4747 4766 4783 4843
refl 4838
law 4845
subst 4840 4766 4747 4844 4846
= 0 4839
addS 4766 0
law 4849
subst 4848 4838 4834 4850 4846
subst 4837 4838 4792 4847 4851
= 4831 147
+ 4825 0
+ 4657 8
= 4854 4855
+ 4691 8
+ 4857 0
+ 4699 8
= 4858 4859
all 4860
spec 32 59 244
spec 4861 0 4862
spec 4856 8 4863
refl 4829
law 4865
subst 4853 4828 4833 4864 4866
subst 4832 4834 4792 4852 4867
addS 60 8
law 4869
subst 4827 4829 4792 4868 4870
= 4822 4103
refl 4820
law 4873
subst 4872 58 60 244 4874
subst 4823 4824 4792 4871 4875
mulS 9 0
law 4877
subst 4819 4820 4792 4876 4878
intro 4879
gen 4880
mp 4795 4817 4881
gen 4882
mp 63 4790 4883
intro 4884
* 54 147
= 4886 147
imp 56 4887
all 4888
* 54 1
= 4890 1
ind 56
mul0 54
law 4893
mp 4891 4892 4894
* 54 9
= 4896 0
+ 342 54
= 4898 0
s 866
+ 342 1
s 4901
= 4902 0
s 55
s 342
= 4905 147
refl 4904
law 4907
subst 4906 55 0 244 4908
= 4902 147
add0 55
law 4911
refl 4900
law 4913
subst 4910 866 55 4912 4914
subst 4903 4904 147 4909 4915
addS 55 1
law 4917
subst 4899 4900 147 4916 4918
mulS 54 0
law 4920
subst 4897 530 147 4919 4921
intro 4922
gen 4923
mp 4889 4895 4924
mp 57 4885 4925
intro 4926
* 1 147
= 4928 1
imp 52 4929
all 4930
* 1 1
= 4932 1
ind 52
mul0 1
law 4935
mp 4933 4934 4936
* 1 9
= 4938 0
+ 350 1
= 4940 0
add0 51
law 4942
subst 4941 51 1 244 4943
mulS 1 0
law 4945
subst 4939 709 1 4944 4946
intro 4947
gen 4948
mp 4931 4937 4949
mp 53 4927 4950
intro 4951
= 97 28
= 96 20
imp 4953 4954
= 112 11
imp 4956 1708
all 4957
spec 43 20 244
spec 4958 8 4959
spec 4955 0 4960
= 4208 0
spec 17 8 3759
subst 4962 16 11 4963 244
subst 2564 45 11 4964 4251
mp 39 4961 4965
intro 4966
gen 4967
gen 4968
gen 4969
mp 50 4952 4970
intro 4971
+ 20 147
= 4973 4097
imp 4974 40
imp 41 4975
all 4976
= 1179 2
imp 4978 88
ind 41
subst 4582 2 0 1009 244
subst 187 1179 0 4981 4117
intro 4982
mp 4979 4980 4983
= 4203 12
inj 28 11
law 4986
+ 96 9
= 4988 0
subst 4989 4097 12 4735 244
= 0 4988
addS 20 0
law 4992
refl 4973
law 4994
subst 4991 4973 4203 4993 4995
subst 4206 4973 12 4990 4996
mp 4985 4987 4997
mp 39 244 4998
intro 4999
intro 5000
gen 5001
mp 4977 4984 5002
gen 5003
gen 5004
mp 44 4972 5005
intro 5006
+ 96 21
= 5008 0
+ 188 8
= 5010 0
+ 20 97
= 3372 5012
spec 4378 20 4379
spec 5013 0 5014
= 5010 16
spec 4219 8 4220
refl 22
law 5018
subst 5016 21 2366 5017 5019
subst 5011 2367 34 5015 5020
= 0 5010
+ 188 0
+ 96 28
= 5023 5024
= 4510 4421
all 5026
spec 26 20 244
spec 5027 8 5028
spec 5025 0 5029
subst 5022 22 23 5030 5019
subst 5009 22 34 5021 5031
gen 5032
gen 5033
gen 5034
mp 38 5007 5035
intro 5036
+ 20 16
= 0 3126
spec 5027 0 5028
spec 4377 8 5040
refl 29
law 5042
subst 5039 29 5038 5041 5043
= 5008 97
refl 23
law 5046
subst 5045 11 16 4127 5047
subst 5009 5038 29 5044 5048
subst 5011 23 29 5049 5030
gen 5050
gen 5051
gen 5052
mp 33 5037 5053
intro 5054
+ 21 147
+ 20 4097
= 5056 5057
imp 24 5058
all 5059
+ 11 1
+ 8 2
= 5061 5062
ind 24
+ 21 1
= 5065 0
= 21 28
= 0 1179
refl 2
law 5069
subst 5068 2 0 1009 5070
refl 11
law 5072
subst 5067 0 2 5071 5073
add0 11
law 5075
subst 5066 11 5062 5074 5076
mp 5063 5064 5077
+ 188 9
= 5079 0
s 22
s 5010
= 5082 0
s 23
s 5008
= 5085 0
+ 20 12
+ 96 4683
= 5088 97
= 0 4110
subst 5090 4097 12 4735 4174
refl 5087
law 5092
subst 5089 12 4097 5091 5093
= 0 5088
addS 20 11
law 5096
subst 5095 5087 5084 5097 5093
subst 5086 5087 5057 5094 5098
= 5082 147
refl 5081
law 5101
subst 5100 22 23 244 5102
subst 5083 5084 5057 5099 5103
addS 21 0
law 5105
subst 5080 5081 5057 5104 5106
intro 5107
gen 5108
mp 5060 5078 5109
gen 5110
gen 5111
mp 27 5055 5112
intro 5113
+ 147 8
= 4097 5115
imp 17 5116
all 5117
= 2 5
ind 17
= 0 1173
refl 5
law 5122
subst 5121 5 0 3744 5123
subst 4580 0 5 5124 1009
mp 5119 5120 5125
= 4683 0
s 16
+ 9 20
= 0 5129
spec 14 0 244
spec 13 8 5131
refl 5115
law 5133
subst 5130 5115 5128 5132 5134
= 4683 147
refl 12
law 5137
subst 5136 11 16 244 5138
subst 5127 5128 5115 5135 5139
subst 4111 12 5115 5140 4735
intro 5141
gen 5142
mp 5118 5126 5143
gen 5144
mp 19 5114 5145
intro 5146
+ 9 147
s 4097
= 5148 5149
imp 13 5150
all 5151
+ 147 1
= 5153 3764
ind 13
+ 9 1
= 5156 0
subst 4064 0 2 5071 4086
add0 147
law 5159
subst 5157 147 3764 5158 5160
mp 5154 5155 5161
+ 130 9
= 5163 0
s 10
s 4112
= 5166 0
s 12
s 4683
= 5169 147
refl 5168
law 5171
subst 5170 12 4097 5091 5172
= 5166 147
refl 5165
law 5175
subst 5174 10 12 244 5176
subst 5167 5168 5149 5173 5177
addS 9 0
law 5179
subst 5164 5165 5149 5178 5180
intro 5181
gen 5182
mp 5152 5162 5183
gen 5184
mp 15 5147 5185
intro 5186
+ 1 147
= 5188 147
imp 6 5189
all 5190
ind 6
mp 659 5192 1015
+ 1 9
= 5194 0
s 5
s 1173
= 5197 147
refl 5196
law 5199
subst 5198 5 0 244 5200
addS 1 0
law 5202
subst 5195 5196 147 5201 5203
intro 5204
gen 5205
mp 5191 5193 5206
mp 7 5187 5207
intro 5208
gen 1009
mp 4 5209 5210"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (n2 = n1)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (n3 = n1)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n3 = (Nat.succ n1))) → False)) → False) → (n3 = n2))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (n2 = n1)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n2 = (Nat.succ n1)))) → ((((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (n3 = n1)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n3 = (Nat.succ n1)))) → (n3 = n2))))))) :=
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
