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
  peanis_table% "v n7
s 0
v n0
+ 1 2
v n9
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n8
= 3 10
imp 11 6
all 12
imp 13 6
v n5
v n4
+ 15 16
= 17 10
v n3
+ 15 19
= 20 0
z
= 10 22
v n1
v n6
+ 16 25
= 24 26
imp 23 27
s 22
+ 29 2
= 30 4
imp 31 6
all 32
imp 33 6
v n2
s 35
+ 36 2
= 37 4
imp 38 6
all 39
imp 40 6
* 4 2
+ 42 35
+ 15 0
= 43 44
imp 45 6
all 46
imp 47 6
imp 48 6
imp 41 49
imp 50 6
imp 34 51
imp 52 6
imp 28 53
imp 54 6
= 0 22
+ 19 25
= 2 57
imp 56 58
= 30 10
imp 60 6
all 61
imp 62 6
s 24
+ 64 2
= 65 10
imp 66 6
all 67
imp 68 6
* 10 2
+ 70 24
+ 16 0
= 71 72
imp 73 6
all 74
imp 75 6
imp 76 6
imp 69 77
imp 78 6
imp 63 79
imp 80 6
imp 59 81
imp 82 6
+ 15 35
= 84 25
= 2 24
imp 85 86
imp 83 87
imp 55 88
imp 21 89
imp 18 90
imp 14 91
imp 9 92
all 93
all 94
all 95
all 96
all 97
all 98
all 99
all 100
all 101"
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
* 0 54
= 55 0
all 56
* 54 0
= 58 0
all 59
* 9 0
* 8 0
+ 62 0
= 61 63
all 64
all 65
* 0 8
= 62 67
all 68
all 69
* 20 11
* 20 8
* 20 0
+ 72 73
= 71 74
all 75
all 76
all 77
* 21 0
+ 73 62
= 79 80
all 81
all 82
all 83
= 11 8
bot
imp 85 86
all 87
imp 88 86
all 89
= 5 8
imp 91 86
all 92
imp 93 86
all 94
= 8 0
= 28 8
imp 97 86
all 98
imp 99 86
imp 96 100
all 101
all 102
v n3
+ 104 0
= 105 20
imp 106 86
all 107
imp 108 86
= 105 8
imp 110 86
all 111
imp 112 86
imp 100 113
imp 109 114
all 115
all 116
all 117
v n4
+ 119 0
= 120 104
imp 121 86
all 122
imp 123 86
+ 119 20
+ 125 0
+ 104 8
= 126 127
imp 128 86
all 129
imp 130 86
imp 100 131
imp 124 132
all 133
all 134
all 135
all 136
* 119 20
+ 138 0
* 104 8
= 139 140
imp 141 86
all 142
imp 143 86
imp 100 144
imp 124 145
all 146
all 147
all 148
all 149
s 20
+ 151 0
= 152 9
imp 153 86
all 154
imp 155 86
imp 100 156
all 157
all 158
= 10 8
imp 160 86
all 161
imp 162 86
imp 163 86
all 164
= 152 8
imp 166 86
all 167
imp 168 86
imp 96 86
imp 169 170
all 171
all 172
= 0 1
imp 174 86
s 0
= 8 176
imp 177 86
all 178
imp 179 86
imp 175 180
all 181
imp 100 86
= 11 20
imp 184 86
all 185
imp 186 86
imp 183 187
all 188
all 189
imp 170 169
imp 100 191
all 192
all 193
imp 187 96
imp 100 195
all 196
all 197
= 10 20
imp 199 86
all 200
imp 201 86
imp 183 202
all 203
all 204
= 104 8
= 20 0
+ 104 20
= 208 11
imp 207 209
imp 206 210
all 211
all 212
all 213
all 214
+ 54 0
= 176 216
all 217
* 1 20
+ 219 0
= 8 220
imp 96 221
all 222
all 223
all 224
v n6
v n5
+ 226 227
= 228 20
+ 119 104
= 230 8
* 226 0
+ 232 119
* 227 0
+ 234 104
+ 233 235
+ 73 8
= 236 237
imp 231 238
imp 229 239
all 240
all 241
all 242
all 243
all 244
all 245
all 246
imp 169 86
imp 248 187
all 249
all 250
= 216 8
imp 252 86
all 253
imp 254 86
imp 255 180
all 256
s 119
+ 258 0
s 227
= 259 260
imp 261 86
all 262
imp 263 86
* 258 8
+ 265 104
= 266 227
* 258 0
+ 268 20
= 269 227
imp 270 187
imp 267 271
imp 264 272
all 273
all 274
all 275
all 276
all 277
all 278
s 104
+ 280 0
= 281 227
imp 282 86
all 283
imp 284 86
* 119 104
+ 286 20
= 287 227
imp 288 86
imp 285 289
imp 290 86
= 10 227
imp 292 86
all 293
imp 294 86
* 119 8
+ 296 0
= 297 227
imp 298 86
imp 295 299
imp 300 86
imp 207 86
imp 206 302
imp 303 86
imp 301 304
imp 291 305
all 306
all 307
all 308
all 309
all 310
all 311
= 20 1
= 8 104
imp 313 314
= 216 104
imp 316 86
all 317
imp 318 86
= 152 104
imp 320 86
all 321
imp 322 86
* 104 0
+ 324 20
= 325 119
imp 326 86
all 327
imp 328 86
imp 329 86
imp 323 330
imp 331 86
imp 319 332
imp 333 86
imp 315 334
imp 335 86
= 0 104
imp 313 337
= 10 104
imp 339 86
all 340
imp 341 86
+ 324 8
= 343 119
imp 344 86
all 345
imp 346 86
imp 347 86
imp 342 348
imp 349 86
imp 319 350
imp 351 86
imp 338 352
imp 353 86
imp 354 96
imp 336 355
all 356
all 357
all 358
all 359
= 8 20
= 0 20
hyp
spec 197 0 363
spec 196 8 364
= 281 8
imp 366 86
all 367
imp 368 86
imp 369 86
= 11 104
imp 371 86
all 372
imp 373 86
imp 370 374
spec 250 8 363
spec 375 0 376
+ 20 104
+ 378 8
s 379
+ 380 0
= 381 379
imp 382 86
all 383
imp 384 86
+ 8 20
+ 386 0
spec 164 387 363
+ 127 151
+ 389 0
= 390 379
imp 391 86
all 392
imp 393 86
= 381 389
imp 395 86
all 396
imp 397 86
+ 104 119
+ 399 20
s 400
+ 401 0
+ 125 280
= 402 403
imp 404 86
all 405
imp 406 86
+ 403 0
= 408 8
imp 409 86
all 410
imp 411 86
= 402 8
imp 413 86
all 414
imp 415 86
imp 412 416
imp 407 417
+ 119 227
+ 419 104
s 420
+ 421 0
= 422 20
imp 423 86
all 424
imp 425 86
= 422 8
imp 427 86
all 428
imp 429 86
imp 100 430
imp 426 431
all 432
+ 28 9
s 387
spec 117 435 363
spec 433 434 436
spec 418 387 437
+ 435 1
= 439 434
spec 396 1 363
+ 380 1
= 442 0
* 54 8
* 54 20
* 1 104
* 1 119
* 1 227
* 1 226
v n7
* 1 450
v n8
* 1 452
+ 453 54
+ 451 454
+ 449 455
+ 448 456
+ 447 457
+ 446 458
+ 445 459
+ 444 460
+ 58 461
= 0 389
= 389 0
* 1 8
+ 453 1
+ 451 466
+ 449 467
+ 448 468
+ 447 469
+ 446 470
+ 445 471
+ 465 472
+ 58 473
+ 219 459
+ 444 475
+ 51 476
+ 474 477
+ 473 476
= 479 461
+ 54 1
= 481 54
* 54 104
v n9
* 1 484
+ 485 1
+ 453 486
+ 451 487
+ 449 488
+ 448 489
+ 447 490
+ 483 491
+ 219 492
+ 485 54
+ 453 494
+ 451 495
+ 449 496
+ 448 497
+ 447 498
+ 446 499
+ 445 500
+ 493 501
+ 483 499
+ 445 503
= 502 504
+ 58 493
+ 51 501
+ 506 507
+ 58 504
= 508 509
imp 505 510
imp 482 511
* 54 119
v n10
* 1 514
+ 515 1
+ 485 516
+ 453 517
+ 451 518
+ 449 519
+ 448 520
+ 513 521
+ 446 522
+ 515 54
+ 485 524
+ 453 525
+ 451 526
+ 449 527
+ 448 528
+ 447 529
+ 483 530
+ 523 531
= 532 8
+ 58 523
+ 51 531
+ 534 535
+ 58 8
= 536 537
imp 533 538
imp 482 539
all 540
= 481 20
* 54 227
v n11
* 1 544
+ 545 1
+ 515 546
+ 485 547
+ 453 548
+ 451 549
+ 449 550
+ 543 551
+ 447 552
+ 545 54
+ 515 554
+ 485 555
+ 453 556
+ 451 557
+ 449 558
+ 448 559
+ 513 560
+ 553 561
= 562 8
+ 58 553
+ 51 561
+ 564 565
= 566 237
imp 563 567
imp 542 568
all 569
all 570
* 54 226
v n12
* 1 573
+ 574 1
+ 545 575
+ 515 576
+ 485 577
+ 453 578
+ 451 579
+ 572 580
+ 448 581
+ 582 104
= 583 8
+ 58 582
+ 51 104
+ 585 586
= 587 237
imp 584 588
imp 542 589
all 590
all 591
all 592
+ 58 119
+ 594 586
= 595 237
imp 231 596
imp 542 597
all 598
all 599
all 600
all 601
+ 54 227
= 603 20
+ 594 235
= 605 237
imp 231 606
imp 604 607
all 608
all 609
all 610
all 611
all 612
spec 246 54 363
spec 613 1 614
spec 602 473 615
spec 593 476 616
spec 571 54 617
spec 541 461 618
spec 512 0 619
spec 3 54 363
mp 482 620 621
+ 472 475
= 623 460
+ 1 54
= 625 54
+ 492 500
= 627 503
+ 51 492
+ 58 500
+ 629 630
+ 58 503
= 631 632
imp 628 633
imp 626 634
+ 522 530
= 636 8
+ 51 522
+ 58 530
+ 638 639
= 640 537
imp 637 641
imp 626 642
all 643
= 625 20
+ 552 560
= 646 8
+ 51 552
+ 58 560
+ 648 649
= 650 237
imp 647 651
imp 645 652
all 653
all 654
+ 581 104
= 656 8
+ 51 581
+ 58 104
+ 658 659
= 660 237
imp 657 661
imp 645 662
all 663
all 664
all 665
+ 51 119
+ 667 659
= 668 237
imp 231 669
imp 645 670
all 671
all 672
all 673
all 674
+ 1 227
= 676 20
+ 667 235
= 678 237
imp 231 679
imp 677 680
all 681
all 682
all 683
all 684
all 685
spec 246 1 363
spec 686 54 687
spec 675 472 688
spec 666 475 689
spec 655 54 690
spec 644 460 691
spec 635 8 692
spec 6 54 363
mp 626 693 694
+ 471 459
= 696 459
+ 491 499
= 698 499
+ 58 491
+ 51 499
+ 700 701
+ 58 499
= 702 703
imp 699 704
imp 482 705
+ 521 529
= 707 8
+ 58 521
+ 51 529
+ 709 710
= 711 537
imp 708 712
imp 482 713
all 714
+ 551 559
= 716 8
+ 58 551
+ 51 559
+ 718 719
= 720 237
imp 717 721
imp 542 722
all 723
all 724
+ 580 104
= 726 8
+ 58 580
+ 728 586
= 729 237
imp 727 730
imp 542 731
all 732
all 733
all 734
spec 602 471 615
spec 735 459 736
spec 725 54 737
spec 715 459 738
spec 706 20 739
mp 482 740 621
+ 470 458
= 742 458
+ 1 1
= 744 1
+ 490 498
= 746 498
+ 51 490
+ 51 498
+ 748 749
= 750 749
imp 747 751
imp 745 752
+ 520 528
= 754 8
+ 51 520
+ 51 528
+ 756 757
+ 51 8
= 758 759
imp 755 760
imp 745 761
all 762
= 744 20
+ 550 558
= 765 8
+ 51 550
+ 51 558
+ 767 768
= 769 237
imp 766 770
imp 764 771
all 772
all 773
+ 579 104
= 775 8
+ 51 579
+ 777 586
= 778 237
imp 776 779
imp 764 780
all 781
all 782
all 783
+ 667 586
= 785 237
imp 231 786
imp 764 787
all 788
all 789
all 790
all 791
spec 686 1 687
spec 792 470 793
spec 784 458 794
spec 774 1 795
spec 763 458 796
spec 753 104 797
spec 3 1 363
mp 745 798 799
+ 469 457
= 801 457
+ 489 497
= 803 497
+ 51 489
+ 51 497
+ 805 806
= 807 806
imp 804 808
imp 745 809
+ 519 527
= 811 8
+ 51 519
+ 51 527
+ 813 814
= 815 759
imp 812 816
imp 745 817
all 818
+ 549 557
= 820 8
+ 51 549
+ 51 557
+ 822 823
= 824 237
imp 821 825
imp 764 826
all 827
all 828
+ 578 104
= 830 8
+ 51 578
+ 832 586
= 833 237
imp 831 834
imp 764 835
all 836
all 837
all 838
spec 792 469 793
spec 839 457 840
spec 829 1 841
spec 819 457 842
spec 810 119 843
mp 745 844 799
+ 468 456
= 846 456
+ 488 496
= 848 496
+ 51 488
+ 51 496
+ 850 851
= 852 851
imp 849 853
imp 745 854
+ 518 526
= 856 8
+ 51 518
+ 51 526
+ 858 859
= 860 759
imp 857 861
imp 745 862
all 863
+ 548 556
= 865 8
+ 51 548
+ 51 556
+ 867 868
= 869 237
imp 866 870
imp 764 871
all 872
all 873
+ 577 104
= 875 8
+ 51 577
+ 877 586
= 878 237
imp 876 879
imp 764 880
all 881
all 882
all 883
spec 792 468 793
spec 884 456 885
spec 874 1 886
spec 864 456 887
spec 855 227 888
mp 745 889 799
+ 467 455
= 891 455
+ 487 495
= 893 495
+ 51 487
+ 51 495
+ 895 896
= 897 896
imp 894 898
imp 745 899
+ 517 525
= 901 8
+ 51 517
+ 51 525
+ 903 904
= 905 759
imp 902 906
imp 745 907
all 908
+ 547 555
= 910 8
+ 51 547
+ 51 555
+ 912 913
= 914 237
imp 911 915
imp 764 916
all 917
all 918
+ 576 104
= 920 8
+ 51 576
+ 922 586
= 923 237
imp 921 924
imp 764 925
all 926
all 927
all 928
spec 792 467 793
spec 929 455 930
spec 919 1 931
spec 909 455 932
spec 900 226 933
mp 745 934 799
+ 466 454
= 936 454
+ 486 494
= 938 494
+ 51 486
+ 51 494
+ 940 941
= 942 941
imp 939 943
imp 745 944
+ 516 524
= 946 8
+ 51 516
+ 51 524
+ 948 949
= 950 759
imp 947 951
imp 745 952
all 953
+ 546 554
= 955 8
+ 51 546
+ 51 554
+ 957 958
= 959 237
imp 956 960
imp 764 961
all 962
all 963
+ 575 104
= 965 8
+ 51 575
+ 967 586
= 968 237
imp 966 969
imp 764 970
all 971
all 972
all 973
spec 792 466 793
spec 974 454 975
spec 964 1 976
spec 954 454 977
spec 945 450 978
mp 745 979 799
+ 51 1
+ 51 54
+ 981 982
= 983 982
imp 626 984
imp 745 985
= 625 8
= 983 759
imp 987 988
imp 745 989
all 990
= 983 237
imp 987 992
imp 764 993
all 994
all 995
+ 1 104
= 997 8
+ 981 586
= 999 237
imp 998 1000
imp 764 1001
all 1002
all 1003
all 1004
spec 792 1 793
spec 1005 54 1006
spec 996 1 1007
spec 991 54 1008
spec 986 452 1009
mp 745 1010 799
mp 626 1011 694
mp 937 980 1012
mp 892 935 1013
mp 847 890 1014
mp 802 845 1015
mp 743 800 1016
mp 697 741 1017
mp 624 695 1018
mp 480 622 1019
= 9 477
= 28 474
+ 444 493
= 127 1023
= 151 0
+ 1023 0
= 389 1026
imp 1025 1027
imp 1024 1028
= 125 8
= 280 0
= 403 11
imp 1031 1032
imp 1030 1033
all 1034
+ 227 104
= 1036 8
+ 1036 20
= 1038 11
imp 207 1039
imp 1037 1040
all 1041
all 1042
spec 214 28 363
spec 1043 9 1044
spec 1035 474 1045
spec 1029 477 1046
= 127 0
+ 51 473
+ 219 471
+ 465 1050
+ 58 1051
+ 1049 1052
+ 473 1051
= 1054 473
+ 446 491
+ 219 1056
+ 493 1057
= 1058 493
+ 51 493
+ 58 1057
+ 1060 1061
= 1062 506
imp 1059 1063
imp 626 1064
+ 447 521
+ 446 1066
+ 523 1067
= 1068 8
+ 51 523
+ 58 1067
+ 1070 1071
= 1072 537
imp 1069 1073
imp 626 1074
all 1075
+ 448 551
+ 447 1077
+ 553 1078
= 1079 8
+ 51 553
+ 58 1078
+ 1081 1082
= 1083 237
imp 1080 1084
imp 645 1085
all 1086
all 1087
+ 51 582
+ 1089 659
= 1090 237
imp 584 1091
imp 645 1092
all 1093
all 1094
all 1095
spec 675 473 688
spec 1096 1051 1097
spec 1088 54 1098
spec 1076 473 1099
spec 1065 0 1100
mp 626 1101 694
+ 472 1050
= 1103 472
+ 492 1056
= 1105 492
+ 51 1056
+ 629 1107
= 1108 629
imp 1106 1109
imp 745 1110
+ 522 1066
= 1112 8
+ 51 1066
+ 638 1114
= 1115 759
imp 1113 1116
imp 745 1117
all 1118
+ 552 1077
= 1120 8
+ 51 1077
+ 648 1122
= 1123 237
imp 1121 1124
imp 764 1125
all 1126
all 1127
+ 658 586
= 1129 237
imp 657 1130
imp 764 1131
all 1132
all 1133
all 1134
spec 792 472 793
spec 1135 1050 1136
spec 1128 1 1137
spec 1119 472 1138
spec 1111 8 1139
mp 745 1140 799
+ 471 471
= 1142 471
+ 491 491
= 1144 491
+ 51 491
+ 700 1146
= 1147 700
imp 1145 1148
imp 482 1149
+ 521 521
= 1151 8
+ 51 521
+ 709 1153
= 1154 537
imp 1152 1155
imp 482 1156
all 1157
+ 551 551
= 1159 8
+ 51 551
+ 718 1161
= 1162 237
imp 1160 1163
imp 542 1164
all 1165
all 1166
spec 735 471 736
spec 1167 54 1168
spec 1158 471 1169
spec 1150 20 1170
mp 482 1171 621
+ 470 470
= 1173 470
+ 490 490
= 1175 490
+ 748 748
= 1177 748
imp 1176 1178
imp 745 1179
+ 520 520
= 1181 8
+ 756 756
= 1183 759
imp 1182 1184
imp 745 1185
all 1186
+ 550 550
= 1188 8
+ 767 767
= 1190 237
imp 1189 1191
imp 764 1192
all 1193
all 1194
spec 784 470 794
spec 1195 1 1196
spec 1187 470 1197
spec 1180 104 1198
mp 745 1199 799
+ 469 469
= 1201 469
+ 489 489
= 1203 489
+ 805 805
= 1205 805
imp 1204 1206
imp 745 1207
+ 519 519
= 1209 8
+ 813 813
= 1211 759
imp 1210 1212
imp 745 1213
all 1214
+ 549 549
= 1216 8
+ 822 822
= 1218 237
imp 1217 1219
imp 764 1220
all 1221
all 1222
spec 839 469 840
spec 1223 1 1224
spec 1215 469 1225
spec 1208 119 1226
mp 745 1227 799
+ 468 468
= 1229 468
+ 488 488
= 1231 488
+ 850 850
= 1233 850
imp 1232 1234
imp 745 1235
+ 518 518
= 1237 8
+ 858 858
= 1239 759
imp 1238 1240
imp 745 1241
all 1242
+ 548 548
= 1244 8
+ 867 867
= 1246 237
imp 1245 1247
imp 764 1248
all 1249
all 1250
spec 884 468 885
spec 1251 1 1252
spec 1243 468 1253
spec 1236 227 1254
mp 745 1255 799
+ 467 467
= 1257 467
+ 487 487
= 1259 487
+ 895 895
= 1261 895
imp 1260 1262
imp 745 1263
+ 517 517
= 1265 8
+ 903 903
= 1267 759
imp 1266 1268
imp 745 1269
all 1270
+ 547 547
= 1272 8
+ 912 912
= 1274 237
imp 1273 1275
imp 764 1276
all 1277
all 1278
spec 929 467 930
spec 1279 1 1280
spec 1271 467 1281
spec 1264 226 1282
mp 745 1283 799
+ 466 466
= 1285 466
+ 486 486
= 1287 486
+ 940 940
= 1289 940
imp 1288 1290
imp 745 1291
+ 516 516
= 1293 8
+ 948 948
= 1295 759
imp 1294 1296
imp 745 1297
all 1298
+ 546 546
= 1300 8
+ 957 957
= 1302 237
imp 1301 1303
imp 764 1304
all 1305
all 1306
spec 974 466 975
spec 1307 1 1308
spec 1299 466 1309
spec 1292 450 1310
mp 745 1311 799
+ 981 981
= 1313 981
imp 745 1314
imp 745 1315
= 744 8
= 1313 759
imp 1317 1318
imp 745 1319
all 1320
= 1313 237
imp 1317 1322
imp 764 1323
all 1324
all 1325
spec 1005 1 1006
spec 1326 1 1327
spec 1321 1 1328
spec 1316 452 1329
mp 745 1330 799
mp 745 1331 799
mp 1286 1312 1332
mp 1258 1284 1333
mp 1230 1256 1334
mp 1202 1228 1335
mp 1174 1200 1336
mp 1143 1172 1337
mp 1104 1141 1338
mp 1055 1102 1339
= 0 1052
= 20 1049
+ 465 493
= 104 1343
+ 1343 0
= 127 1345
imp 96 1346
imp 1344 1347
= 119 8
= 125 11
imp 207 1350
imp 1349 1351
all 1352
= 227 8
+ 227 20
= 1355 11
imp 207 1356
imp 1354 1357
all 1358
all 1359
spec 214 20 363
spec 1360 0 1361
spec 1353 1049 1362
spec 1348 1052 1363
= 0 1343
= 1343 0
+ 1 20
spec 6 20 363
+ 1 473
+ 1 493
= 1370 5
= 493 0
+ 1 472
+ 1 492
= 1374 5
= 492 0
+ 20 1
add0 20
law 1378
+ 20 471
+ 104 491
= 1381 105
= 491 0
add0 1
law 1384
+ 1 470
+ 1 490
= 1387 5
= 490 0
+ 1 469
+ 1 489
= 1391 5
= 489 0
+ 1 468
+ 1 488
= 1395 5
= 488 0
+ 1 467
+ 1 487
= 1399 5
= 487 0
+ 1 466
+ 1 486
= 1403 5
= 486 0
= 486 2
spec 52 452 363
refl 466
law 1408
subst 1406 453 1 1407 1409
subst 1405 744 1 1385 1410
refl 1402
law 1412
subst 1404 466 1 1411 1413
+ 0 486
= 487 1415
spec 52 450 363
refl 467
law 1418
subst 1416 451 1 1417 1419
subst 1401 1402 744 1414 1420
subst 1401 744 1 1385 1421
refl 1398
law 1423
subst 1400 467 1 1422 1424
+ 0 487
= 488 1426
spec 52 226 363
refl 468
law 1429
subst 1427 449 1 1428 1430
subst 1397 1398 744 1425 1431
subst 1397 744 1 1385 1432
refl 1394
law 1434
subst 1396 468 1 1433 1435
+ 0 488
= 489 1437
spec 52 227 363
refl 469
law 1440
subst 1438 448 1 1439 1441
subst 1393 1394 744 1436 1442
subst 1393 744 1 1385 1443
refl 1390
law 1445
subst 1392 469 1 1444 1446
+ 0 489
= 490 1448
spec 52 119 363
refl 470
law 1451
subst 1449 447 1 1450 1452
subst 1389 1390 744 1447 1453
subst 1389 744 1 1385 1454
refl 1386
law 1456
subst 1388 470 1 1455 1457
+ 0 490
= 491 1459
spec 52 104 363
refl 471
law 1462
subst 1460 446 1 1461 1463
subst 1383 1386 744 1458 1464
subst 1383 744 1 1385 1465
refl 1380
law 1467
subst 1382 471 1 1466 1468
+ 0 491
= 492 1470
spec 59 20 363
refl 472
law 1473
subst 1471 445 20 1472 1474
subst 1376 1380 1377 1469 1475
subst 1376 1377 20 1379 1476
refl 1373
law 1478
subst 1375 472 20 1477 1479
+ 0 492
= 493 1481
spec 52 8 363
refl 473
law 1484
subst 1482 465 1 1483 1485
subst 1372 1373 1367 1480 1486
subst 1372 1367 20 1368 1487
refl 1369
law 1489
subst 1371 473 20 1488 1490
+ 0 493
= 1343 1492
spec 52 0 363
refl 1049
law 1495
subst 1493 51 1 1494 1496
subst 1366 1369 1367 1491 1497
subst 1366 1367 20 1368 1498
subst 1365 1049 20 1499 1496
mp 1342 1364 1500
+ 444 1057
= 0 1502
= 1502 0
add0 0
law 1505
+ 0 1051
+ 8 1057
= 1508 11
= 1057 0
+ 1 1050
+ 1 1056
= 1512 5
= 1056 0
+ 1 471
+ 1 491
= 1516 5
refl 1515
law 1518
subst 1517 471 1 1466 1519
= 1056 1470
spec 52 20 363
refl 1050
law 1523
subst 1521 219 1 1522 1524
subst 1514 1515 744 1520 1525
subst 1514 744 1 1385 1526
refl 1511
law 1528
subst 1513 1050 1 1527 1529
+ 0 1056
= 1057 1531
refl 1051
law 1533
subst 1532 465 1 1483 1534
subst 1510 1511 744 1530 1535
subst 1510 744 1 1385 1536
refl 1507
law 1538
subst 1509 1051 1 1537 1539
+ 0 1057
= 1502 1541
spec 59 0 363
refl 1052
law 1544
subst 1542 58 0 1543 1545
subst 1504 1507 2 1540 1546
subst 1504 2 0 1506 1547
subst 1503 1052 0 1548 1545
mp 1341 1501 1549
subst 1048 1053 474 1340 1550
mp 1022 1047 1551
+ 54 8
+ 54 20
= 1554 0
+ 465 475
+ 51 1556
+ 444 1050
+ 51 1558
+ 1557 1559
+ 1556 1558
= 1561 476
+ 219 500
+ 445 1056
+ 1563 1564
= 1565 501
+ 51 1563
+ 51 1564
+ 1567 1568
= 1569 507
imp 1566 1570
imp 745 1571
+ 446 530
+ 483 1066
+ 1573 1574
= 1575 8
+ 51 1573
+ 51 1574
+ 1577 1578
= 1579 759
imp 1576 1580
imp 745 1581
all 1582
+ 447 560
+ 513 1077
+ 1584 1585
= 1586 8
+ 51 1584
+ 51 1585
+ 1588 1589
= 1590 237
imp 1587 1591
imp 764 1592
all 1593
all 1594
+ 574 54
+ 545 1596
+ 515 1597
+ 485 1598
+ 453 1599
+ 451 1600
+ 449 1601
+ 448 1602
+ 1603 104
= 1604 8
+ 51 1603
+ 1606 586
= 1607 237
imp 1605 1608
imp 764 1609
all 1610
all 1611
all 1612
spec 792 1556 793
spec 1613 1558 1614
spec 1595 1 1615
spec 1583 476 1616
spec 1572 0 1617
mp 745 1618 799
+ 475 1050
= 1620 475
+ 500 1056
= 1622 500
+ 51 500
+ 58 1056
+ 1624 1625
= 1626 630
imp 1623 1627
imp 626 1628
+ 530 1066
= 1630 8
+ 51 530
+ 58 1066
+ 1632 1633
= 1634 537
imp 1631 1635
imp 626 1636
all 1637
+ 560 1077
= 1639 8
+ 51 560
+ 58 1077
+ 1641 1642
= 1643 237
imp 1640 1644
imp 645 1645
all 1646
all 1647
+ 1602 104
= 1649 8
+ 51 1602
+ 1651 659
= 1652 237
imp 1650 1653
imp 645 1654
all 1655
all 1656
all 1657
spec 675 475 688
spec 1658 1050 1659
spec 1648 54 1660
spec 1638 475 1661
spec 1629 8 1662
mp 626 1663 694
+ 459 471
= 1665 459
+ 499 491
= 1667 499
+ 701 1146
= 1669 701
imp 1668 1670
imp 745 1671
+ 529 521
= 1673 8
+ 710 1153
= 1675 759
imp 1674 1676
imp 745 1677
all 1678
+ 559 551
= 1680 8
+ 719 1161
= 1682 237
imp 1681 1683
imp 764 1684
all 1685
all 1686
+ 1601 104
= 1688 8
+ 51 1601
+ 1690 586
= 1691 237
imp 1689 1692
imp 764 1693
all 1694
all 1695
all 1696
spec 792 459 793
spec 1697 471 1698
spec 1687 1 1699
spec 1679 459 1700
spec 1672 20 1701
mp 745 1702 799
+ 458 470
= 1704 458
+ 498 490
= 1706 498
+ 749 748
= 1708 749
imp 1707 1709
imp 745 1710
+ 528 520
= 1712 8
+ 757 756
= 1714 759
imp 1713 1715
imp 745 1716
all 1717
+ 558 550
= 1719 8
+ 768 767
= 1721 237
imp 1720 1722
imp 764 1723
all 1724
all 1725
+ 1600 104
= 1727 8
+ 51 1600
+ 1729 586
= 1730 237
imp 1728 1731
imp 764 1732
all 1733
all 1734
all 1735
spec 792 458 793
spec 1736 470 1737
spec 1726 1 1738
spec 1718 458 1739
spec 1711 104 1740
mp 745 1741 799
+ 457 469
= 1743 457
+ 497 489
= 1745 497
+ 806 805
= 1747 806
imp 1746 1748
imp 745 1749
+ 527 519
= 1751 8
+ 814 813
= 1753 759
imp 1752 1754
imp 745 1755
all 1756
+ 557 549
= 1758 8
+ 823 822
= 1760 237
imp 1759 1761
imp 764 1762
all 1763
all 1764
+ 1599 104
= 1766 8
+ 51 1599
+ 1768 586
= 1769 237
imp 1767 1770
imp 764 1771
all 1772
all 1773
all 1774
spec 792 457 793
spec 1775 469 1776
spec 1765 1 1777
spec 1757 457 1778
spec 1750 119 1779
mp 745 1780 799
+ 456 468
= 1782 456
+ 496 488
= 1784 496
+ 851 850
= 1786 851
imp 1785 1787
imp 745 1788
+ 526 518
= 1790 8
+ 859 858
= 1792 759
imp 1791 1793
imp 745 1794
all 1795
+ 556 548
= 1797 8
+ 868 867
= 1799 237
imp 1798 1800
imp 764 1801
all 1802
all 1803
+ 1598 104
= 1805 8
+ 51 1598
+ 1807 586
= 1808 237
imp 1806 1809
imp 764 1810
all 1811
all 1812
all 1813
spec 792 456 793
spec 1814 468 1815
spec 1804 1 1816
spec 1796 456 1817
spec 1789 227 1818
mp 745 1819 799
+ 455 467
= 1821 455
+ 495 487
= 1823 495
+ 896 895
= 1825 896
imp 1824 1826
imp 745 1827
+ 525 517
= 1829 8
+ 904 903
= 1831 759
imp 1830 1832
imp 745 1833
all 1834
+ 555 547
= 1836 8
+ 913 912
= 1838 237
imp 1837 1839
imp 764 1840
all 1841
all 1842
+ 1597 104
= 1844 8
+ 51 1597
+ 1846 586
= 1847 237
imp 1845 1848
imp 764 1849
all 1850
all 1851
all 1852
spec 792 455 793
spec 1853 467 1854
spec 1843 1 1855
spec 1835 455 1856
spec 1828 226 1857
mp 745 1858 799
+ 454 466
= 1860 454
+ 494 486
= 1862 494
+ 941 940
= 1864 941
imp 1863 1865
imp 745 1866
+ 524 516
= 1868 8
+ 949 948
= 1870 759
imp 1869 1871
imp 745 1872
all 1873
+ 554 546
= 1875 8
+ 958 957
= 1877 237
imp 1876 1878
imp 764 1879
all 1880
all 1881
+ 1596 104
= 1883 8
+ 51 1596
+ 1885 586
= 1886 237
imp 1884 1887
imp 764 1888
all 1889
all 1890
all 1891
spec 792 454 793
spec 1892 466 1893
spec 1882 1 1894
spec 1874 454 1895
spec 1867 450 1896
mp 745 1897 799
+ 982 981
= 1899 982
imp 482 1900
imp 745 1901
= 481 8
= 1899 759
imp 1903 1904
imp 745 1905
all 1906
= 1899 237
imp 1903 1908
imp 764 1909
all 1910
all 1911
+ 54 104
= 1913 8
+ 982 586
= 1915 237
imp 1914 1916
imp 764 1917
all 1918
all 1919
all 1920
spec 792 54 793
spec 1921 1 1922
spec 1912 1 1923
spec 1907 54 1924
spec 1902 452 1925
mp 745 1926 799
mp 482 1927 621
mp 1861 1898 1928
mp 1822 1859 1929
mp 1783 1820 1930
mp 1744 1781 1931
mp 1705 1742 1932
mp 1666 1703 1933
mp 1621 1664 1934
mp 1562 1619 1935
= 8 1559
= 54 1557
+ 465 1563
= 54 1939
+ 1939 0
= 1554 1941
imp 207 1942
imp 1940 1943
= 54 8
= 104 0
= 1913 11
imp 1946 1947
imp 1945 1948
all 1949
= 1554 11
imp 207 1951
imp 1945 1952
all 1953
all 1954
spec 214 54 363
spec 1955 8 1956
spec 1950 1557 1957
spec 1944 1559 1958
= 54 1556
= 54 0
+ 465 0
= 54 1962
imp 1961 1963
spec 224 0 363
spec 223 54 1965
spec 1964 1556 1966
= 54 475
= 54 220
imp 1961 1969
+ 446 0
= 8 1971
imp 96 1972
all 1973
spec 224 8 363
spec 1974 54 1975
spec 1970 475 1976
= 54 459
= 54 1971
imp 1961 1979
+ 447 0
= 8 1981
imp 96 1982
all 1983
spec 224 20 363
spec 1984 54 1985
spec 1980 459 1986
= 54 458
= 54 1981
imp 1961 1989
+ 448 0
= 8 1991
imp 96 1992
all 1993
spec 224 104 363
spec 1994 54 1995
spec 1990 458 1996
= 54 457
= 54 1991
imp 1961 1999
+ 449 0
= 8 2001
imp 96 2002
all 2003
spec 224 119 363
spec 2004 54 2005
spec 2000 457 2006
= 54 456
= 54 2001
imp 1961 2009
+ 451 0
= 8 2011
imp 96 2012
all 2013
spec 224 227 363
spec 2014 54 2015
spec 2010 456 2016
= 54 455
= 54 2011
imp 1961 2019
+ 453 0
= 8 2021
imp 96 2022
all 2023
spec 224 226 363
spec 2024 54 2025
spec 2020 455 2026
= 54 454
= 54 2021
imp 1961 2029
+ 485 0
= 8 2031
imp 96 2032
all 2033
spec 224 450 363
spec 2034 54 2035
spec 2030 454 2036
= 54 54
= 54 2031
imp 1961 2039
+ 515 0
= 8 2041
imp 96 2042
all 2043
spec 224 452 363
spec 2044 54 2045
spec 2040 54 2046
refl 54
law 2048
mp 2038 2047 2049
mp 2028 2037 2050
mp 2018 2027 2051
mp 2008 2017 2052
mp 1998 2007 2053
mp 1988 1997 2054
mp 1978 1987 2055
mp 1968 1977 2056
mp 1960 1967 2057
mp 1938 1959 2058
+ 465 1564
= 0 2060
= 2060 0
+ 1 8
spec 6 8 363
+ 1 1558
+ 1 1564
= 2066 5
= 1564 0
+ 8 1
add0 8
law 2070
+ 8 1050
+ 20 1056
= 2073 28
refl 2072
law 2075
subst 2074 1050 1 1527 2076
= 1564 1531
spec 59 8 363
refl 1558
law 2080
subst 2078 444 8 2079 2081
subst 2068 2072 2069 2077 2082
subst 2068 2069 8 2071 2083
refl 2065
law 2085
subst 2067 1558 8 2084 2086
+ 0 1564
= 2060 2088
refl 1559
law 2090
subst 2089 51 1 1494 2091
subst 2062 2065 2063 2087 2092
subst 2062 2063 8 2064 2093
subst 2061 1559 8 2094 2091
mp 1937 2059 2095
subst 1555 1560 477 1936 2096
spec 217 8 363
subst 1025 1553 477 2097 2098
mp 1021 1552 2099
subst 464 478 462 1020 2100
refl 434
law 2102
subst 463 434 462 2101 2103
+ 51 1051
+ 462 2105
+ 461 1051
= 2107 461
+ 504 1057
= 2109 504
+ 51 1057
+ 509 2111
= 2112 509
imp 2110 2113
imp 482 2114
+ 513 529
+ 483 2116
+ 2117 1067
= 2118 8
+ 58 2117
+ 51 1067
+ 2120 2121
= 2122 537
imp 2119 2123
imp 482 2124
all 2125
+ 543 559
+ 513 2127
+ 2128 1078
= 2129 8
+ 58 2128
+ 51 1078
+ 2131 2132
= 2133 237
imp 2130 2134
imp 542 2135
all 2136
all 2137
+ 572 1601
+ 543 2139
+ 2140 104
= 2141 8
+ 58 2140
+ 2143 586
= 2144 237
imp 2142 2145
imp 542 2146
all 2147
all 2148
all 2149
spec 602 461 615
spec 2150 1051 2151
spec 2138 54 2152
spec 2126 461 2153
spec 2115 0 2154
mp 482 2155 621
+ 460 1050
= 2157 460
+ 503 1056
= 2159 503
+ 632 1107
= 2161 632
imp 2160 2162
imp 482 2163
+ 2116 1066
= 2165 8
+ 58 2116
+ 2167 1114
= 2168 537
imp 2166 2169
imp 482 2170
all 2171
+ 2127 1077
= 2173 8
+ 58 2127
+ 2175 1122
= 2176 237
imp 2174 2177
imp 542 2178
all 2179
all 2180
+ 2139 104
= 2182 8
+ 58 2139
+ 2184 586
= 2185 237
imp 2183 2186
imp 542 2187
all 2188
all 2189
all 2190
spec 602 460 615
spec 2191 1050 2192
spec 2181 54 2193
spec 2172 460 2194
spec 2164 8 2195
mp 482 2196 621
+ 703 1146
= 2198 703
imp 1668 2199
imp 482 2200
+ 58 529
+ 2202 1153
= 2203 537
imp 1674 2204
imp 482 2205
all 2206
+ 58 559
+ 2208 1161
= 2209 237
imp 1681 2210
imp 542 2211
all 2212
all 2213
+ 58 1601
+ 2215 586
= 2216 237
imp 1689 2217
imp 542 2218
all 2219
all 2220
all 2221
spec 602 459 615
spec 2222 471 2223
spec 2214 54 2224
spec 2207 459 2225
spec 2201 20 2226
mp 482 2227 621
mp 1666 2228 1933
mp 2158 2197 2229
mp 2108 2156 2230
= 1 2105
= 435 462
+ 444 504
= 380 2234
= 1 0
+ 2234 0
= 442 2237
imp 2236 2238
imp 2235 2239
= 401 8
+ 401 1
= 2242 11
imp 2236 2243
imp 2241 2244
all 2245
= 421 8
+ 421 20
= 2248 11
imp 207 2249
imp 2247 2250
all 2251
all 2252
spec 214 435 363
spec 2253 1 2254
spec 2246 462 2255
spec 2240 2105 2256
= 380 0
+ 54 387
+ 54 379
= 2260 0
+ 444 472
+ 58 2262
+ 1557 2263
+ 1556 2262
= 2265 461
+ 445 492
+ 1563 2267
= 2268 504
+ 58 2267
+ 1567 2270
= 2271 509
imp 2269 2272
imp 626 2273
+ 483 522
+ 1573 2275
= 2276 8
+ 58 2275
+ 1577 2278
= 2279 537
imp 2277 2280
imp 626 2281
all 2282
+ 513 552
+ 1584 2284
= 2285 8
+ 58 2284
+ 1588 2287
= 2288 237
imp 2286 2289
imp 645 2290
all 2291
all 2292
+ 1606 659
= 2294 237
imp 1605 2295
imp 645 2296
all 2297
all 2298
all 2299
spec 675 1556 688
spec 2300 2262 2301
spec 2293 54 2302
spec 2283 461 2303
spec 2274 0 2304
mp 626 2305 694
+ 475 472
= 2307 460
+ 500 492
= 2309 503
+ 58 492
+ 1624 2311
= 2312 632
imp 2310 2313
imp 626 2314
+ 530 522
= 2316 8
+ 58 522
+ 1632 2318
= 2319 537
imp 2317 2320
imp 626 2321
all 2322
+ 560 552
= 2324 8
+ 58 552
+ 1641 2326
= 2327 237
imp 2325 2328
imp 645 2329
all 2330
all 2331
spec 1658 472 1659
spec 2332 54 2333
spec 2323 460 2334
spec 2315 8 2335
mp 626 2336 694
+ 701 700
= 2338 703
imp 1668 2339
imp 626 2340
+ 710 709
= 2342 537
imp 1674 2343
imp 626 2344
all 2345
+ 719 718
= 2347 237
imp 1681 2348
imp 645 2349
all 2350
all 2351
+ 1690 659
= 2353 237
imp 1689 2354
imp 645 2355
all 2356
all 2357
all 2358
spec 675 459 688
spec 2359 471 2360
spec 2352 54 2361
spec 2346 459 2362
spec 2341 20 2363
mp 626 2364 694
mp 1666 2365 1933
mp 2308 2337 2366
mp 2266 2306 2367
= 387 2263
= 379 0
= 2260 1941
imp 2370 2371
imp 1940 2372
= 400 0
+ 54 400
= 2375 11
imp 2374 2376
imp 1945 2377
all 2378
spec 1955 387 1956
spec 2379 1557 2380
spec 2373 2263 2381
mp 1938 2382 2058
+ 51 2262
+ 2384 1052
+ 2262 1051
= 2386 2262
+ 2267 1057
= 2388 2267
+ 51 2267
+ 2390 1061
= 2391 2270
imp 2389 2392
imp 626 2393
+ 2275 1067
= 2395 8
+ 51 2275
+ 2397 1071
= 2398 537
imp 2396 2399
imp 626 2400
all 2401
+ 2284 1078
= 2403 8
+ 51 2284
+ 2405 1082
= 2406 237
imp 2404 2407
imp 645 2408
all 2409
all 2410
+ 543 581
+ 2412 104
= 2413 8
+ 51 2412
+ 2415 659
= 2416 237
imp 2414 2417
imp 645 2418
all 2419
all 2420
all 2421
spec 675 2262 688
spec 2422 1051 2423
spec 2411 54 2424
spec 2402 2262 2425
spec 2394 0 2426
mp 626 2427 694
+ 2311 1107
= 2429 2311
imp 1106 2430
imp 482 2431
+ 2318 1114
= 2433 537
imp 1113 2434
imp 482 2435
all 2436
+ 2326 1122
= 2438 237
imp 1121 2439
imp 542 2440
all 2441
all 2442
+ 58 581
+ 2444 586
= 2445 237
imp 657 2446
imp 542 2447
all 2448
all 2449
all 2450
spec 602 472 615
spec 2451 1050 2452
spec 2443 54 2453
spec 2437 472 2454
spec 2432 8 2455
mp 482 2456 621
mp 1104 2457 1338
mp 2387 2428 2458
= 386 2384
+ 465 2267
= 378 2461
+ 2461 0
= 379 2463
imp 96 2464
imp 2462 2465
= 399 8
= 400 11
imp 207 2468
imp 2467 2469
all 2470
= 419 8
+ 419 20
= 2473 11
imp 207 2474
imp 2472 2475
all 2476
all 2477
spec 214 386 363
spec 2478 0 2479
spec 2471 2384 2480
spec 2466 1052 2481
= 378 0
+ 1559 1049
+ 1558 473
= 2485 2262
+ 1564 493
= 2487 2267
+ 1568 1060
= 2489 2390
imp 2488 2490
imp 745 2491
+ 1574 523
= 2493 8
+ 1578 1070
= 2495 759
imp 2494 2496
imp 745 2497
all 2498
+ 1585 553
= 2500 8
+ 1589 1081
= 2502 237
imp 2501 2503
imp 764 2504
all 2505
all 2506
+ 449 580
+ 543 2508
+ 2509 104
= 2510 8
+ 51 2509
+ 2512 586
= 2513 237
imp 2511 2514
imp 764 2515
all 2516
all 2517
all 2518
spec 792 1558 793
spec 2519 473 2520
spec 2507 1 2521
spec 2499 2262 2522
spec 2492 0 2523
mp 745 2524 799
+ 1050 472
= 2526 472
+ 1056 492
= 2528 492
+ 1625 629
= 2530 2311
imp 2529 2531
imp 482 2532
+ 1066 522
= 2534 8
+ 1633 638
= 2536 537
imp 2535 2537
imp 482 2538
all 2539
+ 1077 552
= 2541 8
+ 1642 648
= 2543 237
imp 2542 2544
imp 542 2545
all 2546
all 2547
+ 2508 104
= 2549 8
+ 58 2508
+ 2551 586
= 2552 237
imp 2550 2553
imp 542 2554
all 2555
all 2556
all 2557
spec 602 1050 615
spec 2558 472 2559
spec 2548 54 2560
spec 2540 472 2561
spec 2533 8 2562
mp 482 2563 621
+ 1146 700
= 2565 700
imp 1145 2566
imp 626 2567
+ 1153 709
= 2569 537
imp 1152 2570
imp 626 2571
all 2572
+ 1161 718
= 2574 237
imp 1160 2575
imp 645 2576
all 2577
all 2578
+ 51 580
+ 2580 659
= 2581 237
imp 727 2582
imp 645 2583
all 2584
all 2585
all 2586
spec 675 471 688
spec 2587 471 2588
spec 2579 54 2589
spec 2573 471 2590
spec 2568 20 2591
mp 626 2592 694
mp 1143 2593 1337
mp 2527 2564 2594
mp 2486 2525 2595
= 20 2060
+ 2060 0
= 378 2598
imp 1946 2599
imp 2597 2600
= 119 0
= 399 11
imp 2602 2603
imp 206 2604
all 2605
all 1353
spec 214 8 363
spec 2607 20 2608
spec 2606 1559 2609
spec 2601 1049 2610
mp 1937 2611 2095
mp 1342 2612 1500
subst 2483 2484 2384 2596 2613
mp 2460 2482 2614
mp 1341 2615 1549
subst 2370 2385 2263 2459 2616
mp 2369 2383 2617
subst 2261 2264 462 2368 2618
spec 217 387 363
subst 2258 2259 462 2619 2620
mp 2233 2257 2621
= 1 1051
= 1 1962
imp 2236 2624
spec 223 1 1965
spec 2625 1051 2626
= 1 1050
= 1 220
imp 2236 2629
spec 1974 1 1975
spec 2630 1050 2631
= 1 471
= 1 1971
imp 2236 2634
spec 1984 1 1985
spec 2635 471 2636
= 1 470
= 1 1981
imp 2236 2639
spec 1994 1 1995
spec 2640 470 2641
= 1 469
= 1 1991
imp 2236 2644
spec 2004 1 2005
spec 2645 469 2646
= 1 468
= 1 2001
imp 2236 2649
spec 2014 1 2015
spec 2650 468 2651
= 1 467
= 1 2011
imp 2236 2654
spec 2024 1 2025
spec 2655 467 2656
= 1 466
= 1 2021
imp 2236 2659
spec 2034 1 2035
spec 2660 466 2661
= 1 1
= 1 2031
imp 2236 2664
spec 2044 1 2045
spec 2665 1 2666
refl 1
law 2668
mp 2663 2667 2669
mp 2658 2662 2670
mp 2653 2657 2671
mp 2648 2652 2672
mp 2643 2647 2673
mp 2638 2642 2674
mp 2633 2637 2675
mp 2628 2632 2676
mp 2623 2627 2677
mp 2232 2622 2678
subst 443 2106 462 2231 2679
subst 443 462 434 2104 2680
mp 440 441 2681
intro 2682
mp 398 438 2683
+ 127 0
= 2685 378
imp 2686 86
all 2687
imp 2688 86
= 126 399
imp 2690 86
all 2691
imp 2692 86
+ 399 8
= 408 2694
imp 2695 86
all 2696
imp 2697 86
imp 369 2698
imp 2693 2699
+ 1036 0
= 2701 419
imp 2702 86
all 2703
imp 2704 86
+ 1038 0
+ 419 8
= 2706 2707
imp 2708 86
all 2709
imp 2710 86
imp 100 2711
imp 2705 2712
all 2713
+ 226 119
+ 2715 0
= 2716 104
imp 2717 86
all 2718
imp 2719 86
+ 2715 20
+ 2721 0
= 2722 127
imp 2723 86
all 2724
imp 2725 86
imp 100 2726
imp 2720 2727
all 2728
all 2729
spec 136 28 363
spec 2730 386 2731
spec 2714 9 2732
spec 2700 0 2733
+ 227 0
= 2735 119
imp 2736 86
all 2737
imp 2738 86
+ 1355 0
+ 119 8
= 2740 2741
imp 2742 86
all 2743
imp 2744 86
imp 100 2745
imp 2739 2746
all 2747
+ 226 0
= 2749 104
imp 2750 86
all 2751
imp 2752 86
+ 226 20
+ 2754 0
= 2755 127
imp 2756 86
all 2757
imp 2758 86
imp 100 2759
imp 2753 2760
all 2761
all 2762
spec 136 20 363
spec 2763 8 2764
spec 2748 0 2765
spec 133 20 2766
= 120 8
imp 2768 86
all 2769
imp 2770 86
imp 1946 2771
spec 102 20 363
spec 2772 8 2773
refl 8
law 2775
subst 362 8 20 363 2776
mp 40 2774 2777
mp 109 2767 2778
spec 102 0 363
spec 101 20 2780
mp 362 2781 363
mp 374 2779 2782
mp 2689 2734 2783
mp 169 2784 363
mp 394 2684 2785
mp 385 388 2786
intro 2787
mp 248 377 2788
mp 187 365 2789
imp 202 86
spec 250 0 363
spec 249 8 2792
+ 127 20
s 2794
+ 2795 0
= 2796 2794
imp 2797 86
all 2798
imp 2799 86
spec 164 29 363
+ 378 9
+ 2802 0
= 2803 2794
imp 2804 86
all 2805
imp 2806 86
= 2796 2802
imp 2808 86
all 2809
imp 2810 86
+ 125 104
s 2812
+ 2813 0
+ 399 151
= 2814 2815
imp 2816 86
all 2817
imp 2818 86
+ 2815 0
= 2820 8
imp 2821 86
all 2822
imp 2823 86
= 2814 8
imp 2825 86
all 2826
imp 2827 86
imp 2824 2828
imp 2819 2829
+ 1036 119
s 2831
+ 2832 0
= 2833 20
imp 2834 86
all 2835
imp 2836 86
= 2833 8
imp 2838 86
all 2839
imp 2840 86
imp 100 2841
imp 2837 2842
all 2843
+ 386 176
s 29
spec 117 2846 363
spec 2844 2845 2847
spec 2830 29 2848
+ 2846 1
= 2850 2845
spec 2809 1 363
+ 2795 1
= 2853 0
= 0 2802
= 2802 0
+ 58 1556
+ 2384 2857
+ 2262 1556
= 2859 461
+ 2267 1563
= 2861 504
+ 58 1563
+ 2390 2863
= 2864 509
imp 2862 2865
imp 626 2866
+ 2275 1573
= 2868 8
+ 58 1573
+ 2397 2870
= 2871 537
imp 2869 2872
imp 626 2873
all 2874
+ 2284 1584
= 2876 8
+ 58 1584
+ 2405 2878
= 2879 237
imp 2877 2880
imp 645 2881
all 2882
all 2883
spec 2422 1556 2423
spec 2884 54 2885
spec 2875 461 2886
spec 2867 0 2887
mp 626 2888 694
+ 2311 1624
= 2890 632
imp 628 2891
imp 482 2892
+ 2318 1632
= 2894 537
imp 637 2895
imp 482 2896
all 2897
+ 2326 1641
= 2899 237
imp 647 2900
imp 542 2901
all 2902
all 2903
spec 2451 475 2452
spec 2904 54 2905
spec 2898 460 2906
spec 2893 8 2907
mp 482 2908 621
mp 624 2909 1018
mp 2860 2889 2910
= 176 2857
= 9 0
= 2802 2463
imp 2913 2914
imp 2462 2915
= 2815 11
imp 1025 2917
imp 2467 2918
all 2919
spec 2478 176 2479
spec 2920 2384 2921
spec 2916 2857 2922
mp 2460 2923 2614
= 1553 0
+ 1557 1052
+ 1556 1051
= 2927 1556
+ 1563 1057
= 2929 1563
+ 1567 1061
= 2931 2863
imp 2930 2932
imp 626 2933
+ 1573 1067
= 2935 8
+ 1577 1071
= 2937 537
imp 2936 2938
imp 626 2939
all 2940
+ 1584 1078
= 2942 8
+ 1588 1082
= 2944 237
imp 2943 2945
imp 645 2946
all 2947
all 2948
spec 2300 1051 2301
spec 2949 54 2950
spec 2941 1556 2951
spec 2934 0 2952
mp 626 2953 694
+ 1624 1107
= 2955 1624
imp 1623 2956
imp 745 2957
+ 1632 1114
= 2959 759
imp 1631 2960
imp 745 2961
all 2962
+ 1641 1122
= 2964 237
imp 1640 2965
imp 764 2966
all 2967
all 2968
+ 1651 586
= 2970 237
imp 1650 2971
imp 764 2972
all 2973
all 2974
all 2975
spec 792 475 793
spec 2976 1050 2977
spec 2969 1 2978
spec 2963 475 2979
spec 2958 8 2980
mp 745 2981 799
mp 1621 2982 1934
mp 2928 2954 2983
= 1553 1941
imp 96 2985
imp 1940 2986
spec 1955 0 1956
spec 1954 1557 2988
spec 2987 1052 2989
mp 1938 2990 2058
mp 1341 2991 1549
subst 2925 2926 2857 2984 2992
spec 217 0 363
subst 2913 216 2857 2993 2994
mp 2912 2924 2995
subst 2856 2858 462 2911 2996
refl 2845
law 2998
subst 2855 2845 462 2997 2999
= 2846 462
= 2795 2234
= 2853 2237
imp 2236 3003
imp 3002 3004
= 2813 8
+ 2813 1
= 3007 11
imp 2236 3008
imp 3006 3009
all 3010
= 2832 8
+ 2832 20
= 3013 11
imp 207 3014
imp 3012 3015
all 3016
all 3017
spec 214 2846 363
spec 3018 1 3019
spec 3011 462 3020
spec 3005 2105 3021
= 2795 0
+ 54 29
+ 54 2794
= 3025 0
= 29 2263
= 2794 0
= 3025 1941
imp 3028 3029
imp 1940 3030
= 2812 0
+ 54 2812
= 3033 11
imp 3032 3034
imp 1945 3035
all 3036
spec 1955 29 1956
spec 3037 1557 3038
spec 3031 2263 3039
mp 1938 3040 2058
+ 474 1559
+ 473 1558
= 3043 2262
+ 493 1564
= 3045 2267
+ 506 1568
= 3047 2270
imp 3046 3048
imp 482 3049
+ 523 1574
= 3051 8
+ 534 1578
= 3053 537
imp 3052 3054
imp 482 3055
all 3056
+ 553 1585
= 3058 8
+ 564 1589
= 3060 237
imp 3059 3061
imp 542 3062
all 3063
all 3064
spec 593 1558 616
spec 3065 54 3066
spec 3057 2262 3067
spec 3050 0 3068
mp 482 3069 621
+ 629 1625
= 3071 2311
imp 1106 3072
imp 626 3073
+ 638 1633
= 3075 537
imp 1113 3076
imp 626 3077
all 3078
+ 648 1642
= 3080 237
imp 1121 3081
imp 645 3082
all 3083
all 3084
spec 666 1050 689
spec 3085 54 3086
spec 3079 472 3087
spec 3074 8 3088
mp 626 3089 694
mp 1104 3090 1338
mp 3044 3070 3091
= 2794 1026
imp 207 3093
imp 1024 3094
= 2812 11
imp 1946 3096
imp 1030 3097
all 3098
spec 1043 8 1044
spec 3099 474 3100
spec 3095 1559 3101
mp 1022 3102 1551
mp 1937 3103 2095
subst 3028 3042 2263 3092 3104
mp 3027 3041 3105
subst 3026 2264 462 2368 3106
spec 217 29 363
subst 3023 3024 462 3107 3108
mp 3001 3022 3109
mp 2232 3110 2678
subst 2854 2106 462 2231 3111
subst 2854 462 2845 3000 3112
mp 2851 2852 3113
intro 3114
mp 2811 2849 3115
+ 378 0
= 3117 127
imp 3118 86
all 3119
imp 3120 86
+ 399 0
= 3122 125
imp 3123 86
all 3124
imp 3125 86
+ 125 8
= 2820 3127
imp 3128 86
all 3129
imp 3130 86
imp 169 3131
imp 3126 3132
+ 419 0
= 3134 1036
imp 3135 86
all 3136
imp 3137 86
+ 2473 0
+ 1036 8
= 3139 3140
imp 3141 86
all 3142
imp 3143 86
imp 100 3144
imp 3138 3145
all 3146
+ 227 226
+ 3148 0
= 3149 104
imp 3150 86
all 3151
imp 3152 86
+ 3148 20
+ 3154 0
= 3155 127
imp 3156 86
all 3157
imp 3158 86
imp 100 3159
imp 3153 3160
all 3161
all 3162
spec 136 386 363
spec 3163 28 3164
spec 3147 176 3165
spec 3133 8 3166
= 28 104
imp 3168 86
all 3169
imp 3170 86
= 105 119
imp 3172 86
all 3173
imp 3174 86
= 3122 2741
imp 3176 86
all 3177
imp 3178 86
imp 2771 3179
imp 3175 3180
= 120 227
imp 3182 86
all 3183
imp 3184 86
+ 227 8
= 126 3186
imp 3187 86
all 3188
imp 3189 86
imp 100 3190
imp 3185 3191
all 3192
= 2735 104
imp 3194 86
all 3195
imp 3196 86
= 2740 127
imp 3198 86
all 3199
imp 3200 86
imp 100 3201
imp 3197 3202
all 3203
all 3204
spec 136 8 363
spec 3205 20 3206
spec 3193 20 3207
spec 3181 0 3208
imp 207 113
spec 102 8 363
spec 3210 20 3211
mp 361 3212 363
mp 3171 3209 3213
spec 2772 0 2773
= 0 8
refl 0
law 3217
subst 3216 0 20 363 3218
mp 207 3215 3219
mp 113 3214 3220
mp 3121 3167 3221
mp 202 3222 363
mp 2807 3116 3223
mp 2800 2801 3224
intro 3225
mp 2791 2793 3226
mp 100 2790 3227
intro 3228
= 281 452
imp 3230 86
all 3231
imp 3232 86
+ 450 20
+ 104 226
= 3234 3235
= 450 1
= 20 3235
imp 3237 3238
= 216 452
imp 3240 86
all 3241
imp 3242 86
* 452 0
+ 3244 104
+ 119 450
= 3245 3246
imp 3247 86
all 3248
imp 3249 86
imp 3250 86
imp 3233 3251
imp 3252 86
imp 3243 3253
imp 3254 86
imp 3239 3255
imp 3256 86
= 0 3235
imp 3237 3258
= 10 452
imp 3260 86
all 3261
imp 3262 86
+ 3244 8
= 3264 3246
imp 3265 86
all 3266
imp 3267 86
imp 3268 86
imp 3263 3269
imp 3270 86
imp 3243 3271
imp 3272 86
imp 3259 3273
imp 3274 86
= 452 1
= 8 3246
imp 3276 3277
= 216 484
imp 3279 86
all 3280
imp 3281 86
= 152 484
imp 3283 86
all 3284
imp 3285 86
* 484 0
+ 3287 20
+ 227 452
= 3288 3289
imp 3290 86
all 3291
imp 3292 86
imp 3293 86
imp 3286 3294
imp 3295 86
imp 3282 3296
imp 3297 86
imp 3278 3298
imp 3299 86
= 0 3246
imp 3276 3301
= 10 484
imp 3303 86
all 3304
imp 3305 86
+ 3287 8
= 3307 3289
imp 3308 86
all 3309
imp 3310 86
imp 3311 86
imp 3306 3312
imp 3313 86
imp 3282 3314
imp 3315 86
imp 3302 3316
imp 3317 86
imp 3318 96
imp 3300 3319
= 484 1
= 8 3289
imp 3321 3322
= 216 514
imp 3324 86
all 3325
imp 3326 86
= 152 514
imp 3328 86
all 3329
imp 3330 86
* 514 0
+ 3332 20
+ 226 484
= 3333 3334
imp 3335 86
all 3336
imp 3337 86
imp 3338 86
imp 3331 3339
imp 3340 86
imp 3327 3341
imp 3342 86
imp 3323 3343
imp 3344 86
= 0 3289
imp 3321 3346
= 10 514
imp 3348 86
all 3349
imp 3350 86
+ 3332 8
= 3352 3334
imp 3353 86
all 3354
imp 3355 86
imp 3356 86
imp 3351 3357
imp 3358 86
imp 3327 3359
imp 3360 86
imp 3347 3361
imp 3362 86
imp 3363 96
imp 3345 3364
all 3365
= 8 3334
imp 313 3367
+ 450 514
= 325 3369
imp 3370 86
all 3371
imp 3372 86
imp 3373 86
imp 323 3374
imp 3375 86
imp 319 3376
imp 3377 86
imp 3368 3378
imp 3379 86
= 0 3334
imp 313 3381
= 343 3369
imp 3383 86
all 3384
imp 3385 86
imp 3386 86
imp 342 3387
imp 3388 86
imp 319 3389
imp 3390 86
imp 3382 3391
imp 3392 86
imp 3393 96
imp 3380 3394
all 3395
all 3396
spec 359 3235 363
spec 3397 450 3398
spec 3366 0 3399
spec 3320 20 3400
mp 3275 3401 363
mp 3257 3402 363
intro 3403
+ 3246 0
= 3405 104
imp 3406 86
all 3407
imp 3408 86
= 105 3246
imp 3410 86
all 3411
imp 3412 86
= 11 119
imp 3414 86
all 3415
imp 3416 86
imp 3417 1946
imp 2771 3418
spec 197 20 363
spec 3419 3235 3420
s 3246
+ 3422 0
= 3423 104
imp 3424 86
all 3425
imp 3426 86
imp 3427 86
s 3289
+ 3429 0
= 3430 8
imp 3431 86
all 3432
imp 3433 86
imp 3434 86
= 11 3289
imp 3436 86
all 3437
imp 3438 86
imp 3435 3439
spec 250 3235 363
spec 3440 20 3441
+ 3246 104
s 3443
+ 3444 0
= 3445 3443
imp 3446 86
all 3447
imp 3448 86
+ 3235 20
spec 164 3450 363
+ 452 104
+ 3452 3422
+ 3453 0
= 3454 3443
imp 3455 86
all 3456
imp 3457 86
= 3445 3453
imp 3459 86
all 3460
imp 3461 86
+ 3289 119
s 3463
+ 3464 0
+ 484 119
+ 3466 3429
= 3465 3467
imp 3468 86
all 3469
imp 3470 86
+ 3467 0
= 3472 8
imp 3473 86
all 3474
imp 3475 86
= 3465 8
imp 3477 86
all 3478
imp 3479 86
imp 3476 3480
imp 3471 3481
+ 3334 227
s 3483
+ 3484 0
= 3485 20
imp 3486 86
all 3487
imp 3488 86
= 3485 8
imp 3490 86
all 3491
imp 3492 86
imp 100 3493
imp 3489 3494
all 3495
s 3235
+ 3234 3497
s 3450
spec 117 3499 363
spec 3496 3498 3500
spec 3482 3450 3501
+ 3499 450
= 3503 3498
spec 3460 450 363
+ 3444 452
= 3506 0
* 54 450
+ 3508 454
+ 572 3509
+ 448 3510
+ 447 3511
+ 483 3512
+ 445 3513
+ 465 3514
+ 51 3515
= 0 3453
= 3453 0
+ 3508 466
+ 449 3519
+ 448 3520
+ 447 3521
+ 446 3522
+ 445 3523
+ 465 3524
+ 51 3525
+ 572 455
+ 448 3527
+ 447 3528
+ 483 3529
+ 219 3530
+ 465 3531
+ 51 3532
+ 3526 3533
+ 3525 3532
= 3535 3515
* 54 452
+ 3537 486
+ 451 3538
+ 449 3539
+ 448 3540
+ 447 3541
+ 483 3542
+ 219 3543
+ 3508 495
+ 449 3545
+ 448 3546
+ 513 3547
+ 446 3548
+ 219 3549
+ 3544 3550
+ 3537 494
+ 3508 3552
+ 449 3553
+ 448 3554
+ 513 3555
+ 483 3556
+ 219 3557
= 3551 3558
+ 51 3544
+ 51 3550
+ 3560 3561
+ 51 3558
= 3562 3563
imp 3559 3564
imp 745 3565
* 54 484
+ 3567 516
+ 453 3568
+ 451 3569
+ 449 3570
+ 448 3571
+ 513 3572
+ 446 3573
+ 3537 525
+ 451 3575
+ 449 3576
+ 543 3577
+ 447 3578
+ 446 3579
+ 3574 3580
= 3581 8
+ 51 3574
+ 51 3580
+ 3583 3584
= 3585 759
imp 3582 3586
imp 745 3587
all 3588
* 54 514
+ 3590 546
+ 485 3591
+ 453 3592
+ 451 3593
+ 449 3594
+ 543 3595
+ 447 3596
+ 3567 555
+ 453 3598
+ 451 3599
+ 572 3600
+ 448 3601
+ 447 3602
+ 3597 3603
= 3604 8
+ 51 3597
+ 51 3603
+ 3606 3607
= 3608 237
imp 3605 3609
imp 764 3610
all 3611
all 3612
* 54 544
+ 3614 575
+ 515 3615
+ 485 3616
+ 453 3617
+ 451 3618
+ 572 3619
+ 448 3620
+ 3621 104
= 3622 8
+ 51 3621
+ 3624 586
= 3625 237
imp 3623 3626
imp 764 3627
all 3628
all 3629
all 3630
spec 792 3525 793
spec 3631 3532 3632
spec 3613 1 3633
spec 3589 3515 3634
spec 3566 0 3635
mp 745 3636 799
+ 3524 3531
= 3638 3514
+ 3543 3549
= 3640 3557
+ 51 3543
+ 51 3549
+ 3642 3643
+ 51 3557
= 3644 3645
imp 3641 3646
imp 745 3647
+ 3573 3579
= 3649 8
+ 51 3573
+ 51 3579
+ 3651 3652
= 3653 759
imp 3650 3654
imp 745 3655
all 3656
+ 3596 3602
= 3658 8
+ 51 3596
+ 51 3602
+ 3660 3661
= 3662 237
imp 3659 3663
imp 764 3664
all 3665
all 3666
+ 3620 104
= 3668 8
+ 51 3620
+ 3670 586
= 3671 237
imp 3669 3672
imp 764 3673
all 3674
all 3675
all 3676
spec 792 3524 793
spec 3677 3531 3678
spec 3667 1 3679
spec 3657 3514 3680
spec 3648 8 3681
mp 745 3682 799
+ 3523 3530
= 3684 3513
+ 3542 3548
= 3686 3556
+ 58 3542
+ 51 3548
+ 3688 3689
+ 58 3556
= 3690 3691
imp 3687 3692
imp 482 3693
+ 3572 3578
= 3695 8
+ 58 3572
+ 51 3578
+ 3697 3698
= 3699 537
imp 3696 3700
imp 482 3701
all 3702
+ 3595 3601
= 3704 8
+ 58 3595
+ 51 3601
+ 3706 3707
= 3708 237
imp 3705 3709
imp 542 3710
all 3711
all 3712
+ 3619 104
= 3714 8
+ 58 3619
+ 3716 586
= 3717 237
imp 3715 3718
imp 542 3719
all 3720
all 3721
all 3722
spec 602 3523 615
spec 3723 3530 3724
spec 3713 54 3725
spec 3703 3513 3726
spec 3694 20 3727
mp 482 3728 621
+ 3522 3529
= 3730 3512
+ 3541 3547
= 3732 3555
+ 51 3541
+ 58 3547
+ 3734 3735
+ 58 3555
= 3736 3737
imp 3733 3738
imp 626 3739
+ 3571 3577
= 3741 8
+ 51 3571
+ 58 3577
+ 3743 3744
= 3745 537
imp 3742 3746
imp 626 3747
all 3748
+ 3594 3600
= 3750 8
+ 51 3594
+ 58 3600
+ 3752 3753
= 3754 237
imp 3751 3755
imp 645 3756
all 3757
all 3758
+ 3618 104
= 3760 8
+ 51 3618
+ 3762 659
= 3763 237
imp 3761 3764
imp 645 3765
all 3766
all 3767
all 3768
spec 675 3522 688
spec 3769 3529 3770
spec 3759 54 3771
spec 3749 3512 3772
spec 3740 104 3773
mp 626 3774 694
+ 3521 3528
= 3776 3511
+ 3540 3546
= 3778 3554
+ 51 3540
+ 51 3546
+ 3780 3781
+ 51 3554
= 3782 3783
imp 3779 3784
imp 745 3785
+ 3570 3576
= 3787 8
+ 51 3570
+ 51 3576
+ 3789 3790
= 3791 759
imp 3788 3792
imp 745 3793
all 3794
+ 3593 3599
= 3796 8
+ 51 3593
+ 51 3599
+ 3798 3799
= 3800 237
imp 3797 3801
imp 764 3802
all 3803
all 3804
+ 3617 104
= 3806 8
+ 51 3617
+ 3808 586
= 3809 237
imp 3807 3810
imp 764 3811
all 3812
all 3813
all 3814
spec 792 3521 793
spec 3815 3528 3816
spec 3805 1 3817
spec 3795 3511 3818
spec 3786 119 3819
mp 745 3820 799
+ 3520 3527
= 3822 3510
+ 3539 3545
= 3824 3553
+ 51 3539
+ 51 3545
+ 3826 3827
+ 51 3553
= 3828 3829
imp 3825 3830
imp 745 3831
+ 3569 3575
= 3833 8
+ 51 3569
+ 51 3575
+ 3835 3836
= 3837 759
imp 3834 3838
imp 745 3839
all 3840
+ 3592 3598
= 3842 8
+ 51 3592
+ 51 3598
+ 3844 3845
= 3846 237
imp 3843 3847
imp 764 3848
all 3849
all 3850
+ 3616 104
= 3852 8
+ 51 3616
+ 3854 586
= 3855 237
imp 3853 3856
imp 764 3857
all 3858
all 3859
all 3860
spec 792 3520 793
spec 3861 3527 3862
spec 3851 1 3863
spec 3841 3510 3864
spec 3832 227 3865
mp 745 3866 799
+ 3519 455
= 3868 3509
+ 3538 495
= 3870 3552
+ 51 3538
+ 58 495
+ 3872 3873
+ 58 3552
= 3874 3875
imp 3871 3876
imp 626 3877
+ 3568 525
= 3879 8
+ 51 3568
+ 58 525
+ 3881 3882
= 3883 537
imp 3880 3884
imp 626 3885
all 3886
+ 3591 555
= 3888 8
+ 51 3591
+ 58 555
+ 3890 3891
= 3892 237
imp 3889 3893
imp 645 3894
all 3895
all 3896
+ 3615 104
= 3898 8
+ 51 3615
+ 3900 659
= 3901 237
imp 3899 3902
imp 645 3903
all 3904
all 3905
all 3906
spec 675 3519 688
spec 3907 455 3908
spec 3897 54 3909
spec 3887 3509 3910
spec 3878 226 3911
mp 626 3912 694
+ 58 486
+ 3914 941
+ 58 494
= 3915 3916
imp 939 3917
imp 482 3918
+ 58 516
+ 3920 949
= 3921 537
imp 947 3922
imp 482 3923
all 3924
+ 58 546
+ 3926 958
= 3927 237
imp 956 3928
imp 542 3929
all 3930
all 3931
+ 58 575
+ 3933 586
= 3934 237
imp 966 3935
imp 542 3936
all 3937
all 3938
all 3939
spec 602 466 615
spec 3940 454 3941
spec 3932 54 3942
spec 3925 454 3943
spec 3919 450 3944
mp 482 3945 621
mp 937 3946 1012
mp 3869 3913 3947
mp 3823 3867 3948
mp 3777 3821 3949
mp 3731 3775 3950
mp 3685 3729 3951
mp 3639 3683 3952
mp 3536 3637 3953
= 3497 3533
= 3234 3526
+ 465 3544
= 3452 3957
= 3422 0
+ 3957 0
= 3453 3960
imp 3959 3961
imp 3958 3962
= 3466 8
= 3429 0
= 3467 11
imp 3965 3966
imp 3964 3967
all 3968
+ 514 227
= 3970 8
+ 3970 20
= 3972 11
imp 207 3973
imp 3971 3974
all 3975
all 3976
spec 214 3234 363
spec 3977 3497 3978
spec 3969 3526 3979
spec 3963 3533 3980
= 3452 0
+ 219 3523
+ 465 3983
+ 51 3984
+ 3985 1049
+ 3984 473
= 3987 3525
+ 446 3542
+ 219 3989
+ 3990 493
= 3991 3544
+ 51 3990
+ 3993 1060
= 3994 3560
imp 3992 3995
imp 745 3996
+ 447 3572
+ 446 3998
+ 3999 523
= 4000 8
+ 51 3999
+ 4002 1070
= 4003 759
imp 4001 4004
imp 745 4005
all 4006
+ 448 3595
+ 447 4008
+ 4009 553
= 4010 8
+ 51 4009
+ 4012 1081
= 4013 237
imp 4011 4014
imp 764 4015
all 4016
all 4017
+ 449 3619
+ 448 4019
+ 4020 104
= 4021 8
+ 51 4020
+ 4023 586
= 4024 237
imp 4022 4025
imp 764 4026
all 4027
all 4028
all 4029
spec 792 3984 793
spec 4030 473 4031
spec 4018 1 4032
spec 4007 3525 4033
spec 3997 0 4034
mp 745 4035 799
+ 3983 472
= 4037 3524
+ 3989 492
= 4039 3543
+ 51 3989
+ 4041 629
= 4042 3642
imp 4040 4043
imp 745 4044
+ 3998 522
= 4046 8
+ 51 3998
+ 4048 638
= 4049 759
imp 4047 4050
imp 745 4051
all 4052
+ 4008 552
= 4054 8
+ 51 4008
+ 4056 648
= 4057 237
imp 4055 4058
imp 764 4059
all 4060
all 4061
+ 4019 104
= 4063 8
+ 51 4019
+ 4065 586
= 4066 237
imp 4064 4067
imp 764 4068
all 4069
all 4070
all 4071
spec 792 3983 793
spec 4072 472 4073
spec 4062 1 4074
spec 4053 3524 4075
spec 4045 8 4076
mp 745 4077 799
+ 3523 471
= 4079 3523
+ 3542 491
= 4081 3542
+ 51 3542
+ 4083 700
= 4084 3688
imp 4082 4085
imp 626 4086
+ 3572 521
= 4088 8
+ 51 3572
+ 4090 709
= 4091 537
imp 4089 4092
imp 626 4093
all 4094
+ 3595 551
= 4096 8
+ 51 3595
+ 4098 718
= 4099 237
imp 4097 4100
imp 645 4101
all 4102
all 4103
+ 51 3619
+ 4105 659
= 4106 237
imp 3715 4107
imp 645 4108
all 4109
all 4110
all 4111
spec 675 3523 688
spec 4112 471 4113
spec 4104 54 4114
spec 4095 3523 4115
spec 4087 20 4116
mp 626 4117 694
+ 3522 470
= 4119 3522
+ 3541 490
= 4121 3541
+ 3734 748
= 4123 3734
imp 4122 4124
imp 745 4125
+ 3571 520
= 4127 8
+ 3743 756
= 4129 759
imp 4128 4130
imp 745 4131
all 4132
+ 3594 550
= 4134 8
+ 3752 767
= 4136 237
imp 4135 4137
imp 764 4138
all 4139
all 4140
+ 3762 586
= 4142 237
imp 3761 4143
imp 764 4144
all 4145
all 4146
all 4147
spec 792 3522 793
spec 4148 470 4149
spec 4141 1 4150
spec 4133 3522 4151
spec 4126 104 4152
mp 745 4153 799
+ 3521 469
= 4155 3521
+ 3540 489
= 4157 3540
+ 3780 805
= 4159 3780
imp 4158 4160
imp 745 4161
+ 3570 519
= 4163 8
+ 3789 813
= 4165 759
imp 4164 4166
imp 745 4167
all 4168
+ 3593 549
= 4170 8
+ 3798 822
= 4172 237
imp 4171 4173
imp 764 4174
all 4175
all 4176
spec 3815 469 3816
spec 4177 1 4178
spec 4169 3521 4179
spec 4162 119 4180
mp 745 4181 799
+ 3520 468
= 4183 3520
+ 3539 488
= 4185 3539
+ 3826 850
= 4187 3826
imp 4186 4188
imp 745 4189
+ 3569 518
= 4191 8
+ 3835 858
= 4193 759
imp 4192 4194
imp 745 4195
all 4196
+ 3592 548
= 4198 8
+ 3844 867
= 4200 237
imp 4199 4201
imp 764 4202
all 4203
all 4204
spec 3861 468 3862
spec 4205 1 4206
spec 4197 3520 4207
spec 4190 227 4208
mp 745 4209 799
+ 3519 467
= 4211 3519
+ 3538 487
= 4213 3538
+ 3872 895
= 4215 3872
imp 4214 4216
imp 745 4217
+ 3568 517
= 4219 8
+ 3881 903
= 4221 759
imp 4220 4222
imp 745 4223
all 4224
+ 3591 547
= 4226 8
+ 3890 912
= 4228 237
imp 4227 4229
imp 764 4230
all 4231
all 4232
+ 3900 586
= 4234 237
imp 3899 4235
imp 764 4236
all 4237
all 4238
all 4239
spec 792 3519 793
spec 4240 467 4241
spec 4233 1 4242
spec 4225 3519 4243
spec 4218 226 4244
mp 745 4245 799
+ 3914 940
= 4247 3914
imp 1288 4248
imp 482 4249
+ 3920 948
= 4251 537
imp 1294 4252
imp 482 4253
all 4254
+ 3926 957
= 4256 237
imp 1301 4257
imp 542 4258
all 4259
all 4260
spec 3940 466 3941
spec 4261 54 4262
spec 4255 466 4263
spec 4250 450 4264
mp 482 4265 621
mp 1286 4266 1332
mp 4212 4246 4267
mp 4184 4210 4268
mp 4156 4182 4269
mp 4120 4154 4270
mp 4080 4118 4271
mp 4038 4078 4272
mp 3988 4036 4273
= 450 3985
+ 465 3990
= 452 4276
+ 4276 0
= 3452 4278
imp 1946 4279
imp 4277 4280
= 484 8
= 3466 11
imp 2602 4283
imp 4282 4284
all 4285
= 514 8
+ 514 20
= 4288 11
imp 207 4289
imp 4287 4290
all 4291
all 4292
spec 214 450 363
spec 4293 20 4294
spec 4286 3985 4295
spec 4281 1049 4296
= 0 4276
= 4276 0
+ 1 450
spec 6 450 363
+ 1 3984
+ 1 3990
= 4303 5
= 3990 0
+ 1 3983
+ 1 3989
= 4307 5
= 3989 0
+ 1 3523
+ 1 3542
= 4311 5
= 3542 0
+ 1 3522
+ 1 3541
= 4315 5
= 3541 0
+ 1 3521
+ 1 3540
= 4319 5
= 3540 0
+ 1 3520
+ 1 3539
= 4323 5
= 3539 0
+ 1 3519
+ 1 3538
= 4327 5
= 3538 0
+ 450 1
add0 450
law 4331
+ 450 466
+ 452 486
+ 452 0
= 4334 4335
refl 4333
law 4337
subst 4336 466 1 1411 4338
= 3538 1415
spec 59 450 363
refl 3519
law 4342
subst 4340 3508 450 4341 4343
subst 4329 4333 4330 4339 4344
subst 4329 4330 450 4332 4345
refl 4326
law 4347
subst 4328 3519 450 4346 4348
+ 0 3538
= 3539 4350
refl 3520
law 4352
subst 4351 449 1 1428 4353
subst 4325 4326 4300 4349 4354
subst 4325 4300 450 4301 4355
refl 4322
law 4357
subst 4324 3520 450 4356 4358
+ 0 3539
= 3540 4360
refl 3521
law 4362
subst 4361 448 1 1439 4363
subst 4321 4322 4300 4359 4364
subst 4321 4300 450 4301 4365
refl 4318
law 4367
subst 4320 3521 450 4366 4368
+ 0 3540
= 3541 4370
refl 3522
law 4372
subst 4371 447 1 1450 4373
subst 4317 4318 4300 4369 4374
subst 4317 4300 450 4301 4375
refl 4314
law 4377
subst 4316 3522 450 4376 4378
+ 0 3541
= 3542 4380
refl 3523
law 4382
subst 4381 446 1 1461 4383
subst 4313 4314 4300 4379 4384
subst 4313 4300 450 4301 4385
refl 4310
law 4387
subst 4312 3523 450 4386 4388
+ 0 3542
= 3989 4390
refl 3983
law 4392
subst 4391 219 1 1522 4393
subst 4309 4310 4300 4389 4394
subst 4309 4300 450 4301 4395
refl 4306
law 4397
subst 4308 3983 450 4396 4398
+ 0 3989
= 3990 4400
refl 3984
law 4402
subst 4401 465 1 1483 4403
subst 4305 4306 4300 4399 4404
subst 4305 4300 450 4301 4405
refl 4302
law 4407
subst 4304 3984 450 4406 4408
+ 0 3990
= 4276 4410
refl 3985
law 4412
subst 4411 51 1 1494 4413
subst 4299 4302 4300 4409 4414
subst 4299 4300 450 4301 4415
subst 4298 3985 450 4416 4413
mp 4275 4297 4417
mp 1342 4418 1500
subst 3982 3986 3526 4274 4419
mp 3956 3981 4420
+ 54 3235
+ 54 3246
= 4423 0
+ 572 467
+ 448 4425
+ 447 4426
+ 483 4427
+ 219 4428
+ 465 4429
+ 51 4430
+ 1557 4431
+ 1556 4430
= 4433 3532
+ 3508 487
+ 449 4435
+ 448 4436
+ 513 4437
+ 446 4438
+ 219 4439
+ 1563 4440
= 4441 3550
+ 51 4440
+ 1567 4443
= 4444 3561
imp 4442 4445
imp 745 4446
+ 3537 517
+ 451 4448
+ 449 4449
+ 543 4450
+ 447 4451
+ 446 4452
+ 1573 4453
= 4454 8
+ 51 4453
+ 1577 4456
= 4457 759
imp 4455 4458
imp 745 4459
all 4460
+ 3567 547
+ 453 4462
+ 451 4463
+ 572 4464
+ 448 4465
+ 447 4466
+ 1584 4467
= 4468 8
+ 51 4467
+ 1588 4470
= 4471 237
imp 4469 4472
imp 764 4473
all 4474
all 4475
spec 1613 4430 1614
spec 4476 1 4477
spec 4461 3532 4478
spec 4447 0 4479
mp 745 4480 799
+ 475 4429
= 4482 3531
+ 500 4439
= 4484 3549
+ 51 4439
+ 1624 4486
= 4487 3643
imp 4485 4488
imp 745 4489
+ 530 4452
= 4491 8
+ 51 4452
+ 1632 4493
= 4494 759
imp 4492 4495
imp 745 4496
all 4497
+ 560 4466
= 4499 8
+ 51 4466
+ 1641 4501
= 4502 237
imp 4500 4503
imp 764 4504
all 4505
all 4506
spec 2976 4429 2977
spec 4507 1 4508
spec 4498 3531 4509
spec 4490 8 4510
mp 745 4511 799
+ 459 4428
= 4513 3530
+ 499 4438
= 4515 3548
+ 51 4438
+ 701 4517
= 4518 3689
imp 4516 4519
imp 745 4520
+ 529 4451
= 4522 8
+ 51 4451
+ 710 4524
= 4525 759
imp 4523 4526
imp 745 4527
all 4528
+ 559 4465
= 4530 8
+ 51 4465
+ 719 4532
= 4533 237
imp 4531 4534
imp 764 4535
all 4536
all 4537
spec 1697 4428 1698
spec 4538 1 4539
spec 4529 3530 4540
spec 4521 20 4541
mp 745 4542 799
+ 458 4427
= 4544 3529
+ 498 4437
= 4546 3547
+ 58 4437
+ 749 4548
= 4549 3735
imp 4547 4550
imp 626 4551
+ 528 4450
= 4553 8
+ 58 4450
+ 757 4555
= 4556 537
imp 4554 4557
imp 626 4558
all 4559
+ 558 4464
= 4561 8
+ 58 4464
+ 768 4563
= 4564 237
imp 4562 4565
imp 645 4566
all 4567
all 4568
+ 1729 659
= 4570 237
imp 1728 4571
imp 645 4572
all 4573
all 4574
all 4575
spec 675 458 688
spec 4576 4427 4577
spec 4569 54 4578
spec 4560 3529 4579
spec 4552 104 4580
mp 626 4581 694
+ 457 4426
= 4583 3528
+ 497 4436
= 4585 3546
+ 51 4436
+ 806 4587
= 4588 3781
imp 4586 4589
imp 745 4590
+ 527 4449
= 4592 8
+ 51 4449
+ 814 4594
= 4595 759
imp 4593 4596
imp 745 4597
all 4598
+ 557 4463
= 4600 8
+ 51 4463
+ 823 4602
= 4603 237
imp 4601 4604
imp 764 4605
all 4606
all 4607
spec 1775 4426 1776
spec 4608 1 4609
spec 4599 3528 4610
spec 4591 119 4611
mp 745 4612 799
+ 456 4425
= 4614 3527
+ 496 4435
= 4616 3545
+ 51 4435
+ 851 4618
= 4619 3827
imp 4617 4620
imp 745 4621
+ 526 4448
= 4623 8
+ 51 4448
+ 859 4625
= 4626 759
imp 4624 4627
imp 745 4628
all 4629
+ 556 4462
= 4631 8
+ 51 4462
+ 868 4633
= 4634 237
imp 4632 4635
imp 764 4636
all 4637
all 4638
spec 1814 4425 1815
spec 4639 1 4640
spec 4630 3527 4641
spec 4622 227 4642
mp 745 4643 799
+ 58 487
+ 896 4645
= 4646 3873
imp 1824 4647
imp 626 4648
+ 58 517
+ 904 4650
= 4651 537
imp 1830 4652
imp 626 4653
all 4654
+ 58 547
+ 913 4656
= 4657 237
imp 1837 4658
imp 645 4659
all 4660
all 4661
+ 1846 659
= 4663 237
imp 1845 4664
imp 645 4665
all 4666
all 4667
all 4668
spec 675 455 688
spec 4669 467 4670
spec 4662 54 4671
spec 4655 455 4672
spec 4649 226 4673
mp 626 4674 694
mp 1822 4675 1929
mp 4615 4644 4676
mp 4584 4613 4677
mp 4545 4582 4678
mp 4514 4543 4679
mp 4483 4512 4680
mp 4434 4481 4681
= 3235 4431
= 3246 0
= 4423 1941
imp 4684 4685
imp 1940 4686
= 3289 0
+ 54 3289
= 4689 11
imp 4688 4690
imp 1945 4691
all 4692
spec 1955 3235 1956
spec 4693 1557 4694
spec 4687 4431 4695
mp 1938 4696 2058
+ 483 470
+ 219 4698
+ 465 4699
+ 51 4700
+ 446 4427
+ 219 4702
+ 465 4703
+ 51 4704
+ 4701 4705
+ 4700 4704
= 4707 4430
+ 513 490
+ 446 4709
+ 219 4710
+ 447 4437
+ 446 4712
+ 219 4713
+ 4711 4714
= 4715 4440
+ 51 4711
+ 51 4714
+ 4717 4718
= 4719 4443
imp 4716 4720
imp 745 4721
+ 543 520
+ 447 4723
+ 446 4724
+ 448 4450
+ 447 4726
+ 446 4727
+ 4725 4728
= 4729 8
+ 51 4725
+ 51 4728
+ 4731 4732
= 4733 759
imp 4730 4734
imp 745 4735
all 4736
+ 572 550
+ 448 4738
+ 447 4739
+ 449 4464
+ 448 4741
+ 447 4742
+ 4740 4743
= 4744 8
+ 51 4740
+ 51 4743
+ 4746 4747
= 4748 237
imp 4745 4749
imp 764 4750
all 4751
all 4752
+ 3508 579
+ 449 4754
+ 448 4755
+ 4756 104
= 4757 8
+ 51 4756
+ 4759 586
= 4760 237
imp 4758 4761
imp 764 4762
all 4763
all 4764
all 4765
spec 792 4700 793
spec 4766 4704 4767
spec 4753 1 4768
spec 4737 4430 4769
spec 4722 0 4770
mp 745 4771 799
+ 4699 4703
= 4773 4429
+ 4710 4713
= 4775 4439
+ 51 4710
+ 51 4713
+ 4777 4778
= 4779 4486
imp 4776 4780
imp 745 4781
+ 4724 4727
= 4783 8
+ 51 4724
+ 51 4727
+ 4785 4786
= 4787 759
imp 4784 4788
imp 745 4789
all 4790
+ 4739 4742
= 4792 8
+ 51 4739
+ 51 4742
+ 4794 4795
= 4796 237
imp 4793 4797
imp 764 4798
all 4799
all 4800
+ 4755 104
= 4802 8
+ 51 4755
+ 4804 586
= 4805 237
imp 4803 4806
imp 764 4807
all 4808
all 4809
all 4810
spec 792 4699 793
spec 4811 4703 4812
spec 4801 1 4813
spec 4791 4429 4814
spec 4782 8 4815
mp 745 4816 799
+ 4698 4702
= 4818 4428
+ 4709 4712
= 4820 4438
+ 51 4709
+ 51 4712
+ 4822 4823
= 4824 4517
imp 4821 4825
imp 745 4826
+ 4723 4726
= 4828 8
+ 51 4723
+ 51 4726
+ 4830 4831
= 4832 759
imp 4829 4833
imp 745 4834
all 4835
+ 4738 4741
= 4837 8
+ 51 4738
+ 51 4741
+ 4839 4840
= 4841 237
imp 4838 4842
imp 764 4843
all 4844
all 4845
+ 4754 104
= 4847 8
+ 51 4754
+ 4849 586
= 4850 237
imp 4848 4851
imp 764 4852
all 4853
all 4854
all 4855
spec 792 4698 793
spec 4856 4702 4857
spec 4846 1 4858
spec 4836 4428 4859
spec 4827 20 4860
mp 745 4861 799
+ 470 4427
= 4863 4427
+ 490 4437
= 4865 4437
+ 58 490
+ 51 4437
+ 4867 4868
= 4869 4548
imp 4866 4870
imp 482 4871
+ 520 4450
= 4873 8
+ 58 520
+ 51 4450
+ 4875 4876
= 4877 537
imp 4874 4878
imp 482 4879
all 4880
+ 550 4464
= 4882 8
+ 58 550
+ 51 4464
+ 4884 4885
= 4886 237
imp 4883 4887
imp 542 4888
all 4889
all 4890
+ 58 579
+ 4892 586
= 4893 237
imp 776 4894
imp 542 4895
all 4896
all 4897
all 4898
spec 602 470 615
spec 4899 4427 4900
spec 4891 54 4901
spec 4881 4427 4902
spec 4872 104 4903
mp 482 4904 621
+ 469 4426
= 4906 4426
+ 489 4436
= 4908 4436
+ 805 4587
= 4910 4587
imp 4909 4911
imp 745 4912
+ 519 4449
= 4914 8
+ 813 4594
= 4916 759
imp 4915 4917
imp 745 4918
all 4919
+ 549 4463
= 4921 8
+ 822 4602
= 4923 237
imp 4922 4924
imp 764 4925
all 4926
all 4927
spec 839 4426 840
spec 4928 1 4929
spec 4920 4426 4930
spec 4913 119 4931
mp 745 4932 799
+ 468 4425
= 4934 4425
+ 488 4435
= 4936 4435
+ 850 4618
= 4938 4618
imp 4937 4939
imp 745 4940
+ 518 4448
= 4942 8
+ 858 4625
= 4944 759
imp 4943 4945
imp 745 4946
all 4947
+ 548 4462
= 4949 8
+ 867 4633
= 4951 237
imp 4950 4952
imp 764 4953
all 4954
all 4955
spec 884 4425 885
spec 4956 1 4957
spec 4948 4425 4958
spec 4941 227 4959
mp 745 4960 799
+ 895 4645
= 4962 4645
imp 1260 4963
imp 626 4964
+ 903 4650
= 4966 537
imp 1266 4967
imp 626 4968
all 4969
+ 912 4656
= 4971 237
imp 1273 4972
imp 645 4973
all 4974
all 4975
+ 922 659
= 4977 237
imp 921 4978
imp 645 4979
all 4980
all 4981
all 4982
spec 675 467 688
spec 4983 467 4984
spec 4976 54 4985
spec 4970 467 4986
spec 4965 226 4987
mp 626 4988 694
mp 1258 4989 1333
mp 4935 4961 4990
mp 4907 4933 4991
mp 4864 4905 4992
mp 4819 4862 4993
mp 4774 4817 4994
mp 4708 4772 4995
= 226 4705
= 104 4701
+ 465 4711
= 119 4999
= 450 0
+ 4999 0
= 3246 5002
imp 5001 5003
imp 5000 5004
= 452 0
= 3289 11
imp 5006 5007
imp 1354 5008
all 5009
= 226 8
= 2754 11
imp 207 5012
imp 5011 5013
all 5014
all 5015
spec 214 104 363
spec 5016 226 5017
spec 5010 4701 5018
spec 5005 4705 5019
= 0 4999
= 4999 0
spec 6 104 363
+ 1 4700
+ 1 4711
= 5025 5
= 4711 0
+ 1 4699
+ 1 4710
= 5029 5
= 4710 0
+ 1 4698
+ 1 4709
= 5033 5
= 4709 0
+ 104 1
add0 104
law 5037
+ 104 470
+ 119 490
= 5040 120
refl 5039
law 5042
subst 5041 470 1 1455 5043
= 4709 1459
spec 59 104 363
refl 4698
law 5047
subst 5045 483 104 5046 5048
subst 5035 5039 5036 5044 5049
subst 5035 5036 104 5038 5050
refl 5032
law 5052
subst 5034 4698 104 5051 5053
+ 0 4709
= 4710 5055
refl 4699
law 5057
subst 5056 219 1 1522 5058
subst 5031 5032 997 5054 5059
subst 5031 997 104 5023 5060
refl 5028
law 5062
subst 5030 4699 104 5061 5063
+ 0 4710
= 4711 5065
refl 4700
law 5067
subst 5066 465 1 1483 5068
subst 5027 5028 997 5064 5069
subst 5027 997 104 5023 5070
refl 5024
law 5072
subst 5026 4700 104 5071 5073
+ 0 4711
= 4999 5075
refl 4701
law 5077
subst 5076 51 1 1494 5078
subst 5022 5024 997 5074 5079
subst 5022 997 104 5023 5080
subst 5021 4701 104 5081 5078
mp 4998 5020 5082
+ 465 4714
= 0 5084
= 5084 0
+ 1 226
spec 6 226 363
+ 1 4704
+ 1 4714
= 5090 5
= 4714 0
+ 1 4703
+ 1 4713
= 5094 5
= 4713 0
+ 1 4702
+ 1 4712
= 5098 5
= 4712 0
+ 1 4427
+ 1 4437
= 5102 5
= 4437 0
+ 1 4426
+ 1 4436
= 5106 5
= 4436 0
+ 1 4425
+ 1 4435
= 5110 5
= 4435 0
+ 226 1
add0 226
law 5114
+ 226 467
+ 450 487
+ 450 0
= 5117 5118
refl 5116
law 5120
subst 5119 467 1 1422 5121
= 4435 1426
spec 59 226 363
refl 4425
law 5125
subst 5123 572 226 5124 5126
subst 5112 5116 5113 5122 5127
subst 5112 5113 226 5115 5128
refl 5109
law 5130
subst 5111 4425 226 5129 5131
+ 0 4435
= 4436 5133
refl 4426
law 5135
subst 5134 448 1 1439 5136
subst 5108 5109 5087 5132 5137
subst 5108 5087 226 5088 5138
refl 5105
law 5140
subst 5107 4426 226 5139 5141
+ 0 4436
= 4437 5143
refl 4427
law 5145
subst 5144 447 1 1450 5146
subst 5104 5105 5087 5142 5147
subst 5104 5087 226 5088 5148
refl 5101
law 5150
subst 5103 4427 226 5149 5151
+ 0 4437
= 4712 5153
refl 4702
law 5155
subst 5154 446 1 1461 5156
subst 5100 5101 5087 5152 5157
subst 5100 5087 226 5088 5158
refl 5097
law 5160
subst 5099 4702 226 5159 5161
+ 0 4712
= 4713 5163
refl 4703
law 5165
subst 5164 219 1 1522 5166
subst 5096 5097 5087 5162 5167
subst 5096 5087 226 5088 5168
refl 5093
law 5170
subst 5095 4703 226 5169 5171
+ 0 4713
= 4714 5173
refl 4704
law 5175
subst 5174 465 1 1483 5176
subst 5092 5093 5087 5172 5177
subst 5092 5087 226 5088 5178
refl 5089
law 5180
subst 5091 4704 226 5179 5181
+ 0 4714
= 5084 5183
refl 4705
law 5185
subst 5184 51 1 1494 5186
subst 5086 5089 5087 5182 5187
subst 5086 5087 226 5088 5188
subst 5085 4705 226 5189 5186
mp 4997 5083 5190
subst 4684 4706 4431 4996 5191
mp 4683 4697 5192
subst 4424 4432 3533 4682 5193
spec 217 3235 363
subst 3959 4422 3533 5194 5195
mp 3955 4421 5196
subst 3518 3534 3516 3954 5197
refl 3498
law 5199
subst 3517 3498 3516 5198 5200
+ 445 3530
+ 465 5202
+ 51 5203
+ 5204 3985
+ 5203 3984
= 5206 3515
+ 483 3548
+ 219 5208
+ 5209 3990
= 5210 3558
+ 51 5209
+ 5212 3993
= 5213 3563
imp 5211 5214
imp 745 5215
+ 513 3578
+ 446 5217
+ 5218 3999
= 5219 8
+ 51 5218
+ 5221 4002
= 5222 759
imp 5220 5223
imp 745 5224
all 5225
+ 543 3601
+ 447 5227
+ 5228 4009
= 5229 8
+ 51 5228
+ 5231 4012
= 5232 237
imp 5230 5233
imp 764 5234
all 5235
all 5236
+ 3590 1597
+ 485 5238
+ 453 5239
+ 3508 5240
+ 572 5241
+ 448 5242
+ 5243 104
= 5244 8
+ 51 5243
+ 5246 586
= 5247 237
imp 5245 5248
imp 764 5249
all 5250
all 5251
all 5252
spec 792 5203 793
spec 5253 3984 5254
spec 5237 1 5255
spec 5226 3515 5256
spec 5216 0 5257
mp 745 5258 799
+ 5202 3983
= 5260 3514
+ 5208 3989
= 5262 3557
+ 51 5208
+ 5264 4041
= 5265 3645
imp 5263 5266
imp 745 5267
+ 5217 3998
= 5269 8
+ 51 5217
+ 5271 4048
= 5272 759
imp 5270 5273
imp 745 5274
all 5275
+ 5227 4008
= 5277 8
+ 51 5227
+ 5279 4056
= 5280 237
imp 5278 5281
imp 764 5282
all 5283
all 5284
+ 5242 104
= 5286 8
+ 51 5242
+ 5288 586
= 5289 237
imp 5287 5290
imp 764 5291
all 5292
all 5293
all 5294
spec 792 5202 793
spec 5295 3983 5296
spec 5285 1 5297
spec 5276 3514 5298
spec 5268 8 5299
mp 745 5300 799
+ 3530 3523
= 5302 3513
+ 3548 3542
= 5304 3556
+ 58 3548
+ 5306 4083
= 5307 3691
imp 5305 5308
imp 482 5309
+ 3578 3572
= 5311 8
+ 58 3578
+ 5313 4090
= 5314 537
imp 5312 5315
imp 482 5316
all 5317
+ 3601 3595
= 5319 8
+ 58 3601
+ 5321 4098
= 5322 237
imp 5320 5323
imp 542 5324
all 5325
all 5326
+ 5241 104
= 5328 8
+ 58 5241
+ 5330 586
= 5331 237
imp 5329 5332
imp 542 5333
all 5334
all 5335
all 5336
spec 602 3530 615
spec 5337 3523 5338
spec 5327 54 5339
spec 5318 3513 5340
spec 5310 20 5341
mp 482 5342 621
+ 3529 3522
= 5344 3512
+ 3547 3541
= 5346 3555
+ 3735 3734
= 5348 3737
imp 5347 5349
imp 482 5350
+ 3577 3571
= 5352 8
+ 3744 3743
= 5354 537
imp 5353 5355
imp 482 5356
all 5357
+ 3600 3594
= 5359 8
+ 3753 3752
= 5361 237
imp 5360 5362
imp 542 5363
all 5364
all 5365
+ 5240 104
= 5367 8
+ 58 5240
+ 5369 586
= 5370 237
imp 5368 5371
imp 542 5372
all 5373
all 5374
all 5375
spec 602 3529 615
spec 5376 3522 5377
spec 5366 54 5378
spec 5358 3512 5379
spec 5351 104 5380
mp 482 5381 621
+ 3528 3521
= 5383 3511
+ 3546 3540
= 5385 3554
+ 3781 3780
= 5387 3783
imp 5386 5388
imp 745 5389
+ 3576 3570
= 5391 8
+ 3790 3789
= 5393 759
imp 5392 5394
imp 745 5395
all 5396
+ 3599 3593
= 5398 8
+ 3799 3798
= 5400 237
imp 5399 5401
imp 764 5402
all 5403
all 5404
+ 5239 104
= 5406 8
+ 51 5239
+ 5408 586
= 5409 237
imp 5407 5410
imp 764 5411
all 5412
all 5413
all 5414
spec 792 3528 793
spec 5415 3521 5416
spec 5405 1 5417
spec 5397 3511 5418
spec 5390 119 5419
mp 745 5420 799
+ 3527 3520
= 5422 3510
+ 3545 3539
= 5424 3553
+ 3827 3826
= 5426 3829
imp 5425 5427
imp 745 5428
+ 3575 3569
= 5430 8
+ 3836 3835
= 5432 759
imp 5431 5433
imp 745 5434
all 5435
+ 3598 3592
= 5437 8
+ 3845 3844
= 5439 237
imp 5438 5440
imp 764 5441
all 5442
all 5443
+ 5238 104
= 5445 8
+ 51 5238
+ 5447 586
= 5448 237
imp 5446 5449
imp 764 5450
all 5451
all 5452
all 5453
spec 792 3527 793
spec 5454 3520 5455
spec 5444 1 5456
spec 5436 3510 5457
spec 5429 227 5458
mp 745 5459 799
+ 455 3519
= 5461 3509
+ 495 3538
= 5463 3552
+ 3873 3872
= 5465 3875
imp 5464 5466
imp 482 5467
+ 525 3568
= 5469 8
+ 3882 3881
= 5471 537
imp 5470 5472
imp 482 5473
all 5474
+ 555 3591
= 5476 8
+ 3891 3890
= 5478 237
imp 5477 5479
imp 542 5480
all 5481
all 5482
+ 58 1597
+ 5484 586
= 5485 237
imp 1845 5486
imp 542 5487
all 5488
all 5489
all 5490
spec 602 455 615
spec 5491 3519 5492
spec 5483 54 5493
spec 5475 3509 5494
spec 5468 226 5495
mp 482 5496 621
+ 941 3914
= 5498 3916
imp 1863 5499
imp 626 5500
+ 949 3920
= 5502 537
imp 1869 5503
imp 626 5504
all 5505
+ 958 3926
= 5507 237
imp 1876 5508
imp 645 5509
all 5510
all 5511
+ 1885 659
= 5513 237
imp 1884 5514
imp 645 5515
all 5516
all 5517
all 5518
spec 675 454 688
spec 5519 466 5520
spec 5512 54 5521
spec 5506 454 5522
spec 5501 450 5523
mp 626 5524 694
mp 1861 5525 1928
mp 5462 5497 5526
mp 5423 5460 5527
mp 5384 5421 5528
mp 5345 5382 5529
mp 5303 5343 5530
mp 5261 5301 5531
mp 5207 5259 5532
= 3499 5204
+ 465 5209
= 3444 5535
+ 5535 0
= 3506 5537
imp 5006 5538
imp 5536 5539
= 3464 8
= 484 0
+ 3464 484
= 5543 11
imp 5542 5544
imp 5541 5545
all 5546
= 3484 8
+ 3484 20
= 5549 11
imp 207 5550
imp 5548 5551
all 5552
all 5553
spec 214 3499 363
spec 5554 450 5555
spec 5547 5204 5556
spec 5540 3985 5557
= 3444 0
+ 54 3450
+ 54 3443
= 5561 0
+ 445 4428
+ 465 5563
+ 51 5564
+ 1557 5565
+ 1556 5564
= 5567 5203
+ 483 4438
+ 219 5569
+ 1563 5570
= 5571 5209
+ 51 5570
+ 1567 5573
= 5574 5212
imp 5572 5575
imp 745 5576
+ 513 4451
+ 446 5578
+ 1573 5579
= 5580 8
+ 51 5579
+ 1577 5582
= 5583 759
imp 5581 5584
imp 745 5585
all 5586
+ 543 4465
+ 447 5588
+ 1584 5589
= 5590 8
+ 51 5589
+ 1588 5592
= 5593 237
imp 5591 5594
imp 764 5595
all 5596
all 5597
spec 1613 5564 1614
spec 5598 1 5599
spec 5587 5203 5600
spec 5577 0 5601
mp 745 5602 799
+ 475 5563
= 5604 5202
+ 500 5569
= 5606 5208
+ 51 5569
+ 1624 5608
= 5609 5264
imp 5607 5610
imp 745 5611
+ 530 5578
= 5613 8
+ 51 5578
+ 1632 5615
= 5616 759
imp 5614 5617
imp 745 5618
all 5619
+ 560 5588
= 5621 8
+ 51 5588
+ 1641 5623
= 5624 237
imp 5622 5625
imp 764 5626
all 5627
all 5628
spec 2976 5563 2977
spec 5629 1 5630
spec 5620 5202 5631
spec 5612 8 5632
mp 745 5633 799
+ 58 4438
+ 701 5635
= 5636 5306
imp 4516 5637
imp 626 5638
+ 58 4451
+ 710 5640
= 5641 537
imp 4523 5642
imp 626 5643
all 5644
+ 58 4465
+ 719 5646
= 5647 237
imp 4531 5648
imp 645 5649
all 5650
all 5651
spec 2359 4428 2360
spec 5652 54 5653
spec 5645 3530 5654
spec 5639 20 5655
mp 626 5656 694
mp 4514 5657 4679
mp 5605 5634 5658
mp 5568 5603 5659
= 3450 5565
= 3443 0
= 5561 1941
imp 5662 5663
imp 1940 5664
= 3463 0
+ 54 3463
= 5667 11
imp 5666 5668
imp 1945 5669
all 5670
spec 1955 3450 1956
spec 5671 1557 5672
spec 5665 5565 5673
mp 1938 5674 2058
+ 4431 1049
+ 4430 473
= 5677 5564
+ 4440 493
= 5679 5570
+ 4443 1060
= 5681 5573
imp 5680 5682
imp 745 5683
+ 4453 523
= 5685 8
+ 4456 1070
= 5687 759
imp 5686 5688
imp 745 5689
all 5690
+ 4467 553
= 5692 8
+ 4470 1081
= 5694 237
imp 5693 5695
imp 764 5696
all 5697
all 5698
+ 3590 576
+ 485 5700
+ 453 5701
+ 3508 5702
+ 449 5703
+ 448 5704
+ 5705 104
= 5706 8
+ 51 5705
+ 5708 586
= 5709 237
imp 5707 5710
imp 764 5711
all 5712
all 5713
all 5714
spec 792 4430 793
spec 5715 473 5716
spec 5699 1 5717
spec 5691 5564 5718
spec 5684 0 5719
mp 745 5720 799
+ 4429 472
= 5722 5563
+ 4439 492
= 5724 5569
+ 4486 629
= 5726 5608
imp 5725 5727
imp 745 5728
+ 4452 522
= 5730 8
+ 4493 638
= 5732 759
imp 5731 5733
imp 745 5734
all 5735
+ 4466 552
= 5737 8
+ 4501 648
= 5739 237
imp 5738 5740
imp 764 5741
all 5742
all 5743
+ 5704 104
= 5745 8
+ 51 5704
+ 5747 586
= 5748 237
imp 5746 5749
imp 764 5750
all 5751
all 5752
all 5753
spec 792 4429 793
spec 5754 472 5755
spec 5744 1 5756
spec 5736 5563 5757
spec 5729 8 5758
mp 745 5759 799
+ 4428 471
= 5761 4428
+ 4438 491
= 5763 4438
+ 4517 700
= 5765 5635
imp 5764 5766
imp 626 5767
+ 4451 521
= 5769 8
+ 4524 709
= 5771 537
imp 5770 5772
imp 626 5773
all 5774
+ 4465 551
= 5776 8
+ 4532 718
= 5778 237
imp 5777 5779
imp 645 5780
all 5781
all 5782
+ 5703 104
= 5784 8
+ 51 5703
+ 5786 659
= 5787 237
imp 5785 5788
imp 645 5789
all 5790
all 5791
all 5792
spec 675 4428 688
spec 5793 471 5794
spec 5783 54 5795
spec 5775 4428 5796
spec 5768 20 5797
mp 626 5798 694
+ 4427 470
= 5800 4427
+ 4437 490
= 5802 4437
+ 4548 748
= 5804 4548
imp 5803 5805
imp 482 5806
+ 4450 520
= 5808 8
+ 4555 756
= 5810 537
imp 5809 5811
imp 482 5812
all 5813
+ 4464 550
= 5815 8
+ 4563 767
= 5817 237
imp 5816 5818
imp 542 5819
all 5820
all 5821
+ 5702 104
= 5823 8
+ 58 5702
+ 5825 586
= 5826 237
imp 5824 5827
imp 542 5828
all 5829
all 5830
all 5831
spec 602 4427 615
spec 5832 470 5833
spec 5822 54 5834
spec 5814 4427 5835
spec 5807 104 5836
mp 482 5837 621
+ 4426 469
= 5839 4426
+ 4436 489
= 5841 4436
+ 4587 805
= 5843 4587
imp 5842 5844
imp 745 5845
+ 4449 519
= 5847 8
+ 4594 813
= 5849 759
imp 5848 5850
imp 745 5851
all 5852
+ 4463 549
= 5854 8
+ 4602 822
= 5856 237
imp 5855 5857
imp 764 5858
all 5859
all 5860
+ 5701 104
= 5862 8
+ 51 5701
+ 5864 586
= 5865 237
imp 5863 5866
imp 764 5867
all 5868
all 5869
all 5870
spec 792 4426 793
spec 5871 469 5872
spec 5861 1 5873
spec 5853 4426 5874
spec 5846 119 5875
mp 745 5876 799
+ 4425 468
= 5878 4425
+ 4435 488
= 5880 4435
+ 4618 850
= 5882 4618
imp 5881 5883
imp 745 5884
+ 4448 518
= 5886 8
+ 4625 858
= 5888 759
imp 5887 5889
imp 745 5890
all 5891
+ 4462 548
= 5893 8
+ 4633 867
= 5895 237
imp 5894 5896
imp 764 5897
all 5898
all 5899
+ 5700 104
= 5901 8
+ 51 5700
+ 5903 586
= 5904 237
imp 5902 5905
imp 764 5906
all 5907
all 5908
all 5909
spec 792 4425 793
spec 5910 468 5911
spec 5900 1 5912
spec 5892 4425 5913
spec 5885 227 5914
mp 745 5915 799
+ 4645 895
= 5917 4645
imp 1260 5918
imp 482 5919
+ 4650 903
= 5921 537
imp 1266 5922
imp 482 5923
all 5924
+ 4656 912
= 5926 237
imp 1273 5927
imp 542 5928
all 5929
all 5930
+ 58 576
+ 5932 586
= 5933 237
imp 921 5934
imp 542 5935
all 5936
all 5937
all 5938
spec 602 467 615
spec 5939 467 5940
spec 5931 54 5941
spec 5925 467 5942
spec 5920 226 5943
mp 482 5944 621
mp 1258 5945 1333
mp 5879 5916 5946
mp 5840 5877 5947
mp 5801 5838 5948
mp 5762 5799 5949
mp 5723 5760 5950
mp 5678 5721 5951
+ 465 4440
= 3246 5953
+ 5953 0
= 3443 5955
imp 1946 5956
imp 5954 5957
= 3289 8
= 3463 11
imp 2602 5960
imp 5959 5961
all 5962
= 3334 8
+ 3334 20
= 5965 11
imp 207 5966
imp 5964 5967
all 5968
all 5969
spec 214 3235 363
spec 5970 20 5971
spec 5963 4431 5972
spec 5958 1049 5973
mp 4683 5974 5192
mp 1342 5975 1500
subst 5662 5676 5565 5952 5976
mp 5661 5675 5977
subst 5562 5566 5204 5660 5978
spec 217 3450 363
subst 5559 5560 5204 5979 5980
mp 5534 5558 5981
mp 4275 5982 4417
subst 3507 5205 3516 5533 5983
subst 3507 3516 3498 5201 5984
mp 3504 3505 5985
intro 5986
mp 3462 3502 5987
+ 3452 0
= 5989 3246
imp 5990 86
all 5991
imp 5992 86
+ 3466 0
= 5994 3289
imp 5995 86
all 5996
imp 5997 86
+ 3289 8
= 3472 5999
imp 6000 86
all 6001
imp 6002 86
imp 3434 6003
imp 5998 6004
+ 3970 0
= 6006 3334
imp 6007 86
all 6008
imp 6009 86
+ 3972 0
+ 3334 8
= 6011 6012
imp 6013 86
all 6014
imp 6015 86
imp 100 6016
imp 6010 6017
all 6018
+ 544 226
+ 6020 0
= 6021 104
imp 6022 86
all 6023
imp 6024 86
+ 6020 20
+ 6026 0
= 6027 127
imp 6028 86
all 6029
imp 6030 86
imp 100 6031
imp 6025 6032
all 6033
all 6034
spec 136 3234 363
spec 6035 3235 6036
spec 6019 3497 6037
spec 6005 20 6038
= 5994 8
imp 6040 86
all 6041
imp 6042 86
imp 3982 6043
spec 102 3234 363
spec 6044 3235 6045
mp 3236 6046 363
mp 5993 6039 6047
mp 3427 6048 363
mp 3458 5988 6049
mp 3449 3451 6050
intro 6051
mp 3428 3442 6052
mp 3413 3421 6053
= 281 3246
imp 6055 86
all 6056
imp 6057 86
imp 6058 86
= 259 8
imp 6060 86
all 6061
imp 6062 86
imp 6063 86
imp 6064 3417
spec 250 20 363
spec 6065 3235 6066
+ 3452 1
+ 6068 3246
s 6069
+ 6070 0
= 6071 6069
imp 6072 86
all 6073
imp 6074 86
+ 3234 1
+ 6076 3235
spec 164 6077 363
+ 3246 452
+ 6079 280
+ 6080 0
= 6081 6069
imp 6082 86
all 6083
imp 6084 86
= 6071 6080
imp 6086 86
all 6087
imp 6088 86
+ 3466 1
+ 6090 3289
s 6091
+ 6092 0
+ 3289 484
+ 6094 258
= 6093 6095
imp 6096 86
all 6097
imp 6098 86
+ 6095 0
= 6100 8
imp 6101 86
all 6102
imp 6103 86
= 6093 8
imp 6105 86
all 6106
imp 6107 86
imp 6104 6108
imp 6099 6109
+ 3970 1
+ 6111 3334
s 6112
+ 6113 0
= 6114 20
imp 6115 86
all 6116
imp 6117 86
= 6114 8
imp 6119 86
all 6120
imp 6121 86
imp 100 6122
imp 6118 6123
all 6124
+ 3235 450
+ 6126 151
s 6077
spec 117 6128 363
spec 6125 6127 6129
spec 6110 6077 6130
+ 6128 1
= 6132 6127
spec 6087 1 363
+ 6070 1
= 6135 0
= 0 6080
= 6080 0
+ 572 3519
+ 448 6139
+ 447 6140
+ 483 6141
+ 219 6142
+ 465 6143
+ 51 6144
+ 465 460
+ 51 6146
+ 6145 6147
+ 6144 6146
= 6149 3515
+ 3508 3538
+ 449 6151
+ 448 6152
+ 513 6153
+ 446 6154
+ 219 6155
+ 219 503
+ 6156 6157
= 6158 3558
+ 51 6156
+ 51 6157
+ 6160 6161
= 6162 3563
imp 6159 6163
imp 745 6164
+ 3537 3568
+ 451 6166
+ 449 6167
+ 543 6168
+ 447 6169
+ 446 6170
+ 446 2116
+ 6171 6172
= 6173 8
+ 51 6171
+ 51 6172
+ 6175 6176
= 6177 759
imp 6174 6178
imp 745 6179
all 6180
+ 3567 3591
+ 453 6182
+ 451 6183
+ 572 6184
+ 448 6185
+ 447 6186
+ 447 2127
+ 6187 6188
= 6189 8
+ 51 6187
+ 51 6188
+ 6191 6192
= 6193 237
imp 6190 6194
imp 764 6195
all 6196
all 6197
+ 3590 3615
+ 485 6199
+ 453 6200
+ 3508 6201
+ 449 6202
+ 448 6203
+ 6204 104
= 6205 8
+ 51 6204
+ 6207 586
= 6208 237
imp 6206 6209
imp 764 6210
all 6211
all 6212
all 6213
spec 792 6144 793
spec 6214 6146 6215
spec 6198 1 6216
spec 6181 3515 6217
spec 6165 0 6218
mp 745 6219 799
+ 6143 460
= 6221 3514
+ 6155 503
= 6223 3557
+ 51 6155
+ 51 503
+ 6225 6226
= 6227 3645
imp 6224 6228
imp 745 6229
+ 6170 2116
= 6231 8
+ 51 6170
+ 51 2116
+ 6233 6234
= 6235 759
imp 6232 6236
imp 745 6237
all 6238
+ 6186 2127
= 6240 8
+ 51 6186
+ 51 2127
+ 6242 6243
= 6244 237
imp 6241 6245
imp 764 6246
all 6247
all 6248
+ 6203 104
= 6250 8
+ 51 6203
+ 6252 586
= 6253 237
imp 6251 6254
imp 764 6255
all 6256
all 6257
all 6258
spec 792 6143 793
spec 6259 460 6260
spec 6249 1 6261
spec 6239 3514 6262
spec 6230 8 6263
mp 745 6264 799
+ 6142 459
= 6266 3513
+ 6154 499
= 6268 3556
+ 51 6154
+ 6270 703
= 6271 3691
imp 6269 6272
imp 626 6273
+ 6169 529
= 6275 8
+ 51 6169
+ 6277 2202
= 6278 537
imp 6276 6279
imp 626 6280
all 6281
+ 6185 559
= 6283 8
+ 51 6185
+ 6285 2208
= 6286 237
imp 6284 6287
imp 645 6288
all 6289
all 6290
+ 6202 104
= 6292 8
+ 51 6202
+ 6294 659
= 6295 237
imp 6293 6296
imp 645 6297
all 6298
all 6299
all 6300
spec 675 6142 688
spec 6301 459 6302
spec 6291 54 6303
spec 6282 3513 6304
spec 6274 20 6305
mp 626 6306 694
+ 6141 458
= 6308 3512
+ 6153 498
= 6310 3555
+ 58 6153
+ 6312 749
= 6313 3737
imp 6311 6314
imp 482 6315
+ 6168 528
= 6317 8
+ 58 6168
+ 6319 757
= 6320 537
imp 6318 6321
imp 482 6322
all 6323
+ 6184 558
= 6325 8
+ 58 6184
+ 6327 768
= 6328 237
imp 6326 6329
imp 542 6330
all 6331
all 6332
+ 6201 104
= 6334 8
+ 58 6201
+ 6336 586
= 6337 237
imp 6335 6338
imp 542 6339
all 6340
all 6341
all 6342
spec 602 6141 615
spec 6343 458 6344
spec 6333 54 6345
spec 6324 3512 6346
spec 6316 104 6347
mp 482 6348 621
+ 6140 457
= 6350 3511
+ 6152 497
= 6352 3554
+ 51 6152
+ 6354 806
= 6355 3783
imp 6353 6356
imp 745 6357
+ 6167 527
= 6359 8
+ 51 6167
+ 6361 814
= 6362 759
imp 6360 6363
imp 745 6364
all 6365
+ 6183 557
= 6367 8
+ 51 6183
+ 6369 823
= 6370 237
imp 6368 6371
imp 764 6372
all 6373
all 6374
+ 6200 104
= 6376 8
+ 51 6200
+ 6378 586
= 6379 237
imp 6377 6380
imp 764 6381
all 6382
all 6383
all 6384
spec 792 6140 793
spec 6385 457 6386
spec 6375 1 6387
spec 6366 3511 6388
spec 6358 119 6389
mp 745 6390 799
+ 6139 456
= 6392 3510
+ 6151 496
= 6394 3553
+ 51 6151
+ 6396 851
= 6397 3829
imp 6395 6398
imp 745 6399
+ 6166 526
= 6401 8
+ 51 6166
+ 6403 859
= 6404 759
imp 6402 6405
imp 745 6406
all 6407
+ 6182 556
= 6409 8
+ 51 6182
+ 6411 868
= 6412 237
imp 6410 6413
imp 764 6414
all 6415
all 6416
+ 6199 104
= 6418 8
+ 51 6199
+ 6420 586
= 6421 237
imp 6419 6422
imp 764 6423
all 6424
all 6425
all 6426
spec 792 6139 793
spec 6427 456 6428
spec 6417 1 6429
spec 6408 3510 6430
spec 6400 227 6431
mp 745 6432 799
+ 58 3538
+ 6434 896
= 6435 3875
imp 3871 6436
imp 482 6437
+ 58 3568
+ 6439 904
= 6440 537
imp 3880 6441
imp 482 6442
all 6443
+ 58 3591
+ 6445 913
= 6446 237
imp 3889 6447
imp 542 6448
all 6449
all 6450
+ 58 3615
+ 6452 586
= 6453 237
imp 3899 6454
imp 542 6455
all 6456
all 6457
all 6458
spec 602 3519 615
spec 6459 455 6460
spec 6451 54 6461
spec 6444 3509 6462
spec 6438 226 6463
mp 482 6464 621
mp 3869 6465 3947
mp 6393 6433 6466
mp 6351 6391 6467
mp 6309 6349 6468
mp 6267 6307 6469
mp 6222 6265 6470
mp 6150 6220 6471
= 151 6147
= 6126 6145
+ 465 6156
= 6079 6475
+ 6475 0
= 6080 6477
imp 1031 6478
imp 6476 6479
= 6094 8
= 258 0
= 6095 11
imp 6482 6483
imp 6481 6484
all 6485
+ 3334 514
= 6487 8
+ 6487 20
= 6489 11
imp 207 6490
imp 6488 6491
all 6492
all 6493
spec 214 6126 363
spec 6494 151 6495
spec 6486 6145 6496
spec 6480 6147 6497
= 6079 0
+ 4431 3985
+ 4430 3984
= 6501 6144
+ 4440 3990
= 6503 6156
+ 4443 3993
= 6505 6160
imp 6504 6506
imp 745 6507
+ 4453 3999
= 6509 8
+ 4456 4002
= 6511 759
imp 6510 6512
imp 745 6513
all 6514
+ 4467 4009
= 6516 8
+ 4470 4012
= 6518 237
imp 6517 6519
imp 764 6520
all 6521
all 6522
spec 5715 3984 5716
spec 6523 1 6524
spec 6515 6144 6525
spec 6508 0 6526
mp 745 6527 799
+ 4429 3983
= 6529 6143
+ 4439 3989
= 6531 6155
+ 4486 4041
= 6533 6225
imp 6532 6534
imp 745 6535
+ 4452 3998
= 6537 8
+ 4493 4048
= 6539 759
imp 6538 6540
imp 745 6541
all 6542
+ 4466 4008
= 6544 8
+ 4501 4056
= 6546 237
imp 6545 6547
imp 764 6548
all 6549
all 6550
spec 5754 3983 5755
spec 6551 1 6552
spec 6543 6143 6553
spec 6536 8 6554
mp 745 6555 799
+ 4428 3523
= 6557 6142
+ 4438 3542
= 6559 6154
+ 4517 4083
= 6561 6270
imp 6560 6562
imp 745 6563
+ 4451 3572
= 6565 8
+ 4524 4090
= 6567 759
imp 6566 6568
imp 745 6569
all 6570
+ 4465 3595
= 6572 8
+ 4532 4098
= 6574 237
imp 6573 6575
imp 764 6576
all 6577
all 6578
+ 5786 586
= 6580 237
imp 5785 6581
imp 764 6582
all 6583
all 6584
all 6585
spec 792 4428 793
spec 6586 3523 6587
spec 6579 1 6588
spec 6571 6142 6589
spec 6564 20 6590
mp 745 6591 799
+ 4427 3522
= 6593 6141
+ 4437 3541
= 6595 6153
+ 4548 3734
= 6597 6312
imp 6596 6598
imp 482 6599
+ 4450 3571
= 6601 8
+ 4555 3743
= 6603 537
imp 6602 6604
imp 482 6605
all 6606
+ 4464 3594
= 6608 8
+ 4563 3752
= 6610 237
imp 6609 6611
imp 542 6612
all 6613
all 6614
spec 5832 3522 5833
spec 6615 54 6616
spec 6607 6141 6617
spec 6600 104 6618
mp 482 6619 621
+ 4426 3521
= 6621 6140
+ 4436 3540
= 6623 6152
+ 4587 3780
= 6625 6354
imp 6624 6626
imp 745 6627
+ 4449 3570
= 6629 8
+ 4594 3789
= 6631 759
imp 6630 6632
imp 745 6633
all 6634
+ 4463 3593
= 6636 8
+ 4602 3798
= 6638 237
imp 6637 6639
imp 764 6640
all 6641
all 6642
spec 5871 3521 5872
spec 6643 1 6644
spec 6635 6140 6645
spec 6628 119 6646
mp 745 6647 799
+ 4425 3520
= 6649 6139
+ 4435 3539
= 6651 6151
+ 4618 3826
= 6653 6396
imp 6652 6654
imp 745 6655
+ 4448 3569
= 6657 8
+ 4625 3835
= 6659 759
imp 6658 6660
imp 745 6661
all 6662
+ 4462 3592
= 6664 8
+ 4633 3844
= 6666 237
imp 6665 6667
imp 764 6668
all 6669
all 6670
spec 5910 3520 5911
spec 6671 1 6672
spec 6663 6139 6673
spec 6656 227 6674
mp 745 6675 799
+ 467 3519
= 6677 3519
+ 487 3538
= 6679 3538
+ 4645 3872
= 6681 6434
imp 6680 6682
imp 482 6683
+ 517 3568
= 6685 8
+ 4650 3881
= 6687 537
imp 6686 6688
imp 482 6689
all 6690
+ 547 3591
= 6692 8
+ 4656 3890
= 6694 237
imp 6693 6695
imp 542 6696
all 6697
all 6698
spec 5939 3519 5940
spec 6699 54 6700
spec 6691 3519 6701
spec 6684 226 6702
mp 482 6703 621
+ 940 3914
= 6705 3914
imp 1288 6706
imp 626 6707
+ 948 3920
= 6709 537
imp 1294 6710
imp 626 6711
all 6712
+ 957 3926
= 6714 237
imp 1301 6715
imp 645 6716
all 6717
all 6718
+ 967 659
= 6720 237
imp 966 6721
imp 645 6722
all 6723
all 6724
all 6725
spec 675 466 688
spec 6726 466 6727
spec 6719 54 6728
spec 6713 466 6729
spec 6708 450 6730
mp 626 6731 694
mp 1286 6732 1332
mp 6678 6704 6733
mp 6650 6676 6734
mp 6622 6648 6735
mp 6594 6620 6736
mp 6558 6592 6737
mp 6530 6556 6738
mp 6502 6528 6739
= 6079 5955
imp 5006 6741
imp 5954 6742
= 6094 11
imp 5542 6744
imp 5959 6745
all 6746
spec 5970 450 5971
spec 6747 4431 6748
spec 6743 3985 6749
mp 4683 6750 5192
mp 4275 6751 4417
subst 6499 6500 6145 6740 6752
mp 6474 6498 6753
= 1913 0
+ 1557 1049
+ 1556 473
= 6757 6146
+ 1563 493
= 6759 6157
+ 1567 1060
= 6761 6161
imp 6760 6762
imp 745 6763
+ 1573 523
= 6765 8
+ 1577 1070
= 6767 759
imp 6766 6768
imp 745 6769
all 6770
+ 1584 553
= 6772 8
+ 1588 1081
= 6774 237
imp 6773 6775
imp 764 6776
all 6777
all 6778
spec 1613 473 1614
spec 6779 1 6780
spec 6771 6146 6781
spec 6764 0 6782
mp 745 6783 799
+ 1624 629
= 6785 6226
imp 2310 6786
imp 745 6787
+ 1632 638
= 6789 759
imp 2317 6790
imp 745 6791
all 6792
+ 1641 648
= 6794 237
imp 2325 6795
imp 764 6796
all 6797
all 6798
spec 2976 472 2977
spec 6799 1 6800
spec 6793 460 6801
spec 6788 8 6802
mp 745 6803 799
mp 2308 6804 2366
mp 6758 6784 6805
= 1913 1941
imp 1946 6807
imp 1940 6808
+ 54 119
= 6810 11
imp 2602 6811
imp 1945 6812
all 6813
spec 1955 20 1956
spec 6814 1557 6815
spec 6809 1049 6816
mp 1938 6817 2058
mp 1342 6818 1500
subst 6755 6756 6147 6806 6819
spec 217 20 363
subst 1031 1554 6147 6820 6821
mp 6473 6754 6822
subst 6138 6148 3516 6472 6823
refl 6127
law 6825
subst 6137 6127 3516 6824 6826
+ 3516 2105
+ 3515 1051
= 6829 3515
+ 3558 1057
= 6831 3558
+ 3563 2111
= 6833 3563
imp 6832 6834
imp 745 6835
+ 3567 524
+ 3537 6837
+ 451 6838
+ 449 6839
+ 543 6840
+ 513 6841
+ 446 6842
+ 6843 1067
= 6844 8
+ 51 6843
+ 6846 2121
= 6847 759
imp 6845 6848
imp 745 6849
all 6850
+ 3590 554
+ 3567 6852
+ 453 6853
+ 451 6854
+ 572 6855
+ 543 6856
+ 447 6857
+ 6858 1078
= 6859 8
+ 51 6858
+ 6861 2132
= 6862 237
imp 6860 6863
imp 764 6864
all 6865
all 6866
+ 3614 1596
+ 3590 6868
+ 485 6869
+ 453 6870
+ 3508 6871
+ 572 6872
+ 448 6873
+ 6874 104
= 6875 8
+ 51 6874
+ 6877 586
= 6878 237
imp 6876 6879
imp 764 6880
all 6881
all 6882
all 6883
spec 792 3515 793
spec 6884 1051 6885
spec 6867 1 6886
spec 6851 3515 6887
spec 6836 0 6888
mp 745 6889 799
+ 3514 1050
= 6891 3514
+ 3557 1056
= 6893 3557
+ 3645 1107
= 6895 3645
imp 6894 6896
imp 745 6897
+ 6842 1066
= 6899 8
+ 51 6842
+ 6901 1114
= 6902 759
imp 6900 6903
imp 745 6904
all 6905
+ 6857 1077
= 6907 8
+ 51 6857
+ 6909 1122
= 6910 237
imp 6908 6911
imp 764 6912
all 6913
all 6914
+ 6873 104
= 6916 8
+ 51 6873
+ 6918 586
= 6919 237
imp 6917 6920
imp 764 6921
all 6922
all 6923
all 6924
spec 792 3514 793
spec 6925 1050 6926
spec 6915 1 6927
spec 6906 3514 6928
spec 6898 8 6929
mp 745 6930 799
+ 3513 471
= 6932 3513
+ 3556 491
= 6934 3556
+ 3691 1146
= 6936 3691
imp 6935 6937
imp 482 6938
+ 6841 521
= 6940 8
+ 58 6841
+ 6942 1153
= 6943 537
imp 6941 6944
imp 482 6945
all 6946
+ 6856 551
= 6948 8
+ 58 6856
+ 6950 1161
= 6951 237
imp 6949 6952
imp 542 6953
all 6954
all 6955
+ 6872 104
= 6957 8
+ 58 6872
+ 6959 586
= 6960 237
imp 6958 6961
imp 542 6962
all 6963
all 6964
all 6965
spec 602 3513 615
spec 6966 471 6967
spec 6956 54 6968
spec 6947 3513 6969
spec 6939 20 6970
mp 482 6971 621
+ 3512 470
= 6973 3512
+ 3555 490
= 6975 3555
+ 3737 748
= 6977 3737
imp 6976 6978
imp 482 6979
+ 6840 520
= 6981 8
+ 58 6840
+ 6983 756
= 6984 537
imp 6982 6985
imp 482 6986
all 6987
+ 6855 550
= 6989 8
+ 58 6855
+ 6991 767
= 6992 237
imp 6990 6993
imp 542 6994
all 6995
all 6996
+ 6871 104
= 6998 8
+ 58 6871
+ 7000 586
= 7001 237
imp 6999 7002
imp 542 7003
all 7004
all 7005
all 7006
spec 602 3512 615
spec 7007 470 7008
spec 6997 54 7009
spec 6988 3512 7010
spec 6980 104 7011
mp 482 7012 621
+ 3511 469
= 7014 3511
+ 3554 489
= 7016 3554
+ 3783 805
= 7018 3783
imp 7017 7019
imp 745 7020
+ 6839 519
= 7022 8
+ 51 6839
+ 7024 813
= 7025 759
imp 7023 7026
imp 745 7027
all 7028
+ 6854 549
= 7030 8
+ 51 6854
+ 7032 822
= 7033 237
imp 7031 7034
imp 764 7035
all 7036
all 7037
+ 6870 104
= 7039 8
+ 51 6870
+ 7041 586
= 7042 237
imp 7040 7043
imp 764 7044
all 7045
all 7046
all 7047
spec 792 3511 793
spec 7048 469 7049
spec 7038 1 7050
spec 7029 3511 7051
spec 7021 119 7052
mp 745 7053 799
+ 3510 468
= 7055 3510
+ 3553 488
= 7057 3553
+ 3829 850
= 7059 3829
imp 7058 7060
imp 745 7061
+ 6838 518
= 7063 8
+ 51 6838
+ 7065 858
= 7066 759
imp 7064 7067
imp 745 7068
all 7069
+ 6853 548
= 7071 8
+ 51 6853
+ 7073 867
= 7074 237
imp 7072 7075
imp 764 7076
all 7077
all 7078
+ 6869 104
= 7080 8
+ 51 6869
+ 7082 586
= 7083 237
imp 7081 7084
imp 764 7085
all 7086
all 7087
all 7088
spec 792 3510 793
spec 7089 468 7090
spec 7079 1 7091
spec 7070 3510 7092
spec 7062 227 7093
mp 745 7094 799
+ 3509 467
= 7096 3509
+ 3552 487
= 7098 3552
+ 3875 895
= 7100 3875
imp 7099 7101
imp 482 7102
+ 6837 517
= 7104 8
+ 58 6837
+ 7106 903
= 7107 537
imp 7105 7108
imp 482 7109
all 7110
+ 6852 547
= 7112 8
+ 58 6852
+ 7114 912
= 7115 237
imp 7113 7116
imp 542 7117
all 7118
all 7119
+ 6868 104
= 7121 8
+ 58 6868
+ 7123 586
= 7124 237
imp 7122 7125
imp 542 7126
all 7127
all 7128
all 7129
spec 602 3509 615
spec 7130 467 7131
spec 7120 54 7132
spec 7111 3509 7133
spec 7103 226 7134
mp 482 7135 621
+ 3916 940
= 7137 3916
imp 1863 7138
imp 482 7139
+ 58 524
+ 7141 948
= 7142 537
imp 1869 7143
imp 482 7144
all 7145
+ 58 554
+ 7147 957
= 7148 237
imp 1876 7149
imp 542 7150
all 7151
all 7152
+ 58 1596
+ 7154 586
= 7155 237
imp 1884 7156
imp 542 7157
all 7158
all 7159
all 7160
spec 602 454 615
spec 7161 466 7162
spec 7153 54 7163
spec 7146 454 7164
spec 7140 450 7165
mp 482 7166 621
mp 1861 7167 1928
mp 7097 7136 7168
mp 7056 7095 7169
mp 7015 7054 7170
mp 6974 7013 7171
mp 6933 6972 7172
mp 6892 6931 7173
mp 6830 6890 7174
= 6128 3516
+ 465 3558
= 6070 7177
+ 7177 0
= 6135 7179
imp 2236 7180
imp 7178 7181
= 6092 8
+ 6092 1
= 7184 11
imp 2236 7185
imp 7183 7186
all 7187
= 6113 8
+ 6113 20
= 7190 11
imp 207 7191
imp 7189 7192
all 7193
all 7194
spec 214 6128 363
spec 7195 1 7196
spec 7188 3516 7197
spec 7182 2105 7198
= 6070 0
+ 54 6077
+ 54 6069
= 7202 0
+ 445 6142
+ 465 7204
+ 51 7205
+ 1557 7206
+ 1556 7205
= 7208 3515
+ 483 6154
+ 219 7210
+ 1563 7211
= 7212 3558
+ 51 7211
+ 1567 7214
= 7215 3563
imp 7213 7216
imp 745 7217
+ 513 6169
+ 446 7219
+ 1573 7220
= 7221 8
+ 51 7220
+ 1577 7223
= 7224 759
imp 7222 7225
imp 745 7226
all 7227
+ 543 6185
+ 447 7229
+ 1584 7230
= 7231 8
+ 51 7230
+ 1588 7233
= 7234 237
imp 7232 7235
imp 764 7236
all 7237
all 7238
spec 1613 7205 1614
spec 7239 1 7240
spec 7228 3515 7241
spec 7218 0 7242
mp 745 7243 799
+ 475 7204
= 7245 3514
+ 500 7210
= 7247 3557
+ 51 7210
+ 1624 7249
= 7250 3645
imp 7248 7251
imp 745 7252
+ 530 7219
= 7254 8
+ 51 7219
+ 1632 7256
= 7257 759
imp 7255 7258
imp 745 7259
all 7260
+ 560 7229
= 7262 8
+ 51 7229
+ 1641 7264
= 7265 237
imp 7263 7266
imp 764 7267
all 7268
all 7269
spec 2976 7204 2977
spec 7270 1 7271
spec 7261 3514 7272
spec 7253 8 7273
mp 745 7274 799
+ 459 6142
= 7276 3513
+ 499 6154
= 7278 3556
+ 58 6154
+ 701 7280
= 7281 3691
imp 7279 7282
imp 626 7283
+ 529 6169
= 7285 8
+ 58 6169
+ 710 7287
= 7288 537
imp 7286 7289
imp 626 7290
all 7291
+ 559 6185
= 7293 8
+ 58 6185
+ 719 7295
= 7296 237
imp 7294 7297
imp 645 7298
all 7299
all 7300
spec 2359 6142 2360
spec 7301 54 7302
spec 7292 3513 7303
spec 7284 20 7304
mp 626 7305 694
+ 458 6141
= 7307 3512
+ 498 6153
= 7309 3555
+ 749 6312
= 7311 3737
imp 7310 7312
imp 626 7313
+ 528 6168
= 7315 8
+ 757 6319
= 7317 537
imp 7316 7318
imp 626 7319
all 7320
+ 558 6184
= 7322 8
+ 768 6327
= 7324 237
imp 7323 7325
imp 645 7326
all 7327
all 7328
spec 4576 6141 4577
spec 7329 54 7330
spec 7321 3512 7331
spec 7314 104 7332
mp 626 7333 694
+ 457 6140
= 7335 3511
+ 497 6152
= 7337 3554
+ 806 6354
= 7339 3783
imp 7338 7340
imp 745 7341
+ 527 6167
= 7343 8
+ 814 6361
= 7345 759
imp 7344 7346
imp 745 7347
all 7348
+ 557 6183
= 7350 8
+ 823 6369
= 7352 237
imp 7351 7353
imp 764 7354
all 7355
all 7356
spec 1775 6140 1776
spec 7357 1 7358
spec 7349 3511 7359
spec 7342 119 7360
mp 745 7361 799
+ 456 6139
= 7363 3510
+ 496 6151
= 7365 3553
+ 851 6396
= 7367 3829
imp 7366 7368
imp 745 7369
+ 526 6166
= 7371 8
+ 859 6403
= 7373 759
imp 7372 7374
imp 745 7375
all 7376
+ 556 6182
= 7378 8
+ 868 6411
= 7380 237
imp 7379 7381
imp 764 7382
all 7383
all 7384
spec 1814 6139 1815
spec 7385 1 7386
spec 7377 3510 7387
spec 7370 227 7388
mp 745 7389 799
+ 896 6434
= 7391 3875
imp 5464 7392
imp 626 7393
+ 904 6439
= 7395 537
imp 5470 7396
imp 626 7397
all 7398
+ 913 6445
= 7400 237
imp 5477 7401
imp 645 7402
all 7403
all 7404
spec 4669 3519 4670
spec 7405 54 7406
spec 7399 3509 7407
spec 7394 226 7408
mp 626 7409 694
mp 5462 7410 5526
mp 7364 7390 7411
mp 7336 7362 7412
mp 7308 7334 7413
mp 7277 7306 7414
mp 7246 7275 7415
mp 7209 7244 7416
= 6077 7206
= 6069 0
= 7202 1941
imp 7419 7420
imp 1940 7421
= 6091 0
+ 54 6091
= 7424 11
imp 7423 7425
imp 1945 7426
all 7427
spec 1955 6077 1956
spec 7428 1557 7429
spec 7422 7206 7430
mp 1938 7431 2058
+ 3526 4431
+ 3525 4430
= 7434 7205
+ 3544 4440
= 7436 7211
+ 3560 4443
= 7438 7214
imp 7437 7439
imp 745 7440
+ 3574 4453
= 7442 8
+ 3583 4456
= 7444 759
imp 7443 7445
imp 745 7446
all 7447
+ 3597 4467
= 7449 8
+ 3606 4470
= 7451 237
imp 7450 7452
imp 764 7453
all 7454
all 7455
spec 3631 4430 3632
spec 7456 1 7457
spec 7448 7205 7458
spec 7441 0 7459
mp 745 7460 799
+ 3524 4429
= 7462 7204
+ 3543 4439
= 7464 7210
+ 3642 4486
= 7466 7249
imp 7465 7467
imp 745 7468
+ 3573 4452
= 7470 8
+ 3651 4493
= 7472 759
imp 7471 7473
imp 745 7474
all 7475
+ 3596 4466
= 7477 8
+ 3660 4501
= 7479 237
imp 7478 7480
imp 764 7481
all 7482
all 7483
spec 3677 4429 3678
spec 7484 1 7485
spec 7476 7204 7486
spec 7469 8 7487
mp 745 7488 799
+ 3523 4428
= 7490 6142
+ 3542 4438
= 7492 6154
+ 3688 4517
= 7494 7280
imp 7493 7495
imp 482 7496
+ 3572 4451
= 7498 8
+ 3697 4524
= 7500 537
imp 7499 7501
imp 482 7502
all 7503
+ 3595 4465
= 7505 8
+ 3706 4532
= 7507 237
imp 7506 7508
imp 542 7509
all 7510
all 7511
spec 3723 4428 3724
spec 7512 54 7513
spec 7504 6142 7514
spec 7497 20 7515
mp 482 7516 621
+ 3522 4427
= 7518 6141
+ 3541 4437
= 7520 6153
+ 3734 4548
= 7522 6312
imp 7521 7523
imp 626 7524
+ 3571 4450
= 7526 8
+ 3743 4555
= 7528 537
imp 7527 7529
imp 626 7530
all 7531
+ 3594 4464
= 7533 8
+ 3752 4563
= 7535 237
imp 7534 7536
imp 645 7537
all 7538
all 7539
spec 3769 4427 3770
spec 7540 54 7541
spec 7532 6141 7542
spec 7525 104 7543
mp 626 7544 694
+ 3521 4426
= 7546 6140
+ 3540 4436
= 7548 6152
+ 3780 4587
= 7550 6354
imp 7549 7551
imp 745 7552
+ 3570 4449
= 7554 8
+ 3789 4594
= 7556 759
imp 7555 7557
imp 745 7558
all 7559
+ 3593 4463
= 7561 8
+ 3798 4602
= 7563 237
imp 7562 7564
imp 764 7565
all 7566
all 7567
spec 3815 4426 3816
spec 7568 1 7569
spec 7560 6140 7570
spec 7553 119 7571
mp 745 7572 799
+ 3520 4425
= 7574 6139
+ 3539 4435
= 7576 6151
+ 3826 4618
= 7578 6396
imp 7577 7579
imp 745 7580
+ 3569 4448
= 7582 8
+ 3835 4625
= 7584 759
imp 7583 7585
imp 745 7586
all 7587
+ 3592 4462
= 7589 8
+ 3844 4633
= 7591 237
imp 7590 7592
imp 764 7593
all 7594
all 7595
spec 3861 4425 3862
spec 7596 1 7597
spec 7588 6139 7598
spec 7581 227 7599
mp 745 7600 799
+ 3872 4645
= 7602 6434
imp 4214 7603
imp 626 7604
+ 3881 4650
= 7606 537
imp 4220 7607
imp 626 7608
all 7609
+ 3890 4656
= 7611 237
imp 4227 7612
imp 645 7613
all 7614
all 7615
spec 3907 467 3908
spec 7616 54 7617
spec 7610 3519 7618
spec 7605 226 7619
mp 626 7620 694
mp 4212 7621 4267
mp 7575 7601 7622
mp 7547 7573 7623
mp 7519 7545 7624
mp 7491 7517 7625
mp 7463 7489 7626
mp 7435 7461 7627
= 6076 3526
= 6068 3957
= 6069 3960
imp 4684 7631
imp 7630 7632
= 6090 8
= 6091 11
imp 4688 7635
imp 7634 7636
all 7637
= 6111 8
+ 6111 20
= 7640 11
imp 207 7641
imp 7639 7642
all 7643
all 7644
spec 214 6076 363
spec 7645 3235 7646
spec 7638 3526 7647
spec 7633 4431 7648
= 6068 0
+ 3526 2105
+ 3525 1051
= 7652 3525
+ 3544 1057
= 7654 3544
+ 3560 2111
= 7656 3560
imp 7655 7657
imp 745 7658
+ 3574 1067
= 7660 8
+ 3583 2121
= 7662 759
imp 7661 7663
imp 745 7664
all 7665
+ 3597 1078
= 7667 8
+ 3606 2132
= 7669 237
imp 7668 7670
imp 764 7671
all 7672
all 7673
spec 3631 1051 3632
spec 7674 1 7675
spec 7666 3525 7676
spec 7659 0 7677
mp 745 7678 799
+ 3524 1050
= 7680 3524
+ 3543 1056
= 7682 3543
+ 3642 1107
= 7684 3642
imp 7683 7685
imp 745 7686
+ 3573 1066
= 7688 8
+ 3651 1114
= 7690 759
imp 7689 7691
imp 745 7692
all 7693
+ 3596 1077
= 7695 8
+ 3660 1122
= 7697 237
imp 7696 7698
imp 764 7699
all 7700
all 7701
spec 3677 1050 3678
spec 7702 1 7703
spec 7694 3524 7704
spec 7687 8 7705
mp 745 7706 799
+ 3688 1146
= 7708 3688
imp 4082 7709
imp 482 7710
+ 3697 1153
= 7712 537
imp 4089 7713
imp 482 7714
all 7715
+ 3706 1161
= 7717 237
imp 4097 7718
imp 542 7719
all 7720
all 7721
spec 3723 471 3724
spec 7722 54 7723
spec 7716 3523 7724
spec 7711 20 7725
mp 482 7726 621
mp 4080 7727 4271
mp 7681 7707 7728
mp 7653 7679 7729
= 6068 3960
imp 2236 7731
imp 3958 7732
= 6090 11
imp 2236 7734
imp 3964 7735
all 7736
spec 3977 1 3978
spec 7737 3526 7738
spec 7733 2105 7739
mp 3956 7740 4420
mp 2232 7741 2678
subst 7650 7651 3526 7730 7742
mp 7629 7649 7743
mp 4683 7744 5192
subst 7419 7433 7206 7628 7745
mp 7418 7432 7746
subst 7203 7207 3516 7417 7747
spec 217 6077 363
subst 7200 7201 3516 7748 7749
mp 7176 7199 7750
mp 2232 7751 2678
subst 6136 6828 3516 7175 7752
subst 6136 3516 6127 6827 7753
mp 6133 6134 7754
intro 7755
mp 6089 6131 7756
+ 6079 0
= 7758 6068
imp 7759 86
all 7760
imp 7761 86
+ 6094 0
= 7763 6090
imp 7764 86
all 7765
imp 7766 86
+ 6090 8
= 6100 7768
imp 7769 86
all 7770
imp 7771 86
imp 6063 7772
imp 7767 7773
+ 6487 0
= 7775 6111
imp 7776 86
all 7777
imp 7778 86
+ 6489 0
+ 6111 8
= 7780 7781
imp 7782 86
all 7783
imp 7784 86
imp 100 7785
imp 7779 7786
all 7787
+ 3369 544
+ 7789 0
= 7790 104
imp 7791 86
all 7792
imp 7793 86
+ 7789 20
+ 7795 0
= 7796 127
imp 7797 86
all 7798
imp 7799 86
imp 100 7800
imp 7794 7801
all 7802
all 7803
spec 136 6126 363
spec 7804 6076 7805
spec 7788 151 7806
spec 7774 3235 7807
= 4335 1
imp 7809 86
all 7810
imp 7811 86
= 3405 3452
imp 7813 86
all 7814
imp 7815 86
+ 3289 0
= 7817 3466
imp 7818 86
all 7819
imp 7820 86
+ 484 0
= 7822 8
imp 7823 86
all 7824
imp 7825 86
+ 3466 8
= 7763 7827
imp 7828 86
all 7829
imp 7830 86
imp 7826 7831
imp 7821 7832
+ 3334 0
= 7834 3970
imp 7835 86
all 7836
imp 7837 86
+ 5965 0
+ 3970 8
= 7839 7840
imp 7841 86
all 7842
imp 7843 86
imp 100 7844
imp 7838 7845
all 7846
+ 3369 0
= 7848 104
imp 7849 86
all 7850
imp 7851 86
+ 3369 20
+ 7853 0
= 7854 127
imp 7855 86
all 7856
imp 7857 86
imp 100 7858
imp 7852 7859
all 7860
all 7861
spec 136 3235 363
spec 7862 3234 7863
spec 7847 450 7864
spec 7833 1 7865
= 3235 3234
= 7817 8
imp 7868 86
all 7869
imp 7870 86
imp 4684 7871
spec 102 3235 363
spec 7872 3234 7873
= 0 3452
refl 3234
law 7876
subst 7875 3234 3235 363 7877
mp 7867 7874 7878
mp 7816 7866 7879
imp 5006 7826
spec 102 450 363
spec 7881 1 7882
mp 3237 7883 363
mp 7812 7880 7884
mp 7762 7808 7885
mp 6058 7886 363
mp 6085 7757 7887
mp 6075 6078 7888
intro 7889
mp 6059 6067 7890
mp 3409 6054 7891
intro 7892
mp 3239 363 7893
mp 3233 363 363
* 450 54
+ 7896 20
= 7897 3235
spec 3248 54 363
* 452 54
+ 7900 104
= 7901 0
+ 20 450
+ 0 452
= 4335 7904
spec 18 450 363
spec 7905 20 7906
subst 7875 3234 7903 7907 7877
+ 0 104
= 7901 7909
spec 56 450 363
refl 7897
law 7912
subst 7910 7896 450 7911 7913
subst 7902 3234 7903 7907 7914
subst 7902 7903 3234 7908 7915
subst 7902 3234 3235 363 7916
mp 7898 7899 7917
intro 7918
mp 3250 7895 7919
intro 7920
intro 7921
mp 3254 7894 7922
intro 7923
mp 3257 3404 7924
intro 7925
= 11 3466
imp 7927 86
all 7928
imp 7929 86
imp 7930 3982
imp 6043 7931
spec 197 3234 363
spec 7932 3235 7933
= 3423 3452
imp 7935 86
all 7936
imp 7937 86
imp 7938 86
spec 3440 3234 3441
+ 2715 450
+ 7941 3452
s 7942
+ 7943 0
= 7944 7942
imp 7945 86
all 7946
imp 7947 86
+ 1036 226
+ 7949 3234
spec 164 7950 363
+ 226 104
+ 452 7952
+ 7953 3422
+ 7954 0
= 7955 7942
imp 7956 86
all 7957
imp 7958 86
= 7944 7954
imp 7960 86
all 7961
imp 7962 86
+ 450 227
+ 7964 452
+ 7965 3466
s 7966
+ 7967 0
+ 450 119
+ 484 7969
+ 7970 3429
= 7968 7971
imp 7972 86
all 7973
imp 7974 86
+ 7971 0
= 7976 8
imp 7977 86
all 7978
imp 7979 86
= 7968 8
imp 7981 86
all 7982
imp 7983 86
imp 7980 7984
imp 7975 7985
+ 452 226
+ 7987 484
+ 7988 3970
s 7989
+ 7990 0
= 7991 20
imp 7992 86
all 7993
imp 7994 86
= 7991 8
imp 7996 86
all 7997
imp 7998 86
imp 100 7999
imp 7995 8000
all 8001
+ 450 1355
+ 8003 3497
s 7950
spec 117 8005 363
spec 8002 8004 8006
spec 7986 7950 8007
+ 8005 1
= 8009 8004
spec 7961 1 363
+ 7943 1
= 8012 0
+ 543 3510
+ 447 8014
+ 483 8015
+ 445 8016
+ 465 8017
+ 51 8018
= 0 7954
= 7954 0
+ 543 3520
+ 447 8022
+ 446 8023
+ 445 8024
+ 465 8025
+ 51 8026
+ 8027 3533
+ 8026 3532
= 8029 8018
+ 572 3539
+ 448 8031
+ 447 8032
+ 483 8033
+ 219 8034
+ 8035 3550
+ 572 3553
+ 448 8037
+ 513 8038
+ 483 8039
+ 219 8040
= 8036 8041
+ 51 8035
+ 8043 3561
+ 51 8041
= 8044 8045
imp 8042 8046
imp 745 8047
+ 3508 3569
+ 449 8049
+ 448 8050
+ 513 8051
+ 446 8052
+ 8053 3580
= 8054 8
+ 51 8053
+ 8056 3584
= 8057 759
imp 8055 8058
imp 745 8059
all 8060
+ 3537 3592
+ 451 8062
+ 449 8063
+ 543 8064
+ 447 8065
+ 8066 3603
= 8067 8
+ 51 8066
+ 8069 3607
= 8070 237
imp 8068 8071
imp 764 8072
all 8073
all 8074
+ 3567 3616
+ 453 8076
+ 451 8077
+ 572 8078
+ 448 8079
+ 8080 104
= 8081 8
+ 51 8080
+ 8083 586
= 8084 237
imp 8082 8085
imp 764 8086
all 8087
all 8088
all 8089
spec 792 8026 793
spec 8090 3532 8091
spec 8075 1 8092
spec 8061 8018 8093
spec 8048 0 8094
mp 745 8095 799
+ 8025 3531
= 8097 8017
+ 8034 3549
= 8099 8040
+ 51 8034
+ 8101 3643
+ 51 8040
= 8102 8103
imp 8100 8104
imp 745 8105
+ 8052 3579
= 8107 8
+ 51 8052
+ 8109 3652
= 8110 759
imp 8108 8111
imp 745 8112
all 8113
+ 8065 3602
= 8115 8
+ 51 8065
+ 8117 3661
= 8118 237
imp 8116 8119
imp 764 8120
all 8121
all 8122
+ 8079 104
= 8124 8
+ 51 8079
+ 8126 586
= 8127 237
imp 8125 8128
imp 764 8129
all 8130
all 8131
all 8132
spec 792 8025 793
spec 8133 3531 8134
spec 8123 1 8135
spec 8114 8017 8136
spec 8106 8 8137
mp 745 8138 799
+ 8024 3530
= 8140 8016
+ 8033 3548
= 8142 8039
+ 58 8033
+ 8144 3689
+ 58 8039
= 8145 8146
imp 8143 8147
imp 482 8148
+ 8051 3578
= 8150 8
+ 58 8051
+ 8152 3698
= 8153 537
imp 8151 8154
imp 482 8155
all 8156
+ 8064 3601
= 8158 8
+ 58 8064
+ 8160 3707
= 8161 237
imp 8159 8162
imp 542 8163
all 8164
all 8165
+ 8078 104
= 8167 8
+ 58 8078
+ 8169 586
= 8170 237
imp 8168 8171
imp 542 8172
all 8173
all 8174
all 8175
spec 602 8024 615
spec 8176 3530 8177
spec 8166 54 8178
spec 8157 8016 8179
spec 8149 20 8180
mp 482 8181 621
+ 8023 3529
= 8183 8015
+ 8032 3547
= 8185 8038
+ 51 8032
+ 8187 3735
+ 58 8038
= 8188 8189
imp 8186 8190
imp 626 8191
+ 8050 3577
= 8193 8
+ 51 8050
+ 8195 3744
= 8196 537
imp 8194 8197
imp 626 8198
all 8199
+ 8063 3600
= 8201 8
+ 51 8063
+ 8203 3753
= 8204 237
imp 8202 8205
imp 645 8206
all 8207
all 8208
+ 8077 104
= 8210 8
+ 51 8077
+ 8212 659
= 8213 237
imp 8211 8214
imp 645 8215
all 8216
all 8217
all 8218
spec 675 8023 688
spec 8219 3529 8220
spec 8209 54 8221
spec 8200 8015 8222
spec 8192 104 8223
mp 626 8224 694
+ 8022 3528
= 8226 8014
+ 8031 3546
= 8228 8037
+ 51 8031
+ 8230 3781
+ 51 8037
= 8231 8232
imp 8229 8233
imp 745 8234
+ 8049 3576
= 8236 8
+ 51 8049
+ 8238 3790
= 8239 759
imp 8237 8240
imp 745 8241
all 8242
+ 8062 3599
= 8244 8
+ 51 8062
+ 8246 3799
= 8247 237
imp 8245 8248
imp 764 8249
all 8250
all 8251
+ 8076 104
= 8253 8
+ 51 8076
+ 8255 586
= 8256 237
imp 8254 8257
imp 764 8258
all 8259
all 8260
all 8261
spec 792 8022 793
spec 8262 3528 8263
spec 8252 1 8264
spec 8243 8014 8265
spec 8235 119 8266
mp 745 8267 799
+ 58 3539
+ 8269 3827
+ 58 3553
= 8270 8271
imp 3825 8272
imp 482 8273
+ 58 3569
+ 8275 3836
= 8276 537
imp 3834 8277
imp 482 8278
all 8279
+ 58 3592
+ 8281 3845
= 8282 237
imp 3843 8283
imp 542 8284
all 8285
all 8286
+ 58 3616
+ 8288 586
= 8289 237
imp 3853 8290
imp 542 8291
all 8292
all 8293
all 8294
spec 602 3520 615
spec 8295 3527 8296
spec 8287 54 8297
spec 8280 3510 8298
spec 8274 227 8299
mp 482 8300 621
mp 3823 8301 3948
mp 8227 8268 8302
mp 8184 8225 8303
mp 8141 8182 8304
mp 8098 8139 8305
mp 8030 8096 8306
= 8003 8027
+ 465 8035
= 7953 8309
+ 8309 0
= 7954 8311
imp 3959 8312
imp 8310 8313
= 7970 8
= 7971 11
imp 3965 8316
imp 8315 8317
all 8318
+ 452 227
+ 514 8320
= 8321 8
+ 8321 20
= 8323 11
imp 207 8324
imp 8322 8325
all 8326
all 8327
spec 214 8003 363
spec 8328 3497 8329
spec 8319 8027 8330
spec 8314 3533 8331
= 7953 0
+ 543 468
+ 447 8334
+ 446 8335
+ 445 8336
+ 465 8337
+ 51 8338
+ 3985 8339
+ 3984 8338
= 8341 8026
+ 572 488
+ 448 8343
+ 447 8344
+ 483 8345
+ 219 8346
+ 3990 8347
= 8348 8035
+ 51 8347
+ 3993 8350
= 8351 8043
imp 8349 8352
imp 745 8353
+ 3508 518
+ 449 8355
+ 448 8356
+ 513 8357
+ 446 8358
+ 3999 8359
= 8360 8
+ 51 8359
+ 4002 8362
= 8363 759
imp 8361 8364
imp 745 8365
all 8366
+ 3537 548
+ 451 8368
+ 449 8369
+ 543 8370
+ 447 8371
+ 4009 8372
= 8373 8
+ 51 8372
+ 4012 8375
= 8376 237
imp 8374 8377
imp 764 8378
all 8379
all 8380
spec 4030 8338 4031
spec 8381 1 8382
spec 8367 8026 8383
spec 8354 0 8384
mp 745 8385 799
+ 3983 8337
= 8387 8025
+ 3989 8346
= 8389 8034
+ 51 8346
+ 4041 8391
= 8392 8101
imp 8390 8393
imp 745 8394
+ 3998 8358
= 8396 8
+ 51 8358
+ 4048 8398
= 8399 759
imp 8397 8400
imp 745 8401
all 8402
+ 4008 8371
= 8404 8
+ 51 8371
+ 4056 8406
= 8407 237
imp 8405 8408
imp 764 8409
all 8410
all 8411
spec 4072 8337 4073
spec 8412 1 8413
spec 8403 8025 8414
spec 8395 8 8415
mp 745 8416 799
+ 3523 8336
= 8418 8024
+ 3542 8345
= 8420 8033
+ 58 8345
+ 4083 8422
= 8423 8144
imp 8421 8424
imp 626 8425
+ 3572 8357
= 8427 8
+ 58 8357
+ 4090 8429
= 8430 537
imp 8428 8431
imp 626 8432
all 8433
+ 3595 8370
= 8435 8
+ 58 8370
+ 4098 8437
= 8438 237
imp 8436 8439
imp 645 8440
all 8441
all 8442
spec 4112 8336 4113
spec 8443 54 8444
spec 8434 8024 8445
spec 8426 20 8446
mp 626 8447 694
+ 3522 8335
= 8449 8023
+ 3541 8344
= 8451 8032
+ 51 8344
+ 3734 8453
= 8454 8187
imp 8452 8455
imp 745 8456
+ 3571 8356
= 8458 8
+ 51 8356
+ 3743 8460
= 8461 759
imp 8459 8462
imp 745 8463
all 8464
+ 3594 8369
= 8466 8
+ 51 8369
+ 3752 8468
= 8469 237
imp 8467 8470
imp 764 8471
all 8472
all 8473
spec 4148 8335 4149
spec 8474 1 8475
spec 8465 8023 8476
spec 8457 104 8477
mp 745 8478 799
+ 3521 8334
= 8480 8022
+ 3540 8343
= 8482 8031
+ 51 8343
+ 3780 8484
= 8485 8230
imp 8483 8486
imp 745 8487
+ 3570 8355
= 8489 8
+ 51 8355
+ 3789 8491
= 8492 759
imp 8490 8493
imp 745 8494
all 8495
+ 3593 8368
= 8497 8
+ 51 8368
+ 3798 8499
= 8500 237
imp 8498 8501
imp 764 8502
all 8503
all 8504
spec 3815 8334 3816
spec 8505 1 8506
spec 8496 8022 8507
spec 8488 119 8508
mp 745 8509 799
+ 58 488
+ 3826 8511
= 8512 8269
imp 4186 8513
imp 626 8514
+ 58 518
+ 3835 8516
= 8517 537
imp 4192 8518
imp 626 8519
all 8520
+ 58 548
+ 3844 8522
= 8523 237
imp 4199 8524
imp 645 8525
all 8526
all 8527
+ 3854 659
= 8529 237
imp 3853 8530
imp 645 8531
all 8532
all 8533
all 8534
spec 675 3520 688
spec 8535 468 8536
spec 8528 54 8537
spec 8521 3520 8538
spec 8515 227 8539
mp 626 8540 694
mp 4184 8541 4268
mp 8481 8510 8542
mp 8450 8479 8543
mp 8419 8448 8544
mp 8388 8417 8545
mp 8342 8386 8546
= 1355 8339
= 7952 0
= 7953 4278
imp 8549 8550
imp 4277 8551
= 7969 0
= 7970 11
imp 8553 8554
imp 4282 8555
all 8556
spec 4293 1355 4294
spec 8557 3985 8558
spec 8552 8339 8559
mp 4275 8560 4417
+ 219 8336
+ 465 8562
+ 51 8563
+ 8564 1049
+ 8563 473
= 8566 8338
+ 446 8345
+ 219 8568
+ 8569 493
= 8570 8347
+ 51 8569
+ 8572 1060
= 8573 8350
imp 8571 8574
imp 745 8575
+ 447 8357
+ 446 8577
+ 8578 523
= 8579 8
+ 51 8578
+ 8581 1070
= 8582 759
imp 8580 8583
imp 745 8584
all 8585
+ 448 8370
+ 447 8587
+ 8588 553
= 8589 8
+ 51 8588
+ 8591 1081
= 8592 237
imp 8590 8593
imp 764 8594
all 8595
all 8596
+ 3567 577
+ 453 8598
+ 451 8599
+ 449 8600
+ 448 8601
+ 8602 104
= 8603 8
+ 51 8602
+ 8605 586
= 8606 237
imp 8604 8607
imp 764 8608
all 8609
all 8610
all 8611
spec 792 8563 793
spec 8612 473 8613
spec 8597 1 8614
spec 8586 8338 8615
spec 8576 0 8616
mp 745 8617 799
+ 8562 472
= 8619 8337
+ 8568 492
= 8621 8346
+ 51 8568
+ 8623 629
= 8624 8391
imp 8622 8625
imp 745 8626
+ 8577 522
= 8628 8
+ 51 8577
+ 8630 638
= 8631 759
imp 8629 8632
imp 745 8633
all 8634
+ 8587 552
= 8636 8
+ 51 8587
+ 8638 648
= 8639 237
imp 8637 8640
imp 764 8641
all 8642
all 8643
+ 8601 104
= 8645 8
+ 51 8601
+ 8647 586
= 8648 237
imp 8646 8649
imp 764 8650
all 8651
all 8652
all 8653
spec 792 8562 793
spec 8654 472 8655
spec 8644 1 8656
spec 8635 8337 8657
spec 8627 8 8658
mp 745 8659 799
+ 8336 471
= 8661 8336
+ 8345 491
= 8663 8345
+ 51 8345
+ 8665 700
= 8666 8422
imp 8664 8667
imp 626 8668
+ 8357 521
= 8670 8
+ 51 8357
+ 8672 709
= 8673 537
imp 8671 8674
imp 626 8675
all 8676
+ 8370 551
= 8678 8
+ 51 8370
+ 8680 718
= 8681 237
imp 8679 8682
imp 645 8683
all 8684
all 8685
+ 8600 104
= 8687 8
+ 51 8600
+ 8689 659
= 8690 237
imp 8688 8691
imp 645 8692
all 8693
all 8694
all 8695
spec 675 8336 688
spec 8696 471 8697
spec 8686 54 8698
spec 8677 8336 8699
spec 8669 20 8700
mp 626 8701 694
+ 8335 470
= 8703 8335
+ 8344 490
= 8705 8344
+ 8453 748
= 8707 8453
imp 8706 8708
imp 745 8709
+ 8356 520
= 8711 8
+ 8460 756
= 8713 759
imp 8712 8714
imp 745 8715
all 8716
+ 8369 550
= 8718 8
+ 8468 767
= 8720 237
imp 8719 8721
imp 764 8722
all 8723
all 8724
+ 8599 104
= 8726 8
+ 51 8599
+ 8728 586
= 8729 237
imp 8727 8730
imp 764 8731
all 8732
all 8733
all 8734
spec 792 8335 793
spec 8735 470 8736
spec 8725 1 8737
spec 8717 8335 8738
spec 8710 104 8739
mp 745 8740 799
+ 8334 469
= 8742 8334
+ 8343 489
= 8744 8343
+ 8484 805
= 8746 8484
imp 8745 8747
imp 745 8748
+ 8355 519
= 8750 8
+ 8491 813
= 8752 759
imp 8751 8753
imp 745 8754
all 8755
+ 8368 549
= 8757 8
+ 8499 822
= 8759 237
imp 8758 8760
imp 764 8761
all 8762
all 8763
+ 8598 104
= 8765 8
+ 51 8598
+ 8767 586
= 8768 237
imp 8766 8769
imp 764 8770
all 8771
all 8772
all 8773
spec 792 8334 793
spec 8774 469 8775
spec 8764 1 8776
spec 8756 8334 8777
spec 8749 119 8778
mp 745 8779 799
+ 8511 850
= 8781 8511
imp 1232 8782
imp 482 8783
+ 8516 858
= 8785 537
imp 1238 8786
imp 482 8787
all 8788
+ 8522 867
= 8790 237
imp 1245 8791
imp 542 8792
all 8793
all 8794
+ 58 577
+ 8796 586
= 8797 237
imp 876 8798
imp 542 8799
all 8800
all 8801
all 8802
spec 602 468 615
spec 8803 468 8804
spec 8795 54 8805
spec 8789 468 8806
spec 8784 227 8807
mp 482 8808 621
mp 1230 8809 1334
mp 8743 8780 8810
mp 8704 8741 8811
mp 8662 8702 8812
mp 8620 8660 8813
mp 8567 8618 8814
= 227 8564
+ 465 8569
= 226 8817
+ 8817 0
= 7952 8819
imp 1946 8820
imp 8818 8821
= 450 8
= 7969 11
imp 2602 8824
imp 8823 8825
all 8826
= 452 8
+ 452 20
= 8829 11
imp 207 8830
imp 8828 8831
all 8832
all 8833
spec 214 227 363
spec 8834 20 8835
spec 8827 8564 8836
spec 8822 1049 8837
= 0 8817
= 8817 0
spec 6 227 363
+ 1 8563
+ 1 8569
= 8843 5
= 8569 0
+ 1 8562
+ 1 8568
= 8847 5
= 8568 0
+ 1 8336
+ 1 8345
= 8851 5
= 8345 0
+ 1 8335
+ 1 8344
= 8855 5
= 8344 0
+ 1 8334
+ 1 8343
= 8859 5
= 8343 0
+ 227 1
add0 227
law 8863
+ 227 468
+ 226 488
= 8866 2749
refl 8865
law 8868
subst 8867 468 1 1433 8869
= 8343 1437
spec 59 227 363
refl 8334
law 8873
subst 8871 543 227 8872 8874
subst 8861 8865 8862 8870 8875
subst 8861 8862 227 8864 8876
refl 8858
law 8878
subst 8860 8334 227 8877 8879
+ 0 8343
= 8344 8881
refl 8335
law 8883
subst 8882 447 1 1450 8884
subst 8857 8858 676 8880 8885
subst 8857 676 227 8841 8886
refl 8854
law 8888
subst 8856 8335 227 8887 8889
+ 0 8344
= 8345 8891
refl 8336
law 8893
subst 8892 446 1 1461 8894
subst 8853 8854 676 8890 8895
subst 8853 676 227 8841 8896
refl 8850
law 8898
subst 8852 8336 227 8897 8899
+ 0 8345
= 8568 8901
refl 8562
law 8903
subst 8902 219 1 1522 8904
subst 8849 8850 676 8900 8905
subst 8849 676 227 8841 8906
refl 8846
law 8908
subst 8848 8562 227 8907 8909
+ 0 8568
= 8569 8911
refl 8563
law 8913
subst 8912 465 1 1483 8914
subst 8845 8846 676 8910 8915
subst 8845 676 227 8841 8916
refl 8842
law 8918
subst 8844 8563 227 8917 8919
+ 0 8569
= 8817 8921
refl 8564
law 8923
subst 8922 51 1 1494 8924
subst 8840 8842 676 8920 8925
subst 8840 676 227 8841 8926
subst 8839 8564 227 8927 8924
mp 8816 8838 8928
mp 1342 8929 1500
subst 8549 8565 8339 8815 8930
mp 8548 8561 8931
subst 8333 8340 8027 8547 8932
mp 8308 8332 8933
mp 3955 8934 5196
subst 8021 8028 8019 8307 8935
refl 8004
law 8937
subst 8020 8004 8019 8936 8938
+ 8019 2105
+ 8018 1051
= 8941 8018
+ 8041 1057
= 8943 8041
+ 8045 2111
= 8945 8045
imp 8944 8946
imp 745 8947
+ 3508 6838
+ 449 8949
+ 543 8950
+ 513 8951
+ 446 8952
+ 8953 1067
= 8954 8
+ 51 8953
+ 8956 2121
= 8957 759
imp 8955 8958
imp 745 8959
all 8960
+ 3537 6853
+ 451 8962
+ 572 8963
+ 543 8964
+ 447 8965
+ 8966 1078
= 8967 8
+ 51 8966
+ 8969 2132
= 8970 237
imp 8968 8971
imp 764 8972
all 8973
all 8974
+ 3567 6869
+ 453 8976
+ 3508 8977
+ 572 8978
+ 448 8979
+ 8980 104
= 8981 8
+ 51 8980
+ 8983 586
= 8984 237
imp 8982 8985
imp 764 8986
all 8987
all 8988
all 8989
spec 792 8018 793
spec 8990 1051 8991
spec 8975 1 8992
spec 8961 8018 8993
spec 8948 0 8994
mp 745 8995 799
+ 8017 1050
= 8997 8017
+ 8040 1056
= 8999 8040
+ 8103 1107
= 9001 8103
imp 9000 9002
imp 745 9003
+ 8952 1066
= 9005 8
+ 51 8952
+ 9007 1114
= 9008 759
imp 9006 9009
imp 745 9010
all 9011
+ 8965 1077
= 9013 8
+ 51 8965
+ 9015 1122
= 9016 237
imp 9014 9017
imp 764 9018
all 9019
all 9020
+ 8979 104
= 9022 8
+ 51 8979
+ 9024 586
= 9025 237
imp 9023 9026
imp 764 9027
all 9028
all 9029
all 9030
spec 792 8017 793
spec 9031 1050 9032
spec 9021 1 9033
spec 9012 8017 9034
spec 9004 8 9035
mp 745 9036 799
+ 8016 471
= 9038 8016
+ 8039 491
= 9040 8039
+ 8146 1146
= 9042 8146
imp 9041 9043
imp 482 9044
+ 8951 521
= 9046 8
+ 58 8951
+ 9048 1153
= 9049 537
imp 9047 9050
imp 482 9051
all 9052
+ 8964 551
= 9054 8
+ 58 8964
+ 9056 1161
= 9057 237
imp 9055 9058
imp 542 9059
all 9060
all 9061
+ 8978 104
= 9063 8
+ 58 8978
+ 9065 586
= 9066 237
imp 9064 9067
imp 542 9068
all 9069
all 9070
all 9071
spec 602 8016 615
spec 9072 471 9073
spec 9062 54 9074
spec 9053 8016 9075
spec 9045 20 9076
mp 482 9077 621
+ 8015 470
= 9079 8015
+ 8038 490
= 9081 8038
+ 8189 748
= 9083 8189
imp 9082 9084
imp 482 9085
+ 8950 520
= 9087 8
+ 58 8950
+ 9089 756
= 9090 537
imp 9088 9091
imp 482 9092
all 9093
+ 8963 550
= 9095 8
+ 58 8963
+ 9097 767
= 9098 237
imp 9096 9099
imp 542 9100
all 9101
all 9102
+ 8977 104
= 9104 8
+ 58 8977
+ 9106 586
= 9107 237
imp 9105 9108
imp 542 9109
all 9110
all 9111
all 9112
spec 602 8015 615
spec 9113 470 9114
spec 9103 54 9115
spec 9094 8015 9116
spec 9086 104 9117
mp 482 9118 621
+ 8014 469
= 9120 8014
+ 8037 489
= 9122 8037
+ 8232 805
= 9124 8232
imp 9123 9125
imp 745 9126
+ 8949 519
= 9128 8
+ 51 8949
+ 9130 813
= 9131 759
imp 9129 9132
imp 745 9133
all 9134
+ 8962 549
= 9136 8
+ 51 8962
+ 9138 822
= 9139 237
imp 9137 9140
imp 764 9141
all 9142
all 9143
+ 8976 104
= 9145 8
+ 51 8976
+ 9147 586
= 9148 237
imp 9146 9149
imp 764 9150
all 9151
all 9152
all 9153
spec 792 8014 793
spec 9154 469 9155
spec 9144 1 9156
spec 9135 8014 9157
spec 9127 119 9158
mp 745 9159 799
+ 8271 850
= 9161 8271
imp 7058 9162
imp 482 9163
+ 58 6838
+ 9165 858
= 9166 537
imp 7064 9167
imp 482 9168
all 9169
+ 58 6853
+ 9171 867
= 9172 237
imp 7072 9173
imp 542 9174
all 9175
all 9176
+ 58 6869
+ 9178 586
= 9179 237
imp 7081 9180
imp 542 9181
all 9182
all 9183
all 9184
spec 602 3510 615
spec 9185 468 9186
spec 9177 54 9187
spec 9170 3510 9188
spec 9164 227 9189
mp 482 9190 621
mp 7056 9191 7169
mp 9121 9160 9192
mp 9080 9119 9193
mp 9039 9078 9194
mp 8998 9037 9195
mp 8942 8996 9196
= 8005 8019
+ 465 8041
= 7943 9199
+ 9199 0
= 8012 9201
imp 2236 9202
imp 9200 9203
= 7967 8
+ 7967 1
= 9206 11
imp 2236 9207
imp 9205 9208
all 9209
= 7990 8
+ 7990 20
= 9212 11
imp 207 9213
imp 9211 9214
all 9215
all 9216
spec 214 8005 363
spec 9217 1 9218
spec 9210 8019 9219
spec 9204 2105 9220
= 7943 0
+ 54 7950
+ 54 7942
= 9224 0
+ 543 6139
+ 447 9226
+ 483 9227
+ 445 9228
+ 465 9229
+ 51 9230
+ 1557 9231
+ 1556 9230
= 9233 8018
+ 572 6151
+ 448 9235
+ 513 9236
+ 483 9237
+ 219 9238
+ 1563 9239
= 9240 8041
+ 51 9239
+ 1567 9242
= 9243 8045
imp 9241 9244
imp 745 9245
+ 3508 6166
+ 449 9247
+ 543 9248
+ 513 9249
+ 446 9250
+ 1573 9251
= 9252 8
+ 51 9251
+ 1577 9254
= 9255 759
imp 9253 9256
imp 745 9257
all 9258
+ 3537 6182
+ 451 9260
+ 572 9261
+ 543 9262
+ 447 9263
+ 1584 9264
= 9265 8
+ 51 9264
+ 1588 9267
= 9268 237
imp 9266 9269
imp 764 9270
all 9271
all 9272
spec 1613 9230 1614
spec 9273 1 9274
spec 9259 8018 9275
spec 9246 0 9276
mp 745 9277 799
+ 475 9229
= 9279 8017
+ 500 9238
= 9281 8040
+ 51 9238
+ 1624 9283
= 9284 8103
imp 9282 9285
imp 745 9286
+ 530 9250
= 9288 8
+ 51 9250
+ 1632 9290
= 9291 759
imp 9289 9292
imp 745 9293
all 9294
+ 560 9263
= 9296 8
+ 51 9263
+ 1641 9298
= 9299 237
imp 9297 9300
imp 764 9301
all 9302
all 9303
spec 2976 9229 2977
spec 9304 1 9305
spec 9295 8017 9306
spec 9287 8 9307
mp 745 9308 799
+ 459 9228
= 9310 8016
+ 499 9237
= 9312 8039
+ 58 9237
+ 701 9314
= 9315 8146
imp 9313 9316
imp 626 9317
+ 529 9249
= 9319 8
+ 58 9249
+ 710 9321
= 9322 537
imp 9320 9323
imp 626 9324
all 9325
+ 559 9262
= 9327 8
+ 58 9262
+ 719 9329
= 9330 237
imp 9328 9331
imp 645 9332
all 9333
all 9334
spec 2359 9228 2360
spec 9335 54 9336
spec 9326 8016 9337
spec 9318 20 9338
mp 626 9339 694
+ 458 9227
= 9341 8015
+ 498 9236
= 9343 8038
+ 58 9236
+ 749 9345
= 9346 8189
imp 9344 9347
imp 626 9348
+ 528 9248
= 9350 8
+ 58 9248
+ 757 9352
= 9353 537
imp 9351 9354
imp 626 9355
all 9356
+ 558 9261
= 9358 8
+ 58 9261
+ 768 9360
= 9361 237
imp 9359 9362
imp 645 9363
all 9364
all 9365
spec 4576 9227 4577
spec 9366 54 9367
spec 9357 8015 9368
spec 9349 104 9369
mp 626 9370 694
+ 457 9226
= 9372 8014
+ 497 9235
= 9374 8037
+ 51 9235
+ 806 9376
= 9377 8232
imp 9375 9378
imp 745 9379
+ 527 9247
= 9381 8
+ 51 9247
+ 814 9383
= 9384 759
imp 9382 9385
imp 745 9386
all 9387
+ 557 9260
= 9389 8
+ 51 9260
+ 823 9391
= 9392 237
imp 9390 9393
imp 764 9394
all 9395
all 9396
spec 1775 9226 1776
spec 9397 1 9398
spec 9388 8014 9399
spec 9380 119 9400
mp 745 9401 799
+ 58 6151
+ 851 9403
= 9404 8271
imp 7366 9405
imp 626 9406
+ 58 6166
+ 859 9408
= 9409 537
imp 7372 9410
imp 626 9411
all 9412
+ 58 6182
+ 868 9414
= 9415 237
imp 7379 9416
imp 645 9417
all 9418
all 9419
+ 1807 659
= 9421 237
imp 1806 9422
imp 645 9423
all 9424
all 9425
all 9426
spec 675 456 688
spec 9427 6139 9428
spec 9420 54 9429
spec 9413 3510 9430
spec 9407 227 9431
mp 626 9432 694
mp 7364 9433 7411
mp 9373 9402 9434
mp 9342 9371 9435
mp 9311 9340 9436
mp 9280 9309 9437
mp 9234 9278 9438
= 7950 9231
= 7942 0
= 9224 1941
imp 9441 9442
imp 1940 9443
= 7966 0
+ 54 7966
= 9446 11
imp 9445 9447
imp 1945 9448
all 9449
spec 1955 7950 1956
spec 9450 1557 9451
spec 9444 9231 9452
mp 1938 9453 2058
+ 543 4425
+ 447 9455
+ 483 9456
+ 219 9457
+ 465 9458
+ 51 9459
+ 9460 3526
+ 9459 3525
= 9462 9230
+ 572 4435
+ 448 9464
+ 513 9465
+ 446 9466
+ 219 9467
+ 9468 3544
= 9469 9239
+ 51 9468
+ 9471 3560
= 9472 9242
imp 9470 9473
imp 745 9474
+ 3508 4448
+ 449 9476
+ 543 9477
+ 447 9478
+ 446 9479
+ 9480 3574
= 9481 8
+ 51 9480
+ 9483 3583
= 9484 759
imp 9482 9485
imp 745 9486
all 9487
+ 3537 4462
+ 451 9489
+ 572 9490
+ 448 9491
+ 447 9492
+ 9493 3597
= 9494 8
+ 51 9493
+ 9496 3606
= 9497 237
imp 9495 9498
imp 764 9499
all 9500
all 9501
+ 3567 5700
+ 453 9503
+ 3508 9504
+ 449 9505
+ 448 9506
+ 9507 104
= 9508 8
+ 51 9507
+ 9510 586
= 9511 237
imp 9509 9512
imp 764 9513
all 9514
all 9515
all 9516
spec 792 9459 793
spec 9517 3525 9518
spec 9502 1 9519
spec 9488 9230 9520
spec 9475 0 9521
mp 745 9522 799
+ 9458 3524
= 9524 9229
+ 9467 3543
= 9526 9238
+ 51 9467
+ 9528 3642
= 9529 9283
imp 9527 9530
imp 745 9531
+ 9479 3573
= 9533 8
+ 51 9479
+ 9535 3651
= 9536 759
imp 9534 9537
imp 745 9538
all 9539
+ 9492 3596
= 9541 8
+ 51 9492
+ 9543 3660
= 9544 237
imp 9542 9545
imp 764 9546
all 9547
all 9548
+ 9506 104
= 9550 8
+ 51 9506
+ 9552 586
= 9553 237
imp 9551 9554
imp 764 9555
all 9556
all 9557
all 9558
spec 792 9458 793
spec 9559 3524 9560
spec 9549 1 9561
spec 9540 9229 9562
spec 9532 8 9563
mp 745 9564 799
+ 9457 3523
= 9566 9228
+ 9466 3542
= 9568 9237
+ 51 9466
+ 9570 3688
= 9571 9314
imp 9569 9572
imp 626 9573
+ 9478 3572
= 9575 8
+ 51 9478
+ 9577 3697
= 9578 537
imp 9576 9579
imp 626 9580
all 9581
+ 9491 3595
= 9583 8
+ 51 9491
+ 9585 3706
= 9586 237
imp 9584 9587
imp 645 9588
all 9589
all 9590
+ 9505 104
= 9592 8
+ 51 9505
+ 9594 659
= 9595 237
imp 9593 9596
imp 645 9597
all 9598
all 9599
all 9600
spec 675 9457 688
spec 9601 3523 9602
spec 9591 54 9603
spec 9582 9228 9604
spec 9574 20 9605
mp 626 9606 694
+ 9456 3522
= 9608 9227
+ 9465 3541
= 9610 9236
+ 58 9465
+ 9612 3734
= 9613 9345
imp 9611 9614
imp 482 9615
+ 9477 3571
= 9617 8
+ 58 9477
+ 9619 3743
= 9620 537
imp 9618 9621
imp 482 9622
all 9623
+ 9490 3594
= 9625 8
+ 58 9490
+ 9627 3752
= 9628 237
imp 9626 9629
imp 542 9630
all 9631
all 9632
+ 9504 104
= 9634 8
+ 58 9504
+ 9636 586
= 9637 237
imp 9635 9638
imp 542 9639
all 9640
all 9641
all 9642
spec 602 9456 615
spec 9643 3522 9644
spec 9633 54 9645
spec 9624 9227 9646
spec 9616 104 9647
mp 482 9648 621
+ 9455 3521
= 9650 9226
+ 9464 3540
= 9652 9235
+ 51 9464
+ 9654 3780
= 9655 9376
imp 9653 9656
imp 745 9657
+ 9476 3570
= 9659 8
+ 51 9476
+ 9661 3789
= 9662 759
imp 9660 9663
imp 745 9664
all 9665
+ 9489 3593
= 9667 8
+ 51 9489
+ 9669 3798
= 9670 237
imp 9668 9671
imp 764 9672
all 9673
all 9674
+ 9503 104
= 9676 8
+ 51 9503
+ 9678 586
= 9679 237
imp 9677 9680
imp 764 9681
all 9682
all 9683
all 9684
spec 792 9455 793
spec 9685 3521 9686
spec 9675 1 9687
spec 9666 9226 9688
spec 9658 119 9689
mp 745 9690 799
+ 58 4435
+ 9692 3826
= 9693 9403
imp 6652 9694
imp 482 9695
+ 58 4448
+ 9697 3835
= 9698 537
imp 6658 9699
imp 482 9700
all 9701
+ 58 4462
+ 9703 3844
= 9704 237
imp 6665 9705
imp 542 9706
all 9707
all 9708
+ 58 5700
+ 9710 586
= 9711 237
imp 5902 9712
imp 542 9713
all 9714
all 9715
all 9716
spec 602 4425 615
spec 9717 3520 9718
spec 9709 54 9719
spec 9702 6139 9720
spec 9696 227 9721
mp 482 9722 621
mp 6650 9723 6734
mp 9651 9691 9724
mp 9609 9649 9725
mp 9567 9607 9726
mp 9525 9565 9727
mp 9463 9523 9728
= 7949 9460
+ 465 9468
= 7941 9731
+ 9731 0
= 7942 9733
imp 3982 9734
imp 9732 9735
= 7965 8
= 3466 0
= 7966 11
imp 9738 9739
imp 9737 9740
all 9741
= 7988 8
+ 7988 20
= 9744 11
imp 207 9745
imp 9743 9746
all 9747
all 9748
spec 214 7949 363
spec 9749 3234 9750
spec 9742 9460 9751
spec 9736 3526 9752
= 7941 0
+ 483 8335
+ 219 9755
+ 465 9756
+ 51 9757
+ 9758 4705
+ 9757 4704
= 9760 9459
+ 513 8344
+ 446 9762
+ 219 9763
+ 9764 4714
= 9765 9468
+ 51 9764
+ 9767 4718
= 9768 9471
imp 9766 9769
imp 745 9770
+ 543 8356
+ 447 9772
+ 446 9773
+ 9774 4728
= 9775 8
+ 51 9774
+ 9777 4732
= 9778 759
imp 9776 9779
imp 745 9780
all 9781
+ 572 8369
+ 448 9783
+ 447 9784
+ 9785 4743
= 9786 8
+ 51 9785
+ 9788 4747
= 9789 237
imp 9787 9790
imp 764 9791
all 9792
all 9793
+ 3508 8599
+ 449 9795
+ 448 9796
+ 9797 104
= 9798 8
+ 51 9797
+ 9800 586
= 9801 237
imp 9799 9802
imp 764 9803
all 9804
all 9805
all 9806
spec 792 9757 793
spec 9807 4704 9808
spec 9794 1 9809
spec 9782 9459 9810
spec 9771 0 9811
mp 745 9812 799
+ 9756 4703
= 9814 9458
+ 9763 4713
= 9816 9467
+ 51 9763
+ 9818 4778
= 9819 9528
imp 9817 9820
imp 745 9821
+ 9773 4727
= 9823 8
+ 51 9773
+ 9825 4786
= 9826 759
imp 9824 9827
imp 745 9828
all 9829
+ 9784 4742
= 9831 8
+ 51 9784
+ 9833 4795
= 9834 237
imp 9832 9835
imp 764 9836
all 9837
all 9838
+ 9796 104
= 9840 8
+ 51 9796
+ 9842 586
= 9843 237
imp 9841 9844
imp 764 9845
all 9846
all 9847
all 9848
spec 792 9756 793
spec 9849 4703 9850
spec 9839 1 9851
spec 9830 9458 9852
spec 9822 8 9853
mp 745 9854 799
+ 9755 4702
= 9856 9457
+ 9762 4712
= 9858 9466
+ 51 9762
+ 9860 4823
= 9861 9570
imp 9859 9862
imp 745 9863
+ 9772 4726
= 9865 8
+ 51 9772
+ 9867 4831
= 9868 759
imp 9866 9869
imp 745 9870
all 9871
+ 9783 4741
= 9873 8
+ 51 9783
+ 9875 4840
= 9876 237
imp 9874 9877
imp 764 9878
all 9879
all 9880
+ 9795 104
= 9882 8
+ 51 9795
+ 9884 586
= 9885 237
imp 9883 9886
imp 764 9887
all 9888
all 9889
all 9890
spec 792 9755 793
spec 9891 4702 9892
spec 9881 1 9893
spec 9872 9457 9894
spec 9864 20 9895
mp 745 9896 799
+ 8335 4427
= 9898 9456
+ 8344 4437
= 9900 9465
+ 58 8344
+ 9902 4868
= 9903 9612
imp 9901 9904
imp 482 9905
+ 8356 4450
= 9907 8
+ 58 8356
+ 9909 4876
= 9910 537
imp 9908 9911
imp 482 9912
all 9913
+ 8369 4464
= 9915 8
+ 58 8369
+ 9917 4885
= 9918 237
imp 9916 9919
imp 542 9920
all 9921
all 9922
+ 58 8599
+ 9924 586
= 9925 237
imp 8727 9926
imp 542 9927
all 9928
all 9929
all 9930
spec 602 8335 615
spec 9931 4427 9932
spec 9923 54 9933
spec 9914 9456 9934
spec 9906 104 9935
mp 482 9936 621
+ 8334 4426
= 9938 9455
+ 8343 4436
= 9940 9464
+ 8484 4587
= 9942 9654
imp 9941 9943
imp 745 9944
+ 8355 4449
= 9946 8
+ 8491 4594
= 9948 759
imp 9947 9949
imp 745 9950
all 9951
+ 8368 4463
= 9953 8
+ 8499 4602
= 9955 237
imp 9954 9956
imp 764 9957
all 9958
all 9959
spec 8774 4426 8775
spec 9960 1 9961
spec 9952 9455 9962
spec 9945 119 9963
mp 745 9964 799
+ 8511 4618
= 9966 9692
imp 4937 9967
imp 482 9968
+ 8516 4625
= 9970 537
imp 4943 9971
imp 482 9972
all 9973
+ 8522 4633
= 9975 237
imp 4950 9976
imp 542 9977
all 9978
all 9979
spec 8803 4425 8804
spec 9980 54 9981
spec 9974 4425 9982
spec 9969 227 9983
mp 482 9984 621
mp 4935 9985 4990
mp 9939 9965 9986
mp 9899 9937 9987
mp 9857 9897 9988
mp 9815 9855 9989
mp 9761 9813 9990
= 1036 9758
+ 465 9764
= 2715 9993
+ 9993 0
= 7941 9995
imp 5001 9996
imp 9994 9997
= 7964 8
= 7965 11
imp 5006 10000
imp 9999 10001
all 10002
= 7987 8
+ 7987 20
= 10005 11
imp 207 10006
imp 10004 10007
all 10008
all 10009
spec 214 1036 363
spec 10010 226 10011
spec 10003 9758 10012
spec 9998 4705 10013
= 2715 0
+ 8564 4701
+ 8563 4700
= 10017 9757
+ 8569 4711
= 10019 9764
+ 8572 4717
= 10021 9767
imp 10020 10022
imp 745 10023
+ 8578 4725
= 10025 8
+ 8581 4731
= 10027 759
imp 10026 10028
imp 745 10029
all 10030
+ 8588 4740
= 10032 8
+ 8591 4746
= 10034 237
imp 10033 10035
imp 764 10036
all 10037
all 10038
spec 8612 4700 8613
spec 10039 1 10040
spec 10031 9757 10041
spec 10024 0 10042
mp 745 10043 799
+ 8562 4699
= 10045 9756
+ 8568 4710
= 10047 9763
+ 8623 4777
= 10049 9818
imp 10048 10050
imp 745 10051
+ 8577 4724
= 10053 8
+ 8630 4785
= 10055 759
imp 10054 10056
imp 745 10057
all 10058
+ 8587 4739
= 10060 8
+ 8638 4794
= 10062 237
imp 10061 10063
imp 764 10064
all 10065
all 10066
spec 8654 4699 8655
spec 10067 1 10068
spec 10059 9756 10069
spec 10052 8 10070
mp 745 10071 799
+ 8336 4698
= 10073 9755
+ 8345 4709
= 10075 9762
+ 8665 4822
= 10077 9860
imp 10076 10078
imp 745 10079
+ 8357 4723
= 10081 8
+ 8672 4830
= 10083 759
imp 10082 10084
imp 745 10085
all 10086
+ 8370 4738
= 10088 8
+ 8680 4839
= 10090 237
imp 10089 10091
imp 764 10092
all 10093
all 10094
+ 8689 586
= 10096 237
imp 8688 10097
imp 764 10098
all 10099
all 10100
all 10101
spec 792 8336 793
spec 10102 4698 10103
spec 10095 1 10104
spec 10087 9755 10105
spec 10080 20 10106
mp 745 10107 799
+ 8453 4867
= 10109 9902
imp 8706 10110
imp 626 10111
+ 8460 4875
= 10113 537
imp 8712 10114
imp 626 10115
all 10116
+ 8468 4884
= 10118 237
imp 8719 10119
imp 645 10120
all 10121
all 10122
+ 8728 659
= 10124 237
imp 8727 10125
imp 645 10126
all 10127
all 10128
all 10129
spec 675 8335 688
spec 10130 470 10131
spec 10123 54 10132
spec 10117 8335 10133
spec 10112 104 10134
mp 626 10135 694
mp 8704 10136 8811
mp 10074 10108 10137
mp 10046 10072 10138
mp 10018 10044 10139
= 2715 8819
imp 2602 10141
imp 8818 10142
= 227 0
= 7964 11
imp 10144 10145
imp 8823 10146
all 10147
spec 8834 104 8835
spec 10148 8564 10149
spec 10143 4701 10150
mp 8816 10151 8928
mp 4998 10152 5082
subst 10015 10016 9758 10140 10153
mp 9992 10014 10154
mp 4997 10155 5190
subst 9754 9759 9460 9991 10156
mp 9730 9753 10157
mp 3956 10158 4420
subst 9441 9461 9231 9729 10159
mp 9440 9454 10160
subst 9225 9232 8019 9439 10161
spec 217 7950 363
subst 9222 9223 8019 10162 10163
mp 9198 9221 10164
mp 2232 10165 2678
subst 8013 8940 8019 9197 10166
subst 8013 8019 8004 8939 10167
mp 8010 8011 10168
intro 10169
mp 7963 8008 10170
+ 7953 0
= 10172 7941
imp 10173 86
all 10174
imp 10175 86
+ 7970 0
= 10177 7965
imp 10178 86
all 10179
imp 10180 86
+ 7965 8
= 7976 10182
imp 10183 86
all 10184
imp 10185 86
imp 3434 10186
imp 10181 10187
+ 8321 0
= 10189 7988
imp 10190 86
all 10191
imp 10192 86
+ 8323 0
+ 7988 8
= 10194 10195
imp 10196 86
all 10197
imp 10198 86
imp 100 10199
imp 10193 10200
all 10201
+ 484 226
+ 544 10203
+ 10204 0
= 10205 104
imp 10206 86
all 10207
imp 10208 86
+ 10204 20
+ 10210 0
= 10211 127
imp 10212 86
all 10213
imp 10214 86
imp 100 10215
imp 10209 10216
all 10217
all 10218
spec 136 8003 363
spec 10219 7949 10220
spec 10202 3497 10221
spec 10188 3234 10222
+ 7952 0
= 10224 450
imp 10225 86
all 10226
imp 10227 86
= 4335 2715
imp 10229 86
all 10230
imp 10231 86
= 7822 7964
imp 10233 86
all 10234
imp 10235 86
+ 7969 0
= 10237 8
imp 10238 86
all 10239
imp 10240 86
+ 7964 8
= 10177 10242
imp 10243 86
all 10244
imp 10245 86
imp 10241 10246
imp 10236 10247
+ 514 0
= 10249 7987
imp 10250 86
all 10251
imp 10252 86
+ 4288 0
+ 7987 8
= 10254 10255
imp 10256 86
all 10257
imp 10258 86
imp 100 10259
imp 10253 10260
all 10261
+ 544 0
= 10263 104
imp 10264 86
all 10265
imp 10266 86
+ 544 20
+ 10268 0
= 10269 127
imp 10270 86
all 10271
imp 10272 86
imp 100 10273
imp 10267 10274
all 10275
all 10276
spec 136 450 363
spec 10277 1036 10278
spec 10262 1355 10279
spec 10248 226 10280
= 450 1036
spec 7881 1036 7882
= 0 2715
refl 1036
law 10285
subst 10284 1036 450 363 10286
mp 10282 10283 10287
mp 10232 10281 10288
= 1355 226
imp 8549 10241
spec 102 1355 363
spec 10291 226 10292
mp 10290 10293 363
mp 10228 10289 10294
mp 10176 10223 10295
mp 7938 10296 363
mp 7959 10171 10297
mp 7948 7951 10298
intro 10299
mp 7939 7940 10300
mp 5993 7934 10301
s 3452
+ 10303 0
= 10304 3246
imp 10305 86
all 10306
imp 10307 86
imp 10308 86
s 3466
+ 10310 0
= 10311 8
imp 10312 86
all 10313
imp 10314 86
imp 10315 86
imp 10316 7930
spec 250 3234 363
spec 10317 3235 10318
+ 7953 3246
s 10320
+ 10321 0
= 10322 10320
imp 10323 86
all 10324
imp 10325 86
+ 8003 3235
spec 164 10327 363
+ 7941 10303
+ 10329 0
= 10330 10320
imp 10331 86
all 10332
imp 10333 86
= 10322 10329
imp 10335 86
all 10336
imp 10337 86
+ 7970 3289
s 10339
+ 10340 0
+ 7965 10310
= 10341 10342
imp 10343 86
all 10344
imp 10345 86
+ 10342 0
= 10347 8
imp 10348 86
all 10349
imp 10350 86
= 10341 8
imp 10352 86
all 10353
imp 10354 86
imp 10351 10355
imp 10346 10356
+ 8321 3334
s 10358
+ 10359 0
= 10360 20
imp 10361 86
all 10362
imp 10363 86
= 10360 8
imp 10365 86
all 10366
imp 10367 86
imp 100 10368
imp 10364 10369
all 10370
s 3234
+ 7949 10372
s 10327
spec 117 10374 363
spec 10371 10373 10375
spec 10357 10327 10376
+ 10374 1
= 10378 10373
spec 10336 1 363
+ 10321 1
= 10381 0
= 0 10329
= 10329 0
+ 449 3509
+ 448 10385
+ 447 10386
+ 446 10387
+ 445 10388
+ 465 10389
+ 51 10390
+ 9460 10391
+ 9459 10390
= 10393 8018
+ 451 3552
+ 449 10395
+ 448 10396
+ 447 10397
+ 483 10398
+ 219 10399
+ 9468 10400
= 10401 8041
+ 51 10400
+ 9471 10403
= 10404 8045
imp 10402 10405
imp 745 10406
+ 453 6837
+ 451 10408
+ 449 10409
+ 448 10410
+ 513 10411
+ 446 10412
+ 9480 10413
= 10414 8
+ 51 10413
+ 9483 10416
= 10417 759
imp 10415 10418
imp 745 10419
all 10420
+ 485 6852
+ 453 10422
+ 451 10423
+ 449 10424
+ 543 10425
+ 447 10426
+ 9493 10427
= 10428 8
+ 51 10427
+ 9496 10430
= 10431 237
imp 10429 10432
imp 764 10433
all 10434
all 10435
spec 9517 10390 9518
spec 10436 1 10437
spec 10421 8018 10438
spec 10407 0 10439
mp 745 10440 799
+ 9458 10389
= 10442 8017
+ 9467 10399
= 10444 8040
+ 51 10399
+ 9528 10446
= 10447 8103
imp 10445 10448
imp 745 10449
+ 9479 10412
= 10451 8
+ 51 10412
+ 9535 10453
= 10454 759
imp 10452 10455
imp 745 10456
all 10457
+ 9492 10426
= 10459 8
+ 51 10426
+ 9543 10461
= 10462 237
imp 10460 10463
imp 764 10464
all 10465
all 10466
spec 9559 10389 9560
spec 10467 1 10468
spec 10458 8017 10469
spec 10450 8 10470
mp 745 10471 799
+ 9457 10388
= 10473 8016
+ 9466 10398
= 10475 8039
+ 58 10398
+ 9570 10477
= 10478 8146
imp 10476 10479
imp 626 10480
+ 9478 10411
= 10482 8
+ 58 10411
+ 9577 10484
= 10485 537
imp 10483 10486
imp 626 10487
all 10488
+ 9491 10425
= 10490 8
+ 58 10425
+ 9585 10492
= 10493 237
imp 10491 10494
imp 645 10495
all 10496
all 10497
spec 9601 10388 9602
spec 10498 54 10499
spec 10489 8016 10500
spec 10481 20 10501
mp 626 10502 694
+ 9456 10387
= 10504 8015
+ 9465 10397
= 10506 8038
+ 51 10397
+ 9612 10508
= 10509 8189
imp 10507 10510
imp 482 10511
+ 9477 10410
= 10513 8
+ 51 10410
+ 9619 10515
= 10516 537
imp 10514 10517
imp 482 10518
all 10519
+ 9490 10424
= 10521 8
+ 51 10424
+ 9627 10523
= 10524 237
imp 10522 10525
imp 542 10526
all 10527
all 10528
spec 9643 10387 9644
spec 10529 54 10530
spec 10520 8015 10531
spec 10512 104 10532
mp 482 10533 621
+ 9455 10386
= 10535 8014
+ 9464 10396
= 10537 8037
+ 51 10396
+ 9654 10539
= 10540 8232
imp 10538 10541
imp 745 10542
+ 9476 10409
= 10544 8
+ 51 10409
+ 9661 10546
= 10547 759
imp 10545 10548
imp 745 10549
all 10550
+ 9489 10423
= 10552 8
+ 51 10423
+ 9669 10554
= 10555 237
imp 10553 10556
imp 764 10557
all 10558
all 10559
spec 9685 10386 9686
spec 10560 1 10561
spec 10551 8014 10562
spec 10543 119 10563
mp 745 10564 799
+ 4425 10385
= 10566 3510
+ 4435 10395
= 10568 3553
+ 51 10395
+ 9692 10570
= 10571 8271
imp 10569 10572
imp 482 10573
+ 4448 10408
= 10575 8
+ 51 10408
+ 9697 10577
= 10578 537
imp 10576 10579
imp 482 10580
all 10581
+ 4462 10422
= 10583 8
+ 51 10422
+ 9703 10585
= 10586 237
imp 10584 10587
imp 542 10588
all 10589
all 10590
spec 9717 10385 9718
spec 10591 54 10592
spec 10582 3510 10593
spec 10574 227 10594
mp 482 10595 621
+ 467 3509
= 10597 3509
+ 487 3552
= 10599 3552
+ 51 3552
+ 4645 10601
= 10602 3875
imp 10600 10603
imp 482 10604
+ 517 6837
= 10606 8
+ 51 6837
+ 4650 10608
= 10609 537
imp 10607 10610
imp 482 10611
all 10612
+ 547 6852
= 10614 8
+ 51 6852
+ 4656 10616
= 10617 237
imp 10615 10618
imp 542 10619
all 10620
all 10621
spec 5939 3509 5940
spec 10622 54 10623
spec 10613 3509 10624
spec 10605 226 10625
mp 482 10626 621
+ 940 3916
= 10628 3916
imp 939 10629
imp 626 10630
+ 948 7141
= 10632 537
imp 947 10633
imp 626 10634
all 10635
+ 957 7147
= 10637 237
imp 956 10638
imp 645 10639
all 10640
all 10641
spec 6726 454 6727
spec 10642 54 10643
spec 10636 454 10644
spec 10631 450 10645
mp 626 10646 694
mp 937 10647 1012
mp 10598 10627 10648
mp 10567 10596 10649
mp 10536 10565 10650
mp 10505 10534 10651
mp 10474 10503 10652
mp 10443 10472 10653
mp 10394 10441 10654
= 10372 10391
= 10303 0
= 10329 9733
imp 10657 10658
imp 9732 10659
= 10310 0
= 10342 11
imp 10661 10662
imp 9737 10663
all 10664
spec 9749 10372 9750
spec 10665 9460 10666
spec 10660 10391 10667
mp 9730 10668 10157
+ 54 3234
+ 54 3452
= 10671 0
+ 1557 3526
+ 1556 3525
= 10674 10390
+ 1563 3544
= 10676 10400
+ 1567 3560
= 10678 10403
imp 10677 10679
imp 745 10680
+ 1573 3574
= 10682 8
+ 1577 3583
= 10684 759
imp 10683 10685
imp 745 10686
all 10687
+ 1584 3597
= 10689 8
+ 1588 3606
= 10691 237
imp 10690 10692
imp 764 10693
all 10694
all 10695
spec 1613 3525 1614
spec 10696 1 10697
spec 10688 10390 10698
spec 10681 0 10699
mp 745 10700 799
+ 475 3524
= 10702 10389
+ 500 3543
= 10704 10399
+ 1624 3642
= 10706 10446
imp 10705 10707
imp 745 10708
+ 530 3573
= 10710 8
+ 1632 3651
= 10712 759
imp 10711 10713
imp 745 10714
all 10715
+ 560 3596
= 10717 8
+ 1641 3660
= 10719 237
imp 10718 10720
imp 764 10721
all 10722
all 10723
spec 2976 3524 2977
spec 10724 1 10725
spec 10716 10389 10726
spec 10709 8 10727
mp 745 10728 799
+ 459 3523
= 10730 10388
+ 499 3542
= 10732 10398
+ 701 3688
= 10734 10477
imp 10733 10735
imp 626 10736
+ 529 3572
= 10738 8
+ 710 3697
= 10740 537
imp 10739 10741
imp 626 10742
all 10743
+ 559 3595
= 10745 8
+ 719 3706
= 10747 237
imp 10746 10748
imp 645 10749
all 10750
all 10751
spec 2359 3523 2360
spec 10752 54 10753
spec 10744 10388 10754
spec 10737 20 10755
mp 626 10756 694
+ 458 3522
= 10758 10387
+ 498 3541
= 10760 10397
+ 749 3734
= 10762 10508
imp 10761 10763
imp 745 10764
+ 528 3571
= 10766 8
+ 757 3743
= 10768 759
imp 10767 10769
imp 745 10770
all 10771
+ 558 3594
= 10773 8
+ 768 3752
= 10775 237
imp 10774 10776
imp 764 10777
all 10778
all 10779
spec 1736 3522 1737
spec 10780 1 10781
spec 10772 10387 10782
spec 10765 104 10783
mp 745 10784 799
+ 457 3521
= 10786 10386
+ 497 3540
= 10788 10396
+ 806 3780
= 10790 10539
imp 10789 10791
imp 745 10792
+ 527 3570
= 10794 8
+ 814 3789
= 10796 759
imp 10795 10797
imp 745 10798
all 10799
+ 557 3593
= 10801 8
+ 823 3798
= 10803 237
imp 10802 10804
imp 764 10805
all 10806
all 10807
spec 1775 3521 1776
spec 10808 1 10809
spec 10800 10386 10810
spec 10793 119 10811
mp 745 10812 799
+ 456 3520
= 10814 10385
+ 496 3539
= 10816 10395
+ 851 3826
= 10818 10570
imp 10817 10819
imp 745 10820
+ 526 3569
= 10822 8
+ 859 3835
= 10824 759
imp 10823 10825
imp 745 10826
all 10827
+ 556 3592
= 10829 8
+ 868 3844
= 10831 237
imp 10830 10832
imp 764 10833
all 10834
all 10835
spec 1814 3520 1815
spec 10836 1 10837
spec 10828 10385 10838
spec 10821 227 10839
mp 745 10840 799
+ 896 3872
= 10842 10601
imp 5464 10843
imp 745 10844
+ 904 3881
= 10846 759
imp 5470 10847
imp 745 10848
all 10849
+ 913 3890
= 10851 237
imp 5477 10852
imp 764 10853
all 10854
all 10855
spec 1853 3519 1854
spec 10856 1 10857
spec 10850 3509 10858
spec 10845 226 10859
mp 745 10860 799
mp 5462 10861 5526
mp 10815 10841 10862
mp 10787 10813 10863
mp 10759 10785 10864
mp 10731 10757 10865
mp 10703 10729 10866
mp 10675 10701 10867
= 10671 1941
imp 3982 10869
imp 1940 10870
+ 54 3466
= 10872 11
imp 9738 10873
imp 1945 10874
all 10875
spec 1955 3234 1956
spec 10876 1557 10877
spec 10871 3526 10878
mp 1938 10879 2058
mp 3956 10880 4420
subst 10672 10673 10391 10868 10881
spec 217 3234 363
subst 10657 10670 10391 10882 10883
mp 10656 10669 10884
subst 10384 10392 8019 10655 10885
refl 10373
law 10887
subst 10383 10373 8019 10886 10888
= 10374 8019
= 10321 9199
= 10381 9201
imp 2236 10892
imp 10891 10893
= 10340 8
+ 10340 1
= 10896 11
imp 2236 10897
imp 10895 10898
all 10899
= 10359 8
+ 10359 20
= 10902 11
imp 207 10903
imp 10901 10904
all 10905
all 10906
spec 214 10374 363
spec 10907 1 10908
spec 10900 8019 10909
spec 10894 2105 10910
= 10321 0
+ 54 10327
+ 54 10320
= 10914 0
= 10327 9231
= 10320 0
= 10914 1941
imp 10917 10918
imp 1940 10919
= 10339 0
+ 54 10339
= 10922 11
imp 10921 10923
imp 1945 10924
all 10925
spec 1955 10327 1956
spec 10926 1557 10927
spec 10920 9231 10928
mp 1938 10929 2058
+ 8027 4431
+ 8026 4430
= 10932 9230
+ 8035 4440
= 10934 9239
+ 8043 4443
= 10936 9242
imp 10935 10937
imp 745 10938
+ 8053 4453
= 10940 8
+ 8056 4456
= 10942 759
imp 10941 10943
imp 745 10944
all 10945
+ 8066 4467
= 10947 8
+ 8069 4470
= 10949 237
imp 10948 10950
imp 764 10951
all 10952
all 10953
spec 8090 4430 8091
spec 10954 1 10955
spec 10946 9230 10956
spec 10939 0 10957
mp 745 10958 799
+ 8025 4429
= 10960 9229
+ 8034 4439
= 10962 9238
+ 8101 4486
= 10964 9283
imp 10963 10965
imp 745 10966
+ 8052 4452
= 10968 8
+ 8109 4493
= 10970 759
imp 10969 10971
imp 745 10972
all 10973
+ 8065 4466
= 10975 8
+ 8117 4501
= 10977 237
imp 10976 10978
imp 764 10979
all 10980
all 10981
spec 8133 4429 8134
spec 10982 1 10983
spec 10974 9229 10984
spec 10967 8 10985
mp 745 10986 799
+ 8024 4428
= 10988 9228
+ 8033 4438
= 10990 9237
+ 8144 4517
= 10992 9314
imp 10991 10993
imp 482 10994
+ 8051 4451
= 10996 8
+ 8152 4524
= 10998 537
imp 10997 10999
imp 482 11000
all 11001
+ 8064 4465
= 11003 8
+ 8160 4532
= 11005 237
imp 11004 11006
imp 542 11007
all 11008
all 11009
spec 8176 4428 8177
spec 11010 54 11011
spec 11002 9228 11012
spec 10995 20 11013
mp 482 11014 621
+ 8023 4427
= 11016 9227
+ 8032 4437
= 11018 9236
+ 8187 4548
= 11020 9345
imp 11019 11021
imp 626 11022
+ 8050 4450
= 11024 8
+ 8195 4555
= 11026 537
imp 11025 11027
imp 626 11028
all 11029
+ 8063 4464
= 11031 8
+ 8203 4563
= 11033 237
imp 11032 11034
imp 645 11035
all 11036
all 11037
spec 8219 4427 8220
spec 11038 54 11039
spec 11030 9227 11040
spec 11023 104 11041
mp 626 11042 694
+ 8022 4426
= 11044 9226
+ 8031 4436
= 11046 9235
+ 8230 4587
= 11048 9376
imp 11047 11049
imp 745 11050
+ 8049 4449
= 11052 8
+ 8238 4594
= 11054 759
imp 11053 11055
imp 745 11056
all 11057
+ 8062 4463
= 11059 8
+ 8246 4602
= 11061 237
imp 11060 11062
imp 764 11063
all 11064
all 11065
spec 8262 4426 8263
spec 11066 1 11067
spec 11058 9226 11068
spec 11051 119 11069
mp 745 11070 799
+ 8269 4618
= 11072 9403
imp 7577 11073
imp 482 11074
+ 8275 4625
= 11076 537
imp 7583 11077
imp 482 11078
all 11079
+ 8281 4633
= 11081 237
imp 7590 11082
imp 542 11083
all 11084
all 11085
spec 8295 4425 8296
spec 11086 54 11087
spec 11080 6139 11088
spec 11075 227 11089
mp 482 11090 621
mp 7575 11091 7622
mp 11045 11071 11092
mp 11017 11043 11093
mp 10989 11015 11094
mp 10961 10987 11095
mp 10933 10959 11096
= 10320 8311
imp 4684 11098
imp 8310 11099
= 10339 11
imp 4688 11101
imp 8315 11102
all 11103
spec 8328 3235 8329
spec 11104 8027 11105
spec 11100 4431 11106
mp 8308 11107 8933
mp 4683 11108 5192
subst 10917 10931 9231 11097 11109
mp 10916 10930 11110
subst 10915 9232 8019 9439 11111
spec 217 10327 363
subst 10912 10913 8019 11112 11113
mp 10890 10911 11114
mp 2232 11115 2678
subst 10382 8940 8019 9197 11116
subst 10382 8019 10373 10889 11117
mp 10379 10380 11118
intro 11119
mp 10338 10377 11120
+ 7941 0
= 11122 7953
imp 11123 86
all 11124
imp 11125 86
+ 7965 0
= 11127 7970
imp 11128 86
all 11129
imp 11130 86
+ 7970 8
= 10347 11132
imp 11133 86
all 11134
imp 11135 86
imp 10315 11136
imp 11131 11137
+ 7988 0
= 11139 8321
imp 11140 86
all 11141
imp 11142 86
+ 9744 0
+ 8321 8
= 11144 11145
imp 11146 86
all 11147
imp 11148 86
imp 100 11149
imp 11143 11150
all 11151
+ 484 450
+ 11153 514
+ 11154 0
= 11155 104
imp 11156 86
all 11157
imp 11158 86
+ 11154 20
+ 11160 0
= 11161 127
imp 11162 86
all 11163
imp 11164 86
imp 100 11165
imp 11159 11166
all 11167
all 11168
spec 136 7949 363
spec 11169 8003 11170
spec 11152 10372 11171
spec 11138 3235 11172
= 5118 7952
imp 11174 86
all 11175
imp 11176 86
= 2716 452
imp 11178 86
all 11179
imp 11180 86
+ 7964 0
= 11182 484
imp 11183 86
all 11184
imp 11185 86
= 4335 8
imp 11187 86
all 11188
imp 11189 86
+ 484 8
= 11127 11191
imp 11192 86
all 11193
imp 11194 86
imp 11190 11195
imp 11186 11196
+ 7987 0
= 11198 514
imp 11199 86
all 11200
imp 11201 86
+ 10005 0
+ 514 8
= 11203 11204
imp 11205 86
all 11206
imp 11207 86
imp 100 11208
imp 11202 11209
all 11210
+ 11153 0
= 11212 104
imp 11213 86
all 11214
imp 11215 86
+ 11153 20
+ 11217 0
= 11218 127
imp 11219 86
all 11220
imp 11221 86
imp 100 11222
imp 11216 11223
all 11224
all 11225
spec 136 1036 363
spec 11226 450 11227
spec 11211 226 11228
spec 11197 1355 11229
= 1036 450
= 11182 8
imp 11232 86
all 11233
imp 11234 86
imp 10015 11235
spec 102 1036 363
spec 11236 450 11237
mp 11231 11238 363
mp 11181 11230 11239
= 226 1355
imp 5001 11190
spec 102 226 363
spec 11242 1355 11243
= 0 7952
refl 1355
law 11246
subst 11245 1355 226 363 11247
mp 11241 11244 11248
mp 11177 11240 11249
mp 11126 11173 11250
mp 10308 11251 363
mp 10334 11121 11252
mp 10326 10328 11253
intro 11254
mp 10309 10319 11255
mp 7816 10302 11256
mp 3236 7926 11257
intro 11258
= 4335 104
imp 11260 86
all 11261
imp 11262 86
imp 11263 86
imp 7826 86
imp 11265 3306
spec 204 450 363
spec 11266 20 11267
+ 452 450
+ 11269 104
s 11270
+ 11271 0
= 11272 11270
imp 11273 86
all 11274
imp 11275 86
+ 450 226
+ 11277 20
spec 164 11278 363
s 450
+ 11280 7952
+ 11281 452
+ 11282 0
= 11283 11270
imp 11284 86
all 11285
imp 11286 86
= 11272 11282
imp 11288 86
all 11289
imp 11290 86
+ 484 452
+ 11292 119
s 11293
+ 11294 0
s 452
+ 11296 7969
+ 11297 484
= 11295 11298
imp 11299 86
all 11300
imp 11301 86
+ 11298 0
= 11303 8
imp 11304 86
all 11305
imp 11306 86
= 11295 8
imp 11308 86
all 11309
imp 11310 86
imp 11307 11311
imp 11302 11312
+ 514 484
+ 11314 227
s 11315
+ 11316 0
= 11317 20
imp 11318 86
all 11319
imp 11320 86
= 11317 8
imp 11322 86
all 11323
imp 11324 86
imp 100 11325
imp 11321 11326
all 11327
s 226
+ 11329 1355
+ 11330 450
s 11278
spec 117 11332 363
spec 11328 11331 11333
spec 11313 11278 11334
+ 11332 227
= 11336 11331
spec 11289 227 363
+ 11271 226
= 11339 0
+ 446 8015
+ 445 11341
+ 465 11342
+ 51 11343
= 0 11282
= 11282 0
+ 543 3527
+ 447 11347
+ 446 11348
+ 445 11349
+ 465 11350
+ 51 11351
+ 11352 3985
+ 11351 3984
= 11354 11343
+ 572 3545
+ 448 11356
+ 447 11357
+ 483 11358
+ 219 11359
+ 11360 3990
+ 447 8038
+ 483 11362
+ 219 11363
= 11361 11364
+ 51 11360
+ 11366 3993
+ 51 11364
= 11367 11368
imp 11365 11369
imp 745 11370
+ 3508 3575
+ 449 11372
+ 448 11373
+ 513 11374
+ 446 11375
+ 11376 3999
= 11377 8
+ 51 11376
+ 11379 4002
= 11380 759
imp 11378 11381
imp 745 11382
all 11383
+ 3537 3598
+ 451 11385
+ 449 11386
+ 543 11387
+ 447 11388
+ 11389 4009
= 11390 8
+ 51 11389
+ 11392 4012
= 11393 237
imp 11391 11394
imp 764 11395
all 11396
all 11397
+ 3567 5238
+ 453 11399
+ 451 11400
+ 572 11401
+ 448 11402
+ 11403 104
= 11404 8
+ 51 11403
+ 11406 586
= 11407 237
imp 11405 11408
imp 764 11409
all 11410
all 11411
all 11412
spec 792 11351 793
spec 11413 3984 11414
spec 11398 1 11415
spec 11384 11343 11416
spec 11371 0 11417
mp 745 11418 799
+ 11350 3983
= 11420 11342
+ 11359 3989
= 11422 11363
+ 51 11359
+ 11424 4041
+ 51 11363
= 11425 11426
imp 11423 11427
imp 745 11428
+ 11375 3998
= 11430 8
+ 51 11375
+ 11432 4048
= 11433 759
imp 11431 11434
imp 745 11435
all 11436
+ 11388 4008
= 11438 8
+ 51 11388
+ 11440 4056
= 11441 237
imp 11439 11442
imp 764 11443
all 11444
all 11445
+ 11402 104
= 11447 8
+ 51 11402
+ 11449 586
= 11450 237
imp 11448 11451
imp 764 11452
all 11453
all 11454
all 11455
spec 792 11350 793
spec 11456 3983 11457
spec 11446 1 11458
spec 11437 11342 11459
spec 11429 8 11460
mp 745 11461 799
+ 11349 3523
= 11463 11341
+ 11358 3542
= 11465 11362
+ 58 11358
+ 11467 4083
+ 58 11362
= 11468 11469
imp 11466 11470
imp 482 11471
+ 11374 3572
= 11473 8
+ 58 11374
+ 11475 4090
= 11476 537
imp 11474 11477
imp 482 11478
all 11479
+ 11387 3595
= 11481 8
+ 58 11387
+ 11483 4098
= 11484 237
imp 11482 11485
imp 542 11486
all 11487
all 11488
+ 11401 104
= 11490 8
+ 58 11401
+ 11492 586
= 11493 237
imp 11491 11494
imp 542 11495
all 11496
all 11497
all 11498
spec 602 11349 615
spec 11499 3523 11500
spec 11489 54 11501
spec 11480 11341 11502
spec 11472 20 11503
mp 482 11504 621
+ 11348 3522
= 11506 8015
+ 11357 3541
= 11508 8038
+ 51 11357
+ 11510 3734
+ 51 8038
= 11511 11512
imp 11509 11513
imp 745 11514
+ 11373 3571
= 11516 8
+ 51 11373
+ 11518 3743
= 11519 759
imp 11517 11520
imp 745 11521
all 11522
+ 11386 3594
= 11524 8
+ 51 11386
+ 11526 3752
= 11527 237
imp 11525 11528
imp 764 11529
all 11530
all 11531
+ 11400 104
= 11533 8
+ 51 11400
+ 11535 586
= 11536 237
imp 11534 11537
imp 764 11538
all 11539
all 11540
all 11541
spec 792 11348 793
spec 11542 3522 11543
spec 11532 1 11544
spec 11523 8015 11545
spec 11515 104 11546
mp 745 11547 799
+ 11347 3521
= 11549 8014
+ 11356 3540
= 11551 8037
+ 51 11356
+ 11553 3780
= 11554 8232
imp 11552 11555
imp 745 11556
+ 11372 3570
= 11558 8
+ 51 11372
+ 11560 3789
= 11561 759
imp 11559 11562
imp 745 11563
all 11564
+ 11385 3593
= 11566 8
+ 51 11385
+ 11568 3798
= 11569 237
imp 11567 11570
imp 764 11571
all 11572
all 11573
+ 11399 104
= 11575 8
+ 51 11399
+ 11577 586
= 11578 237
imp 11576 11579
imp 764 11580
all 11581
all 11582
all 11583
spec 792 11347 793
spec 11584 3521 11585
spec 11574 1 11586
spec 11565 8014 11587
spec 11557 119 11588
mp 745 11589 799
+ 58 3545
+ 11591 3826
= 11592 8271
imp 5425 11593
imp 482 11594
+ 58 3575
+ 11596 3835
= 11597 537
imp 5431 11598
imp 482 11599
all 11600
+ 58 3598
+ 11602 3844
= 11603 237
imp 5438 11604
imp 542 11605
all 11606
all 11607
+ 58 5238
+ 11609 586
= 11610 237
imp 5446 11611
imp 542 11612
all 11613
all 11614
all 11615
spec 602 3527 615
spec 11616 3520 11617
spec 11608 54 11618
spec 11601 3510 11619
spec 11595 227 11620
mp 482 11621 621
mp 5423 11622 5527
mp 11550 11590 11623
mp 11507 11548 11624
mp 11464 11505 11625
mp 11421 11462 11626
mp 11355 11419 11627
= 11330 11352
+ 465 11360
= 11281 11630
+ 11630 0
= 11282 11632
imp 5006 11633
imp 11631 11634
= 11297 8
= 11298 11
imp 5542 11637
imp 11636 11638
all 11639
s 484
+ 11641 8320
= 11642 8
+ 11642 20
= 11644 11
imp 207 11645
imp 11643 11646
all 11647
all 11648
spec 214 11330 363
spec 11649 450 11650
spec 11640 11352 11651
spec 11635 3985 11652
= 11281 0
+ 446 3529
+ 219 11655
+ 465 11656
+ 51 11657
+ 11658 8339
+ 11657 8338
= 11660 11351
+ 447 3547
+ 446 11662
+ 219 11663
+ 11664 8347
= 11665 11360
+ 51 11664
+ 11667 8350
= 11668 11366
imp 11666 11669
imp 745 11670
+ 448 3577
+ 447 11672
+ 446 11673
+ 11674 8359
= 11675 8
+ 51 11674
+ 11677 8362
= 11678 759
imp 11676 11679
imp 745 11680
all 11681
+ 449 3600
+ 448 11683
+ 447 11684
+ 11685 8372
= 11686 8
+ 51 11685
+ 11688 8375
= 11689 237
imp 11687 11690
imp 764 11691
all 11692
all 11693
+ 451 5240
+ 449 11695
+ 448 11696
+ 11697 104
= 11698 8
+ 51 11697
+ 11700 586
= 11701 237
imp 11699 11702
imp 764 11703
all 11704
all 11705
all 11706
spec 792 11657 793
spec 11707 8338 11708
spec 11694 1 11709
spec 11682 11351 11710
spec 11671 0 11711
mp 745 11712 799
+ 11656 8337
= 11714 11350
+ 11663 8346
= 11716 11359
+ 51 11663
+ 11718 8391
= 11719 11424
imp 11717 11720
imp 745 11721
+ 11673 8358
= 11723 8
+ 51 11673
+ 11725 8398
= 11726 759
imp 11724 11727
imp 745 11728
all 11729
+ 11684 8371
= 11731 8
+ 51 11684
+ 11733 8406
= 11734 237
imp 11732 11735
imp 764 11736
all 11737
all 11738
+ 11696 104
= 11740 8
+ 51 11696
+ 11742 586
= 11743 237
imp 11741 11744
imp 764 11745
all 11746
all 11747
all 11748
spec 792 11656 793
spec 11749 8337 11750
spec 11739 1 11751
spec 11730 11350 11752
spec 11722 8 11753
mp 745 11754 799
+ 11655 8336
= 11756 11349
+ 11662 8345
= 11758 11358
+ 51 11662
+ 11760 8422
= 11761 11467
imp 11759 11762
imp 626 11763
+ 11672 8357
= 11765 8
+ 51 11672
+ 11767 8429
= 11768 537
imp 11766 11769
imp 626 11770
all 11771
+ 11683 8370
= 11773 8
+ 51 11683
+ 11775 8437
= 11776 237
imp 11774 11777
imp 645 11778
all 11779
all 11780
+ 11695 104
= 11782 8
+ 51 11695
+ 11784 659
= 11785 237
imp 11783 11786
imp 645 11787
all 11788
all 11789
all 11790
spec 675 11655 688
spec 11791 8336 11792
spec 11781 54 11793
spec 11772 11349 11794
spec 11764 20 11795
mp 626 11796 694
+ 3529 8335
= 11798 11348
+ 3547 8344
= 11800 11357
+ 51 3547
+ 11802 8453
= 11803 11510
imp 11801 11804
imp 745 11805
+ 3577 8356
= 11807 8
+ 51 3577
+ 11809 8460
= 11810 759
imp 11808 11811
imp 745 11812
all 11813
+ 3600 8369
= 11815 8
+ 51 3600
+ 11817 8468
= 11818 237
imp 11816 11819
imp 764 11820
all 11821
all 11822
+ 51 5240
+ 11824 586
= 11825 237
imp 5368 11826
imp 764 11827
all 11828
all 11829
all 11830
spec 792 3529 793
spec 11831 8335 11832
spec 11823 1 11833
spec 11814 11348 11834
spec 11806 104 11835
mp 745 11836 799
+ 3528 8334
= 11838 11347
+ 3546 8343
= 11840 11356
+ 3781 8484
= 11842 11553
imp 11841 11843
imp 745 11844
+ 3576 8355
= 11846 8
+ 3790 8491
= 11848 759
imp 11847 11849
imp 745 11850
all 11851
+ 3599 8368
= 11853 8
+ 3799 8499
= 11855 237
imp 11854 11856
imp 764 11857
all 11858
all 11859
spec 5415 8334 5416
spec 11860 1 11861
spec 11852 11347 11862
spec 11845 119 11863
mp 745 11864 799
+ 3527 468
= 11866 3527
+ 3545 488
= 11868 3545
+ 3827 8511
= 11870 11591
imp 11869 11871
imp 626 11872
+ 3575 518
= 11874 8
+ 3836 8516
= 11876 537
imp 11875 11877
imp 626 11878
all 11879
+ 3598 548
= 11881 8
+ 3845 8522
= 11883 237
imp 11882 11884
imp 645 11885
all 11886
all 11887
+ 5447 659
= 11889 237
imp 5446 11890
imp 645 11891
all 11892
all 11893
all 11894
spec 675 3527 688
spec 11895 468 11896
spec 11888 54 11897
spec 11880 3527 11898
spec 11873 227 11899
mp 626 11900 694
+ 3873 895
= 11902 3873
imp 1824 11903
imp 482 11904
+ 3882 903
= 11906 537
imp 1830 11907
imp 482 11908
all 11909
+ 3891 912
= 11911 237
imp 1837 11912
imp 542 11913
all 11914
all 11915
spec 5491 467 5492
spec 11916 54 11917
spec 11910 455 11918
spec 11905 226 11919
mp 482 11920 621
mp 1822 11921 1929
mp 11867 11901 11922
mp 11839 11865 11923
mp 11799 11837 11924
mp 11757 11797 11925
mp 11715 11755 11926
mp 11661 11713 11927
= 11329 11658
+ 465 11664
= 11280 11930
+ 11930 0
= 11281 11932
imp 8549 11933
imp 11931 11934
= 11296 8
= 11297 11
imp 8553 11937
imp 11936 11938
all 11939
= 11641 8
+ 11641 20
= 11942 11
imp 207 11943
imp 11941 11944
all 11945
all 11946
spec 214 11329 363
spec 11947 1355 11948
spec 11940 11658 11949
spec 11935 8339 11950
= 11280 0
+ 54 226
+ 54 450
= 11954 0
+ 1557 4705
+ 1556 4704
= 11957 11657
+ 1563 4714
= 11959 11664
+ 1567 4718
= 11961 11667
imp 11960 11962
imp 745 11963
+ 1573 4728
= 11965 8
+ 1577 4732
= 11967 759
imp 11966 11968
imp 745 11969
all 11970
+ 1584 4743
= 11972 8
+ 1588 4747
= 11974 237
imp 11973 11975
imp 764 11976
all 11977
all 11978
spec 1613 4704 1614
spec 11979 1 11980
spec 11971 11657 11981
spec 11964 0 11982
mp 745 11983 799
+ 475 4703
= 11985 11656
+ 500 4713
= 11987 11663
+ 1624 4778
= 11989 11718
imp 11988 11990
imp 745 11991
+ 530 4727
= 11993 8
+ 1632 4786
= 11995 759
imp 11994 11996
imp 745 11997
all 11998
+ 560 4742
= 12000 8
+ 1641 4795
= 12002 237
imp 12001 12003
imp 764 12004
all 12005
all 12006
spec 2976 4703 2977
spec 12007 1 12008
spec 11999 11656 12009
spec 11992 8 12010
mp 745 12011 799
+ 459 4702
= 12013 11655
+ 499 4712
= 12015 11662
+ 701 4823
= 12017 11760
imp 12016 12018
imp 745 12019
+ 529 4726
= 12021 8
+ 710 4831
= 12023 759
imp 12022 12024
imp 745 12025
all 12026
+ 559 4741
= 12028 8
+ 719 4840
= 12030 237
imp 12029 12031
imp 764 12032
all 12033
all 12034
spec 1697 4702 1698
spec 12035 1 12036
spec 12027 11655 12037
spec 12020 20 12038
mp 745 12039 799
+ 749 4868
= 12041 11802
imp 4547 12042
imp 745 12043
+ 757 4876
= 12045 759
imp 4554 12046
imp 745 12047
all 12048
+ 768 4885
= 12050 237
imp 4562 12051
imp 764 12052
all 12053
all 12054
spec 1736 4427 1737
spec 12055 1 12056
spec 12049 3529 12057
spec 12044 104 12058
mp 745 12059 799
mp 4545 12060 4678
mp 12014 12040 12061
mp 11986 12012 12062
mp 11958 11984 12063
= 11954 1941
imp 5001 12065
imp 1940 12066
+ 54 452
= 12068 11
imp 5006 12069
imp 1945 12070
all 12071
spec 1955 226 1956
spec 12072 1557 12073
spec 12067 4705 12074
mp 1938 12075 2058
mp 4997 12076 5190
subst 11955 11956 11658 12064 12077
spec 217 226 363
subst 11952 11953 11658 12078 12079
mp 11929 11951 12080
mp 8548 12081 8931
subst 11654 11659 11352 11928 12082
mp 11629 11653 12083
mp 4275 12084 4417
subst 11346 11353 11344 11628 12085
refl 11331
law 12087
subst 11345 11331 11344 12086 12088
+ 446 3512
+ 445 12090
+ 465 12091
+ 51 12092
+ 12093 8564
+ 12092 8563
= 12095 11343
+ 447 3555
+ 483 12097
+ 219 12098
+ 12099 8569
= 12100 11364
+ 51 12099
+ 12102 8572
= 12103 11368
imp 12101 12104
imp 745 12105
+ 448 6840
+ 513 12107
+ 446 12108
+ 12109 8578
= 12110 8
+ 51 12109
+ 12112 8581
= 12113 759
imp 12111 12114
imp 745 12115
all 12116
+ 449 6855
+ 543 12118
+ 447 12119
+ 12120 8588
= 12121 8
+ 51 12120
+ 12123 8591
= 12124 237
imp 12122 12125
imp 764 12126
all 12127
all 12128
+ 451 6871
+ 572 12130
+ 448 12131
+ 12132 104
= 12133 8
+ 51 12132
+ 12135 586
= 12136 237
imp 12134 12137
imp 764 12138
all 12139
all 12140
all 12141
spec 792 12092 793
spec 12142 8563 12143
spec 12129 1 12144
spec 12117 11343 12145
spec 12106 0 12146
mp 745 12147 799
+ 12091 8562
= 12149 11342
+ 12098 8568
= 12151 11363
+ 51 12098
+ 12153 8623
= 12154 11426
imp 12152 12155
imp 745 12156
+ 12108 8577
= 12158 8
+ 51 12108
+ 12160 8630
= 12161 759
imp 12159 12162
imp 745 12163
all 12164
+ 12119 8587
= 12166 8
+ 51 12119
+ 12168 8638
= 12169 237
imp 12167 12170
imp 764 12171
all 12172
all 12173
+ 12131 104
= 12175 8
+ 51 12131
+ 12177 586
= 12178 237
imp 12176 12179
imp 764 12180
all 12181
all 12182
all 12183
spec 792 12091 793
spec 12184 8562 12185
spec 12174 1 12186
spec 12165 11342 12187
spec 12157 8 12188
mp 745 12189 799
+ 12090 8336
= 12191 11341
+ 12097 8345
= 12193 11362
+ 58 12097
+ 12195 8665
= 12196 11469
imp 12194 12197
imp 482 12198
+ 12107 8357
= 12200 8
+ 58 12107
+ 12202 8672
= 12203 537
imp 12201 12204
imp 482 12205
all 12206
+ 12118 8370
= 12208 8
+ 58 12118
+ 12210 8680
= 12211 237
imp 12209 12212
imp 542 12213
all 12214
all 12215
+ 12130 104
= 12217 8
+ 58 12130
+ 12219 586
= 12220 237
imp 12218 12221
imp 542 12222
all 12223
all 12224
all 12225
spec 602 12090 615
spec 12226 8336 12227
spec 12216 54 12228
spec 12207 11341 12229
spec 12199 20 12230
mp 482 12231 621
+ 3512 8335
= 12233 8015
+ 3555 8344
= 12235 8038
+ 51 3555
+ 12237 8453
= 12238 11512
imp 12236 12239
imp 745 12240
+ 6840 8356
= 12242 8
+ 51 6840
+ 12244 8460
= 12245 759
imp 12243 12246
imp 745 12247
all 12248
+ 6855 8369
= 12250 8
+ 51 6855
+ 12252 8468
= 12253 237
imp 12251 12254
imp 764 12255
all 12256
all 12257
+ 51 6871
+ 12259 586
= 12260 237
imp 6999 12261
imp 764 12262
all 12263
all 12264
all 12265
spec 792 3512 793
spec 12266 8335 12267
spec 12258 1 12268
spec 12249 8015 12269
spec 12241 104 12270
mp 745 12271 799
+ 3511 8334
= 12273 8014
+ 3554 8343
= 12275 8037
+ 3783 8484
= 12277 8232
imp 12276 12278
imp 745 12279
+ 6839 8355
= 12281 8
+ 7024 8491
= 12283 759
imp 12282 12284
imp 745 12285
all 12286
+ 6854 8368
= 12288 8
+ 7032 8499
= 12290 237
imp 12289 12291
imp 764 12292
all 12293
all 12294
spec 7048 8334 7049
spec 12295 1 12296
spec 12287 8014 12297
spec 12280 119 12298
mp 745 12299 799
+ 3829 8511
= 12301 8271
imp 7058 12302
imp 626 12303
+ 7065 8516
= 12305 537
imp 7064 12306
imp 626 12307
all 12308
+ 7073 8522
= 12310 237
imp 7072 12311
imp 645 12312
all 12313
all 12314
+ 7082 659
= 12316 237
imp 7081 12317
imp 645 12318
all 12319
all 12320
all 12321
spec 675 3510 688
spec 12322 468 12323
spec 12315 54 12324
spec 12309 3510 12325
spec 12304 227 12326
mp 626 12327 694
mp 7056 12328 7169
mp 12274 12300 12329
mp 12234 12272 12330
mp 12192 12232 12331
mp 12150 12190 12332
mp 12096 12148 12333
= 11332 12093
+ 465 12099
= 11271 12336
= 226 0
+ 12336 0
= 11339 12339
imp 12338 12340
imp 12337 12341
= 11294 8
+ 11294 450
= 12344 11
imp 5001 12345
imp 12343 12346
all 12347
= 11316 8
+ 11316 20
= 12350 11
imp 207 12351
imp 12349 12352
all 12353
all 12354
spec 214 11332 363
spec 12355 227 12356
spec 12348 12093 12357
spec 12342 8564 12358
= 11271 0
+ 54 11278
+ 54 11270
= 12362 0
+ 446 6141
+ 445 12364
+ 465 12365
+ 51 12366
+ 1557 12367
+ 1556 12366
= 12369 12092
+ 447 6153
+ 483 12371
+ 219 12372
+ 1563 12373
= 12374 12099
+ 51 12373
+ 1567 12376
= 12377 12102
imp 12375 12378
imp 745 12379
+ 448 6168
+ 513 12381
+ 446 12382
+ 1573 12383
= 12384 8
+ 51 12383
+ 1577 12386
= 12387 759
imp 12385 12388
imp 745 12389
all 12390
+ 449 6184
+ 543 12392
+ 447 12393
+ 1584 12394
= 12395 8
+ 51 12394
+ 1588 12397
= 12398 237
imp 12396 12399
imp 764 12400
all 12401
all 12402
spec 1613 12366 1614
spec 12403 1 12404
spec 12391 12092 12405
spec 12380 0 12406
mp 745 12407 799
+ 475 12365
= 12409 12091
+ 500 12372
= 12411 12098
+ 51 12372
+ 1624 12413
= 12414 12153
imp 12412 12415
imp 745 12416
+ 530 12382
= 12418 8
+ 51 12382
+ 1632 12420
= 12421 759
imp 12419 12422
imp 745 12423
all 12424
+ 560 12393
= 12426 8
+ 51 12393
+ 1641 12428
= 12429 237
imp 12427 12430
imp 764 12431
all 12432
all 12433
spec 2976 12365 2977
spec 12434 1 12435
spec 12425 12091 12436
spec 12417 8 12437
mp 745 12438 799
+ 459 12364
= 12440 12090
+ 499 12371
= 12442 12097
+ 58 12371
+ 701 12444
= 12445 12195
imp 12443 12446
imp 626 12447
+ 529 12381
= 12449 8
+ 58 12381
+ 710 12451
= 12452 537
imp 12450 12453
imp 626 12454
all 12455
+ 559 12392
= 12457 8
+ 58 12392
+ 719 12459
= 12460 237
imp 12458 12461
imp 645 12462
all 12463
all 12464
spec 2359 12364 2360
spec 12465 54 12466
spec 12456 12090 12467
spec 12448 20 12468
mp 626 12469 694
+ 51 6153
+ 749 12471
= 12472 12237
imp 7310 12473
imp 745 12474
+ 51 6168
+ 757 12476
= 12477 759
imp 7316 12478
imp 745 12479
all 12480
+ 51 6184
+ 768 12482
= 12483 237
imp 7323 12484
imp 764 12485
all 12486
all 12487
spec 1736 6141 1737
spec 12488 1 12489
spec 12481 3512 12490
spec 12475 104 12491
mp 745 12492 799
mp 7308 12493 7413
mp 12441 12470 12494
mp 12410 12439 12495
mp 12370 12408 12496
= 11278 12367
= 11270 0
= 12362 1941
imp 12499 12500
imp 1940 12501
= 11293 0
+ 54 11293
= 12504 11
imp 12503 12505
imp 1945 12506
all 12507
spec 1955 11278 1956
spec 12508 1557 12509
spec 12502 12367 12510
mp 1938 12511 2058
+ 219 12364
+ 465 12513
+ 51 12514
+ 12515 1049
+ 12514 473
= 12517 12366
+ 446 12371
+ 219 12519
+ 12520 493
= 12521 12373
+ 51 12520
+ 12523 1060
= 12524 12376
imp 12522 12525
imp 745 12526
+ 447 12381
+ 446 12528
+ 12529 523
= 12530 8
+ 51 12529
+ 12532 1070
= 12533 759
imp 12531 12534
imp 745 12535
all 12536
+ 448 12392
+ 447 12538
+ 12539 553
= 12540 8
+ 51 12539
+ 12542 1081
= 12543 237
imp 12541 12544
imp 764 12545
all 12546
all 12547
+ 451 6201
+ 449 12549
+ 448 12550
+ 12551 104
= 12552 8
+ 51 12551
+ 12554 586
= 12555 237
imp 12553 12556
imp 764 12557
all 12558
all 12559
all 12560
spec 792 12514 793
spec 12561 473 12562
spec 12548 1 12563
spec 12537 12366 12564
spec 12527 0 12565
mp 745 12566 799
+ 12513 472
= 12568 12365
+ 12519 492
= 12570 12372
+ 51 12519
+ 12572 629
= 12573 12413
imp 12571 12574
imp 745 12575
+ 12528 522
= 12577 8
+ 51 12528
+ 12579 638
= 12580 759
imp 12578 12581
imp 745 12582
all 12583
+ 12538 552
= 12585 8
+ 51 12538
+ 12587 648
= 12588 237
imp 12586 12589
imp 764 12590
all 12591
all 12592
+ 12550 104
= 12594 8
+ 51 12550
+ 12596 586
= 12597 237
imp 12595 12598
imp 764 12599
all 12600
all 12601
all 12602
spec 792 12513 793
spec 12603 472 12604
spec 12593 1 12605
spec 12584 12365 12606
spec 12576 8 12607
mp 745 12608 799
+ 12364 471
= 12610 12364
+ 12371 491
= 12612 12371
+ 51 12371
+ 12614 700
= 12615 12444
imp 12613 12616
imp 626 12617
+ 12381 521
= 12619 8
+ 51 12381
+ 12621 709
= 12622 537
imp 12620 12623
imp 626 12624
all 12625
+ 12392 551
= 12627 8
+ 51 12392
+ 12629 718
= 12630 237
imp 12628 12631
imp 645 12632
all 12633
all 12634
+ 12549 104
= 12636 8
+ 51 12549
+ 12638 659
= 12639 237
imp 12637 12640
imp 645 12641
all 12642
all 12643
all 12644
spec 675 12364 688
spec 12645 471 12646
spec 12635 54 12647
spec 12626 12364 12648
spec 12618 20 12649
mp 626 12650 694
+ 6141 470
= 12652 6141
+ 6153 490
= 12654 6153
+ 12471 748
= 12656 12471
imp 12655 12657
imp 745 12658
+ 6168 520
= 12660 8
+ 12476 756
= 12662 759
imp 12661 12663
imp 745 12664
all 12665
+ 6184 550
= 12667 8
+ 12482 767
= 12669 237
imp 12668 12670
imp 764 12671
all 12672
all 12673
+ 51 6201
+ 12675 586
= 12676 237
imp 6335 12677
imp 764 12678
all 12679
all 12680
all 12681
spec 792 6141 793
spec 12682 470 12683
spec 12674 1 12684
spec 12666 6141 12685
spec 12659 104 12686
mp 745 12687 799
+ 6140 469
= 12689 6140
+ 6152 489
= 12691 6152
+ 6354 805
= 12693 6354
imp 12692 12694
imp 745 12695
+ 6167 519
= 12697 8
+ 6361 813
= 12699 759
imp 12698 12700
imp 745 12701
all 12702
+ 6183 549
= 12704 8
+ 6369 822
= 12706 237
imp 12705 12707
imp 764 12708
all 12709
all 12710
spec 6385 469 6386
spec 12711 1 12712
spec 12703 6140 12713
spec 12696 119 12714
mp 745 12715 799
+ 6139 468
= 12717 6139
+ 6151 488
= 12719 6151
+ 6396 850
= 12721 6396
imp 12720 12722
imp 745 12723
+ 6166 518
= 12725 8
+ 6403 858
= 12727 759
imp 12726 12728
imp 745 12729
all 12730
+ 6182 548
= 12732 8
+ 6411 867
= 12734 237
imp 12733 12735
imp 764 12736
all 12737
all 12738
spec 6427 468 6428
spec 12739 1 12740
spec 12731 6139 12741
spec 12724 227 12742
mp 745 12743 799
+ 6434 895
= 12745 6434
imp 4214 12746
imp 482 12747
+ 6439 903
= 12749 537
imp 4220 12750
imp 482 12751
all 12752
+ 6445 912
= 12754 237
imp 4227 12755
imp 542 12756
all 12757
all 12758
spec 6459 467 6460
spec 12759 54 12760
spec 12753 3519 12761
spec 12748 226 12762
mp 482 12763 621
mp 4212 12764 4267
mp 12718 12744 12765
mp 12690 12716 12766
mp 12653 12688 12767
mp 12611 12651 12768
mp 12569 12609 12769
mp 12518 12567 12770
= 11277 12515
+ 465 12520
= 11269 12773
+ 12773 0
= 11270 12775
imp 1946 12776
imp 12774 12777
= 11292 8
= 11293 11
imp 2602 12780
imp 12779 12781
all 12782
= 11314 8
+ 11314 20
= 12785 11
imp 207 12786
imp 12784 12787
all 12788
all 12789
spec 214 11277 363
spec 12790 20 12791
spec 12783 12515 12792
spec 12778 1049 12793
= 11269 0
+ 3985 4705
+ 3984 4704
= 12797 12514
+ 3990 4714
= 12799 12520
+ 3993 4718
= 12801 12523
imp 12800 12802
imp 745 12803
+ 3999 4728
= 12805 8
+ 4002 4732
= 12807 759
imp 12806 12808
imp 745 12809
all 12810
+ 4009 4743
= 12812 8
+ 4012 4747
= 12814 237
imp 12813 12815
imp 764 12816
all 12817
all 12818
spec 4030 4704 4031
spec 12819 1 12820
spec 12811 12514 12821
spec 12804 0 12822
mp 745 12823 799
+ 3983 4703
= 12825 12513
+ 3989 4713
= 12827 12519
+ 4041 4778
= 12829 12572
imp 12828 12830
imp 745 12831
+ 3998 4727
= 12833 8
+ 4048 4786
= 12835 759
imp 12834 12836
imp 745 12837
all 12838
+ 4008 4742
= 12840 8
+ 4056 4795
= 12842 237
imp 12841 12843
imp 764 12844
all 12845
all 12846
spec 4072 4703 4073
spec 12847 1 12848
spec 12839 12513 12849
spec 12832 8 12850
mp 745 12851 799
+ 3523 4702
= 12853 12364
+ 3542 4712
= 12855 12371
+ 4083 4823
= 12857 12614
imp 12856 12858
imp 745 12859
+ 3572 4726
= 12861 8
+ 4090 4831
= 12863 759
imp 12862 12864
imp 745 12865
all 12866
+ 3595 4741
= 12868 8
+ 4098 4840
= 12870 237
imp 12869 12871
imp 764 12872
all 12873
all 12874
+ 4105 586
= 12876 237
imp 3715 12877
imp 764 12878
all 12879
all 12880
all 12881
spec 792 3523 793
spec 12882 4702 12883
spec 12875 1 12884
spec 12867 12364 12885
spec 12860 20 12886
mp 745 12887 799
+ 3734 4868
= 12889 12471
imp 7521 12890
imp 745 12891
+ 3743 4876
= 12893 759
imp 7527 12894
imp 745 12895
all 12896
+ 3752 4885
= 12898 237
imp 7534 12899
imp 764 12900
all 12901
all 12902
spec 4148 4427 4149
spec 12903 1 12904
spec 12897 6141 12905
spec 12892 104 12906
mp 745 12907 799
mp 7519 12908 7624
mp 12854 12888 12909
mp 12826 12852 12910
mp 12798 12824 12911
= 11269 4278
imp 5001 12913
imp 4277 12914
= 11292 11
imp 5006 12916
imp 4282 12917
all 12918
spec 4293 226 4294
spec 12919 3985 12920
spec 12915 4705 12921
mp 4275 12922 4417
mp 4997 12923 5190
subst 12795 12796 12515 12912 12924
mp 12772 12794 12925
mp 1342 12926 1500
subst 12499 12516 12367 12771 12927
mp 12498 12512 12928
subst 12363 12368 12093 12497 12929
spec 217 11278 363
subst 12360 12361 12093 12930 12931
mp 12335 12359 12932
mp 8816 12933 8928
subst 11340 12094 11344 12334 12934
subst 11340 11344 11331 12089 12935
mp 11337 11338 12936
intro 12937
mp 11291 11335 12938
+ 11281 0
= 12940 11269
imp 12941 86
all 12942
imp 12943 86
+ 11297 0
= 12945 11292
imp 12946 86
all 12947
imp 12948 86
+ 11292 8
= 11303 12950
imp 12951 86
all 12952
imp 12953 86
imp 7826 12954
imp 12949 12955
+ 11642 0
= 12957 11314
imp 12958 86
all 12959
imp 12960 86
+ 11644 0
+ 11314 8
= 12962 12963
imp 12964 86
all 12965
imp 12966 86
imp 100 12967
imp 12961 12968
all 12969
s 514
+ 12971 10203
+ 12972 0
= 12973 104
imp 12974 86
all 12975
imp 12976 86
+ 12972 20
+ 12978 0
= 12979 127
imp 12980 86
all 12981
imp 12982 86
imp 100 12983
imp 12977 12984
all 12985
all 12986
spec 136 11330 363
spec 12987 11277 12988
spec 12970 450 12989
spec 12956 20 12990
+ 11280 0
= 12992 452
imp 12993 86
all 12994
imp 12995 86
+ 11296 0
= 12997 484
imp 12998 86
all 12999
imp 13000 86
= 12945 11191
imp 13002 86
all 13003
imp 13004 86
imp 10241 13005
imp 13001 13006
+ 11641 0
= 13008 514
imp 13009 86
all 13010
imp 13011 86
+ 11942 0
= 13013 11204
imp 13014 86
all 13015
imp 13016 86
imp 100 13017
imp 13012 13018
all 13019
+ 12971 0
= 13021 104
imp 13022 86
all 13023
imp 13024 86
+ 12971 20
+ 13026 0
= 13027 127
imp 13028 86
all 13029
imp 13030 86
imp 100 13031
imp 13025 13032
all 13033
all 13034
spec 136 11329 363
spec 13035 450 13036
spec 13020 1355 13037
spec 13007 226 13038
mp 12996 13039 363
mp 10228 13040 10294
mp 12944 12991 13041
mp 11263 13042 363
mp 11287 12939 13043
mp 11276 11279 13044
intro 13045
mp 11264 11268 13046
mp 3233 11259 13047
mp 362 3229 13048
intro 13049
= 281 484
imp 13051 86
all 13052
imp 13053 86
+ 119 226
= 8829 13055
= 20 13055
imp 3276 13057
+ 3287 104
+ 227 450
= 13059 13060
imp 13061 86
all 13062
imp 13063 86
imp 13064 86
imp 13054 13065
imp 13066 86
imp 3282 13067
imp 13068 86
imp 13058 13069
imp 13070 86
= 8 13055
imp 3276 13072
= 3288 13060
imp 13074 86
all 13075
imp 13076 86
imp 13077 86
imp 3286 13078
imp 13079 86
imp 3282 13080
imp 13081 86
imp 13073 13082
imp 13083 86
= 20 13060
imp 3321 13085
= 281 514
imp 13087 86
all 13088
imp 13089 86
+ 3332 104
+ 226 452
= 13091 13092
imp 13093 86
all 13094
imp 13095 86
imp 13096 86
imp 13090 13097
imp 13098 86
imp 3327 13099
imp 13100 86
imp 13086 13101
imp 13102 86
= 0 13060
imp 3321 13104
= 3352 13092
imp 13106 86
all 13107
imp 13108 86
imp 13109 86
imp 3351 13110
imp 13111 86
imp 3327 13112
imp 13113 86
imp 13105 13114
imp 13115 86
imp 13116 207
imp 13103 13117
= 514 1
= 8 13092
imp 13119 13120
= 216 544
imp 13122 86
all 13123
imp 13124 86
= 152 544
imp 13126 86
all 13127
imp 13128 86
* 544 0
+ 13130 20
+ 450 484
= 13131 13132
imp 13133 86
all 13134
imp 13135 86
imp 13136 86
imp 13129 13137
imp 13138 86
imp 13125 13139
imp 13140 86
imp 13121 13141
imp 13142 86
= 0 13092
imp 13119 13144
= 10 544
imp 13146 86
all 13147
imp 13148 86
+ 13130 8
= 13150 13132
imp 13151 86
all 13152
imp 13153 86
imp 13154 86
imp 13149 13155
imp 13156 86
imp 13125 13157
imp 13158 86
imp 13145 13159
imp 13160 86
imp 13161 96
imp 13143 13162
all 13163
= 8 13132
imp 313 13165
+ 452 514
= 325 13167
imp 13168 86
all 13169
imp 13170 86
imp 13171 86
imp 323 13172
imp 13173 86
imp 319 13174
imp 13175 86
imp 13166 13176
imp 13177 86
= 0 13132
imp 313 13179
= 343 13167
imp 13181 86
all 13182
imp 13183 86
imp 13184 86
imp 342 13185
imp 13186 86
imp 319 13187
imp 13188 86
imp 13180 13189
imp 13190 86
imp 13191 96
imp 13178 13192
all 13193
all 13194
spec 359 13055 363
spec 13195 452 13196
spec 13164 8 13197
spec 13118 20 13198
mp 13084 13199 363
mp 13071 13200 363
intro 13201
+ 13060 0
= 13203 104
imp 13204 86
all 13205
imp 13206 86
= 105 13060
imp 13208 86
all 13209
imp 13210 86
spec 3419 13055 3420
s 13060
+ 13213 0
= 13214 104
imp 13215 86
all 13216
imp 13217 86
imp 13218 86
s 13092
+ 13220 0
= 13221 8
imp 13222 86
all 13223
imp 13224 86
imp 13225 86
= 11 13092
imp 13227 86
all 13228
imp 13229 86
imp 13226 13230
spec 250 13055 363
spec 13231 20 13232
+ 13060 104
s 13234
+ 13235 0
= 13236 13234
imp 13237 86
all 13238
imp 13239 86
+ 13055 20
spec 164 13241 363
+ 484 104
+ 13243 13213
+ 13244 0
= 13245 13234
imp 13246 86
all 13247
imp 13248 86
= 13236 13244
imp 13250 86
all 13251
imp 13252 86
+ 13092 119
s 13254
+ 13255 0
+ 514 119
+ 13257 13220
= 13256 13258
imp 13259 86
all 13260
imp 13261 86
+ 13258 0
= 13263 8
imp 13264 86
all 13265
imp 13266 86
= 13256 8
imp 13268 86
all 13269
imp 13270 86
imp 13267 13271
imp 13262 13272
+ 13132 227
s 13274
+ 13275 0
= 13276 20
imp 13277 86
all 13278
imp 13279 86
= 13276 8
imp 13281 86
all 13282
imp 13283 86
imp 100 13284
imp 13280 13285
all 13286
s 13055
+ 8829 13288
s 13241
spec 117 13290 363
spec 13287 13289 13291
spec 13273 13241 13292
+ 13290 452
= 13294 13289
spec 13251 452 363
+ 13235 484
= 13297 0
+ 3537 54
+ 451 13299
+ 572 13300
+ 448 13301
+ 513 13302
+ 446 13303
+ 445 13304
+ 465 13305
+ 51 13306
= 0 13244
= 13244 0
+ 3537 1
+ 451 13310
+ 449 13311
+ 448 13312
+ 447 13313
+ 446 13314
+ 445 13315
+ 465 13316
+ 51 13317
+ 513 3528
+ 446 13319
+ 219 13320
+ 465 13321
+ 51 13322
+ 13318 13323
+ 13317 13322
= 13325 13306
+ 3567 1
+ 453 13327
+ 451 13328
+ 449 13329
+ 448 13330
+ 447 13331
+ 483 13332
+ 219 13333
+ 543 3546
+ 447 13335
+ 446 13336
+ 219 13337
+ 13334 13338
+ 3567 54
+ 453 13340
+ 3508 13341
+ 449 13342
+ 543 13343
+ 447 13344
+ 483 13345
+ 219 13346
= 13339 13347
+ 51 13334
+ 51 13338
+ 13349 13350
+ 51 13347
= 13351 13352
imp 13348 13353
imp 745 13354
+ 3590 1
+ 485 13356
+ 453 13357
+ 451 13358
+ 449 13359
+ 448 13360
+ 513 13361
+ 446 13362
+ 572 3576
+ 448 13364
+ 447 13365
+ 446 13366
+ 13363 13367
= 13368 8
+ 51 13363
+ 51 13367
+ 13370 13371
= 13372 759
imp 13369 13373
imp 745 13374
all 13375
+ 3614 1
+ 515 13377
+ 485 13378
+ 453 13379
+ 451 13380
+ 449 13381
+ 543 13382
+ 447 13383
+ 3508 3599
+ 449 13385
+ 448 13386
+ 447 13387
+ 13384 13388
= 13389 8
+ 51 13384
+ 51 13388
+ 13391 13392
= 13393 237
imp 13390 13394
imp 764 13395
all 13396
all 13397
* 54 573
+ 13399 1
+ 545 13400
+ 515 13401
+ 485 13402
+ 453 13403
+ 451 13404
+ 572 13405
+ 448 13406
+ 13407 104
= 13408 8
+ 51 13407
+ 13410 586
= 13411 237
imp 13409 13412
imp 764 13413
all 13414
all 13415
all 13416
spec 792 13317 793
spec 13417 13322 13418
spec 13398 1 13419
spec 13376 13306 13420
spec 13355 0 13421
mp 745 13422 799
+ 13316 13321
= 13424 13305
+ 13333 13337
= 13426 13346
+ 51 13333
+ 51 13337
+ 13428 13429
+ 51 13346
= 13430 13431
imp 13427 13432
imp 745 13433
+ 13362 13366
= 13435 8
+ 51 13362
+ 51 13366
+ 13437 13438
= 13439 759
imp 13436 13440
imp 745 13441
all 13442
+ 13383 13387
= 13444 8
+ 51 13383
+ 51 13387
+ 13446 13447
= 13448 237
imp 13445 13449
imp 764 13450
all 13451
all 13452
+ 13406 104
= 13454 8
+ 51 13406
+ 13456 586
= 13457 237
imp 13455 13458
imp 764 13459
all 13460
all 13461
all 13462
spec 792 13316 793
spec 13463 13321 13464
spec 13453 1 13465
spec 13443 13305 13466
spec 13434 8 13467
mp 745 13468 799
+ 13315 13320
= 13470 13304
+ 13332 13336
= 13472 13345
+ 58 13332
+ 51 13336
+ 13474 13475
+ 58 13345
= 13476 13477
imp 13473 13478
imp 482 13479
+ 13361 13365
= 13481 8
+ 58 13361
+ 51 13365
+ 13483 13484
= 13485 537
imp 13482 13486
imp 482 13487
all 13488
+ 13382 13386
= 13490 8
+ 58 13382
+ 51 13386
+ 13492 13493
= 13494 237
imp 13491 13495
imp 542 13496
all 13497
all 13498
+ 13405 104
= 13500 8
+ 58 13405
+ 13502 586
= 13503 237
imp 13501 13504
imp 542 13505
all 13506
all 13507
all 13508
spec 602 13315 615
spec 13509 13320 13510
spec 13499 54 13511
spec 13489 13304 13512
spec 13480 20 13513
mp 482 13514 621
+ 13314 13319
= 13516 13303
+ 13331 13335
= 13518 13344
+ 51 13331
+ 51 13335
+ 13520 13521
+ 51 13344
= 13522 13523
imp 13519 13524
imp 745 13525
+ 13360 13364
= 13527 8
+ 51 13360
+ 51 13364
+ 13529 13530
= 13531 759
imp 13528 13532
imp 745 13533
all 13534
+ 13381 13385
= 13536 8
+ 51 13381
+ 51 13385
+ 13538 13539
= 13540 237
imp 13537 13541
imp 764 13542
all 13543
all 13544
+ 13404 104
= 13546 8
+ 51 13404
+ 13548 586
= 13549 237
imp 13547 13550
imp 764 13551
all 13552
all 13553
all 13554
spec 792 13314 793
spec 13555 13319 13556
spec 13545 1 13557
spec 13535 13303 13558
spec 13526 104 13559
mp 745 13560 799
+ 13313 3528
= 13562 13302
+ 13330 3546
= 13564 13343
+ 51 13330
+ 58 3546
+ 13566 13567
+ 58 13343
= 13568 13569
imp 13565 13570
imp 626 13571
+ 13359 3576
= 13573 8
+ 51 13359
+ 58 3576
+ 13575 13576
= 13577 537
imp 13574 13578
imp 626 13579
all 13580
+ 13380 3599
= 13582 8
+ 51 13380
+ 58 3599
+ 13584 13585
= 13586 237
imp 13583 13587
imp 645 13588
all 13589
all 13590
+ 13403 104
= 13592 8
+ 51 13403
+ 13594 659
= 13595 237
imp 13593 13596
imp 645 13597
all 13598
all 13599
all 13600
spec 675 13313 688
spec 13601 3528 13602
spec 13591 54 13603
spec 13581 13302 13604
spec 13572 119 13605
mp 626 13606 694
+ 13312 3527
= 13608 13301
+ 13329 3545
= 13610 13342
+ 51 13329
+ 13612 3827
+ 51 13342
= 13613 13614
imp 13611 13615
imp 745 13616
+ 13358 3575
= 13618 8
+ 51 13358
+ 13620 3836
= 13621 759
imp 13619 13622
imp 745 13623
all 13624
+ 13379 3598
= 13626 8
+ 51 13379
+ 13628 3845
= 13629 237
imp 13627 13630
imp 764 13631
all 13632
all 13633
+ 13402 104
= 13635 8
+ 51 13402
+ 13637 586
= 13638 237
imp 13636 13639
imp 764 13640
all 13641
all 13642
all 13643
spec 792 13312 793
spec 13644 3527 13645
spec 13634 1 13646
spec 13625 13301 13647
spec 13617 227 13648
mp 745 13649 799
+ 13311 455
= 13651 13300
+ 13328 495
= 13653 13341
+ 51 13328
+ 13655 3873
+ 58 13341
= 13656 13657
imp 13654 13658
imp 626 13659
+ 13357 525
= 13661 8
+ 51 13357
+ 13663 3882
= 13664 537
imp 13662 13665
imp 626 13666
all 13667
+ 13378 555
= 13669 8
+ 51 13378
+ 13671 3891
= 13672 237
imp 13670 13673
imp 645 13674
all 13675
all 13676
+ 13401 104
= 13678 8
+ 51 13401
+ 13680 659
= 13681 237
imp 13679 13682
imp 645 13683
all 13684
all 13685
all 13686
spec 675 13311 688
spec 13687 455 13688
spec 13677 54 13689
spec 13668 13300 13690
spec 13660 226 13691
mp 626 13692 694
+ 13310 454
= 13694 13299
+ 13327 494
= 13696 13340
+ 51 13327
+ 13698 941
+ 51 13340
= 13699 13700
imp 13697 13701
imp 745 13702
+ 13356 524
= 13704 8
+ 51 13356
+ 13706 949
= 13707 759
imp 13705 13708
imp 745 13709
all 13710
+ 13377 554
= 13712 8
+ 51 13377
+ 13714 958
= 13715 237
imp 13713 13716
imp 764 13717
all 13718
all 13719
+ 13400 104
= 13721 8
+ 51 13400
+ 13723 586
= 13724 237
imp 13722 13725
imp 764 13726
all 13727
all 13728
all 13729
spec 792 13310 793
spec 13730 454 13731
spec 13720 1 13732
spec 13711 13299 13733
spec 13703 450 13734
mp 745 13735 799
+ 58 1
+ 13737 982
+ 58 54
= 13738 13739
imp 626 13740
imp 482 13741
= 13738 537
imp 987 13743
imp 482 13744
all 13745
= 13738 237
imp 987 13747
imp 542 13748
all 13749
all 13750
+ 13737 586
= 13752 237
imp 998 13753
imp 542 13754
all 13755
all 13756
all 13757
spec 602 1 615
spec 13758 54 13759
spec 13751 54 13760
spec 13746 54 13761
spec 13742 452 13762
mp 482 13763 621
mp 626 13764 694
mp 13695 13736 13765
mp 13652 13693 13766
mp 13609 13650 13767
mp 13563 13607 13768
mp 13517 13561 13769
mp 13471 13515 13770
mp 13425 13469 13771
mp 13326 13423 13772
= 13288 13323
= 8829 13318
+ 465 13334
= 13243 13776
= 13213 0
+ 13776 0
= 13244 13779
imp 13778 13780
imp 13777 13781
= 13257 8
= 13220 0
= 13258 11
imp 13784 13785
imp 13783 13786
all 13787
+ 544 227
= 13789 8
+ 13789 20
= 13791 11
imp 207 13792
imp 13790 13793
all 13794
all 13795
spec 214 8829 363
spec 13796 13288 13797
spec 13788 13318 13798
spec 13782 13323 13799
= 13243 0
+ 219 13315
+ 465 13802
+ 51 13803
+ 13804 1049
+ 13803 473
= 13806 13317
+ 446 13332
+ 219 13808
+ 13809 493
= 13810 13334
+ 51 13809
+ 13812 1060
= 13813 13349
imp 13811 13814
imp 745 13815
+ 447 13361
+ 446 13817
+ 13818 523
= 13819 8
+ 51 13818
+ 13821 1070
= 13822 759
imp 13820 13823
imp 745 13824
all 13825
+ 448 13382
+ 447 13827
+ 13828 553
= 13829 8
+ 51 13828
+ 13831 1081
= 13832 237
imp 13830 13833
imp 764 13834
all 13835
all 13836
+ 449 13405
+ 448 13838
+ 13839 104
= 13840 8
+ 51 13839
+ 13842 586
= 13843 237
imp 13841 13844
imp 764 13845
all 13846
all 13847
all 13848
spec 792 13803 793
spec 13849 473 13850
spec 13837 1 13851
spec 13826 13317 13852
spec 13816 0 13853
mp 745 13854 799
+ 13802 472
= 13856 13316
+ 13808 492
= 13858 13333
+ 51 13808
+ 13860 629
= 13861 13428
imp 13859 13862
imp 745 13863
+ 13817 522
= 13865 8
+ 51 13817
+ 13867 638
= 13868 759
imp 13866 13869
imp 745 13870
all 13871
+ 13827 552
= 13873 8
+ 51 13827
+ 13875 648
= 13876 237
imp 13874 13877
imp 764 13878
all 13879
all 13880
+ 13838 104
= 13882 8
+ 51 13838
+ 13884 586
= 13885 237
imp 13883 13886
imp 764 13887
all 13888
all 13889
all 13890
spec 792 13802 793
spec 13891 472 13892
spec 13881 1 13893
spec 13872 13316 13894
spec 13864 8 13895
mp 745 13896 799
+ 13315 471
= 13898 13315
+ 13332 491
= 13900 13332
+ 51 13332
+ 13902 700
= 13903 13474
imp 13901 13904
imp 626 13905
+ 13361 521
= 13907 8
+ 51 13361
+ 13909 709
= 13910 537
imp 13908 13911
imp 626 13912
all 13913
+ 13382 551
= 13915 8
+ 51 13382
+ 13917 718
= 13918 237
imp 13916 13919
imp 645 13920
all 13921
all 13922
+ 51 13405
+ 13924 659
= 13925 237
imp 13501 13926
imp 645 13927
all 13928
all 13929
all 13930
spec 675 13315 688
spec 13931 471 13932
spec 13923 54 13933
spec 13914 13315 13934
spec 13906 20 13935
mp 626 13936 694
+ 13314 470
= 13938 13314
+ 13331 490
= 13940 13331
+ 13520 748
= 13942 13520
imp 13941 13943
imp 745 13944
+ 13360 520
= 13946 8
+ 13529 756
= 13948 759
imp 13947 13949
imp 745 13950
all 13951
+ 13381 550
= 13953 8
+ 13538 767
= 13955 237
imp 13954 13956
imp 764 13957
all 13958
all 13959
spec 13555 470 13556
spec 13960 1 13961
spec 13952 13314 13962
spec 13945 104 13963
mp 745 13964 799
+ 13313 469
= 13966 13313
+ 13330 489
= 13968 13330
+ 13566 805
= 13970 13566
imp 13969 13971
imp 745 13972
+ 13359 519
= 13974 8
+ 13575 813
= 13976 759
imp 13975 13977
imp 745 13978
all 13979
+ 13380 549
= 13981 8
+ 13584 822
= 13983 237
imp 13982 13984
imp 764 13985
all 13986
all 13987
+ 13594 586
= 13989 237
imp 13593 13990
imp 764 13991
all 13992
all 13993
all 13994
spec 792 13313 793
spec 13995 469 13996
spec 13988 1 13997
spec 13980 13313 13998
spec 13973 119 13999
mp 745 14000 799
+ 13312 468
= 14002 13312
+ 13329 488
= 14004 13329
+ 13612 850
= 14006 13612
imp 14005 14007
imp 745 14008
+ 13358 518
= 14010 8
+ 13620 858
= 14012 759
imp 14011 14013
imp 745 14014
all 14015
+ 13379 548
= 14017 8
+ 13628 867
= 14019 237
imp 14018 14020
imp 764 14021
all 14022
all 14023
spec 13644 468 13645
spec 14024 1 14025
spec 14016 13312 14026
spec 14009 227 14027
mp 745 14028 799
+ 13311 467
= 14030 13311
+ 13328 487
= 14032 13328
+ 13655 895
= 14034 13655
imp 14033 14035
imp 745 14036
+ 13357 517
= 14038 8
+ 13663 903
= 14040 759
imp 14039 14041
imp 745 14042
all 14043
+ 13378 547
= 14045 8
+ 13671 912
= 14047 237
imp 14046 14048
imp 764 14049
all 14050
all 14051
+ 13680 586
= 14053 237
imp 13679 14054
imp 764 14055
all 14056
all 14057
all 14058
spec 792 13311 793
spec 14059 467 14060
spec 14052 1 14061
spec 14044 13311 14062
spec 14037 226 14063
mp 745 14064 799
+ 13310 466
= 14066 13310
+ 13327 486
= 14068 13327
+ 13698 940
= 14070 13698
imp 14069 14071
imp 745 14072
+ 13356 516
= 14074 8
+ 13706 948
= 14076 759
imp 14075 14077
imp 745 14078
all 14079
+ 13377 546
= 14081 8
+ 13714 957
= 14083 237
imp 14082 14084
imp 764 14085
all 14086
all 14087
spec 13730 466 13731
spec 14088 1 14089
spec 14080 13310 14090
spec 14073 450 14091
mp 745 14092 799
+ 13737 981
= 14094 13737
imp 745 14095
imp 482 14096
= 14094 537
imp 1317 14098
imp 482 14099
all 14100
= 14094 237
imp 1317 14102
imp 542 14103
all 14104
all 14105
spec 13758 1 13759
spec 14106 54 14107
spec 14101 1 14108
spec 14097 452 14109
mp 482 14110 621
mp 745 14111 799
mp 14067 14093 14112
mp 14031 14065 14113
mp 14003 14029 14114
mp 13967 14001 14115
mp 13939 13965 14116
mp 13899 13937 14117
mp 13857 13897 14118
mp 13807 13855 14119
= 452 13804
+ 465 13809
= 484 14122
+ 14122 0
= 13243 14124
imp 1946 14125
imp 14123 14126
= 13257 11
imp 2602 14128
imp 4287 14129
all 14130
= 544 8
= 10268 11
imp 207 14133
imp 14132 14134
all 14135
all 14136
spec 214 452 363
spec 14137 20 14138
spec 14131 13804 14139
spec 14127 1049 14140
= 0 14122
= 14122 0
+ 1 452
spec 6 452 363
+ 1 13803
+ 1 13809
= 14147 5
= 13809 0
+ 1 13802
+ 1 13808
= 14151 5
= 13808 0
+ 1 13315
+ 1 13332
= 14155 5
= 13332 0
+ 1 13314
+ 1 13331
= 14159 5
= 13331 0
+ 1 13313
+ 1 13330
= 14163 5
= 13330 0
+ 1 13312
+ 1 13329
= 14167 5
= 13329 0
+ 1 13311
+ 1 13328
= 14171 5
= 13328 0
+ 1 13310
+ 1 13327
= 14175 5
= 13327 0
+ 452 1
add0 452
law 14179
= 13327 2
spec 59 452 363
refl 13310
law 14183
subst 14181 3537 452 14182 14184
subst 14177 14178 452 14180 14185
refl 14174
law 14187
subst 14176 13310 452 14186 14188
+ 0 13327
= 13328 14190
refl 13311
law 14192
subst 14191 451 1 1417 14193
subst 14173 14174 14144 14189 14194
subst 14173 14144 452 14145 14195
refl 14170
law 14197
subst 14172 13311 452 14196 14198
+ 0 13328
= 13329 14200
refl 13312
law 14202
subst 14201 449 1 1428 14203
subst 14169 14170 14144 14199 14204
subst 14169 14144 452 14145 14205
refl 14166
law 14207
subst 14168 13312 452 14206 14208
+ 0 13329
= 13330 14210
refl 13313
law 14212
subst 14211 448 1 1439 14213
subst 14165 14166 14144 14209 14214
subst 14165 14144 452 14145 14215
refl 14162
law 14217
subst 14164 13313 452 14216 14218
+ 0 13330
= 13331 14220
refl 13314
law 14222
subst 14221 447 1 1450 14223
subst 14161 14162 14144 14219 14224
subst 14161 14144 452 14145 14225
refl 14158
law 14227
subst 14160 13314 452 14226 14228
+ 0 13331
= 13332 14230
refl 13315
law 14232
subst 14231 446 1 1461 14233
subst 14157 14158 14144 14229 14234
subst 14157 14144 452 14145 14235
refl 14154
law 14237
subst 14156 13315 452 14236 14238
+ 0 13332
= 13808 14240
refl 13802
law 14242
subst 14241 219 1 1522 14243
subst 14153 14154 14144 14239 14244
subst 14153 14144 452 14145 14245
refl 14150
law 14247
subst 14152 13802 452 14246 14248
+ 0 13808
= 13809 14250
refl 13803
law 14252
subst 14251 465 1 1483 14253
subst 14149 14150 14144 14249 14254
subst 14149 14144 452 14145 14255
refl 14146
law 14257
subst 14148 13803 452 14256 14258
+ 0 13809
= 14122 14260
refl 13804
law 14262
subst 14261 51 1 1494 14263
subst 14143 14146 14144 14259 14264
subst 14143 14144 452 14145 14265
subst 14142 13804 452 14266 14263
mp 14121 14141 14267
mp 1342 14268 1500
subst 13801 13805 13318 14120 14269
mp 13775 13800 14270
+ 54 13055
+ 54 13060
= 14273 0
+ 513 4426
+ 446 14275
+ 219 14276
+ 465 14277
+ 51 14278
+ 1557 14279
+ 1556 14278
= 14281 13322
+ 543 4436
+ 447 14283
+ 446 14284
+ 219 14285
+ 1563 14286
= 14287 13338
+ 51 14286
+ 1567 14289
= 14290 13350
imp 14288 14291
imp 745 14292
+ 572 4449
+ 448 14294
+ 447 14295
+ 446 14296
+ 1573 14297
= 14298 8
+ 51 14297
+ 1577 14300
= 14301 759
imp 14299 14302
imp 745 14303
all 14304
+ 3508 4463
+ 449 14306
+ 448 14307
+ 447 14308
+ 1584 14309
= 14310 8
+ 51 14309
+ 1588 14312
= 14313 237
imp 14311 14314
imp 764 14315
all 14316
all 14317
spec 1613 14278 1614
spec 14318 1 14319
spec 14305 13322 14320
spec 14293 0 14321
mp 745 14322 799
+ 475 14277
= 14324 13321
+ 500 14285
= 14326 13337
+ 51 14285
+ 1624 14328
= 14329 13429
imp 14327 14330
imp 745 14331
+ 530 14296
= 14333 8
+ 51 14296
+ 1632 14335
= 14336 759
imp 14334 14337
imp 745 14338
all 14339
+ 560 14308
= 14341 8
+ 51 14308
+ 1641 14343
= 14344 237
imp 14342 14345
imp 764 14346
all 14347
all 14348
spec 2976 14277 2977
spec 14349 1 14350
spec 14340 13321 14351
spec 14332 8 14352
mp 745 14353 799
+ 459 14276
= 14355 13320
+ 499 14284
= 14357 13336
+ 51 14284
+ 701 14359
= 14360 13475
imp 14358 14361
imp 745 14362
+ 529 14295
= 14364 8
+ 51 14295
+ 710 14366
= 14367 759
imp 14365 14368
imp 745 14369
all 14370
+ 559 14307
= 14372 8
+ 51 14307
+ 719 14374
= 14375 237
imp 14373 14376
imp 764 14377
all 14378
all 14379
spec 1697 14276 1698
spec 14380 1 14381
spec 14371 13320 14382
spec 14363 20 14383
mp 745 14384 799
+ 458 14275
= 14386 13319
+ 498 14283
= 14388 13335
+ 51 14283
+ 749 14390
= 14391 13521
imp 14389 14392
imp 745 14393
+ 528 14294
= 14395 8
+ 51 14294
+ 757 14397
= 14398 759
imp 14396 14399
imp 745 14400
all 14401
+ 558 14306
= 14403 8
+ 51 14306
+ 768 14405
= 14406 237
imp 14404 14407
imp 764 14408
all 14409
all 14410
spec 1736 14275 1737
spec 14411 1 14412
spec 14402 13319 14413
spec 14394 104 14414
mp 745 14415 799
+ 58 4436
+ 806 14417
= 14418 13567
imp 4586 14419
imp 626 14420
+ 58 4449
+ 814 14422
= 14423 537
imp 4593 14424
imp 626 14425
all 14426
+ 58 4463
+ 823 14428
= 14429 237
imp 4601 14430
imp 645 14431
all 14432
all 14433
+ 1768 659
= 14435 237
imp 1767 14436
imp 645 14437
all 14438
all 14439
all 14440
spec 675 457 688
spec 14441 4426 14442
spec 14434 54 14443
spec 14427 3528 14444
spec 14421 119 14445
mp 626 14446 694
mp 4584 14447 4677
mp 14387 14416 14448
mp 14356 14385 14449
mp 14325 14354 14450
mp 14282 14323 14451
= 13055 14279
= 13060 0
= 14273 1941
imp 14454 14455
imp 1940 14456
= 13092 0
+ 54 13092
= 14459 11
imp 14458 14460
imp 1945 14461
all 14462
spec 1955 13055 1956
spec 14463 1557 14464
spec 14457 14279 14465
mp 1938 14466 2058
+ 513 469
+ 446 14468
+ 219 14469
+ 465 14470
+ 51 14471
+ 14472 4705
+ 14471 4704
= 14474 14278
+ 543 489
+ 447 14476
+ 446 14477
+ 219 14478
+ 14479 4714
= 14480 14286
+ 51 14479
+ 14482 4718
= 14483 14289
imp 14481 14484
imp 745 14485
+ 572 519
+ 448 14487
+ 447 14488
+ 446 14489
+ 14490 4728
= 14491 8
+ 51 14490
+ 14493 4732
= 14494 759
imp 14492 14495
imp 745 14496
all 14497
+ 3508 549
+ 449 14499
+ 448 14500
+ 447 14501
+ 14502 4743
= 14503 8
+ 51 14502
+ 14505 4747
= 14506 237
imp 14504 14507
imp 764 14508
all 14509
all 14510
+ 3537 578
+ 451 14512
+ 449 14513
+ 448 14514
+ 14515 104
= 14516 8
+ 51 14515
+ 14518 586
= 14519 237
imp 14517 14520
imp 764 14521
all 14522
all 14523
all 14524
spec 792 14471 793
spec 14525 4704 14526
spec 14511 1 14527
spec 14498 14278 14528
spec 14486 0 14529
mp 745 14530 799
+ 14470 4703
= 14532 14277
+ 14478 4713
= 14534 14285
+ 51 14478
+ 14536 4778
= 14537 14328
imp 14535 14538
imp 745 14539
+ 14489 4727
= 14541 8
+ 51 14489
+ 14543 4786
= 14544 759
imp 14542 14545
imp 745 14546
all 14547
+ 14501 4742
= 14549 8
+ 51 14501
+ 14551 4795
= 14552 237
imp 14550 14553
imp 764 14554
all 14555
all 14556
+ 14514 104
= 14558 8
+ 51 14514
+ 14560 586
= 14561 237
imp 14559 14562
imp 764 14563
all 14564
all 14565
all 14566
spec 792 14470 793
spec 14567 4703 14568
spec 14557 1 14569
spec 14548 14277 14570
spec 14540 8 14571
mp 745 14572 799
+ 14469 4702
= 14574 14276
+ 14477 4712
= 14576 14284
+ 51 14477
+ 14578 4823
= 14579 14359
imp 14577 14580
imp 745 14581
+ 14488 4726
= 14583 8
+ 51 14488
+ 14585 4831
= 14586 759
imp 14584 14587
imp 745 14588
all 14589
+ 14500 4741
= 14591 8
+ 51 14500
+ 14593 4840
= 14594 237
imp 14592 14595
imp 764 14596
all 14597
all 14598
+ 14513 104
= 14600 8
+ 51 14513
+ 14602 586
= 14603 237
imp 14601 14604
imp 764 14605
all 14606
all 14607
all 14608
spec 792 14469 793
spec 14609 4702 14610
spec 14599 1 14611
spec 14590 14276 14612
spec 14582 20 14613
mp 745 14614 799
+ 14468 4427
= 14616 14275
+ 14476 4437
= 14618 14283
+ 51 14476
+ 14620 4868
= 14621 14390
imp 14619 14622
imp 745 14623
+ 14487 4450
= 14625 8
+ 51 14487
+ 14627 4876
= 14628 759
imp 14626 14629
imp 745 14630
all 14631
+ 14499 4464
= 14633 8
+ 51 14499
+ 14635 4885
= 14636 237
imp 14634 14637
imp 764 14638
all 14639
all 14640
+ 14512 104
= 14642 8
+ 51 14512
+ 14644 586
= 14645 237
imp 14643 14646
imp 764 14647
all 14648
all 14649
all 14650
spec 792 14468 793
spec 14651 4427 14652
spec 14641 1 14653
spec 14632 14275 14654
spec 14624 104 14655
mp 745 14656 799
+ 58 489
+ 14658 4587
= 14659 14417
imp 4909 14660
imp 482 14661
+ 58 519
+ 14663 4594
= 14664 537
imp 4915 14665
imp 482 14666
all 14667
+ 58 549
+ 14669 4602
= 14670 237
imp 4922 14671
imp 542 14672
all 14673
all 14674
+ 58 578
+ 14676 586
= 14677 237
imp 831 14678
imp 542 14679
all 14680
all 14681
all 14682
spec 602 469 615
spec 14683 4426 14684
spec 14675 54 14685
spec 14668 4426 14686
spec 14662 119 14687
mp 482 14688 621
mp 4907 14689 4991
mp 14617 14657 14690
mp 14575 14615 14691
mp 14533 14573 14692
mp 14475 14531 14693
= 119 14472
+ 465 14479
= 227 14696
+ 14696 0
= 13060 14698
imp 5001 14699
imp 14697 14700
= 13092 11
imp 5006 14702
imp 5011 14703
all 14704
= 3234 11
imp 207 14706
imp 8823 14707
all 14708
all 14709
spec 214 119 363
spec 14710 226 14711
spec 14705 14472 14712
spec 14701 4705 14713
= 0 14696
= 14696 0
+ 1 119
spec 6 119 363
+ 1 14471
+ 1 14479
= 14720 5
= 14479 0
+ 1 14470
+ 1 14478
= 14724 5
= 14478 0
+ 1 14469
+ 1 14477
= 14728 5
= 14477 0
+ 1 14468
+ 1 14476
= 14732 5
= 14476 0
+ 119 1
add0 119
law 14736
+ 119 469
+ 227 489
= 14739 2735
refl 14738
law 14741
subst 14740 469 1 1444 14742
= 14476 1448
spec 59 119 363
refl 14468
law 14746
subst 14744 513 119 14745 14747
subst 14734 14738 14735 14743 14748
subst 14734 14735 119 14737 14749
refl 14731
law 14751
subst 14733 14468 119 14750 14752
+ 0 14476
= 14477 14754
refl 14469
law 14756
subst 14755 446 1 1461 14757
subst 14730 14731 14717 14753 14758
subst 14730 14717 119 14718 14759
refl 14727
law 14761
subst 14729 14469 119 14760 14762
+ 0 14477
= 14478 14764
refl 14470
law 14766
subst 14765 219 1 1522 14767
subst 14726 14727 14717 14763 14768
subst 14726 14717 119 14718 14769
refl 14723
law 14771
subst 14725 14470 119 14770 14772
+ 0 14478
= 14479 14774
refl 14471
law 14776
subst 14775 465 1 1483 14777
subst 14722 14723 14717 14773 14778
subst 14722 14717 119 14718 14779
refl 14719
law 14781
subst 14721 14471 119 14780 14782
+ 0 14479
= 14696 14784
refl 14472
law 14786
subst 14785 51 1 1494 14787
subst 14716 14719 14717 14783 14788
subst 14716 14717 119 14718 14789
subst 14715 14472 119 14790 14787
mp 14695 14714 14791
mp 4997 14792 5190
subst 14454 14473 14279 14694 14793
mp 14453 14467 14794
subst 14274 14280 13323 14452 14795
spec 217 13055 363
subst 13778 14272 13323 14796 14797
mp 13774 14271 14798
subst 13309 13324 13307 13773 14799
refl 13289
law 14801
subst 13308 13289 13307 14800 14802
+ 445 13320
+ 465 14804
+ 51 14805
+ 14806 13804
+ 14805 13803
= 14808 13306
+ 483 13336
+ 219 14810
+ 14811 13809
= 14812 13347
+ 51 14811
+ 14814 13812
= 14815 13352
imp 14813 14816
imp 745 14817
+ 513 13365
+ 446 14819
+ 14820 13818
= 14821 8
+ 51 14820
+ 14823 13821
= 14824 759
imp 14822 14825
imp 745 14826
all 14827
+ 543 13386
+ 447 14829
+ 14830 13828
= 14831 8
+ 51 14830
+ 14833 13831
= 14834 237
imp 14832 14835
imp 764 14836
all 14837
all 14838
+ 3537 5239
+ 451 14840
+ 572 14841
+ 448 14842
+ 14843 104
= 14844 8
+ 51 14843
+ 14846 586
= 14847 237
imp 14845 14848
imp 764 14849
all 14850
all 14851
all 14852
spec 792 14805 793
spec 14853 13803 14854
spec 14839 1 14855
spec 14828 13306 14856
spec 14818 0 14857
mp 745 14858 799
+ 14804 13802
= 14860 13305
+ 14810 13808
= 14862 13346
+ 51 14810
+ 14864 13860
= 14865 13431
imp 14863 14866
imp 745 14867
+ 14819 13817
= 14869 8
+ 51 14819
+ 14871 13867
= 14872 759
imp 14870 14873
imp 745 14874
all 14875
+ 14829 13827
= 14877 8
+ 51 14829
+ 14879 13875
= 14880 237
imp 14878 14881
imp 764 14882
all 14883
all 14884
+ 14842 104
= 14886 8
+ 51 14842
+ 14888 586
= 14889 237
imp 14887 14890
imp 764 14891
all 14892
all 14893
all 14894
spec 792 14804 793
spec 14895 13802 14896
spec 14885 1 14897
spec 14876 13305 14898
spec 14868 8 14899
mp 745 14900 799
+ 13320 13315
= 14902 13304
+ 13336 13332
= 14904 13345
+ 58 13336
+ 14906 13902
= 14907 13477
imp 14905 14908
imp 482 14909
+ 13365 13361
= 14911 8
+ 58 13365
+ 14913 13909
= 14914 537
imp 14912 14915
imp 482 14916
all 14917
+ 13386 13382
= 14919 8
+ 58 13386
+ 14921 13917
= 14922 237
imp 14920 14923
imp 542 14924
all 14925
all 14926
+ 14841 104
= 14928 8
+ 58 14841
+ 14930 586
= 14931 237
imp 14929 14932
imp 542 14933
all 14934
all 14935
all 14936
spec 602 13320 615
spec 14937 13315 14938
spec 14927 54 14939
spec 14918 13304 14940
spec 14910 20 14941
mp 482 14942 621
+ 13319 13314
= 14944 13303
+ 13335 13331
= 14946 13344
+ 13521 13520
= 14948 13523
imp 14947 14949
imp 745 14950
+ 13364 13360
= 14952 8
+ 13530 13529
= 14954 759
imp 14953 14955
imp 745 14956
all 14957
+ 13385 13381
= 14959 8
+ 13539 13538
= 14961 237
imp 14960 14962
imp 764 14963
all 14964
all 14965
+ 14840 104
= 14967 8
+ 51 14840
+ 14969 586
= 14970 237
imp 14968 14971
imp 764 14972
all 14973
all 14974
all 14975
spec 792 13319 793
spec 14976 13314 14977
spec 14966 1 14978
spec 14958 13303 14979
spec 14951 104 14980
mp 745 14981 799
+ 3528 13313
= 14983 13302
+ 3546 13330
= 14985 13343
+ 13567 13566
= 14987 13569
imp 14986 14988
imp 482 14989
+ 3576 13359
= 14991 8
+ 13576 13575
= 14993 537
imp 14992 14994
imp 482 14995
all 14996
+ 3599 13380
= 14998 8
+ 13585 13584
= 15000 237
imp 14999 15001
imp 542 15002
all 15003
all 15004
+ 58 5239
+ 15006 586
= 15007 237
imp 5407 15008
imp 542 15009
all 15010
all 15011
all 15012
spec 602 3528 615
spec 15013 13313 15014
spec 15005 54 15015
spec 14997 13302 15016
spec 14990 119 15017
mp 482 15018 621
+ 3527 13312
= 15020 13301
+ 3545 13329
= 15022 13342
+ 3827 13612
= 15024 13614
imp 15023 15025
imp 745 15026
+ 3575 13358
= 15028 8
+ 3836 13620
= 15030 759
imp 15029 15031
imp 745 15032
all 15033
+ 3598 13379
= 15035 8
+ 3845 13628
= 15037 237
imp 15036 15038
imp 764 15039
all 15040
all 15041
spec 5454 13312 5455
spec 15042 1 15043
spec 15034 13301 15044
spec 15027 227 15045
mp 745 15046 799
+ 455 13311
= 15048 13300
+ 495 13328
= 15050 13341
+ 3873 13655
= 15052 13657
imp 15051 15053
imp 482 15054
+ 525 13357
= 15056 8
+ 3882 13663
= 15058 537
imp 15057 15059
imp 482 15060
all 15061
+ 555 13378
= 15063 8
+ 3891 13671
= 15065 237
imp 15064 15066
imp 542 15067
all 15068
all 15069
spec 5491 13311 5492
spec 15070 54 15071
spec 15062 13300 15072
spec 15055 226 15073
mp 482 15074 621
+ 454 13310
= 15076 13299
+ 494 13327
= 15078 13340
+ 941 13698
= 15080 13700
imp 15079 15081
imp 745 15082
+ 524 13356
= 15084 8
+ 949 13706
= 15086 759
imp 15085 15087
imp 745 15088
all 15089
+ 554 13377
= 15091 8
+ 958 13714
= 15093 237
imp 15092 15094
imp 764 15095
all 15096
all 15097
spec 1892 13310 1893
spec 15098 1 15099
spec 15090 13299 15100
spec 15083 450 15101
mp 745 15102 799
+ 982 13737
= 15104 13739
imp 482 15105
imp 626 15106
= 15104 537
imp 1903 15108
imp 626 15109
all 15110
= 15104 237
imp 1903 15112
imp 645 15113
all 15114
all 15115
+ 982 659
= 15117 237
imp 1914 15118
imp 645 15119
all 15120
all 15121
all 15122
spec 675 54 688
spec 15123 1 15124
spec 15116 54 15125
spec 15111 54 15126
spec 15107 452 15127
mp 626 15128 694
mp 482 15129 621
mp 15077 15103 15130
mp 15049 15075 15131
mp 15021 15047 15132
mp 14984 15019 15133
mp 14945 14982 15134
mp 14903 14943 15135
mp 14861 14901 15136
mp 14809 14859 15137
= 13290 14806
+ 465 14811
= 13235 15140
+ 15140 0
= 13297 15142
imp 5542 15143
imp 15141 15144
= 13255 8
= 514 0
+ 13255 514
= 15148 11
imp 15147 15149
imp 15146 15150
all 15151
= 13275 8
+ 13275 20
= 15154 11
imp 207 15155
imp 15153 15156
all 15157
all 15158
spec 214 13290 363
spec 15159 452 15160
spec 15152 14806 15161
spec 15145 13804 15162
= 13235 0
+ 54 13241
+ 54 13234
= 15166 0
+ 445 14276
+ 465 15168
+ 51 15169
+ 1557 15170
+ 1556 15169
= 15172 14805
+ 483 14284
+ 219 15174
+ 1563 15175
= 15176 14811
+ 51 15175
+ 1567 15178
= 15179 14814
imp 15177 15180
imp 745 15181
+ 513 14295
+ 446 15183
+ 1573 15184
= 15185 8
+ 51 15184
+ 1577 15187
= 15188 759
imp 15186 15189
imp 745 15190
all 15191
+ 543 14307
+ 447 15193
+ 1584 15194
= 15195 8
+ 51 15194
+ 1588 15197
= 15198 237
imp 15196 15199
imp 764 15200
all 15201
all 15202
spec 1613 15169 1614
spec 15203 1 15204
spec 15192 14805 15205
spec 15182 0 15206
mp 745 15207 799
+ 475 15168
= 15209 14804
+ 500 15174
= 15211 14810
+ 51 15174
+ 1624 15213
= 15214 14864
imp 15212 15215
imp 745 15216
+ 530 15183
= 15218 8
+ 51 15183
+ 1632 15220
= 15221 759
imp 15219 15222
imp 745 15223
all 15224
+ 560 15193
= 15226 8
+ 51 15193
+ 1641 15228
= 15229 237
imp 15227 15230
imp 764 15231
all 15232
all 15233
spec 2976 15168 2977
spec 15234 1 15235
spec 15225 14804 15236
spec 15217 8 15237
mp 745 15238 799
+ 58 14284
+ 701 15240
= 15241 14906
imp 14358 15242
imp 626 15243
+ 58 14295
+ 710 15245
= 15246 537
imp 14365 15247
imp 626 15248
all 15249
+ 58 14307
+ 719 15251
= 15252 237
imp 14373 15253
imp 645 15254
all 15255
all 15256
spec 2359 14276 2360
spec 15257 54 15258
spec 15250 13320 15259
spec 15244 20 15260
mp 626 15261 694
mp 14356 15262 14449
mp 15210 15239 15263
mp 15173 15208 15264
= 13241 15170
= 13234 0
= 15166 1941
imp 15267 15268
imp 1940 15269
= 13254 0
+ 54 13254
= 15272 11
imp 15271 15273
imp 1945 15274
all 15275
spec 1955 13241 1956
spec 15276 1557 15277
spec 15270 15170 15278
mp 1938 15279 2058
+ 14279 1049
+ 14278 473
= 15282 15169
+ 14286 493
= 15284 15175
+ 14289 1060
= 15286 15178
imp 15285 15287
imp 745 15288
+ 14297 523
= 15290 8
+ 14300 1070
= 15292 759
imp 15291 15293
imp 745 15294
all 15295
+ 14309 553
= 15297 8
+ 14312 1081
= 15299 237
imp 15298 15300
imp 764 15301
all 15302
all 15303
+ 3537 5701
+ 451 15305
+ 449 15306
+ 448 15307
+ 15308 104
= 15309 8
+ 51 15308
+ 15311 586
= 15312 237
imp 15310 15313
imp 764 15314
all 15315
all 15316
all 15317
spec 792 14278 793
spec 15318 473 15319
spec 15304 1 15320
spec 15296 15169 15321
spec 15289 0 15322
mp 745 15323 799
+ 14277 472
= 15325 15168
+ 14285 492
= 15327 15174
+ 14328 629
= 15329 15213
imp 15328 15330
imp 745 15331
+ 14296 522
= 15333 8
+ 14335 638
= 15335 759
imp 15334 15336
imp 745 15337
all 15338
+ 14308 552
= 15340 8
+ 14343 648
= 15342 237
imp 15341 15343
imp 764 15344
all 15345
all 15346
+ 15307 104
= 15348 8
+ 51 15307
+ 15350 586
= 15351 237
imp 15349 15352
imp 764 15353
all 15354
all 15355
all 15356
spec 792 14277 793
spec 15357 472 15358
spec 15347 1 15359
spec 15339 15168 15360
spec 15332 8 15361
mp 745 15362 799
+ 14276 471
= 15364 14276
+ 14284 491
= 15366 14284
+ 14359 700
= 15368 15240
imp 15367 15369
imp 626 15370
+ 14295 521
= 15372 8
+ 14366 709
= 15374 537
imp 15373 15375
imp 626 15376
all 15377
+ 14307 551
= 15379 8
+ 14374 718
= 15381 237
imp 15380 15382
imp 645 15383
all 15384
all 15385
+ 15306 104
= 15387 8
+ 51 15306
+ 15389 659
= 15390 237
imp 15388 15391
imp 645 15392
all 15393
all 15394
all 15395
spec 675 14276 688
spec 15396 471 15397
spec 15386 54 15398
spec 15378 14276 15399
spec 15371 20 15400
mp 626 15401 694
+ 14275 470
= 15403 14275
+ 14283 490
= 15405 14283
+ 14390 748
= 15407 14390
imp 15406 15408
imp 745 15409
+ 14294 520
= 15411 8
+ 14397 756
= 15413 759
imp 15412 15414
imp 745 15415
all 15416
+ 14306 550
= 15418 8
+ 14405 767
= 15420 237
imp 15419 15421
imp 764 15422
all 15423
all 15424
+ 15305 104
= 15426 8
+ 51 15305
+ 15428 586
= 15429 237
imp 15427 15430
imp 764 15431
all 15432
all 15433
all 15434
spec 792 14275 793
spec 15435 470 15436
spec 15425 1 15437
spec 15417 14275 15438
spec 15410 104 15439
mp 745 15440 799
+ 14417 805
= 15442 14417
imp 5842 15443
imp 482 15444
+ 14422 813
= 15446 537
imp 5848 15447
imp 482 15448
all 15449
+ 14428 822
= 15451 237
imp 5855 15452
imp 542 15453
all 15454
all 15455
+ 58 5701
+ 15457 586
= 15458 237
imp 5863 15459
imp 542 15460
all 15461
all 15462
all 15463
spec 602 4426 615
spec 15464 469 15465
spec 15456 54 15466
spec 15450 4426 15467
spec 15445 119 15468
mp 482 15469 621
mp 5840 15470 5947
mp 15404 15441 15471
mp 15365 15402 15472
mp 15326 15363 15473
mp 15283 15324 15474
+ 465 14286
= 13060 15476
+ 15476 0
= 13234 15478
imp 1946 15479
imp 15477 15480
= 13092 8
= 13254 11
imp 2602 15483
imp 15482 15484
all 15485
= 13132 8
+ 13132 20
= 15488 11
imp 207 15489
imp 15487 15490
all 15491
all 15492
spec 214 13055 363
spec 15493 20 15494
spec 15486 14279 15495
spec 15481 1049 15496
mp 14453 15497 14794
mp 1342 15498 1500
subst 15267 15281 15170 15475 15499
mp 15266 15280 15500
subst 15167 15171 14806 15265 15501
spec 217 13241 363
subst 15164 15165 14806 15502 15503
mp 15139 15163 15504
mp 14121 15505 14267
subst 13298 14807 13307 15138 15506
subst 13298 13307 13289 14803 15507
mp 13295 13296 15508
intro 15509
mp 13253 13293 15510
+ 13243 0
= 15512 13060
imp 15513 86
all 15514
imp 15515 86
+ 13257 0
= 15517 13092
imp 15518 86
all 15519
imp 15520 86
+ 13092 8
= 13263 15522
imp 15523 86
all 15524
imp 15525 86
imp 13225 15526
imp 15521 15527
+ 13789 0
= 15529 13132
imp 15530 86
all 15531
imp 15532 86
+ 13791 0
+ 13132 8
= 15534 15535
imp 15536 86
all 15537
imp 15538 86
imp 100 15539
imp 15533 15540
all 15541
+ 573 226
+ 15543 0
= 15544 104
imp 15545 86
all 15546
imp 15547 86
+ 15543 20
+ 15549 0
= 15550 127
imp 15551 86
all 15552
imp 15553 86
imp 100 15554
imp 15548 15555
all 15556
all 15557
spec 136 8829 363
spec 15558 13055 15559
spec 15542 13288 15560
spec 15528 20 15561
= 15517 8
imp 15563 86
all 15564
imp 15565 86
imp 13801 15566
spec 102 8829 363
spec 15567 13055 15568
mp 13056 15569 363
mp 15516 15562 15570
mp 13218 15571 363
mp 13249 15511 15572
mp 13240 13242 15573
intro 15574
mp 13219 13233 15575
mp 13211 13212 15576
= 281 13060
imp 15578 86
all 15579
imp 15580 86
imp 15581 86
spec 6065 13055 6066
+ 13243 1
+ 15584 13060
s 15585
+ 15586 0
= 15587 15585
imp 15588 86
all 15589
imp 15590 86
+ 8829 1
+ 15592 13055
spec 164 15593 363
+ 13060 484
+ 15595 280
+ 15596 0
= 15597 15585
imp 15598 86
all 15599
imp 15600 86
= 15587 15596
imp 15602 86
all 15603
imp 15604 86
+ 13257 1
+ 15606 13092
s 15607
+ 15608 0
+ 13092 514
+ 15610 258
= 15609 15611
imp 15612 86
all 15613
imp 15614 86
+ 15611 0
= 15616 8
imp 15617 86
all 15618
imp 15619 86
= 15609 8
imp 15621 86
all 15622
imp 15623 86
imp 15620 15624
imp 15615 15625
+ 13789 1
+ 15627 13132
s 15628
+ 15629 0
= 15630 20
imp 15631 86
all 15632
imp 15633 86
= 15630 8
imp 15635 86
all 15636
imp 15637 86
imp 100 15638
imp 15634 15639
all 15640
+ 13055 452
+ 15642 151
s 15593
spec 117 15644 363
spec 15641 15643 15645
spec 15626 15593 15646
+ 15644 1
= 15648 15643
spec 15603 1 363
+ 15586 1
= 15651 0
= 0 15596
= 15596 0
+ 572 13311
+ 448 15655
+ 513 15656
+ 446 15657
+ 219 15658
+ 465 15659
+ 51 15660
+ 15661 6147
+ 15660 6146
= 15663 13306
+ 3508 13328
+ 449 15665
+ 543 15666
+ 447 15667
+ 446 15668
+ 219 15669
+ 15670 6157
= 15671 13347
+ 51 15670
+ 15673 6161
= 15674 13352
imp 15672 15675
imp 745 15676
+ 3537 13357
+ 451 15678
+ 572 15679
+ 448 15680
+ 447 15681
+ 446 15682
+ 15683 6172
= 15684 8
+ 51 15683
+ 15686 6176
= 15687 759
imp 15685 15688
imp 745 15689
all 15690
+ 3567 13378
+ 453 15692
+ 3508 15693
+ 449 15694
+ 448 15695
+ 447 15696
+ 15697 6188
= 15698 8
+ 51 15697
+ 15700 6192
= 15701 237
imp 15699 15702
imp 764 15703
all 15704
all 15705
+ 3590 13401
+ 485 15707
+ 3537 15708
+ 451 15709
+ 449 15710
+ 448 15711
+ 15712 104
= 15713 8
+ 51 15712
+ 15715 586
= 15716 237
imp 15714 15717
imp 764 15718
all 15719
all 15720
all 15721
spec 792 15660 793
spec 15722 6146 15723
spec 15706 1 15724
spec 15691 13306 15725
spec 15677 0 15726
mp 745 15727 799
+ 15659 460
= 15729 13305
+ 15669 503
= 15731 13346
+ 51 15669
+ 15733 6226
= 15734 13431
imp 15732 15735
imp 745 15736
+ 15682 2116
= 15738 8
+ 51 15682
+ 15740 6234
= 15741 759
imp 15739 15742
imp 745 15743
all 15744
+ 15696 2127
= 15746 8
+ 51 15696
+ 15748 6243
= 15749 237
imp 15747 15750
imp 764 15751
all 15752
all 15753
+ 15711 104
= 15755 8
+ 51 15711
+ 15757 586
= 15758 237
imp 15756 15759
imp 764 15760
all 15761
all 15762
all 15763
spec 792 15659 793
spec 15764 460 15765
spec 15754 1 15766
spec 15745 13305 15767
spec 15737 8 15768
mp 745 15769 799
+ 15658 459
= 15771 13304
+ 15668 499
= 15773 13345
+ 51 15668
+ 15775 703
= 15776 13477
imp 15774 15777
imp 626 15778
+ 15681 529
= 15780 8
+ 51 15681
+ 15782 2202
= 15783 537
imp 15781 15784
imp 626 15785
all 15786
+ 15695 559
= 15788 8
+ 51 15695
+ 15790 2208
= 15791 237
imp 15789 15792
imp 645 15793
all 15794
all 15795
+ 15710 104
= 15797 8
+ 51 15710
+ 15799 659
= 15800 237
imp 15798 15801
imp 645 15802
all 15803
all 15804
all 15805
spec 675 15658 688
spec 15806 459 15807
spec 15796 54 15808
spec 15787 13304 15809
spec 15779 20 15810
mp 626 15811 694
+ 15657 458
= 15813 13303
+ 15667 498
= 15815 13344
+ 51 15667
+ 15817 749
= 15818 13523
imp 15816 15819
imp 745 15820
+ 15680 528
= 15822 8
+ 51 15680
+ 15824 757
= 15825 759
imp 15823 15826
imp 745 15827
all 15828
+ 15694 558
= 15830 8
+ 51 15694
+ 15832 768
= 15833 237
imp 15831 15834
imp 764 15835
all 15836
all 15837
+ 15709 104
= 15839 8
+ 51 15709
+ 15841 586
= 15842 237
imp 15840 15843
imp 764 15844
all 15845
all 15846
all 15847
spec 792 15657 793
spec 15848 458 15849
spec 15838 1 15850
spec 15829 13303 15851
spec 15821 104 15852
mp 745 15853 799
+ 15656 457
= 15855 13302
+ 15666 497
= 15857 13343
+ 58 15666
+ 15859 806
= 15860 13569
imp 15858 15861
imp 482 15862
+ 15679 527
= 15864 8
+ 58 15679
+ 15866 814
= 15867 537
imp 15865 15868
imp 482 15869
all 15870
+ 15693 557
= 15872 8
+ 58 15693
+ 15874 823
= 15875 237
imp 15873 15876
imp 542 15877
all 15878
all 15879
+ 15708 104
= 15881 8
+ 58 15708
+ 15883 586
= 15884 237
imp 15882 15885
imp 542 15886
all 15887
all 15888
all 15889
spec 602 15656 615
spec 15890 457 15891
spec 15880 54 15892
spec 15871 13302 15893
spec 15863 119 15894
mp 482 15895 621
+ 15655 456
= 15897 13301
+ 15665 496
= 15899 13342
+ 51 15665
+ 15901 851
= 15902 13614
imp 15900 15903
imp 745 15904
+ 15678 526
= 15906 8
+ 51 15678
+ 15908 859
= 15909 759
imp 15907 15910
imp 745 15911
all 15912
+ 15692 556
= 15914 8
+ 51 15692
+ 15916 868
= 15917 237
imp 15915 15918
imp 764 15919
all 15920
all 15921
+ 15707 104
= 15923 8
+ 51 15707
+ 15925 586
= 15926 237
imp 15924 15927
imp 764 15928
all 15929
all 15930
all 15931
spec 792 15655 793
spec 15932 456 15933
spec 15922 1 15934
spec 15913 13301 15935
spec 15905 227 15936
mp 745 15937 799
+ 58 13328
+ 15939 896
= 15940 13657
imp 13654 15941
imp 482 15942
+ 58 13357
+ 15944 904
= 15945 537
imp 13662 15946
imp 482 15947
all 15948
+ 58 13378
+ 15950 913
= 15951 237
imp 13670 15952
imp 542 15953
all 15954
all 15955
+ 58 13401
+ 15957 586
= 15958 237
imp 13679 15959
imp 542 15960
all 15961
all 15962
all 15963
spec 602 13311 615
spec 15964 455 15965
spec 15956 54 15966
spec 15949 13300 15967
spec 15943 226 15968
mp 482 15969 621
mp 13652 15970 13766
mp 15898 15938 15971
mp 15856 15896 15972
mp 15814 15854 15973
mp 15772 15812 15974
mp 15730 15770 15975
mp 15664 15728 15976
= 15642 15661
+ 465 15670
= 15595 15979
+ 15979 0
= 15596 15981
imp 1031 15982
imp 15980 15983
= 15610 8
= 15611 11
imp 6482 15986
imp 15985 15987
all 15988
+ 13132 544
= 15990 8
+ 15990 20
= 15992 11
imp 207 15993
imp 15991 15994
all 15995
all 15996
spec 214 15642 363
spec 15997 151 15998
spec 15989 15661 15999
spec 15984 6147 16000
= 15595 0
+ 14279 13804
+ 14278 13803
= 16004 15660
+ 14286 13809
= 16006 15670
+ 14289 13812
= 16008 15673
imp 16007 16009
imp 745 16010
+ 14297 13818
= 16012 8
+ 14300 13821
= 16014 759
imp 16013 16015
imp 745 16016
all 16017
+ 14309 13828
= 16019 8
+ 14312 13831
= 16021 237
imp 16020 16022
imp 764 16023
all 16024
all 16025
spec 15318 13803 15319
spec 16026 1 16027
spec 16018 15660 16028
spec 16011 0 16029
mp 745 16030 799
+ 14277 13802
= 16032 15659
+ 14285 13808
= 16034 15669
+ 14328 13860
= 16036 15733
imp 16035 16037
imp 745 16038
+ 14296 13817
= 16040 8
+ 14335 13867
= 16042 759
imp 16041 16043
imp 745 16044
all 16045
+ 14308 13827
= 16047 8
+ 14343 13875
= 16049 237
imp 16048 16050
imp 764 16051
all 16052
all 16053
spec 15357 13802 15358
spec 16054 1 16055
spec 16046 15659 16056
spec 16039 8 16057
mp 745 16058 799
+ 14276 13315
= 16060 15658
+ 14284 13332
= 16062 15668
+ 14359 13902
= 16064 15775
imp 16063 16065
imp 745 16066
+ 14295 13361
= 16068 8
+ 14366 13909
= 16070 759
imp 16069 16071
imp 745 16072
all 16073
+ 14307 13382
= 16075 8
+ 14374 13917
= 16077 237
imp 16076 16078
imp 764 16079
all 16080
all 16081
+ 15389 586
= 16083 237
imp 15388 16084
imp 764 16085
all 16086
all 16087
all 16088
spec 792 14276 793
spec 16089 13315 16090
spec 16082 1 16091
spec 16074 15658 16092
spec 16067 20 16093
mp 745 16094 799
+ 14275 13314
= 16096 15657
+ 14283 13331
= 16098 15667
+ 14390 13520
= 16100 15817
imp 16099 16101
imp 745 16102
+ 14294 13360
= 16104 8
+ 14397 13529
= 16106 759
imp 16105 16107
imp 745 16108
all 16109
+ 14306 13381
= 16111 8
+ 14405 13538
= 16113 237
imp 16112 16114
imp 764 16115
all 16116
all 16117
spec 15435 13314 15436
spec 16118 1 16119
spec 16110 15657 16120
spec 16103 104 16121
mp 745 16122 799
+ 4426 13313
= 16124 15656
+ 4436 13330
= 16126 15666
+ 14417 13566
= 16128 15859
imp 16127 16129
imp 482 16130
+ 4449 13359
= 16132 8
+ 14422 13575
= 16134 537
imp 16133 16135
imp 482 16136
all 16137
+ 4463 13380
= 16139 8
+ 14428 13584
= 16141 237
imp 16140 16142
imp 542 16143
all 16144
all 16145
spec 15464 13313 15465
spec 16146 54 16147
spec 16138 15656 16148
spec 16131 119 16149
mp 482 16150 621
+ 4425 13312
= 16152 15655
+ 4435 13329
= 16154 15665
+ 4618 13612
= 16156 15901
imp 16155 16157
imp 745 16158
+ 4448 13358
= 16160 8
+ 4625 13620
= 16162 759
imp 16161 16163
imp 745 16164
all 16165
+ 4462 13379
= 16167 8
+ 4633 13628
= 16169 237
imp 16168 16170
imp 764 16171
all 16172
all 16173
spec 5910 13312 5911
spec 16174 1 16175
spec 16166 15655 16176
spec 16159 227 16177
mp 745 16178 799
+ 467 13311
= 16180 13311
+ 487 13328
= 16182 13328
+ 4645 13655
= 16184 15939
imp 16183 16185
imp 482 16186
+ 517 13357
= 16188 8
+ 4650 13663
= 16190 537
imp 16189 16191
imp 482 16192
all 16193
+ 547 13378
= 16195 8
+ 4656 13671
= 16197 237
imp 16196 16198
imp 542 16199
all 16200
all 16201
spec 5939 13311 5940
spec 16202 54 16203
spec 16194 13311 16204
spec 16187 226 16205
mp 482 16206 621
+ 466 13310
= 16208 13310
+ 486 13327
= 16210 13327
+ 940 13698
= 16212 13698
imp 16211 16213
imp 745 16214
+ 516 13356
= 16216 8
+ 948 13706
= 16218 759
imp 16217 16219
imp 745 16220
all 16221
+ 546 13377
= 16223 8
+ 957 13714
= 16225 237
imp 16224 16226
imp 764 16227
all 16228
all 16229
spec 974 13310 975
spec 16230 1 16231
spec 16222 13310 16232
spec 16215 450 16233
mp 745 16234 799
+ 981 13737
= 16236 13737
imp 745 16237
imp 626 16238
= 16236 537
imp 1317 16240
imp 626 16241
all 16242
= 16236 237
imp 1317 16244
imp 645 16245
all 16246
all 16247
+ 981 659
= 16249 237
imp 998 16250
imp 645 16251
all 16252
all 16253
all 16254
spec 675 1 688
spec 16255 1 16256
spec 16248 54 16257
spec 16243 1 16258
spec 16239 452 16259
mp 626 16260 694
mp 745 16261 799
mp 16209 16235 16262
mp 16181 16207 16263
mp 16153 16179 16264
mp 16125 16151 16265
mp 16097 16123 16266
mp 16061 16095 16267
mp 16033 16059 16268
mp 16005 16031 16269
= 15595 15478
imp 5542 16271
imp 15477 16272
= 15610 11
imp 15147 16274
imp 15482 16275
all 16276
spec 15493 452 15494
spec 16277 14279 16278
spec 16273 13804 16279
mp 14453 16280 14794
mp 14121 16281 14267
subst 16002 16003 15661 16270 16282
mp 15978 16001 16283
mp 6473 16284 6822
subst 15654 15662 13307 15977 16285
refl 15643
law 16287
subst 15653 15643 13307 16286 16288
+ 13307 2105
+ 13306 1051
= 16291 13306
+ 13347 1057
= 16293 13347
+ 13352 2111
= 16295 13352
imp 16294 16296
imp 745 16297
+ 3590 54
+ 485 16299
+ 3537 16300
+ 451 16301
+ 572 16302
+ 448 16303
+ 513 16304
+ 446 16305
+ 16306 1067
= 16307 8
+ 51 16306
+ 16309 2121
= 16310 759
imp 16308 16311
imp 745 16312
all 16313
+ 3614 54
+ 515 16315
+ 3567 16316
+ 453 16317
+ 3508 16318
+ 449 16319
+ 543 16320
+ 447 16321
+ 16322 1078
= 16323 8
+ 51 16322
+ 16325 2132
= 16326 237
imp 16324 16327
imp 764 16328
all 16329
all 16330
+ 13399 54
+ 545 16332
+ 3590 16333
+ 485 16334
+ 3537 16335
+ 451 16336
+ 572 16337
+ 448 16338
+ 16339 104
= 16340 8
+ 51 16339
+ 16342 586
= 16343 237
imp 16341 16344
imp 764 16345
all 16346
all 16347
all 16348
spec 792 13306 793
spec 16349 1051 16350
spec 16331 1 16351
spec 16314 13306 16352
spec 16298 0 16353
mp 745 16354 799
+ 13305 1050
= 16356 13305
+ 13346 1056
= 16358 13346
+ 13431 1107
= 16360 13431
imp 16359 16361
imp 745 16362
+ 16305 1066
= 16364 8
+ 51 16305
+ 16366 1114
= 16367 759
imp 16365 16368
imp 745 16369
all 16370
+ 16321 1077
= 16372 8
+ 51 16321
+ 16374 1122
= 16375 237
imp 16373 16376
imp 764 16377
all 16378
all 16379
+ 16338 104
= 16381 8
+ 51 16338
+ 16383 586
= 16384 237
imp 16382 16385
imp 764 16386
all 16387
all 16388
all 16389
spec 792 13305 793
spec 16390 1050 16391
spec 16380 1 16392
spec 16371 13305 16393
spec 16363 8 16394
mp 745 16395 799
+ 13304 471
= 16397 13304
+ 13345 491
= 16399 13345
+ 13477 1146
= 16401 13477
imp 16400 16402
imp 482 16403
+ 16304 521
= 16405 8
+ 58 16304
+ 16407 1153
= 16408 537
imp 16406 16409
imp 482 16410
all 16411
+ 16320 551
= 16413 8
+ 58 16320
+ 16415 1161
= 16416 237
imp 16414 16417
imp 542 16418
all 16419
all 16420
+ 16337 104
= 16422 8
+ 58 16337
+ 16424 586
= 16425 237
imp 16423 16426
imp 542 16427
all 16428
all 16429
all 16430
spec 602 13304 615
spec 16431 471 16432
spec 16421 54 16433
spec 16412 13304 16434
spec 16404 20 16435
mp 482 16436 621
+ 13303 470
= 16438 13303
+ 13344 490
= 16440 13344
+ 13523 748
= 16442 13523
imp 16441 16443
imp 745 16444
+ 16303 520
= 16446 8
+ 51 16303
+ 16448 756
= 16449 759
imp 16447 16450
imp 745 16451
all 16452
+ 16319 550
= 16454 8
+ 51 16319
+ 16456 767
= 16457 237
imp 16455 16458
imp 764 16459
all 16460
all 16461
+ 16336 104
= 16463 8
+ 51 16336
+ 16465 586
= 16466 237
imp 16464 16467
imp 764 16468
all 16469
all 16470
all 16471
spec 792 13303 793
spec 16472 470 16473
spec 16462 1 16474
spec 16453 13303 16475
spec 16445 104 16476
mp 745 16477 799
+ 13302 469
= 16479 13302
+ 13343 489
= 16481 13343
+ 13569 805
= 16483 13569
imp 16482 16484
imp 482 16485
+ 16302 519
= 16487 8
+ 58 16302
+ 16489 813
= 16490 537
imp 16488 16491
imp 482 16492
all 16493
+ 16318 549
= 16495 8
+ 58 16318
+ 16497 822
= 16498 237
imp 16496 16499
imp 542 16500
all 16501
all 16502
+ 16335 104
= 16504 8
+ 58 16335
+ 16506 586
= 16507 237
imp 16505 16508
imp 542 16509
all 16510
all 16511
all 16512
spec 602 13302 615
spec 16513 469 16514
spec 16503 54 16515
spec 16494 13302 16516
spec 16486 119 16517
mp 482 16518 621
+ 13301 468
= 16520 13301
+ 13342 488
= 16522 13342
+ 13614 850
= 16524 13614
imp 16523 16525
imp 745 16526
+ 16301 518
= 16528 8
+ 51 16301
+ 16530 858
= 16531 759
imp 16529 16532
imp 745 16533
all 16534
+ 16317 548
= 16536 8
+ 51 16317
+ 16538 867
= 16539 237
imp 16537 16540
imp 764 16541
all 16542
all 16543
+ 16334 104
= 16545 8
+ 51 16334
+ 16547 586
= 16548 237
imp 16546 16549
imp 764 16550
all 16551
all 16552
all 16553
spec 792 13301 793
spec 16554 468 16555
spec 16544 1 16556
spec 16535 13301 16557
spec 16527 227 16558
mp 745 16559 799
+ 13300 467
= 16561 13300
+ 13341 487
= 16563 13341
+ 13657 895
= 16565 13657
imp 16564 16566
imp 482 16567
+ 16300 517
= 16569 8
+ 58 16300
+ 16571 903
= 16572 537
imp 16570 16573
imp 482 16574
all 16575
+ 16316 547
= 16577 8
+ 58 16316
+ 16579 912
= 16580 237
imp 16578 16581
imp 542 16582
all 16583
all 16584
+ 16333 104
= 16586 8
+ 58 16333
+ 16588 586
= 16589 237
imp 16587 16590
imp 542 16591
all 16592
all 16593
all 16594
spec 602 13300 615
spec 16595 467 16596
spec 16585 54 16597
spec 16576 13300 16598
spec 16568 226 16599
mp 482 16600 621
+ 13299 466
= 16602 13299
+ 13340 486
= 16604 13340
+ 13700 940
= 16606 13700
imp 16605 16607
imp 745 16608
+ 16299 516
= 16610 8
+ 51 16299
+ 16612 948
= 16613 759
imp 16611 16614
imp 745 16615
all 16616
+ 16315 546
= 16618 8
+ 51 16315
+ 16620 957
= 16621 237
imp 16619 16622
imp 764 16623
all 16624
all 16625
+ 16332 104
= 16627 8
+ 51 16332
+ 16629 586
= 16630 237
imp 16628 16631
imp 764 16632
all 16633
all 16634
all 16635
spec 792 13299 793
spec 16636 466 16637
spec 16626 1 16638
spec 16617 13299 16639
spec 16609 450 16640
mp 745 16641 799
+ 13739 981
= 16643 13739
imp 482 16644
imp 482 16645
= 16643 537
imp 1903 16647
imp 482 16648
all 16649
= 16643 237
imp 1903 16651
imp 542 16652
all 16653
all 16654
+ 13739 586
= 16656 237
imp 1914 16657
imp 542 16658
all 16659
all 16660
all 16661
spec 602 54 615
spec 16662 1 16663
spec 16655 54 16664
spec 16650 54 16665
spec 16646 452 16666
mp 482 16667 621
mp 482 16668 621
mp 16603 16642 16669
mp 16562 16601 16670
mp 16521 16560 16671
mp 16480 16519 16672
mp 16439 16478 16673
mp 16398 16437 16674
mp 16357 16396 16675
mp 16292 16355 16676
= 15644 13307
+ 465 13347
= 15586 16679
+ 16679 0
= 15651 16681
imp 2236 16682
imp 16680 16683
= 15608 8
+ 15608 1
= 16686 11
imp 2236 16687
imp 16685 16688
all 16689
= 15629 8
+ 15629 20
= 16692 11
imp 207 16693
imp 16691 16694
all 16695
all 16696
spec 214 15644 363
spec 16697 1 16698
spec 16690 13307 16699
spec 16684 2105 16700
= 15586 0
+ 54 15593
+ 54 15585
= 16704 0
+ 445 15658
+ 465 16706
+ 51 16707
+ 1557 16708
+ 1556 16707
= 16710 13306
+ 483 15668
+ 219 16712
+ 1563 16713
= 16714 13347
+ 51 16713
+ 1567 16716
= 16717 13352
imp 16715 16718
imp 745 16719
+ 513 15681
+ 446 16721
+ 1573 16722
= 16723 8
+ 51 16722
+ 1577 16725
= 16726 759
imp 16724 16727
imp 745 16728
all 16729
+ 543 15695
+ 447 16731
+ 1584 16732
= 16733 8
+ 51 16732
+ 1588 16735
= 16736 237
imp 16734 16737
imp 764 16738
all 16739
all 16740
spec 1613 16707 1614
spec 16741 1 16742
spec 16730 13306 16743
spec 16720 0 16744
mp 745 16745 799
+ 475 16706
= 16747 13305
+ 500 16712
= 16749 13346
+ 51 16712
+ 1624 16751
= 16752 13431
imp 16750 16753
imp 745 16754
+ 530 16721
= 16756 8
+ 51 16721
+ 1632 16758
= 16759 759
imp 16757 16760
imp 745 16761
all 16762
+ 560 16731
= 16764 8
+ 51 16731
+ 1641 16766
= 16767 237
imp 16765 16768
imp 764 16769
all 16770
all 16771
spec 2976 16706 2977
spec 16772 1 16773
spec 16763 13305 16774
spec 16755 8 16775
mp 745 16776 799
+ 459 15658
= 16778 13304
+ 499 15668
= 16780 13345
+ 58 15668
+ 701 16782
= 16783 13477
imp 16781 16784
imp 626 16785
+ 529 15681
= 16787 8
+ 58 15681
+ 710 16789
= 16790 537
imp 16788 16791
imp 626 16792
all 16793
+ 559 15695
= 16795 8
+ 58 15695
+ 719 16797
= 16798 237
imp 16796 16799
imp 645 16800
all 16801
all 16802
spec 2359 15658 2360
spec 16803 54 16804
spec 16794 13304 16805
spec 16786 20 16806
mp 626 16807 694
+ 458 15657
= 16809 13303
+ 498 15667
= 16811 13344
+ 749 15817
= 16813 13523
imp 16812 16814
imp 745 16815
+ 528 15680
= 16817 8
+ 757 15824
= 16819 759
imp 16818 16820
imp 745 16821
all 16822
+ 558 15694
= 16824 8
+ 768 15832
= 16826 237
imp 16825 16827
imp 764 16828
all 16829
all 16830
spec 1736 15657 1737
spec 16831 1 16832
spec 16823 13303 16833
spec 16816 104 16834
mp 745 16835 799
+ 457 15656
= 16837 13302
+ 497 15666
= 16839 13343
+ 806 15859
= 16841 13569
imp 16840 16842
imp 626 16843
+ 527 15679
= 16845 8
+ 814 15866
= 16847 537
imp 16846 16848
imp 626 16849
all 16850
+ 557 15693
= 16852 8
+ 823 15874
= 16854 237
imp 16853 16855
imp 645 16856
all 16857
all 16858
spec 14441 15656 14442
spec 16859 54 16860
spec 16851 13302 16861
spec 16844 119 16862
mp 626 16863 694
+ 456 15655
= 16865 13301
+ 496 15665
= 16867 13342
+ 851 15901
= 16869 13614
imp 16868 16870
imp 745 16871
+ 526 15678
= 16873 8
+ 859 15908
= 16875 759
imp 16874 16876
imp 745 16877
all 16878
+ 556 15692
= 16880 8
+ 868 15916
= 16882 237
imp 16881 16883
imp 764 16884
all 16885
all 16886
spec 1814 15655 1815
spec 16887 1 16888
spec 16879 13301 16889
spec 16872 227 16890
mp 745 16891 799
+ 896 15939
= 16893 13657
imp 15051 16894
imp 626 16895
+ 904 15944
= 16897 537
imp 15057 16898
imp 626 16899
all 16900
+ 913 15950
= 16902 237
imp 15064 16903
imp 645 16904
all 16905
all 16906
spec 4669 13311 4670
spec 16907 54 16908
spec 16901 13300 16909
spec 16896 226 16910
mp 626 16911 694
mp 15049 16912 15131
mp 16866 16892 16913
mp 16838 16864 16914
mp 16810 16836 16915
mp 16779 16808 16916
mp 16748 16777 16917
mp 16711 16746 16918
= 15593 16708
= 15585 0
= 16704 1941
imp 16921 16922
imp 1940 16923
= 15607 0
+ 54 15607
= 16926 11
imp 16925 16927
imp 1945 16928
all 16929
spec 1955 15593 1956
spec 16930 1557 16931
spec 16924 16708 16932
mp 1938 16933 2058
+ 13318 14279
+ 13317 14278
= 16936 16707
+ 13334 14286
= 16938 16713
+ 13349 14289
= 16940 16716
imp 16939 16941
imp 745 16942
+ 13363 14297
= 16944 8
+ 13370 14300
= 16946 759
imp 16945 16947
imp 745 16948
all 16949
+ 13384 14309
= 16951 8
+ 13391 14312
= 16953 237
imp 16952 16954
imp 764 16955
all 16956
all 16957
spec 13417 14278 13418
spec 16958 1 16959
spec 16950 16707 16960
spec 16943 0 16961
mp 745 16962 799
+ 13316 14277
= 16964 16706
+ 13333 14285
= 16966 16712
+ 13428 14328
= 16968 16751
imp 16967 16969
imp 745 16970
+ 13362 14296
= 16972 8
+ 13437 14335
= 16974 759
imp 16973 16975
imp 745 16976
all 16977
+ 13383 14308
= 16979 8
+ 13446 14343
= 16981 237
imp 16980 16982
imp 764 16983
all 16984
all 16985
spec 13463 14277 13464
spec 16986 1 16987
spec 16978 16706 16988
spec 16971 8 16989
mp 745 16990 799
+ 13315 14276
= 16992 15658
+ 13332 14284
= 16994 15668
+ 13474 14359
= 16996 16782
imp 16995 16997
imp 482 16998
+ 13361 14295
= 17000 8
+ 13483 14366
= 17002 537
imp 17001 17003
imp 482 17004
all 17005
+ 13382 14307
= 17007 8
+ 13492 14374
= 17009 237
imp 17008 17010
imp 542 17011
all 17012
all 17013
spec 13509 14276 13510
spec 17014 54 17015
spec 17006 15658 17016
spec 16999 20 17017
mp 482 17018 621
+ 13314 14275
= 17020 15657
+ 13331 14283
= 17022 15667
+ 13520 14390
= 17024 15817
imp 17023 17025
imp 745 17026
+ 13360 14294
= 17028 8
+ 13529 14397
= 17030 759
imp 17029 17031
imp 745 17032
all 17033
+ 13381 14306
= 17035 8
+ 13538 14405
= 17037 237
imp 17036 17038
imp 764 17039
all 17040
all 17041
spec 13555 14275 13556
spec 17042 1 17043
spec 17034 15657 17044
spec 17027 104 17045
mp 745 17046 799
+ 13313 4426
= 17048 15656
+ 13330 4436
= 17050 15666
+ 13566 14417
= 17052 15859
imp 17051 17053
imp 626 17054
+ 13359 4449
= 17056 8
+ 13575 14422
= 17058 537
imp 17057 17059
imp 626 17060
all 17061
+ 13380 4463
= 17063 8
+ 13584 14428
= 17065 237
imp 17064 17066
imp 645 17067
all 17068
all 17069
spec 13601 4426 13602
spec 17070 54 17071
spec 17062 15656 17072
spec 17055 119 17073
mp 626 17074 694
+ 13312 4425
= 17076 15655
+ 13329 4435
= 17078 15665
+ 13612 4618
= 17080 15901
imp 17079 17081
imp 745 17082
+ 13358 4448
= 17084 8
+ 13620 4625
= 17086 759
imp 17085 17087
imp 745 17088
all 17089
+ 13379 4462
= 17091 8
+ 13628 4633
= 17093 237
imp 17092 17094
imp 764 17095
all 17096
all 17097
spec 13644 4425 13645
spec 17098 1 17099
spec 17090 15655 17100
spec 17083 227 17101
mp 745 17102 799
+ 13655 4645
= 17104 15939
imp 14033 17105
imp 626 17106
+ 13663 4650
= 17108 537
imp 14039 17109
imp 626 17110
all 17111
+ 13671 4656
= 17113 237
imp 14046 17114
imp 645 17115
all 17116
all 17117
spec 13687 467 13688
spec 17118 54 17119
spec 17112 13311 17120
spec 17107 226 17121
mp 626 17122 694
mp 14031 17123 14113
mp 17077 17103 17124
mp 17049 17075 17125
mp 17021 17047 17126
mp 16993 17019 17127
mp 16965 16991 17128
mp 16937 16963 17129
= 15592 13318
= 15584 13776
= 15585 13779
imp 14454 17133
imp 17132 17134
= 15606 8
= 15607 11
imp 14458 17137
imp 17136 17138
all 17139
= 15627 8
+ 15627 20
= 17142 11
imp 207 17143
imp 17141 17144
all 17145
all 17146
spec 214 15592 363
spec 17147 13055 17148
spec 17140 13318 17149
spec 17135 14279 17150
= 15584 0
+ 13318 2105
+ 13317 1051
= 17154 13317
+ 13334 1057
= 17156 13334
+ 13349 2111
= 17158 13349
imp 17157 17159
imp 745 17160
+ 13363 1067
= 17162 8
+ 13370 2121
= 17164 759
imp 17163 17165
imp 745 17166
all 17167
+ 13384 1078
= 17169 8
+ 13391 2132
= 17171 237
imp 17170 17172
imp 764 17173
all 17174
all 17175
spec 13417 1051 13418
spec 17176 1 17177
spec 17168 13317 17178
spec 17161 0 17179
mp 745 17180 799
+ 13316 1050
= 17182 13316
+ 13333 1056
= 17184 13333
+ 13428 1107
= 17186 13428
imp 17185 17187
imp 745 17188
+ 13362 1066
= 17190 8
+ 13437 1114
= 17192 759
imp 17191 17193
imp 745 17194
all 17195
+ 13383 1077
= 17197 8
+ 13446 1122
= 17199 237
imp 17198 17200
imp 764 17201
all 17202
all 17203
spec 13463 1050 13464
spec 17204 1 17205
spec 17196 13316 17206
spec 17189 8 17207
mp 745 17208 799
+ 13474 1146
= 17210 13474
imp 13901 17211
imp 482 17212
+ 13483 1153
= 17214 537
imp 13908 17215
imp 482 17216
all 17217
+ 13492 1161
= 17219 237
imp 13916 17220
imp 542 17221
all 17222
all 17223
spec 13509 471 13510
spec 17224 54 17225
spec 17218 13315 17226
spec 17213 20 17227
mp 482 17228 621
mp 13899 17229 14117
mp 17183 17209 17230
mp 17155 17181 17231
= 15584 13779
imp 2236 17233
imp 13777 17234
= 15606 11
imp 2236 17236
imp 13783 17237
all 17238
spec 13796 1 13797
spec 17239 13318 17240
spec 17235 2105 17241
mp 13775 17242 14270
mp 2232 17243 2678
subst 17152 17153 13318 17232 17244
mp 17131 17151 17245
mp 14453 17246 14794
subst 16921 16935 16708 17130 17247
mp 16920 16934 17248
subst 16705 16709 13307 16919 17249
spec 217 15593 363
subst 16702 16703 13307 17250 17251
mp 16678 16701 17252
mp 2232 17253 2678
subst 15652 16290 13307 16677 17254
subst 15652 13307 15643 16289 17255
mp 15649 15650 17256
intro 17257
mp 15605 15647 17258
+ 15595 0
= 17260 15584
imp 17261 86
all 17262
imp 17263 86
+ 15610 0
= 17265 15606
imp 17266 86
all 17267
imp 17268 86
+ 15606 8
= 15616 17270
imp 17271 86
all 17272
imp 17273 86
imp 6063 17274
imp 17269 17275
+ 15990 0
= 17277 15627
imp 17278 86
all 17279
imp 17280 86
+ 15992 0
+ 15627 8
= 17282 17283
imp 17284 86
all 17285
imp 17286 86
imp 100 17287
imp 17281 17288
all 17289
+ 13167 573
+ 17291 0
= 17292 104
imp 17293 86
all 17294
imp 17295 86
+ 17291 20
+ 17297 0
= 17298 127
imp 17299 86
all 17300
imp 17301 86
imp 100 17302
imp 17296 17303
all 17304
all 17305
spec 136 15642 363
spec 17306 15592 17307
spec 17290 151 17308
spec 17276 13055 17309
= 7822 1
imp 17311 86
all 17312
imp 17313 86
= 13203 13243
imp 17315 86
all 17316
imp 17317 86
+ 13092 0
= 17319 13257
imp 17320 86
all 17321
imp 17322 86
= 10249 8
imp 17324 86
all 17325
imp 17326 86
+ 13257 8
= 17265 17328
imp 17329 86
all 17330
imp 17331 86
imp 17327 17332
imp 17323 17333
+ 13132 0
= 17335 13789
imp 17336 86
all 17337
imp 17338 86
+ 15488 0
+ 13789 8
= 17340 17341
imp 17342 86
all 17343
imp 17344 86
imp 100 17345
imp 17339 17346
all 17347
+ 13167 0
= 17349 104
imp 17350 86
all 17351
imp 17352 86
+ 13167 20
+ 17354 0
= 17355 127
imp 17356 86
all 17357
imp 17358 86
imp 100 17359
imp 17353 17360
all 17361
all 17362
spec 136 13055 363
spec 17363 8829 17364
spec 17348 452 17365
spec 17334 1 17366
= 13055 8829
= 17319 8
imp 17369 86
all 17370
imp 17371 86
imp 14454 17372
spec 102 13055 363
spec 17373 8829 17374
= 0 13243
refl 8829
law 17377
subst 17376 8829 13055 363 17378
mp 17368 17375 17379
mp 17318 17367 17380
imp 5542 17327
spec 102 452 363
spec 17382 1 17383
mp 3276 17384 363
mp 17314 17381 17385
mp 17264 17310 17386
mp 15581 17387 363
mp 15601 17259 17388
mp 15591 15594 17389
intro 17390
mp 15582 15583 17391
mp 13207 15577 17392
intro 17393
mp 13058 363 17394
mp 13054 363 363
+ 7900 20
= 17397 13055
spec 13062 54 363
* 484 54
+ 17400 104
= 17401 0
+ 20 452
+ 0 484
= 7822 17404
spec 18 452 363
spec 17405 20 17406
subst 17376 8829 17403 17407 17378
= 17401 7909
spec 56 452 363
refl 17397
law 17411
subst 17409 7900 452 17410 17412
subst 17402 8829 17403 17407 17413
subst 17402 17403 8829 17408 17414
subst 17402 8829 13055 363 17415
mp 17398 17399 17416
intro 17417
mp 13064 17396 17418
intro 17419
intro 17420
mp 13068 17395 17421
intro 17422
mp 13071 13202 17423
intro 17424
= 11 13257
imp 17426 86
all 17427
imp 17428 86
imp 17429 13801
imp 15566 17430
spec 197 8829 363
spec 17431 13055 17432
= 13214 13243
imp 17434 86
all 17435
imp 17436 86
imp 17437 86
spec 13231 8829 13232
+ 228 450
+ 17440 13243
s 17441
+ 17442 0
= 17443 17441
imp 17444 86
all 17445
imp 17446 86
+ 227 119
+ 17448 226
+ 17449 8829
spec 164 17450 363
+ 484 7952
+ 17452 13213
+ 17453 0
= 17454 17441
imp 17455 86
all 17456
imp 17457 86
= 17443 17453
imp 17459 86
all 17460
imp 17461 86
+ 11277 452
+ 17463 13257
s 17464
+ 17465 0
+ 514 7969
+ 17467 13220
= 17466 17468
imp 17469 86
all 17470
imp 17471 86
+ 17468 0
= 17473 8
imp 17474 86
all 17475
imp 17476 86
= 17466 8
imp 17478 86
all 17479
imp 17480 86
imp 17477 17481
imp 17472 17482
+ 11269 484
+ 17484 13789
s 17485
+ 17486 0
= 17487 20
imp 17488 86
all 17489
imp 17490 86
= 17487 8
imp 17492 86
all 17493
imp 17494 86
imp 100 17495
imp 17491 17496
all 17497
+ 452 1355
+ 17499 13288
s 17450
spec 117 17501 363
spec 17498 17500 17502
spec 17483 17450 17503
+ 17501 1
= 17505 17500
spec 17460 1 363
+ 17442 1
= 17508 0
+ 543 13301
+ 513 17510
+ 446 17511
+ 445 17512
+ 465 17513
+ 51 17514
= 0 17453
= 17453 0
+ 543 13312
+ 447 17518
+ 446 17519
+ 445 17520
+ 465 17521
+ 51 17522
+ 17523 13323
+ 17522 13322
= 17525 17514
+ 572 13329
+ 448 17527
+ 447 17528
+ 483 17529
+ 219 17530
+ 17531 13338
+ 572 13342
+ 543 17533
+ 447 17534
+ 483 17535
+ 219 17536
= 17532 17537
+ 51 17531
+ 17539 13350
+ 51 17537
= 17540 17541
imp 17538 17542
imp 745 17543
+ 3508 13358
+ 449 17545
+ 448 17546
+ 513 17547
+ 446 17548
+ 17549 13367
= 17550 8
+ 51 17549
+ 17552 13371
= 17553 759
imp 17551 17554
imp 745 17555
all 17556
+ 3537 13379
+ 451 17558
+ 449 17559
+ 543 17560
+ 447 17561
+ 17562 13388
= 17563 8
+ 51 17562
+ 17565 13392
= 17566 237
imp 17564 17567
imp 764 17568
all 17569
all 17570
+ 3567 13402
+ 453 17572
+ 451 17573
+ 572 17574
+ 448 17575
+ 17576 104
= 17577 8
+ 51 17576
+ 17579 586
= 17580 237
imp 17578 17581
imp 764 17582
all 17583
all 17584
all 17585
spec 792 17522 793
spec 17586 13322 17587
spec 17571 1 17588
spec 17557 17514 17589
spec 17544 0 17590
mp 745 17591 799
+ 17521 13321
= 17593 17513
+ 17530 13337
= 17595 17536
+ 51 17530
+ 17597 13429
+ 51 17536
= 17598 17599
imp 17596 17600
imp 745 17601
+ 17548 13366
= 17603 8
+ 51 17548
+ 17605 13438
= 17606 759
imp 17604 17607
imp 745 17608
all 17609
+ 17561 13387
= 17611 8
+ 51 17561
+ 17613 13447
= 17614 237
imp 17612 17615
imp 764 17616
all 17617
all 17618
+ 17575 104
= 17620 8
+ 51 17575
+ 17622 586
= 17623 237
imp 17621 17624
imp 764 17625
all 17626
all 17627
all 17628
spec 792 17521 793
spec 17629 13321 17630
spec 17619 1 17631
spec 17610 17513 17632
spec 17602 8 17633
mp 745 17634 799
+ 17520 13320
= 17636 17512
+ 17529 13336
= 17638 17535
+ 58 17529
+ 17640 13475
+ 58 17535
= 17641 17642
imp 17639 17643
imp 482 17644
+ 17547 13365
= 17646 8
+ 58 17547
+ 17648 13484
= 17649 537
imp 17647 17650
imp 482 17651
all 17652
+ 17560 13386
= 17654 8
+ 58 17560
+ 17656 13493
= 17657 237
imp 17655 17658
imp 542 17659
all 17660
all 17661
+ 17574 104
= 17663 8
+ 58 17574
+ 17665 586
= 17666 237
imp 17664 17667
imp 542 17668
all 17669
all 17670
all 17671
spec 602 17520 615
spec 17672 13320 17673
spec 17662 54 17674
spec 17653 17512 17675
spec 17645 20 17676
mp 482 17677 621
+ 17519 13319
= 17679 17511
+ 17528 13335
= 17681 17534
+ 51 17528
+ 17683 13521
+ 51 17534
= 17684 17685
imp 17682 17686
imp 745 17687
+ 17546 13364
= 17689 8
+ 51 17546
+ 17691 13530
= 17692 759
imp 17690 17693
imp 745 17694
all 17695
+ 17559 13385
= 17697 8
+ 51 17559
+ 17699 13539
= 17700 237
imp 17698 17701
imp 764 17702
all 17703
all 17704
+ 17573 104
= 17706 8
+ 51 17573
+ 17708 586
= 17709 237
imp 17707 17710
imp 764 17711
all 17712
all 17713
all 17714
spec 792 17519 793
spec 17715 13319 17716
spec 17705 1 17717
spec 17696 17511 17718
spec 17688 104 17719
mp 745 17720 799
+ 17518 3528
= 17722 17510
+ 17527 3546
= 17724 17533
+ 51 17527
+ 17726 13567
+ 58 17533
= 17727 17728
imp 17725 17729
imp 626 17730
+ 17545 3576
= 17732 8
+ 51 17545
+ 17734 13576
= 17735 537
imp 17733 17736
imp 626 17737
all 17738
+ 17558 3599
= 17740 8
+ 51 17558
+ 17742 13585
= 17743 237
imp 17741 17744
imp 645 17745
all 17746
all 17747
+ 17572 104
= 17749 8
+ 51 17572
+ 17751 659
= 17752 237
imp 17750 17753
imp 645 17754
all 17755
all 17756
all 17757
spec 675 17518 688
spec 17758 3528 17759
spec 17748 54 17760
spec 17739 17510 17761
spec 17731 119 17762
mp 626 17763 694
+ 58 13329
+ 17765 3827
+ 58 13342
= 17766 17767
imp 13611 17768
imp 482 17769
+ 58 13358
+ 17771 3836
= 17772 537
imp 13619 17773
imp 482 17774
all 17775
+ 58 13379
+ 17777 3845
= 17778 237
imp 13627 17779
imp 542 17780
all 17781
all 17782
+ 58 13402
+ 17784 586
= 17785 237
imp 13636 17786
imp 542 17787
all 17788
all 17789
all 17790
spec 602 13312 615
spec 17791 3527 17792
spec 17783 54 17793
spec 17776 13301 17794
spec 17770 227 17795
mp 482 17796 621
mp 13609 17797 13767
mp 17723 17764 17798
mp 17680 17721 17799
mp 17637 17678 17800
mp 17594 17635 17801
mp 17526 17592 17802
= 17499 17523
+ 465 17531
= 17452 17805
+ 17805 0
= 17453 17807
imp 13778 17808
imp 17806 17809
= 17467 8
= 17468 11
imp 13784 17812
imp 17811 17813
all 17814
+ 544 8320
= 17816 8
+ 17816 20
= 17818 11
imp 207 17819
imp 17817 17820
all 17821
all 17822
spec 214 17499 363
spec 17823 13288 17824
spec 17815 17523 17825
spec 17810 13323 17826
= 17452 0
+ 13804 8339
+ 13803 8338
= 17830 17522
+ 13809 8347
= 17832 17531
+ 13812 8350
= 17834 17539
imp 17833 17835
imp 745 17836
+ 13818 8359
= 17838 8
+ 13821 8362
= 17840 759
imp 17839 17841
imp 745 17842
all 17843
+ 13828 8372
= 17845 8
+ 13831 8375
= 17847 237
imp 17846 17848
imp 764 17849
all 17850
all 17851
spec 13849 8338 13850
spec 17852 1 17853
spec 17844 17522 17854
spec 17837 0 17855
mp 745 17856 799
+ 13802 8337
= 17858 17521
+ 13808 8346
= 17860 17530
+ 13860 8391
= 17862 17597
imp 17861 17863
imp 745 17864
+ 13817 8358
= 17866 8
+ 13867 8398
= 17868 759
imp 17867 17869
imp 745 17870
all 17871
+ 13827 8371
= 17873 8
+ 13875 8406
= 17875 237
imp 17874 17876
imp 764 17877
all 17878
all 17879
spec 13891 8337 13892
spec 17880 1 17881
spec 17872 17521 17882
spec 17865 8 17883
mp 745 17884 799
+ 13315 8336
= 17886 17520
+ 13332 8345
= 17888 17529
+ 13902 8422
= 17890 17640
imp 17889 17891
imp 626 17892
+ 13361 8357
= 17894 8
+ 13909 8429
= 17896 537
imp 17895 17897
imp 626 17898
all 17899
+ 13382 8370
= 17901 8
+ 13917 8437
= 17903 237
imp 17902 17904
imp 645 17905
all 17906
all 17907
spec 13931 8336 13932
spec 17908 54 17909
spec 17900 17520 17910
spec 17893 20 17911
mp 626 17912 694
+ 13314 8335
= 17914 17519
+ 13331 8344
= 17916 17528
+ 13520 8453
= 17918 17683
imp 17917 17919
imp 745 17920
+ 13360 8356
= 17922 8
+ 13529 8460
= 17924 759
imp 17923 17925
imp 745 17926
all 17927
+ 13381 8369
= 17929 8
+ 13538 8468
= 17931 237
imp 17930 17932
imp 764 17933
all 17934
all 17935
spec 13555 8335 13556
spec 17936 1 17937
spec 17928 17519 17938
spec 17921 104 17939
mp 745 17940 799
+ 13313 8334
= 17942 17518
+ 13330 8343
= 17944 17527
+ 13566 8484
= 17946 17726
imp 17945 17947
imp 745 17948
+ 13359 8355
= 17950 8
+ 13575 8491
= 17952 759
imp 17951 17953
imp 745 17954
all 17955
+ 13380 8368
= 17957 8
+ 13584 8499
= 17959 237
imp 17958 17960
imp 764 17961
all 17962
all 17963
spec 13995 8334 13996
spec 17964 1 17965
spec 17956 17518 17966
spec 17949 119 17967
mp 745 17968 799
+ 13612 8511
= 17970 17765
imp 14005 17971
imp 626 17972
+ 13620 8516
= 17974 537
imp 14011 17975
imp 626 17976
all 17977
+ 13628 8522
= 17979 237
imp 14018 17980
imp 645 17981
all 17982
all 17983
+ 13637 659
= 17985 237
imp 13636 17986
imp 645 17987
all 17988
all 17989
all 17990
spec 675 13312 688
spec 17991 468 17992
spec 17984 54 17993
spec 17978 13312 17994
spec 17973 227 17995
mp 626 17996 694
mp 14003 17997 14114
mp 17943 17969 17998
mp 17915 17941 17999
mp 17887 17913 18000
mp 17859 17885 18001
mp 17831 17857 18002
= 17452 14124
imp 8549 18004
imp 14123 18005
= 17467 11
imp 8553 18007
imp 4287 18008
all 18009
spec 14137 1355 14138
spec 18010 13804 18011
spec 18006 8339 18012
mp 14121 18013 14267
mp 8548 18014 8931
subst 17828 17829 17523 18003 18015
mp 17804 17827 18016
mp 13774 18017 14798
subst 17517 17524 17515 17803 18018
refl 17500
law 18020
subst 17516 17500 17515 18019 18021
+ 17515 2105
+ 17514 1051
= 18024 17514
+ 17537 1057
= 18026 17537
+ 17541 2111
= 18028 17541
imp 18027 18029
imp 745 18030
+ 3508 16301
+ 572 18032
+ 448 18033
+ 513 18034
+ 446 18035
+ 18036 1067
= 18037 8
+ 51 18036
+ 18039 2121
= 18040 759
imp 18038 18041
imp 745 18042
all 18043
+ 3537 16317
+ 3508 18045
+ 449 18046
+ 543 18047
+ 447 18048
+ 18049 1078
= 18050 8
+ 51 18049
+ 18052 2132
= 18053 237
imp 18051 18054
imp 764 18055
all 18056
all 18057
+ 3567 16334
+ 3537 18059
+ 451 18060
+ 572 18061
+ 448 18062
+ 18063 104
= 18064 8
+ 51 18063
+ 18066 586
= 18067 237
imp 18065 18068
imp 764 18069
all 18070
all 18071
all 18072
spec 792 17514 793
spec 18073 1051 18074
spec 18058 1 18075
spec 18044 17514 18076
spec 18031 0 18077
mp 745 18078 799
+ 17513 1050
= 18080 17513
+ 17536 1056
= 18082 17536
+ 17599 1107
= 18084 17599
imp 18083 18085
imp 745 18086
+ 18035 1066
= 18088 8
+ 51 18035
+ 18090 1114
= 18091 759
imp 18089 18092
imp 745 18093
all 18094
+ 18048 1077
= 18096 8
+ 51 18048
+ 18098 1122
= 18099 237
imp 18097 18100
imp 764 18101
all 18102
all 18103
+ 18062 104
= 18105 8
+ 51 18062
+ 18107 586
= 18108 237
imp 18106 18109
imp 764 18110
all 18111
all 18112
all 18113
spec 792 17513 793
spec 18114 1050 18115
spec 18104 1 18116
spec 18095 17513 18117
spec 18087 8 18118
mp 745 18119 799
+ 17512 471
= 18121 17512
+ 17535 491
= 18123 17535
+ 17642 1146
= 18125 17642
imp 18124 18126
imp 482 18127
+ 18034 521
= 18129 8
+ 58 18034
+ 18131 1153
= 18132 537
imp 18130 18133
imp 482 18134
all 18135
+ 18047 551
= 18137 8
+ 58 18047
+ 18139 1161
= 18140 237
imp 18138 18141
imp 542 18142
all 18143
all 18144
+ 18061 104
= 18146 8
+ 58 18061
+ 18148 586
= 18149 237
imp 18147 18150
imp 542 18151
all 18152
all 18153
all 18154
spec 602 17512 615
spec 18155 471 18156
spec 18145 54 18157
spec 18136 17512 18158
spec 18128 20 18159
mp 482 18160 621
+ 17511 470
= 18162 17511
+ 17534 490
= 18164 17534
+ 17685 748
= 18166 17685
imp 18165 18167
imp 745 18168
+ 18033 520
= 18170 8
+ 51 18033
+ 18172 756
= 18173 759
imp 18171 18174
imp 745 18175
all 18176
+ 18046 550
= 18178 8
+ 51 18046
+ 18180 767
= 18181 237
imp 18179 18182
imp 764 18183
all 18184
all 18185
+ 18060 104
= 18187 8
+ 51 18060
+ 18189 586
= 18190 237
imp 18188 18191
imp 764 18192
all 18193
all 18194
all 18195
spec 792 17511 793
spec 18196 470 18197
spec 18186 1 18198
spec 18177 17511 18199
spec 18169 104 18200
mp 745 18201 799
+ 17510 469
= 18203 17510
+ 17533 489
= 18205 17533
+ 17728 805
= 18207 17728
imp 18206 18208
imp 482 18209
+ 18032 519
= 18211 8
+ 58 18032
+ 18213 813
= 18214 537
imp 18212 18215
imp 482 18216
all 18217
+ 18045 549
= 18219 8
+ 58 18045
+ 18221 822
= 18222 237
imp 18220 18223
imp 542 18224
all 18225
all 18226
+ 18059 104
= 18228 8
+ 58 18059
+ 18230 586
= 18231 237
imp 18229 18232
imp 542 18233
all 18234
all 18235
all 18236
spec 602 17510 615
spec 18237 469 18238
spec 18227 54 18239
spec 18218 17510 18240
spec 18210 119 18241
mp 482 18242 621
+ 17767 850
= 18244 17767
imp 16523 18245
imp 482 18246
+ 58 16301
+ 18248 858
= 18249 537
imp 16529 18250
imp 482 18251
all 18252
+ 58 16317
+ 18254 867
= 18255 237
imp 16537 18256
imp 542 18257
all 18258
all 18259
+ 58 16334
+ 18261 586
= 18262 237
imp 16546 18263
imp 542 18264
all 18265
all 18266
all 18267
spec 602 13301 615
spec 18268 468 18269
spec 18260 54 18270
spec 18253 13301 18271
spec 18247 227 18272
mp 482 18273 621
mp 16521 18274 16671
mp 18204 18243 18275
mp 18163 18202 18276
mp 18122 18161 18277
mp 18081 18120 18278
mp 18025 18079 18279
= 17501 17515
+ 465 17537
= 17442 18282
+ 18282 0
= 17508 18284
imp 2236 18285
imp 18283 18286
= 17465 8
+ 17465 1
= 18289 11
imp 2236 18290
imp 18288 18291
all 18292
= 17486 8
+ 17486 20
= 18295 11
imp 207 18296
imp 18294 18297
all 18298
all 18299
spec 214 17501 363
spec 18300 1 18301
spec 18293 17515 18302
spec 18287 2105 18303
= 17442 0
+ 54 17450
+ 54 17441
= 18307 0
+ 543 15655
+ 513 18309
+ 446 18310
+ 445 18311
+ 465 18312
+ 51 18313
+ 1557 18314
+ 1556 18313
= 18316 17514
+ 572 15665
+ 543 18318
+ 447 18319
+ 483 18320
+ 219 18321
+ 1563 18322
= 18323 17537
+ 51 18322
+ 1567 18325
= 18326 17541
imp 18324 18327
imp 745 18328
+ 3508 15678
+ 572 18330
+ 448 18331
+ 513 18332
+ 446 18333
+ 1573 18334
= 18335 8
+ 51 18334
+ 1577 18337
= 18338 759
imp 18336 18339
imp 745 18340
all 18341
+ 3537 15692
+ 3508 18343
+ 449 18344
+ 543 18345
+ 447 18346
+ 1584 18347
= 18348 8
+ 51 18347
+ 1588 18350
= 18351 237
imp 18349 18352
imp 764 18353
all 18354
all 18355
spec 1613 18313 1614
spec 18356 1 18357
spec 18342 17514 18358
spec 18329 0 18359
mp 745 18360 799
+ 475 18312
= 18362 17513
+ 500 18321
= 18364 17536
+ 51 18321
+ 1624 18366
= 18367 17599
imp 18365 18368
imp 745 18369
+ 530 18333
= 18371 8
+ 51 18333
+ 1632 18373
= 18374 759
imp 18372 18375
imp 745 18376
all 18377
+ 560 18346
= 18379 8
+ 51 18346
+ 1641 18381
= 18382 237
imp 18380 18383
imp 764 18384
all 18385
all 18386
spec 2976 18312 2977
spec 18387 1 18388
spec 18378 17513 18389
spec 18370 8 18390
mp 745 18391 799
+ 459 18311
= 18393 17512
+ 499 18320
= 18395 17535
+ 58 18320
+ 701 18397
= 18398 17642
imp 18396 18399
imp 626 18400
+ 529 18332
= 18402 8
+ 58 18332
+ 710 18404
= 18405 537
imp 18403 18406
imp 626 18407
all 18408
+ 559 18345
= 18410 8
+ 58 18345
+ 719 18412
= 18413 237
imp 18411 18414
imp 645 18415
all 18416
all 18417
spec 2359 18311 2360
spec 18418 54 18419
spec 18409 17512 18420
spec 18401 20 18421
mp 626 18422 694
+ 458 18310
= 18424 17511
+ 498 18319
= 18426 17534
+ 51 18319
+ 749 18428
= 18429 17685
imp 18427 18430
imp 745 18431
+ 528 18331
= 18433 8
+ 51 18331
+ 757 18435
= 18436 759
imp 18434 18437
imp 745 18438
all 18439
+ 558 18344
= 18441 8
+ 51 18344
+ 768 18443
= 18444 237
imp 18442 18445
imp 764 18446
all 18447
all 18448
spec 1736 18310 1737
spec 18449 1 18450
spec 18440 17511 18451
spec 18432 104 18452
mp 745 18453 799
+ 457 18309
= 18455 17510
+ 497 18318
= 18457 17533
+ 58 18318
+ 806 18459
= 18460 17728
imp 18458 18461
imp 626 18462
+ 527 18330
= 18464 8
+ 58 18330
+ 814 18466
= 18467 537
imp 18465 18468
imp 626 18469
all 18470
+ 557 18343
= 18472 8
+ 58 18343
+ 823 18474
= 18475 237
imp 18473 18476
imp 645 18477
all 18478
all 18479
spec 14441 18309 14442
spec 18480 54 18481
spec 18471 17510 18482
spec 18463 119 18483
mp 626 18484 694
+ 58 15665
+ 851 18486
= 18487 17767
imp 16868 18488
imp 626 18489
+ 58 15678
+ 859 18491
= 18492 537
imp 16874 18493
imp 626 18494
all 18495
+ 58 15692
+ 868 18497
= 18498 237
imp 16881 18499
imp 645 18500
all 18501
all 18502
spec 9427 15655 9428
spec 18503 54 18504
spec 18496 13301 18505
spec 18490 227 18506
mp 626 18507 694
mp 16866 18508 16913
mp 18456 18485 18509
mp 18425 18454 18510
mp 18394 18423 18511
mp 18363 18392 18512
mp 18317 18361 18513
= 17450 18314
= 17441 0
= 18307 1941
imp 18516 18517
imp 1940 18518
= 17464 0
+ 54 17464
= 18521 11
imp 18520 18522
imp 1945 18523
all 18524
spec 1955 17450 1956
spec 18525 1557 18526
spec 18519 18314 18527
mp 1938 18528 2058
+ 513 9455
+ 446 18530
+ 219 18531
+ 465 18532
+ 51 18533
+ 18534 13318
+ 18533 13317
= 18536 18313
+ 543 9464
+ 447 18538
+ 446 18539
+ 219 18540
+ 18541 13334
= 18542 18322
+ 51 18541
+ 18544 13349
= 18545 18325
imp 18543 18546
imp 745 18547
+ 572 9476
+ 448 18549
+ 447 18550
+ 446 18551
+ 18552 13363
= 18553 8
+ 51 18552
+ 18555 13370
= 18556 759
imp 18554 18557
imp 745 18558
all 18559
+ 3508 9489
+ 449 18561
+ 448 18562
+ 447 18563
+ 18564 13384
= 18565 8
+ 51 18564
+ 18567 13391
= 18568 237
imp 18566 18569
imp 764 18570
all 18571
all 18572
+ 3537 9503
+ 451 18574
+ 449 18575
+ 448 18576
+ 18577 104
= 18578 8
+ 51 18577
+ 18580 586
= 18581 237
imp 18579 18582
imp 764 18583
all 18584
all 18585
all 18586
spec 792 18533 793
spec 18587 13317 18588
spec 18573 1 18589
spec 18560 18313 18590
spec 18548 0 18591
mp 745 18592 799
+ 18532 13316
= 18594 18312
+ 18540 13333
= 18596 18321
+ 51 18540
+ 18598 13428
= 18599 18366
imp 18597 18600
imp 745 18601
+ 18551 13362
= 18603 8
+ 51 18551
+ 18605 13437
= 18606 759
imp 18604 18607
imp 745 18608
all 18609
+ 18563 13383
= 18611 8
+ 51 18563
+ 18613 13446
= 18614 237
imp 18612 18615
imp 764 18616
all 18617
all 18618
+ 18576 104
= 18620 8
+ 51 18576
+ 18622 586
= 18623 237
imp 18621 18624
imp 764 18625
all 18626
all 18627
all 18628
spec 792 18532 793
spec 18629 13316 18630
spec 18619 1 18631
spec 18610 18312 18632
spec 18602 8 18633
mp 745 18634 799
+ 18531 13315
= 18636 18311
+ 18539 13332
= 18638 18320
+ 51 18539
+ 18640 13474
= 18641 18397
imp 18639 18642
imp 626 18643
+ 18550 13361
= 18645 8
+ 51 18550
+ 18647 13483
= 18648 537
imp 18646 18649
imp 626 18650
all 18651
+ 18562 13382
= 18653 8
+ 51 18562
+ 18655 13492
= 18656 237
imp 18654 18657
imp 645 18658
all 18659
all 18660
+ 18575 104
= 18662 8
+ 51 18575
+ 18664 659
= 18665 237
imp 18663 18666
imp 645 18667
all 18668
all 18669
all 18670
spec 675 18531 688
spec 18671 13315 18672
spec 18661 54 18673
spec 18652 18311 18674
spec 18644 20 18675
mp 626 18676 694
+ 18530 13314
= 18678 18310
+ 18538 13331
= 18680 18319
+ 51 18538
+ 18682 13520
= 18683 18428
imp 18681 18684
imp 745 18685
+ 18549 13360
= 18687 8
+ 51 18549
+ 18689 13529
= 18690 759
imp 18688 18691
imp 745 18692
all 18693
+ 18561 13381
= 18695 8
+ 51 18561
+ 18697 13538
= 18698 237
imp 18696 18699
imp 764 18700
all 18701
all 18702
+ 18574 104
= 18704 8
+ 51 18574
+ 18706 586
= 18707 237
imp 18705 18708
imp 764 18709
all 18710
all 18711
all 18712
spec 792 18530 793
spec 18713 13314 18714
spec 18703 1 18715
spec 18694 18310 18716
spec 18686 104 18717
mp 745 18718 799
+ 9455 13313
= 18720 18309
+ 9464 13330
= 18722 18318
+ 58 9464
+ 18724 13566
= 18725 18459
imp 18723 18726
imp 482 18727
+ 9476 13359
= 18729 8
+ 58 9476
+ 18731 13575
= 18732 537
imp 18730 18733
imp 482 18734
all 18735
+ 9489 13380
= 18737 8
+ 58 9489
+ 18739 13584
= 18740 237
imp 18738 18741
imp 542 18742
all 18743
all 18744
+ 58 9503
+ 18746 586
= 18747 237
imp 9677 18748
imp 542 18749
all 18750
all 18751
all 18752
spec 602 9455 615
spec 18753 13313 18754
spec 18745 54 18755
spec 18736 18309 18756
spec 18728 119 18757
mp 482 18758 621
+ 9692 13612
= 18760 18486
imp 16155 18761
imp 482 18762
+ 9697 13620
= 18764 537
imp 16161 18765
imp 482 18766
all 18767
+ 9703 13628
= 18769 237
imp 16168 18770
imp 542 18771
all 18772
all 18773
spec 9717 13312 9718
spec 18774 54 18775
spec 18768 15655 18776
spec 18763 227 18777
mp 482 18778 621
mp 16153 18779 16264
mp 18721 18759 18780
mp 18679 18719 18781
mp 18637 18677 18782
mp 18595 18635 18783
mp 18537 18593 18784
= 17449 18534
+ 465 18541
= 17440 18787
+ 18787 0
= 17441 18789
imp 13801 18790
imp 18788 18791
= 17463 8
= 13257 0
= 17464 11
imp 18794 18795
imp 18793 18796
all 18797
= 17484 8
+ 17484 20
= 18800 11
imp 207 18801
imp 18799 18802
all 18803
all 18804
spec 214 17449 363
spec 18805 8829 18806
spec 18798 18534 18807
spec 18792 13318 18808
= 17440 0
+ 513 8334
+ 446 18811
+ 219 18812
+ 465 18813
+ 51 18814
+ 18815 4705
+ 18814 4704
= 18817 18533
+ 543 8343
+ 447 18819
+ 446 18820
+ 219 18821
+ 18822 4714
= 18823 18541
+ 51 18822
+ 18825 4718
= 18826 18544
imp 18824 18827
imp 745 18828
+ 572 8355
+ 448 18830
+ 447 18831
+ 446 18832
+ 18833 4728
= 18834 8
+ 51 18833
+ 18836 4732
= 18837 759
imp 18835 18838
imp 745 18839
all 18840
+ 3508 8368
+ 449 18842
+ 448 18843
+ 447 18844
+ 18845 4743
= 18846 8
+ 51 18845
+ 18848 4747
= 18849 237
imp 18847 18850
imp 764 18851
all 18852
all 18853
+ 3537 8598
+ 451 18855
+ 449 18856
+ 448 18857
+ 18858 104
= 18859 8
+ 51 18858
+ 18861 586
= 18862 237
imp 18860 18863
imp 764 18864
all 18865
all 18866
all 18867
spec 792 18814 793
spec 18868 4704 18869
spec 18854 1 18870
spec 18841 18533 18871
spec 18829 0 18872
mp 745 18873 799
+ 18813 4703
= 18875 18532
+ 18821 4713
= 18877 18540
+ 51 18821
+ 18879 4778
= 18880 18598
imp 18878 18881
imp 745 18882
+ 18832 4727
= 18884 8
+ 51 18832
+ 18886 4786
= 18887 759
imp 18885 18888
imp 745 18889
all 18890
+ 18844 4742
= 18892 8
+ 51 18844
+ 18894 4795
= 18895 237
imp 18893 18896
imp 764 18897
all 18898
all 18899
+ 18857 104
= 18901 8
+ 51 18857
+ 18903 586
= 18904 237
imp 18902 18905
imp 764 18906
all 18907
all 18908
all 18909
spec 792 18813 793
spec 18910 4703 18911
spec 18900 1 18912
spec 18891 18532 18913
spec 18883 8 18914
mp 745 18915 799
+ 18812 4702
= 18917 18531
+ 18820 4712
= 18919 18539
+ 51 18820
+ 18921 4823
= 18922 18640
imp 18920 18923
imp 745 18924
+ 18831 4726
= 18926 8
+ 51 18831
+ 18928 4831
= 18929 759
imp 18927 18930
imp 745 18931
all 18932
+ 18843 4741
= 18934 8
+ 51 18843
+ 18936 4840
= 18937 237
imp 18935 18938
imp 764 18939
all 18940
all 18941
+ 18856 104
= 18943 8
+ 51 18856
+ 18945 586
= 18946 237
imp 18944 18947
imp 764 18948
all 18949
all 18950
all 18951
spec 792 18812 793
spec 18952 4702 18953
spec 18942 1 18954
spec 18933 18531 18955
spec 18925 20 18956
mp 745 18957 799
+ 18811 4427
= 18959 18530
+ 18819 4437
= 18961 18538
+ 51 18819
+ 18963 4868
= 18964 18682
imp 18962 18965
imp 745 18966
+ 18830 4450
= 18968 8
+ 51 18830
+ 18970 4876
= 18971 759
imp 18969 18972
imp 745 18973
all 18974
+ 18842 4464
= 18976 8
+ 51 18842
+ 18978 4885
= 18979 237
imp 18977 18980
imp 764 18981
all 18982
all 18983
+ 18855 104
= 18985 8
+ 51 18855
+ 18987 586
= 18988 237
imp 18986 18989
imp 764 18990
all 18991
all 18992
all 18993
spec 792 18811 793
spec 18994 4427 18995
spec 18984 1 18996
spec 18975 18530 18997
spec 18967 104 18998
mp 745 18999 799
+ 58 8343
+ 19001 4587
= 19002 18724
imp 9941 19003
imp 482 19004
+ 58 8355
+ 19006 4594
= 19007 537
imp 9947 19008
imp 482 19009
all 19010
+ 58 8368
+ 19012 4602
= 19013 237
imp 9954 19014
imp 542 19015
all 19016
all 19017
+ 58 8598
+ 19019 586
= 19020 237
imp 8766 19021
imp 542 19022
all 19023
all 19024
all 19025
spec 602 8334 615
spec 19026 4426 19027
spec 19018 54 19028
spec 19011 9455 19029
spec 19005 119 19030
mp 482 19031 621
mp 9939 19032 9986
mp 18960 19000 19033
mp 18918 18958 19034
mp 18876 18916 19035
mp 18818 18874 19036
= 17448 18815
+ 465 18822
= 228 19039
+ 19039 0
= 17440 19041
imp 5001 19042
imp 19040 19043
= 11277 8
= 17463 11
imp 5006 19046
imp 19045 19047
all 19048
= 11269 8
+ 11269 20
= 19051 11
imp 207 19052
imp 19050 19053
all 19054
all 19055
spec 214 17448 363
spec 19056 226 19057
spec 19049 18815 19058
spec 19044 4705 19059
= 228 0
+ 8564 14472
+ 8563 14471
= 19063 18814
+ 8569 14479
= 19065 18822
+ 8572 14482
= 19067 18825
imp 19066 19068
imp 745 19069
+ 8578 14490
= 19071 8
+ 8581 14493
= 19073 759
imp 19072 19074
imp 745 19075
all 19076
+ 8588 14502
= 19078 8
+ 8591 14505
= 19080 237
imp 19079 19081
imp 764 19082
all 19083
all 19084
spec 8612 14471 8613
spec 19085 1 19086
spec 19077 18814 19087
spec 19070 0 19088
mp 745 19089 799
+ 8562 14470
= 19091 18813
+ 8568 14478
= 19093 18821
+ 8623 14536
= 19095 18879
imp 19094 19096
imp 745 19097
+ 8577 14489
= 19099 8
+ 8630 14543
= 19101 759
imp 19100 19102
imp 745 19103
all 19104
+ 8587 14501
= 19106 8
+ 8638 14551
= 19108 237
imp 19107 19109
imp 764 19110
all 19111
all 19112
spec 8654 14470 8655
spec 19113 1 19114
spec 19105 18813 19115
spec 19098 8 19116
mp 745 19117 799
+ 8336 14469
= 19119 18812
+ 8345 14477
= 19121 18820
+ 8665 14578
= 19123 18921
imp 19122 19124
imp 745 19125
+ 8357 14488
= 19127 8
+ 8672 14585
= 19129 759
imp 19128 19130
imp 745 19131
all 19132
+ 8370 14500
= 19134 8
+ 8680 14593
= 19136 237
imp 19135 19137
imp 764 19138
all 19139
all 19140
spec 10102 14469 10103
spec 19141 1 19142
spec 19133 18812 19143
spec 19126 20 19144
mp 745 19145 799
+ 8335 14468
= 19147 18811
+ 8344 14476
= 19149 18819
+ 8453 14620
= 19151 18963
imp 19150 19152
imp 745 19153
+ 8356 14487
= 19155 8
+ 8460 14627
= 19157 759
imp 19156 19158
imp 745 19159
all 19160
+ 8369 14499
= 19162 8
+ 8468 14635
= 19164 237
imp 19163 19165
imp 764 19166
all 19167
all 19168
spec 8735 14468 8736
spec 19169 1 19170
spec 19161 18811 19171
spec 19154 104 19172
mp 745 19173 799
+ 8484 14658
= 19175 19001
imp 8745 19176
imp 626 19177
+ 8491 14663
= 19179 537
imp 8751 19180
imp 626 19181
all 19182
+ 8499 14669
= 19184 237
imp 8758 19185
imp 645 19186
all 19187
all 19188
+ 8767 659
= 19190 237
imp 8766 19191
imp 645 19192
all 19193
all 19194
all 19195
spec 675 8334 688
spec 19196 469 19197
spec 19189 54 19198
spec 19183 8334 19199
spec 19178 119 19200
mp 626 19201 694
mp 8743 19202 8810
mp 19148 19174 19203
mp 19120 19146 19204
mp 19092 19118 19205
mp 19064 19090 19206
= 228 8819
imp 10144 19208
imp 8818 19209
= 11277 11
imp 12338 19211
imp 8823 19212
all 19213
spec 8834 119 8835
spec 19214 8564 19215
spec 19210 14472 19216
mp 8816 19217 8928
mp 14695 19218 14791
subst 19061 19062 18815 19207 19219
mp 19038 19060 19220
mp 4997 19221 5190
subst 18810 18816 18534 19037 19222
mp 18786 18809 19223
mp 13775 19224 14270
subst 18516 18535 18314 18785 19225
mp 18515 18529 19226
subst 18308 18315 17515 18514 19227
spec 217 17450 363
subst 18305 18306 17515 19228 19229
mp 18281 18304 19230
mp 2232 19231 2678
subst 17509 18023 17515 18280 19232
subst 17509 17515 17500 18022 19233
mp 17506 17507 19234
intro 19235
mp 17462 17504 19236
+ 17452 0
= 19238 17440
imp 19239 86
all 19240
imp 19241 86
+ 17467 0
= 19243 17463
imp 19244 86
all 19245
imp 19246 86
+ 17463 8
= 17473 19248
imp 19249 86
all 19250
imp 19251 86
imp 13225 19252
imp 19247 19253
+ 17816 0
= 19255 17484
imp 19256 86
all 19257
imp 19258 86
+ 17818 0
+ 17484 8
= 19260 19261
imp 19262 86
all 19263
imp 19264 86
imp 100 19265
imp 19259 19266
all 19267
+ 573 10203
+ 19269 0
= 19270 104
imp 19271 86
all 19272
imp 19273 86
+ 19269 20
+ 19275 0
= 19276 127
imp 19277 86
all 19278
imp 19279 86
imp 100 19280
imp 19274 19281
all 19282
all 19283
spec 136 17499 363
spec 19284 17449 19285
spec 19268 13288 19286
spec 19254 8829 19287
= 7822 228
imp 19289 86
all 19290
imp 19291 86
= 10249 11277
imp 19293 86
all 19294
imp 19295 86
+ 11277 8
= 19243 19297
imp 19298 86
all 19299
imp 19300 86
imp 10241 19301
imp 19296 19302
= 10263 11269
imp 19304 86
all 19305
imp 19306 86
+ 11269 8
= 10269 19308
imp 19309 86
all 19310
imp 19311 86
imp 100 19312
imp 19307 19313
all 19314
+ 573 0
= 19316 104
imp 19317 86
all 19318
imp 19319 86
+ 573 20
+ 19321 0
= 19322 127
imp 19323 86
all 19324
imp 19325 86
imp 100 19326
imp 19320 19327
all 19328
all 19329
spec 136 452 363
spec 19330 17448 19331
spec 19315 1355 19332
spec 19303 226 19333
= 452 17448
spec 17382 17448 17383
= 0 228
refl 17448
law 19338
subst 19337 17448 452 363 19339
mp 19335 19336 19340
mp 19292 19334 19341
mp 10228 19342 10294
mp 19242 19288 19343
mp 17437 19344 363
mp 17458 19237 19345
mp 17447 17451 19346
intro 19347
mp 17438 17439 19348
mp 15516 17433 19349
s 13243
+ 19351 0
= 19352 13060
imp 19353 86
all 19354
imp 19355 86
imp 19356 86
s 13257
+ 19358 0
= 19359 8
imp 19360 86
all 19361
imp 19362 86
imp 19363 86
imp 19364 17429
spec 250 8829 363
spec 19365 13055 19366
+ 17452 13060
s 19368
+ 19369 0
= 19370 19368
imp 19371 86
all 19372
imp 19373 86
+ 17499 13055
spec 164 19375 363
+ 17440 19351
+ 19377 0
= 19378 19368
imp 19379 86
all 19380
imp 19381 86
= 19370 19377
imp 19383 86
all 19384
imp 19385 86
+ 17467 13092
s 19387
+ 19388 0
+ 17463 19358
= 19389 19390
imp 19391 86
all 19392
imp 19393 86
+ 19390 0
= 19395 8
imp 19396 86
all 19397
imp 19398 86
= 19389 8
imp 19400 86
all 19401
imp 19402 86
imp 19399 19403
imp 19394 19404
+ 17816 13132
s 19406
+ 19407 0
= 19408 20
imp 19409 86
all 19410
imp 19411 86
= 19408 8
imp 19413 86
all 19414
imp 19415 86
imp 100 19416
imp 19412 19417
all 19418
s 8829
+ 17449 19420
s 19375
spec 117 19422 363
spec 19419 19421 19423
spec 19405 19375 19424
+ 19422 1
= 19426 19421
spec 19384 1 363
+ 19369 1
= 19429 0
= 0 19377
= 19377 0
+ 449 13300
+ 448 19433
+ 447 19434
+ 446 19435
+ 445 19436
+ 465 19437
+ 51 19438
+ 18534 19439
+ 18533 19438
= 19441 17514
+ 451 13341
+ 449 19443
+ 448 19444
+ 447 19445
+ 483 19446
+ 219 19447
+ 18541 19448
= 19449 17537
+ 51 19448
+ 18544 19451
= 19452 17541
imp 19450 19453
imp 745 19454
+ 453 16300
+ 451 19456
+ 449 19457
+ 448 19458
+ 513 19459
+ 446 19460
+ 18552 19461
= 19462 8
+ 51 19461
+ 18555 19464
= 19465 759
imp 19463 19466
imp 745 19467
all 19468
+ 485 16316
+ 453 19470
+ 451 19471
+ 449 19472
+ 543 19473
+ 447 19474
+ 18564 19475
= 19476 8
+ 51 19475
+ 18567 19478
= 19479 237
imp 19477 19480
imp 764 19481
all 19482
all 19483
spec 18587 19438 18588
spec 19484 1 19485
spec 19469 17514 19486
spec 19455 0 19487
mp 745 19488 799
+ 18532 19437
= 19490 17513
+ 18540 19447
= 19492 17536
+ 51 19447
+ 18598 19494
= 19495 17599
imp 19493 19496
imp 745 19497
+ 18551 19460
= 19499 8
+ 51 19460
+ 18605 19501
= 19502 759
imp 19500 19503
imp 745 19504
all 19505
+ 18563 19474
= 19507 8
+ 51 19474
+ 18613 19509
= 19510 237
imp 19508 19511
imp 764 19512
all 19513
all 19514
spec 18629 19437 18630
spec 19515 1 19516
spec 19506 17513 19517
spec 19498 8 19518
mp 745 19519 799
+ 18531 19436
= 19521 17512
+ 18539 19446
= 19523 17535
+ 58 19446
+ 18640 19525
= 19526 17642
imp 19524 19527
imp 626 19528
+ 18550 19459
= 19530 8
+ 58 19459
+ 18647 19532
= 19533 537
imp 19531 19534
imp 626 19535
all 19536
+ 18562 19473
= 19538 8
+ 58 19473
+ 18655 19540
= 19541 237
imp 19539 19542
imp 645 19543
all 19544
all 19545
spec 18671 19436 18672
spec 19546 54 19547
spec 19537 17512 19548
spec 19529 20 19549
mp 626 19550 694
+ 18530 19435
= 19552 17511
+ 18538 19445
= 19554 17534
+ 51 19445
+ 18682 19556
= 19557 17685
imp 19555 19558
imp 745 19559
+ 18549 19458
= 19561 8
+ 51 19458
+ 18689 19563
= 19564 759
imp 19562 19565
imp 745 19566
all 19567
+ 18561 19472
= 19569 8
+ 51 19472
+ 18697 19571
= 19572 237
imp 19570 19573
imp 764 19574
all 19575
all 19576
spec 18713 19435 18714
spec 19577 1 19578
spec 19568 17511 19579
spec 19560 104 19580
mp 745 19581 799
+ 9455 19434
= 19583 17510
+ 9464 19444
= 19585 17533
+ 51 19444
+ 18724 19587
= 19588 17728
imp 19586 19589
imp 482 19590
+ 9476 19457
= 19592 8
+ 51 19457
+ 18731 19594
= 19595 537
imp 19593 19596
imp 482 19597
all 19598
+ 9489 19471
= 19600 8
+ 51 19471
+ 18739 19602
= 19603 237
imp 19601 19604
imp 542 19605
all 19606
all 19607
spec 18753 19434 18754
spec 19608 54 19609
spec 19599 17510 19610
spec 19591 119 19611
mp 482 19612 621
+ 4425 19433
= 19614 13301
+ 4435 19443
= 19616 13342
+ 51 19443
+ 9692 19618
= 19619 17767
imp 19617 19620
imp 482 19621
+ 4448 19456
= 19623 8
+ 51 19456
+ 9697 19625
= 19626 537
imp 19624 19627
imp 482 19628
all 19629
+ 4462 19470
= 19631 8
+ 51 19470
+ 9703 19633
= 19634 237
imp 19632 19635
imp 542 19636
all 19637
all 19638
spec 9717 19433 9718
spec 19639 54 19640
spec 19630 13301 19641
spec 19622 227 19642
mp 482 19643 621
+ 467 13300
= 19645 13300
+ 487 13341
= 19647 13341
+ 51 13341
+ 4645 19649
= 19650 13657
imp 19648 19651
imp 482 19652
+ 517 16300
= 19654 8
+ 51 16300
+ 4650 19656
= 19657 537
imp 19655 19658
imp 482 19659
all 19660
+ 547 16316
= 19662 8
+ 51 16316
+ 4656 19664
= 19665 237
imp 19663 19666
imp 542 19667
all 19668
all 19669
spec 5939 13300 5940
spec 19670 54 19671
spec 19661 13300 19672
spec 19653 226 19673
mp 482 19674 621
+ 466 13299
= 19676 13299
+ 486 13340
= 19678 13340
+ 940 13700
= 19680 13700
imp 19679 19681
imp 745 19682
+ 516 16299
= 19684 8
+ 948 16612
= 19686 759
imp 19685 19687
imp 745 19688
all 19689
+ 546 16315
= 19691 8
+ 957 16620
= 19693 237
imp 19692 19694
imp 764 19695
all 19696
all 19697
spec 974 13299 975
spec 19698 1 19699
spec 19690 13299 19700
spec 19683 450 19701
mp 745 19702 799
+ 981 13739
= 19704 13739
imp 626 19705
imp 626 19706
= 19704 537
imp 987 19708
imp 626 19709
all 19710
= 19704 237
imp 987 19712
imp 645 19713
all 19714
all 19715
spec 16255 54 16256
spec 19716 54 19717
spec 19711 54 19718
spec 19707 452 19719
mp 626 19720 694
mp 626 19721 694
mp 19677 19703 19722
mp 19646 19675 19723
mp 19615 19644 19724
mp 19584 19613 19725
mp 19553 19582 19726
mp 19522 19551 19727
mp 19491 19520 19728
mp 19442 19489 19729
= 19420 19439
= 19351 0
= 19377 18789
imp 19732 19733
imp 18788 19734
= 19358 0
= 19390 11
imp 19736 19737
imp 18793 19738
all 19739
spec 18805 19420 18806
spec 19740 18534 19741
spec 19735 19439 19742
mp 18786 19743 19223
+ 54 8829
+ 54 13243
= 19746 0
+ 1557 13318
+ 1556 13317
= 19749 19438
+ 1563 13334
= 19751 19448
+ 1567 13349
= 19753 19451
imp 19752 19754
imp 745 19755
+ 1573 13363
= 19757 8
+ 1577 13370
= 19759 759
imp 19758 19760
imp 745 19761
all 19762
+ 1584 13384
= 19764 8
+ 1588 13391
= 19766 237
imp 19765 19767
imp 764 19768
all 19769
all 19770
spec 1613 13317 1614
spec 19771 1 19772
spec 19763 19438 19773
spec 19756 0 19774
mp 745 19775 799
+ 475 13316
= 19777 19437
+ 500 13333
= 19779 19447
+ 1624 13428
= 19781 19494
imp 19780 19782
imp 745 19783
+ 530 13362
= 19785 8
+ 1632 13437
= 19787 759
imp 19786 19788
imp 745 19789
all 19790
+ 560 13383
= 19792 8
+ 1641 13446
= 19794 237
imp 19793 19795
imp 764 19796
all 19797
all 19798
spec 2976 13316 2977
spec 19799 1 19800
spec 19791 19437 19801
spec 19784 8 19802
mp 745 19803 799
+ 459 13315
= 19805 19436
+ 499 13332
= 19807 19446
+ 701 13474
= 19809 19525
imp 19808 19810
imp 626 19811
+ 529 13361
= 19813 8
+ 710 13483
= 19815 537
imp 19814 19816
imp 626 19817
all 19818
+ 559 13382
= 19820 8
+ 719 13492
= 19822 237
imp 19821 19823
imp 645 19824
all 19825
all 19826
spec 2359 13315 2360
spec 19827 54 19828
spec 19819 19436 19829
spec 19812 20 19830
mp 626 19831 694
+ 458 13314
= 19833 19435
+ 498 13331
= 19835 19445
+ 749 13520
= 19837 19556
imp 19836 19838
imp 745 19839
+ 528 13360
= 19841 8
+ 757 13529
= 19843 759
imp 19842 19844
imp 745 19845
all 19846
+ 558 13381
= 19848 8
+ 768 13538
= 19850 237
imp 19849 19851
imp 764 19852
all 19853
all 19854
spec 1736 13314 1737
spec 19855 1 19856
spec 19847 19435 19857
spec 19840 104 19858
mp 745 19859 799
+ 457 13313
= 19861 19434
+ 497 13330
= 19863 19444
+ 806 13566
= 19865 19587
imp 19864 19866
imp 745 19867
+ 527 13359
= 19869 8
+ 814 13575
= 19871 759
imp 19870 19872
imp 745 19873
all 19874
+ 557 13380
= 19876 8
+ 823 13584
= 19878 237
imp 19877 19879
imp 764 19880
all 19881
all 19882
spec 1775 13313 1776
spec 19883 1 19884
spec 19875 19434 19885
spec 19868 119 19886
mp 745 19887 799
+ 456 13312
= 19889 19433
+ 496 13329
= 19891 19443
+ 851 13612
= 19893 19618
imp 19892 19894
imp 745 19895
+ 526 13358
= 19897 8
+ 859 13620
= 19899 759
imp 19898 19900
imp 745 19901
all 19902
+ 556 13379
= 19904 8
+ 868 13628
= 19906 237
imp 19905 19907
imp 764 19908
all 19909
all 19910
spec 1814 13312 1815
spec 19911 1 19912
spec 19903 19433 19913
spec 19896 227 19914
mp 745 19915 799
+ 896 13655
= 19917 19649
imp 15051 19918
imp 745 19919
+ 904 13663
= 19921 759
imp 15057 19922
imp 745 19923
all 19924
+ 913 13671
= 19926 237
imp 15064 19927
imp 764 19928
all 19929
all 19930
spec 1853 13311 1854
spec 19931 1 19932
spec 19925 13300 19933
spec 19920 226 19934
mp 745 19935 799
mp 15049 19936 15131
mp 19890 19916 19937
mp 19862 19888 19938
mp 19834 19860 19939
mp 19806 19832 19940
mp 19778 19804 19941
mp 19750 19776 19942
= 19746 1941
imp 13801 19944
imp 1940 19945
+ 54 13257
= 19947 11
imp 18794 19948
imp 1945 19949
all 19950
spec 1955 8829 1956
spec 19951 1557 19952
spec 19946 13318 19953
mp 1938 19954 2058
mp 13775 19955 14270
subst 19747 19748 19439 19943 19956
spec 217 8829 363
subst 19732 19745 19439 19957 19958
mp 19731 19744 19959
subst 19432 19440 17515 19730 19960
refl 19421
law 19962
subst 19431 19421 17515 19961 19963
= 19422 17515
= 19369 18282
= 19429 18284
imp 2236 19967
imp 19966 19968
= 19388 8
+ 19388 1
= 19971 11
imp 2236 19972
imp 19970 19973
all 19974
= 19407 8
+ 19407 20
= 19977 11
imp 207 19978
imp 19976 19979
all 19980
all 19981
spec 214 19422 363
spec 19982 1 19983
spec 19975 17515 19984
spec 19969 2105 19985
= 19369 0
+ 54 19375
+ 54 19368
= 19989 0
= 19375 18314
= 19368 0
= 19989 1941
imp 19992 19993
imp 1940 19994
= 19387 0
+ 54 19387
= 19997 11
imp 19996 19998
imp 1945 19999
all 20000
spec 1955 19375 1956
spec 20001 1557 20002
spec 19995 18314 20003
mp 1938 20004 2058
+ 17523 14279
+ 17522 14278
= 20007 18313
+ 17531 14286
= 20009 18322
+ 17539 14289
= 20011 18325
imp 20010 20012
imp 745 20013
+ 17549 14297
= 20015 8
+ 17552 14300
= 20017 759
imp 20016 20018
imp 745 20019
all 20020
+ 17562 14309
= 20022 8
+ 17565 14312
= 20024 237
imp 20023 20025
imp 764 20026
all 20027
all 20028
spec 17586 14278 17587
spec 20029 1 20030
spec 20021 18313 20031
spec 20014 0 20032
mp 745 20033 799
+ 17521 14277
= 20035 18312
+ 17530 14285
= 20037 18321
+ 17597 14328
= 20039 18366
imp 20038 20040
imp 745 20041
+ 17548 14296
= 20043 8
+ 17605 14335
= 20045 759
imp 20044 20046
imp 745 20047
all 20048
+ 17561 14308
= 20050 8
+ 17613 14343
= 20052 237
imp 20051 20053
imp 764 20054
all 20055
all 20056
spec 17629 14277 17630
spec 20057 1 20058
spec 20049 18312 20059
spec 20042 8 20060
mp 745 20061 799
+ 17520 14276
= 20063 18311
+ 17529 14284
= 20065 18320
+ 17640 14359
= 20067 18397
imp 20066 20068
imp 482 20069
+ 17547 14295
= 20071 8
+ 17648 14366
= 20073 537
imp 20072 20074
imp 482 20075
all 20076
+ 17560 14307
= 20078 8
+ 17656 14374
= 20080 237
imp 20079 20081
imp 542 20082
all 20083
all 20084
spec 17672 14276 17673
spec 20085 54 20086
spec 20077 18311 20087
spec 20070 20 20088
mp 482 20089 621
+ 17519 14275
= 20091 18310
+ 17528 14283
= 20093 18319
+ 17683 14390
= 20095 18428
imp 20094 20096
imp 745 20097
+ 17546 14294
= 20099 8
+ 17691 14397
= 20101 759
imp 20100 20102
imp 745 20103
all 20104
+ 17559 14306
= 20106 8
+ 17699 14405
= 20108 237
imp 20107 20109
imp 764 20110
all 20111
all 20112
spec 17715 14275 17716
spec 20113 1 20114
spec 20105 18310 20115
spec 20098 104 20116
mp 745 20117 799
+ 17518 4426
= 20119 18309
+ 17527 4436
= 20121 18318
+ 17726 14417
= 20123 18459
imp 20122 20124
imp 626 20125
+ 17545 4449
= 20127 8
+ 17734 14422
= 20129 537
imp 20128 20130
imp 626 20131
all 20132
+ 17558 4463
= 20134 8
+ 17742 14428
= 20136 237
imp 20135 20137
imp 645 20138
all 20139
all 20140
spec 17758 4426 17759
spec 20141 54 20142
spec 20133 18309 20143
spec 20126 119 20144
mp 626 20145 694
+ 17765 4618
= 20147 18486
imp 17079 20148
imp 482 20149
+ 17771 4625
= 20151 537
imp 17085 20152
imp 482 20153
all 20154
+ 17777 4633
= 20156 237
imp 17092 20157
imp 542 20158
all 20159
all 20160
spec 17791 4425 17792
spec 20161 54 20162
spec 20155 15655 20163
spec 20150 227 20164
mp 482 20165 621
mp 17077 20166 17124
mp 20120 20146 20167
mp 20092 20118 20168
mp 20064 20090 20169
mp 20036 20062 20170
mp 20008 20034 20171
= 19368 17807
imp 14454 20173
imp 17806 20174
= 19387 11
imp 14458 20176
imp 17811 20177
all 20178
spec 17823 13055 17824
spec 20179 17523 20180
spec 20175 14279 20181
mp 17804 20182 18016
mp 14453 20183 14794
subst 19992 20006 18314 20172 20184
mp 19991 20005 20185
subst 19990 18315 17515 18514 20186
spec 217 19375 363
subst 19987 19988 17515 20187 20188
mp 19965 19986 20189
mp 2232 20190 2678
subst 19430 18023 17515 18280 20191
subst 19430 17515 19421 19964 20192
mp 19427 19428 20193
intro 20194
mp 19386 19425 20195
+ 17440 0
= 20197 17452
imp 20198 86
all 20199
imp 20200 86
+ 17463 0
= 20202 17467
imp 20203 86
all 20204
imp 20205 86
+ 17467 8
= 19395 20207
imp 20208 86
all 20209
imp 20210 86
imp 19363 20211
imp 20206 20212
+ 17484 0
= 20214 17816
imp 20215 86
all 20216
imp 20217 86
+ 18800 0
+ 17816 8
= 20219 20220
imp 20221 86
all 20222
imp 20223 86
imp 100 20224
imp 20218 20225
all 20226
+ 11292 514
+ 20228 0
= 20229 104
imp 20230 86
all 20231
imp 20232 86
+ 20228 20
+ 20234 0
= 20235 127
imp 20236 86
all 20237
imp 20238 86
imp 100 20239
imp 20233 20240
all 20241
all 20242
spec 136 17449 363
spec 20243 17499 20244
spec 20227 19420 20245
spec 20213 13055 20246
+ 228 0
= 20248 484
imp 20249 86
all 20250
imp 20251 86
+ 11277 0
= 20253 514
imp 20254 86
all 20255
imp 20256 86
= 20202 11204
imp 20258 86
all 20259
imp 20260 86
imp 11190 20261
imp 20257 20262
+ 11269 0
= 20264 544
imp 20265 86
all 20266
imp 20267 86
+ 19051 0
+ 544 8
= 20269 20270
imp 20271 86
all 20272
imp 20273 86
imp 100 20274
imp 20268 20275
all 20276
+ 11292 0
= 20278 104
imp 20279 86
all 20280
imp 20281 86
+ 11292 20
+ 20283 0
= 20284 127
imp 20285 86
all 20286
imp 20287 86
imp 100 20288
imp 20282 20289
all 20290
all 20291
spec 136 17448 363
spec 20292 452 20293
spec 20277 226 20294
spec 20263 1355 20295
= 17448 452
= 20253 8
imp 20298 86
all 20299
imp 20300 86
imp 19061 20301
spec 102 17448 363
spec 20302 452 20303
mp 20297 20304 363
mp 20252 20296 20305
mp 11177 20306 11249
mp 20201 20247 20307
mp 19356 20308 363
mp 19382 20196 20309
mp 19374 19376 20310
intro 20311
mp 19357 19367 20312
mp 17318 19350 20313
mp 13056 17425 20314
intro 20315
= 7822 104
imp 20317 86
all 20318
imp 20319 86
imp 20320 86
imp 17327 86
imp 20322 3351
spec 204 452 363
spec 20323 20 20324
+ 11153 104
s 20326
+ 20327 0
= 20328 20326
imp 20329 86
all 20330
imp 20331 86
spec 164 10005 363
+ 11281 484
+ 20334 0
= 20335 20326
imp 20336 86
all 20337
imp 20338 86
= 20328 20334
imp 20340 86
all 20341
imp 20342 86
+ 514 452
+ 20344 119
s 20345
+ 20346 0
+ 11297 514
= 20347 20348
imp 20349 86
all 20350
imp 20351 86
+ 20348 0
= 20353 8
imp 20354 86
all 20355
imp 20356 86
= 20347 8
imp 20358 86
all 20359
imp 20360 86
imp 20357 20361
imp 20352 20362
+ 544 484
+ 20364 227
s 20365
+ 20366 0
= 20367 20
imp 20368 86
all 20369
imp 20370 86
= 20367 8
imp 20372 86
all 20373
imp 20374 86
imp 100 20375
imp 20371 20376
all 20377
+ 11330 452
s 10005
spec 117 20380 363
spec 20378 20379 20381
spec 20363 10005 20382
+ 20380 227
= 20384 20379
spec 20341 227 363
+ 20327 226
= 20387 0
+ 447 17510
+ 446 20389
+ 445 20390
+ 465 20391
+ 51 20392
= 0 20334
= 20334 0
+ 11352 13804
+ 11351 13803
= 20397 20392
+ 11360 13809
+ 448 17533
+ 447 20400
+ 483 20401
+ 219 20402
= 20399 20403
+ 11366 13812
+ 51 20403
= 20405 20406
imp 20404 20407
imp 745 20408
+ 11376 13818
= 20410 8
+ 11379 13821
= 20412 759
imp 20411 20413
imp 745 20414
all 20415
+ 11389 13828
= 20417 8
+ 11392 13831
= 20419 237
imp 20418 20420
imp 764 20421
all 20422
all 20423
spec 11413 13803 11414
spec 20424 1 20425
spec 20416 20392 20426
spec 20409 0 20427
mp 745 20428 799
+ 11350 13802
= 20430 20391
+ 11359 13808
= 20432 20402
+ 11424 13860
+ 51 20402
= 20434 20435
imp 20433 20436
imp 745 20437
+ 11375 13817
= 20439 8
+ 11432 13867
= 20441 759
imp 20440 20442
imp 745 20443
all 20444
+ 11388 13827
= 20446 8
+ 11440 13875
= 20448 237
imp 20447 20449
imp 764 20450
all 20451
all 20452
spec 11456 13802 11457
spec 20453 1 20454
spec 20445 20391 20455
spec 20438 8 20456
mp 745 20457 799
+ 11349 13315
= 20459 20390
+ 11358 13332
= 20461 20401
+ 11467 13902
+ 58 20401
= 20463 20464
imp 20462 20465
imp 482 20466
+ 11374 13361
= 20468 8
+ 11475 13909
= 20470 537
imp 20469 20471
imp 482 20472
all 20473
+ 11387 13382
= 20475 8
+ 11483 13917
= 20477 237
imp 20476 20478
imp 542 20479
all 20480
all 20481
spec 11499 13315 11500
spec 20482 54 20483
spec 20474 20390 20484
spec 20467 20 20485
mp 482 20486 621
+ 11348 13314
= 20488 20389
+ 11357 13331
= 20490 20400
+ 11510 13520
+ 51 20400
= 20492 20493
imp 20491 20494
imp 745 20495
+ 11373 13360
= 20497 8
+ 11518 13529
= 20499 759
imp 20498 20500
imp 745 20501
all 20502
+ 11386 13381
= 20504 8
+ 11526 13538
= 20506 237
imp 20505 20507
imp 764 20508
all 20509
all 20510
spec 11542 13314 11543
spec 20511 1 20512
spec 20503 20389 20513
spec 20496 104 20514
mp 745 20515 799
+ 11347 13313
= 20517 17510
+ 11356 13330
= 20519 17533
+ 11553 13566
+ 51 17533
= 20521 20522
imp 20520 20523
imp 745 20524
+ 11372 13359
= 20526 8
+ 11560 13575
= 20528 759
imp 20527 20529
imp 745 20530
all 20531
+ 11385 13380
= 20533 8
+ 11568 13584
= 20535 237
imp 20534 20536
imp 764 20537
all 20538
all 20539
spec 11584 13313 11585
spec 20540 1 20541
spec 20532 17510 20542
spec 20525 119 20543
mp 745 20544 799
+ 11591 13612
= 20546 17767
imp 15023 20547
imp 482 20548
+ 11596 13620
= 20550 537
imp 15029 20551
imp 482 20552
all 20553
+ 11602 13628
= 20555 237
imp 15036 20556
imp 542 20557
all 20558
all 20559
spec 11616 13312 11617
spec 20560 54 20561
spec 20554 13301 20562
spec 20549 227 20563
mp 482 20564 621
mp 15021 20565 15132
mp 20518 20545 20566
mp 20489 20516 20567
mp 20460 20487 20568
mp 20431 20458 20569
mp 20398 20429 20570
= 20334 11632
imp 5542 20572
imp 11631 20573
= 20348 11
imp 15147 20575
imp 11636 20576
all 20577
spec 11649 452 11650
spec 20578 11352 20579
spec 20574 13804 20580
mp 11629 20581 12083
mp 14121 20582 14267
subst 20395 20396 20393 20571 20583
refl 20379
law 20585
subst 20394 20379 20393 20584 20586
+ 447 13302
+ 446 20588
+ 445 20589
+ 465 20590
+ 51 20591
+ 20592 8564
+ 20591 8563
= 20594 20392
+ 448 13343
+ 447 20596
+ 483 20597
+ 219 20598
+ 20599 8569
= 20600 20403
+ 51 20599
+ 20602 8572
= 20603 20406
imp 20601 20604
imp 745 20605
+ 449 16302
+ 448 20607
+ 513 20608
+ 446 20609
+ 20610 8578
= 20611 8
+ 51 20610
+ 20613 8581
= 20614 759
imp 20612 20615
imp 745 20616
all 20617
+ 451 16318
+ 449 20619
+ 543 20620
+ 447 20621
+ 20622 8588
= 20623 8
+ 51 20622
+ 20625 8591
= 20626 237
imp 20624 20627
imp 764 20628
all 20629
all 20630
+ 453 16335
+ 451 20632
+ 572 20633
+ 448 20634
+ 20635 104
= 20636 8
+ 51 20635
+ 20638 586
= 20639 237
imp 20637 20640
imp 764 20641
all 20642
all 20643
all 20644
spec 792 20591 793
spec 20645 8563 20646
spec 20631 1 20647
spec 20618 20392 20648
spec 20606 0 20649
mp 745 20650 799
+ 20590 8562
= 20652 20391
+ 20598 8568
= 20654 20402
+ 51 20598
+ 20656 8623
= 20657 20435
imp 20655 20658
imp 745 20659
+ 20609 8577
= 20661 8
+ 51 20609
+ 20663 8630
= 20664 759
imp 20662 20665
imp 745 20666
all 20667
+ 20621 8587
= 20669 8
+ 51 20621
+ 20671 8638
= 20672 237
imp 20670 20673
imp 764 20674
all 20675
all 20676
+ 20634 104
= 20678 8
+ 51 20634
+ 20680 586
= 20681 237
imp 20679 20682
imp 764 20683
all 20684
all 20685
all 20686
spec 792 20590 793
spec 20687 8562 20688
spec 20677 1 20689
spec 20668 20391 20690
spec 20660 8 20691
mp 745 20692 799
+ 20589 8336
= 20694 20390
+ 20597 8345
= 20696 20401
+ 58 20597
+ 20698 8665
= 20699 20464
imp 20697 20700
imp 482 20701
+ 20608 8357
= 20703 8
+ 58 20608
+ 20705 8672
= 20706 537
imp 20704 20707
imp 482 20708
all 20709
+ 20620 8370
= 20711 8
+ 58 20620
+ 20713 8680
= 20714 237
imp 20712 20715
imp 542 20716
all 20717
all 20718
+ 20633 104
= 20720 8
+ 58 20633
+ 20722 586
= 20723 237
imp 20721 20724
imp 542 20725
all 20726
all 20727
all 20728
spec 602 20589 615
spec 20729 8336 20730
spec 20719 54 20731
spec 20710 20390 20732
spec 20702 20 20733
mp 482 20734 621
+ 20588 8335
= 20736 20389
+ 20596 8344
= 20738 20400
+ 51 20596
+ 20740 8453
= 20741 20493
imp 20739 20742
imp 745 20743
+ 20607 8356
= 20745 8
+ 51 20607
+ 20747 8460
= 20748 759
imp 20746 20749
imp 745 20750
all 20751
+ 20619 8369
= 20753 8
+ 51 20619
+ 20755 8468
= 20756 237
imp 20754 20757
imp 764 20758
all 20759
all 20760
+ 20632 104
= 20762 8
+ 51 20632
+ 20764 586
= 20765 237
imp 20763 20766
imp 764 20767
all 20768
all 20769
all 20770
spec 792 20588 793
spec 20771 8335 20772
spec 20761 1 20773
spec 20752 20389 20774
spec 20744 104 20775
mp 745 20776 799
+ 13302 8334
= 20778 17510
+ 13343 8343
= 20780 17533
+ 51 13343
+ 20782 8484
= 20783 20522
imp 20781 20784
imp 745 20785
+ 16302 8355
= 20787 8
+ 51 16302
+ 20789 8491
= 20790 759
imp 20788 20791
imp 745 20792
all 20793
+ 16318 8368
= 20795 8
+ 51 16318
+ 20797 8499
= 20798 237
imp 20796 20799
imp 764 20800
all 20801
all 20802
+ 51 16335
+ 20804 586
= 20805 237
imp 16505 20806
imp 764 20807
all 20808
all 20809
all 20810
spec 792 13302 793
spec 20811 8334 20812
spec 20803 1 20813
spec 20794 17510 20814
spec 20786 119 20815
mp 745 20816 799
+ 13614 8511
= 20818 17767
imp 16523 20819
imp 626 20820
+ 16530 8516
= 20822 537
imp 16529 20823
imp 626 20824
all 20825
+ 16538 8522
= 20827 237
imp 16537 20828
imp 645 20829
all 20830
all 20831
+ 16547 659
= 20833 237
imp 16546 20834
imp 645 20835
all 20836
all 20837
all 20838
spec 675 13301 688
spec 20839 468 20840
spec 20832 54 20841
spec 20826 13301 20842
spec 20821 227 20843
mp 626 20844 694
mp 16521 20845 16671
mp 20779 20817 20846
mp 20737 20777 20847
mp 20695 20735 20848
mp 20653 20693 20849
mp 20595 20651 20850
= 20380 20592
+ 465 20599
= 20327 20853
+ 20853 0
= 20387 20855
imp 12338 20856
imp 20854 20857
= 20346 8
+ 20346 450
= 20860 11
imp 5001 20861
imp 20859 20862
all 20863
= 20366 8
+ 20366 20
= 20866 11
imp 207 20867
imp 20865 20868
all 20869
all 20870
spec 214 20380 363
spec 20871 227 20872
spec 20864 20592 20873
spec 20858 8564 20874
= 20327 0
+ 54 10005
+ 54 20326
= 20878 0
+ 447 15656
+ 446 20880
+ 445 20881
+ 465 20882
+ 51 20883
+ 1557 20884
+ 1556 20883
= 20886 20591
+ 448 15666
+ 447 20888
+ 483 20889
+ 219 20890
+ 1563 20891
= 20892 20599
+ 51 20891
+ 1567 20894
= 20895 20602
imp 20893 20896
imp 745 20897
+ 449 15679
+ 448 20899
+ 513 20900
+ 446 20901
+ 1573 20902
= 20903 8
+ 51 20902
+ 1577 20905
= 20906 759
imp 20904 20907
imp 745 20908
all 20909
+ 451 15693
+ 449 20911
+ 543 20912
+ 447 20913
+ 1584 20914
= 20915 8
+ 51 20914
+ 1588 20917
= 20918 237
imp 20916 20919
imp 764 20920
all 20921
all 20922
spec 1613 20883 1614
spec 20923 1 20924
spec 20910 20591 20925
spec 20898 0 20926
mp 745 20927 799
+ 475 20882
= 20929 20590
+ 500 20890
= 20931 20598
+ 51 20890
+ 1624 20933
= 20934 20656
imp 20932 20935
imp 745 20936
+ 530 20901
= 20938 8
+ 51 20901
+ 1632 20940
= 20941 759
imp 20939 20942
imp 745 20943
all 20944
+ 560 20913
= 20946 8
+ 51 20913
+ 1641 20948
= 20949 237
imp 20947 20950
imp 764 20951
all 20952
all 20953
spec 2976 20882 2977
spec 20954 1 20955
spec 20945 20590 20956
spec 20937 8 20957
mp 745 20958 799
+ 459 20881
= 20960 20589
+ 499 20889
= 20962 20597
+ 58 20889
+ 701 20964
= 20965 20698
imp 20963 20966
imp 626 20967
+ 529 20900
= 20969 8
+ 58 20900
+ 710 20971
= 20972 537
imp 20970 20973
imp 626 20974
all 20975
+ 559 20912
= 20977 8
+ 58 20912
+ 719 20979
= 20980 237
imp 20978 20981
imp 645 20982
all 20983
all 20984
spec 2359 20881 2360
spec 20985 54 20986
spec 20976 20589 20987
spec 20968 20 20988
mp 626 20989 694
+ 458 20880
= 20991 20588
+ 498 20888
= 20993 20596
+ 51 20888
+ 749 20995
= 20996 20740
imp 20994 20997
imp 745 20998
+ 528 20899
= 21000 8
+ 51 20899
+ 757 21002
= 21003 759
imp 21001 21004
imp 745 21005
all 21006
+ 558 20911
= 21008 8
+ 51 20911
+ 768 21010
= 21011 237
imp 21009 21012
imp 764 21013
all 21014
all 21015
spec 1736 20880 1737
spec 21016 1 21017
spec 21007 20588 21018
spec 20999 104 21019
mp 745 21020 799
+ 51 15666
+ 806 21022
= 21023 20782
imp 16840 21024
imp 745 21025
+ 51 15679
+ 814 21027
= 21028 759
imp 16846 21029
imp 745 21030
all 21031
+ 51 15693
+ 823 21033
= 21034 237
imp 16853 21035
imp 764 21036
all 21037
all 21038
spec 1775 15656 1776
spec 21039 1 21040
spec 21032 13302 21041
spec 21026 119 21042
mp 745 21043 799
mp 16838 21044 16914
mp 20992 21021 21045
mp 20961 20990 21046
mp 20930 20959 21047
mp 20887 20928 21048
= 10005 20884
= 20326 0
= 20878 1941
imp 21051 21052
imp 1940 21053
= 20345 0
+ 54 20345
= 21056 11
imp 21055 21057
imp 1945 21058
all 21059
spec 1955 10005 1956
spec 21060 1557 21061
spec 21054 20884 21062
mp 1938 21063 2058
+ 219 20881
+ 465 21065
+ 51 21066
+ 21067 1049
+ 21066 473
= 21069 20883
+ 446 20889
+ 219 21071
+ 21072 493
= 21073 20891
+ 51 21072
+ 21075 1060
= 21076 20894
imp 21074 21077
imp 745 21078
+ 447 20900
+ 446 21080
+ 21081 523
= 21082 8
+ 51 21081
+ 21084 1070
= 21085 759
imp 21083 21086
imp 745 21087
all 21088
+ 448 20912
+ 447 21090
+ 21091 553
= 21092 8
+ 51 21091
+ 21094 1081
= 21095 237
imp 21093 21096
imp 764 21097
all 21098
all 21099
+ 453 15708
+ 451 21101
+ 449 21102
+ 448 21103
+ 21104 104
= 21105 8
+ 51 21104
+ 21107 586
= 21108 237
imp 21106 21109
imp 764 21110
all 21111
all 21112
all 21113
spec 792 21066 793
spec 21114 473 21115
spec 21100 1 21116
spec 21089 20883 21117
spec 21079 0 21118
mp 745 21119 799
+ 21065 472
= 21121 20882
+ 21071 492
= 21123 20890
+ 51 21071
+ 21125 629
= 21126 20933
imp 21124 21127
imp 745 21128
+ 21080 522
= 21130 8
+ 51 21080
+ 21132 638
= 21133 759
imp 21131 21134
imp 745 21135
all 21136
+ 21090 552
= 21138 8
+ 51 21090
+ 21140 648
= 21141 237
imp 21139 21142
imp 764 21143
all 21144
all 21145
+ 21103 104
= 21147 8
+ 51 21103
+ 21149 586
= 21150 237
imp 21148 21151
imp 764 21152
all 21153
all 21154
all 21155
spec 792 21065 793
spec 21156 472 21157
spec 21146 1 21158
spec 21137 20882 21159
spec 21129 8 21160
mp 745 21161 799
+ 20881 471
= 21163 20881
+ 20889 491
= 21165 20889
+ 51 20889
+ 21167 700
= 21168 20964
imp 21166 21169
imp 626 21170
+ 20900 521
= 21172 8
+ 51 20900
+ 21174 709
= 21175 537
imp 21173 21176
imp 626 21177
all 21178
+ 20912 551
= 21180 8
+ 51 20912
+ 21182 718
= 21183 237
imp 21181 21184
imp 645 21185
all 21186
all 21187
+ 21102 104
= 21189 8
+ 51 21102
+ 21191 659
= 21192 237
imp 21190 21193
imp 645 21194
all 21195
all 21196
all 21197
spec 675 20881 688
spec 21198 471 21199
spec 21188 54 21200
spec 21179 20881 21201
spec 21171 20 21202
mp 626 21203 694
+ 20880 470
= 21205 20880
+ 20888 490
= 21207 20888
+ 20995 748
= 21209 20995
imp 21208 21210
imp 745 21211
+ 20899 520
= 21213 8
+ 21002 756
= 21215 759
imp 21214 21216
imp 745 21217
all 21218
+ 20911 550
= 21220 8
+ 21010 767
= 21222 237
imp 21221 21223
imp 764 21224
all 21225
all 21226
+ 21101 104
= 21228 8
+ 51 21101
+ 21230 586
= 21231 237
imp 21229 21232
imp 764 21233
all 21234
all 21235
all 21236
spec 792 20880 793
spec 21237 470 21238
spec 21227 1 21239
spec 21219 20880 21240
spec 21212 104 21241
mp 745 21242 799
+ 15656 469
= 21244 15656
+ 15666 489
= 21246 15666
+ 21022 805
= 21248 21022
imp 21247 21249
imp 745 21250
+ 15679 519
= 21252 8
+ 21027 813
= 21254 759
imp 21253 21255
imp 745 21256
all 21257
+ 15693 549
= 21259 8
+ 21033 822
= 21261 237
imp 21260 21262
imp 764 21263
all 21264
all 21265
+ 51 15708
+ 21267 586
= 21268 237
imp 15882 21269
imp 764 21270
all 21271
all 21272
all 21273
spec 792 15656 793
spec 21274 469 21275
spec 21266 1 21276
spec 21258 15656 21277
spec 21251 119 21278
mp 745 21279 799
+ 15655 468
= 21281 15655
+ 15665 488
= 21283 15665
+ 15901 850
= 21285 15901
imp 21284 21286
imp 745 21287
+ 15678 518
= 21289 8
+ 15908 858
= 21291 759
imp 21290 21292
imp 745 21293
all 21294
+ 15692 548
= 21296 8
+ 15916 867
= 21298 237
imp 21297 21299
imp 764 21300
all 21301
all 21302
spec 15932 468 15933
spec 21303 1 21304
spec 21295 15655 21305
spec 21288 227 21306
mp 745 21307 799
+ 15939 895
= 21309 15939
imp 14033 21310
imp 482 21311
+ 15944 903
= 21313 537
imp 14039 21314
imp 482 21315
all 21316
+ 15950 912
= 21318 237
imp 14046 21319
imp 542 21320
all 21321
all 21322
spec 15964 467 15965
spec 21323 54 21324
spec 21317 13311 21325
spec 21312 226 21326
mp 482 21327 621
mp 14031 21328 14113
mp 21282 21308 21329
mp 21245 21280 21330
mp 21206 21243 21331
mp 21164 21204 21332
mp 21122 21162 21333
mp 21070 21120 21334
= 7987 21067
+ 465 21072
= 11153 21337
+ 21337 0
= 20326 21339
imp 1946 21340
imp 21338 21341
= 20344 8
= 20345 11
imp 2602 21344
imp 21343 21345
all 21346
= 20364 8
+ 20364 20
= 21349 11
imp 207 21350
imp 21348 21351
all 21352
all 21353
spec 214 7987 363
spec 21354 20 21355
spec 21347 21067 21356
spec 21342 1049 21357
= 11153 0
+ 13804 4705
+ 13803 4704
= 21361 21066
+ 13809 4714
= 21363 21072
+ 13812 4718
= 21365 21075
imp 21364 21366
imp 745 21367
+ 13818 4728
= 21369 8
+ 13821 4732
= 21371 759
imp 21370 21372
imp 745 21373
all 21374
+ 13828 4743
= 21376 8
+ 13831 4747
= 21378 237
imp 21377 21379
imp 764 21380
all 21381
all 21382
spec 13849 4704 13850
spec 21383 1 21384
spec 21375 21066 21385
spec 21368 0 21386
mp 745 21387 799
+ 13802 4703
= 21389 21065
+ 13808 4713
= 21391 21071
+ 13860 4778
= 21393 21125
imp 21392 21394
imp 745 21395
+ 13817 4727
= 21397 8
+ 13867 4786
= 21399 759
imp 21398 21400
imp 745 21401
all 21402
+ 13827 4742
= 21404 8
+ 13875 4795
= 21406 237
imp 21405 21407
imp 764 21408
all 21409
all 21410
spec 13891 4703 13892
spec 21411 1 21412
spec 21403 21065 21413
spec 21396 8 21414
mp 745 21415 799
+ 13315 4702
= 21417 20881
+ 13332 4712
= 21419 20889
+ 13902 4823
= 21421 21167
imp 21420 21422
imp 745 21423
+ 13361 4726
= 21425 8
+ 13909 4831
= 21427 759
imp 21426 21428
imp 745 21429
all 21430
+ 13382 4741
= 21432 8
+ 13917 4840
= 21434 237
imp 21433 21435
imp 764 21436
all 21437
all 21438
+ 13924 586
= 21440 237
imp 13501 21441
imp 764 21442
all 21443
all 21444
all 21445
spec 792 13315 793
spec 21446 4702 21447
spec 21439 1 21448
spec 21431 20881 21449
spec 21424 20 21450
mp 745 21451 799
+ 13314 4427
= 21453 20880
+ 13331 4437
= 21455 20888
+ 13520 4868
= 21457 20995
imp 21456 21458
imp 745 21459
+ 13360 4450
= 21461 8
+ 13529 4876
= 21463 759
imp 21462 21464
imp 745 21465
all 21466
+ 13381 4464
= 21468 8
+ 13538 4885
= 21470 237
imp 21469 21471
imp 764 21472
all 21473
all 21474
spec 13555 4427 13556
spec 21475 1 21476
spec 21467 20880 21477
spec 21460 104 21478
mp 745 21479 799
+ 13566 4587
= 21481 21022
imp 17051 21482
imp 745 21483
+ 13575 4594
= 21485 759
imp 17057 21486
imp 745 21487
all 21488
+ 13584 4602
= 21490 237
imp 17064 21491
imp 764 21492
all 21493
all 21494
spec 13995 4426 13996
spec 21495 1 21496
spec 21489 15656 21497
spec 21484 119 21498
mp 745 21499 799
mp 17049 21500 17125
mp 21454 21480 21501
mp 21418 21452 21502
mp 21390 21416 21503
mp 21362 21388 21504
= 11153 14124
imp 5001 21506
imp 14123 21507
= 20344 11
imp 5006 21509
imp 4287 21510
all 21511
spec 14137 226 14138
spec 21512 13804 21513
spec 21508 4705 21514
mp 14121 21515 14267
mp 4997 21516 5190
subst 21359 21360 21067 21505 21517
mp 21336 21358 21518
mp 1342 21519 1500
subst 21051 21068 20884 21335 21520
mp 21050 21064 21521
subst 20879 20885 20592 21049 21522
spec 217 10005 363
subst 20876 20877 20592 21523 21524
mp 20852 20875 21525
mp 8816 21526 8928
subst 20388 20593 20393 20851 21527
subst 20388 20393 20379 20587 21528
mp 20385 20386 21529
intro 21530
mp 20343 20383 21531
= 12940 11153
imp 21533 86
all 21534
imp 21535 86
= 12945 20344
imp 21537 86
all 21538
imp 21539 86
+ 20344 8
= 20353 21541
imp 21542 86
all 21543
imp 21544 86
imp 17327 21545
imp 21540 21546
= 12957 20364
imp 21548 86
all 21549
imp 21550 86
+ 20364 8
= 12962 21552
imp 21553 86
all 21554
imp 21555 86
imp 100 21556
imp 21551 21557
all 21558
spec 12987 7987 12988
spec 21559 452 21560
spec 21547 20 21561
= 12992 484
imp 21563 86
all 21564
imp 21565 86
= 12997 514
imp 21567 86
all 21568
imp 21569 86
= 12945 11204
imp 21571 86
all 21572
imp 21573 86
imp 10241 21574
imp 21570 21575
= 13008 544
imp 21577 86
all 21578
imp 21579 86
= 13013 20270
imp 21581 86
all 21582
imp 21583 86
imp 100 21584
imp 21580 21585
all 21586
spec 13035 452 13036
spec 21587 1355 21588
spec 21576 226 21589
mp 21566 21590 363
mp 10228 21591 10294
mp 21536 21562 21592
mp 20320 21593 363
mp 20339 21532 21594
mp 20332 20333 21595
intro 21596
mp 20321 20325 21597
mp 13054 20316 21598
mp 361 13050 21599
intro 21600
intro 21601
intro 21602
intro 21603
intro 21604
intro 21605
intro 21606
gen 21607
gen 21608
gen 21609
gen 21610
gen 21611
gen 21612
gen 21613
gen 21614
gen 21615
intro 21616
imp 313 86
= 281 119
imp 21619 86
all 21620
imp 21621 86
imp 21622 327
imp 21623 86
= 152 119
imp 21625 86
all 21626
imp 21627 86
* 119 0
+ 21629 20
= 21630 227
imp 21631 86
all 21632
imp 21633 86
imp 21634 86
imp 21628 21635
imp 21636 86
= 104 20
imp 285 21632
imp 21639 86
imp 21638 86
imp 96 21641
= 259 227
imp 21643 86
all 21644
imp 21645 86
+ 296 104
= 21647 227
imp 21648 86
imp 21646 21649
imp 21650 86
+ 260 0
= 21652 226
imp 21653 86
all 21654
imp 21655 86
* 227 20
+ 21657 119
= 21658 226
imp 21659 86
imp 21656 21660
imp 21661 86
= 10 226
imp 21663 86
all 21664
imp 21665 86
* 227 8
+ 21667 0
= 21668 226
imp 21669 86
imp 21666 21670
imp 21671 86
imp 2602 86
imp 40 21673
imp 21674 86
imp 21672 21675
imp 21662 21676
+ 11329 0
= 21678 450
imp 21679 86
all 21680
imp 21681 86
* 226 104
+ 21683 227
= 21684 450
imp 21685 86
imp 21682 21686
imp 21687 86
= 10 450
imp 21689 86
all 21690
imp 21691 86
* 226 8
+ 21693 0
= 21694 450
imp 21695 86
imp 21692 21696
imp 21697 86
imp 10144 86
imp 206 21699
imp 21700 86
imp 21698 21701
imp 21688 21702
all 21703
* 450 119
+ 21705 20
= 21706 452
imp 21707 86
imp 3233 21708
imp 21709 86
* 450 8
+ 21711 0
= 21712 452
imp 21713 86
imp 3263 21714
imp 21715 86
imp 1349 302
imp 21717 86
imp 21716 21718
imp 21710 21719
all 21720
all 21721
* 452 104
+ 21723 20
= 21724 484
imp 21725 86
imp 13054 21726
imp 21727 86
* 452 8
+ 21729 0
= 21730 484
imp 21731 86
imp 3306 21732
imp 21733 86
imp 21734 304
imp 21728 21735
all 21736
all 21737
all 21738
= 287 514
imp 21740 86
imp 285 21741
imp 21742 86
= 297 514
imp 21744 86
imp 295 21745
imp 21746 86
imp 21747 304
imp 21743 21748
all 21749
all 21750
all 21751
all 21752
spec 311 227 363
spec 21753 119 21754
spec 21739 8 21755
spec 21722 104 21756
spec 21704 0 21757
spec 21677 20 21758
mp 21651 21759 363
mp 21640 21760 363
mp 21638 363 363
intro 21762
intro 21763
mp 21642 21761 21764
intro 21765
dne 21766
intro 21767
mp 285 363 363
mp 21631 21769 363
intro 21770
mp 21640 21768 21771
mp 21638 363 21772
intro 21773
gen 21774
mp 21633 363 21775
intro 21776
dne 21777
intro 21778
mp 21634 363 363
intro 21780
intro 21781
mp 21636 363 21782
intro 21783
dne 21784
mp 21634 21779 21785
intro 21786
mp 21628 363 363
intro 21788
intro 21789
mp 21636 363 21790
intro 21791
dne 21792
mp 21628 21787 21793
intro 21794
= 216 119
imp 21796 86
all 21797
imp 21798 86
= 104 1
= 8 119
imp 21800 21801
imp 21799 21637
imp 21803 86
imp 21802 21804
mp 21803 363 363
intro 21806
intro 21807
mp 21805 363 21808
intro 21809
dne 21810
= 1 104
imp 21812 86
= 5 119
imp 21814 86
all 21815
imp 21816 86
imp 2236 86
imp 21818 255
imp 94 21819
spec 193 1 363
spec 21820 104 21821
spec 94 104 363
mp 21817 21822 21823
subst 174 1 104 363 2669
mp 21800 363 21825
intro 21826
mp 21813 21824 21827
mp 21799 21811 21828
mp 21637 21795 21829
intro 21830
mp 21622 363 363
mp 326 21832 363
intro 21833
mp 21624 21831 21834
mp 40 363 21835
intro 21836
gen 21837
mp 328 363 21838
intro 21839
dne 21840
intro 21841
mp 329 363 363
intro 21843
intro 21844
mp 331 363 21845
intro 21846
dne 21847
mp 329 21842 21848
intro 21849
mp 323 363 363
intro 21851
intro 21852
mp 331 363 21853
intro 21854
dne 21855
mp 323 21850 21856
intro 21857
mp 333 363 363
intro 21859
intro 21860
mp 335 363 21861
intro 21862
dne 21863
= 1 20
imp 21865 86
= 5 104
imp 21867 86
all 21868
imp 21869 86
spec 21820 20 21821
spec 94 20 363
mp 21870 21871 21872
subst 174 1 20 363 2669
mp 313 363 21874
intro 21875
mp 21866 21873 21876
mp 319 21864 21877
mp 332 21858 21878
mp 96 363 21879
intro 21880
mp 338 363 363
intro 21882
intro 21883
mp 353 363 21884
intro 21885
dne 21886
mp 313 21887 363
subst 3216 0 104 21888 3218
mp 315 363 363
intro 21890
intro 21891
mp 335 363 21892
intro 21893
dne 21894
mp 313 21895 363
subst 207 104 0 21889 21896
mp 96 363 21897
intro 21898
mp 21618 21881 21899
intro 21900
dne 21901
intro 21902
intro 21903
gen 21904
gen 21905
gen 21906
gen 21907
mp 360 21617 21908
intro 21909
= 227 176
imp 21911 86
all 21912
= 216 227
imp 21914 86
all 21915
imp 21916 86
spec 256 119 363
= 216 280
imp 21919 86
all 21920
imp 21921 86
= 216 258
imp 21923 86
all 21924
imp 21925 86
imp 6063 255
imp 21926 21927
= 216 20
imp 21929 86
all 21930
imp 21931 86
imp 100 255
imp 21932 21933
all 21934
spec 117 54 363
spec 21935 151 21936
spec 21928 119 21937
= 216 9
imp 21939 86
all 21940
imp 21941 86
imp 94 21942
spec 158 1 363
spec 21943 20 21944
mp 21870 21945 21872
mp 21922 21938 21946
intro 21769
intro 21948
mp 290 363 21949
intro 21950
dne 21951
mp 285 21947 21952
mp 21917 21918 21953
= 119 20
imp 206 86
imp 21955 21956
imp 21957 86
= 259 9
imp 21959 86
all 21960
imp 21961 86
* 176 119
+ 21963 104
= 21964 226
imp 21965 86
imp 21962 21966
imp 21967 86
* 176 20
+ 21969 8
= 21970 226
imp 21971 86
imp 156 21972
imp 21973 86
= 105 227
imp 21975 86
all 21976
imp 21977 86
= 2749 8
imp 21979 86
all 21980
imp 21981 86
= 11 226
imp 21983 86
all 21984
imp 21985 86
imp 21986 10144
imp 21982 21987
spec 197 119 363
spec 21988 20 21989
= 281 151
imp 21991 86
all 21992
imp 21993 86
* 9 104
+ 21995 20
= 21996 450
+ 61 119
= 21998 450
imp 21999 3417
imp 21997 22000
imp 21994 22001
= 259 280
imp 22003 86
all 22004
imp 22005 86
* 151 8
+ 22007 104
= 22008 452
* 151 0
+ 22010 227
= 22011 452
imp 22012 187
imp 22009 22013
imp 22006 22014
all 22015
= 21652 258
imp 22017 86
all 22018
imp 22019 86
* 280 8
+ 22021 119
= 22022 484
* 280 0
+ 22024 20
= 22025 484
imp 22026 187
imp 22023 22027
imp 22020 22028
all 22029
all 22030
= 266 514
= 269 514
imp 22033 187
imp 22032 22034
imp 264 22035
all 22036
all 22037
all 22038
= 266 544
= 269 544
imp 22041 187
imp 22040 22042
imp 264 22043
all 22044
all 22045
all 22046
all 22047
spec 278 226 363
spec 22048 0 22049
spec 22039 8 22050
spec 22031 104 22051
spec 22016 20 22052
spec 22002 119 22053
mp 156 22054 363
mp 21971 22055 363
mp 21965 22056 363
mp 3197 21990 22057
= 21652 151
imp 22059 86
all 22060
imp 22061 86
* 9 227
+ 22063 119
= 22064 450
+ 61 20
= 22066 450
imp 22067 21986
imp 22065 22068
imp 22062 22069
= 21678 280
imp 22071 86
all 22072
imp 22073 86
+ 22007 227
= 22075 452
+ 22010 104
= 22077 452
imp 22078 187
imp 22076 22079
imp 22074 22080
all 22081
= 12992 258
imp 22083 86
all 22084
imp 22085 86
+ 22021 226
= 22087 484
imp 22088 22027
imp 22086 22089
all 22090
all 22091
spec 22039 104 22050
spec 22092 8 22093
spec 22082 119 22094
spec 22070 20 22095
mp 21962 22096 363
mp 21965 22097 363
mp 21971 22098 363
mp 21978 22058 22099
mp 21955 363 22100
+ 21963 8
= 21964 22102
+ 0 119
= 22104 45
imp 22105 21955
+ 0 227
= 22107 16
imp 22108 1354
all 22109
spec 49 104 363
spec 22110 8 22111
spec 22106 21963 22112
= 22064 0
= 21996 22066
= 0 227
refl 119
law 22117
subst 22116 119 20 22100 22118
refl 21970
law 22120
subst 22115 20 119 22119 22121
= 0 21996
subst 22123 21970 226 363 22121
subst 5001 21970 22102 22122 22124
subst 22114 226 22102 22125 363
mp 22103 22113 22126
mp 206 22101 22127
intro 22128
intro 22129
mp 21971 363 363
intro 22131
intro 22132
mp 21973 363 22133
intro 22134
dne 22135
mp 21971 22130 22136
intro 22137
mp 156 363 363
intro 22139
intro 22140
mp 21973 363 22141
intro 22142
dne 22143
mp 156 22138 22144
intro 22145
* 0 104
+ 22147 20
= 22148 450
imp 22149 86
imp 369 22150
imp 22151 86
subst 22152 227 176 363 363
mp 21974 22146 22153
intro 22154
mp 21965 363 363
intro 22156
intro 22157
mp 21967 363 22158
intro 22159
dne 22160
mp 21965 22155 22161
intro 22162
mp 21962 363 363
intro 22164
intro 22165
mp 21967 363 22166
intro 22167
dne 22168
mp 21962 22163 22169
intro 22170
= 21652 8
imp 22172 86
all 22173
imp 22174 86
* 0 227
+ 22176 119
= 22177 450
imp 22178 86
imp 22175 22179
imp 22180 86
subst 22181 227 176 363 363
mp 21968 22171 22182
mp 21958 363 22183
intro 22184
gen 22185
mp 21913 21954 22186
intro 22187
dne 22188
intro 22189
intro 22190
gen 22191
gen 22192
gen 22193
gen 22194
gen 22195
gen 22196
mp 312 21910 22197
intro 22198
* 260 20
+ 22200 119
s 22201
+ 22202 0
= 22203 22201
imp 22204 86
all 22205
imp 22206 86
spec 164 266 363
* 260 8
+ 22209 104
+ 22210 0
= 22211 22201
imp 22212 86
all 22213
imp 22214 86
= 22203 22210
imp 22216 86
all 22217
imp 22218 86
* 11329 104
+ 22220 227
s 22221
+ 22222 0
* 11329 20
+ 22224 119
= 22223 22225
imp 22226 86
all 22227
imp 22228 86
+ 22225 0
= 22230 8
imp 22231 86
all 22232
imp 22233 86
= 22223 8
imp 22235 86
all 22236
imp 22237 86
imp 22234 22238
imp 22229 22239
* 11280 119
+ 22241 226
s 22242
+ 22243 0
= 22244 20
imp 22245 86
all 22246
imp 22247 86
= 22244 8
imp 22249 86
all 22250
imp 22251 86
imp 100 22252
imp 22248 22253
all 22254
s 266
spec 117 22256 363
spec 22255 269 22257
spec 22240 266 22258
+ 22200 260
+ 22260 0
= 22261 22210
imp 22262 86
all 22263
imp 22264 86
= 22203 22260
imp 22266 86
all 22267
imp 22268 86
+ 22220 11329
= 22223 22270
imp 22271 86
all 22272
imp 22273 86
+ 22270 0
= 22275 8
imp 22276 86
all 22277
imp 22278 86
imp 22279 22238
imp 22274 22280
+ 265 258
spec 22255 22282 22257
spec 22281 269 22283
+ 22200 258
+ 22285 0
= 22286 22260
imp 22287 86
all 22288
imp 22289 86
= 22203 22285
imp 22291 86
all 22292
imp 22293 86
+ 22220 260
= 22223 22295
imp 22296 86
all 22297
imp 22298 86
+ 22295 0
= 22300 8
imp 22301 86
all 22302
imp 22303 86
imp 22304 22238
imp 22299 22305
+ 265 280
spec 22255 22307 22257
spec 22306 22282 22308
= 22256 22307
= 22202 0
imp 22311 22238
spec 102 22256 363
spec 22312 22307 22313
= 0 22285
addS 265 104
law 22316
refl 22307
law 22318
subst 22315 22307 22256 22317 22319
mp 22310 22314 22320
mp 22294 22309 22321
+ 22200 0
= 22323 22200
imp 22324 86
all 22325
imp 22326 86
+ 22220 0
= 22328 22220
imp 22329 86
all 22330
imp 22331 86
+ 22220 8
= 22300 22333
imp 22334 86
all 22335
imp 22336 86
imp 22175 22337
imp 22332 22338
+ 22241 0
= 22340 22241
imp 22341 86
all 22342
imp 22343 86
+ 22241 20
+ 22345 0
+ 22241 8
= 22346 22347
imp 22348 86
all 22349
imp 22350 86
imp 100 22351
imp 22344 22352
all 22353
* 11296 227
+ 22355 0
= 22356 104
imp 22357 86
all 22358
imp 22359 86
+ 22355 20
+ 22361 0
= 22362 127
imp 22363 86
all 22364
imp 22365 86
imp 100 22366
imp 22360 22367
all 22368
all 22369
spec 136 265 363
spec 22370 265 22371
spec 22354 280 22372
spec 22339 258 22373
spec 89 265 363
mp 22327 22374 22375
mp 264 22376 363
mp 22290 22322 22377
mp 22269 22284 22378
+ 22209 0
= 22380 22210
imp 22381 86
all 22382
imp 22383 86
= 22261 22209
imp 22385 86
all 22386
imp 22387 86
= 22275 22224
imp 22389 86
all 22390
imp 22391 86
+ 22224 0
= 22393 8
imp 22394 86
all 22395
imp 22396 86
imp 22397 22279
imp 22392 22398
+ 22241 11280
+ 22400 0
= 22401 20
imp 22402 86
all 22403
imp 22404 86
= 22401 8
imp 22406 86
all 22407
imp 22408 86
imp 100 22409
imp 22405 22410
all 22411
spec 117 22282 363
spec 22412 268 22413
spec 22399 269 22414
* 260 151
+ 22416 0
= 22417 22209
imp 22418 86
all 22419
imp 22420 86
= 22261 22416
imp 22422 86
all 22423
imp 22424 86
* 11329 280
= 22275 22426
imp 22427 86
all 22428
imp 22429 86
+ 22426 0
= 22431 8
imp 22432 86
all 22433
imp 22434 86
imp 22435 22279
imp 22430 22436
* 258 9
spec 22412 22438 22413
spec 22437 268 22439
= 22282 22438
= 22260 0
imp 22442 22279
spec 102 22282 363
spec 22443 22438 22444
= 0 22416
mulS 258 8
law 22447
refl 22438
law 22449
subst 22446 22438 22282 22448 22450
mp 22441 22445 22451
mp 22425 22440 22452
= 21652 260
imp 22454 86
all 22455
imp 22456 86
= 21678 11329
imp 22458 86
all 22459
imp 22460 86
* 11329 8
= 22431 22462
imp 22463 86
all 22464
imp 22465 86
imp 369 22466
imp 22461 22467
= 12992 11280
imp 22469 86
all 22470
imp 22471 86
* 11280 20
+ 22473 0
* 11280 8
= 22474 22475
imp 22476 86
all 22477
imp 22478 86
imp 100 22479
imp 22472 22480
all 22481
= 12997 104
imp 22483 86
all 22484
imp 22485 86
* 11296 20
+ 22487 0
= 22488 140
imp 22489 86
all 22490
imp 22491 86
imp 100 22492
imp 22486 22493
all 22494
all 22495
spec 149 258 363
spec 22496 258 22497
spec 22482 9 22498
spec 22468 0 22499
spec 89 258 363
mp 22457 22500 22501
mp 169 22502 363
mp 22421 22453 22503
mp 22388 22415 22504
= 269 269
spec 22382 20 363
refl 269
law 22508
mp 22506 22507 22509
intro 22510
mp 22384 22505 22511
mp 22265 22379 22512
mp 22219 22259 22513
= 269 266
= 22210 0
imp 22516 22234
spec 102 269 363
spec 22517 266 22518
= 0 22201
refl 266
law 22521
subst 22520 266 227 363 22522
subst 22516 227 266 22523 363
mp 22515 22519 22524
mp 22215 22514 22525
mp 22207 22208 22526
intro 22527
imp 187 86
spec 204 0 363
spec 203 8 22530
mp 22529 22531 363
mp 169 22528 22532
intro 22533
dne 22534
intro 22535
intro 22536
intro 22537
gen 22538
gen 22539
gen 22540
gen 22541
gen 22542
gen 22543
mp 279 22199 22544
intro 22545
spec 181 0 363
imp 255 21818
spec 172 1 363
spec 22548 0 22549
mp 255 22550 363
subst 3216 0 1 363 3218
mp 2236 22551 22552
intro 22553
mp 175 22547 22554
intro 22555
gen 22556
mp 257 22546 22557
intro 22558
mp 169 363 22532
intro 22560
dne 22561
intro 22562
gen 22563
gen 22564
mp 251 22559 22565
intro 22566
+ 21711 227
+ 21693 119
+ 22568 22569
= 22570 0
* 228 0
+ 22572 230
* 11277 8
+ 22574 17448
= 22575 0
+ 73 230
+ 140 17448
+ 140 0
= 22578 22579
refl 22577
law 22581
subst 22580 230 8 363 22582
+ 67 17448
= 22575 22584
refl 22573
law 22586
subst 22585 228 20 363 22587
subst 22576 22577 237 22583 22588
* 0 226
+ 22590 399
+ 22176 22591
= 0 22575
+ 22176 22590
+ 22594 399
* 8 226
* 8 450
+ 22596 22597
+ 22598 0
+ 22597 0
+ 22596 22600
= 22599 22601
* 20 450
+ 22603 8
+ 22604 0
+ 22603 11
= 22605 22606
all 22607
spec 26 22176 363
spec 22608 22590 22609
spec 22602 399 22610
+ 22594 230
+ 22598 17448
= 22613 22599
= 2735 22107
spec 18 119 363
spec 22615 104 22616
refl 22612
law 22618
subst 22614 230 399 22617 22619
+ 0 17448
= 22575 22621
= 22574 0
* 3148 0
+ 226 450
* 22625 8
= 22626 0
+ 234 232
+ 21693 21711
= 22629 0
+ 22176 232
+ 22596 21711
+ 22596 0
= 22632 22633
* 450 0
* 0 450
= 22635 22636
spec 69 226 363
spec 22637 0 22638
refl 22631
law 22640
subst 22634 232 22590 22639 22641
+ 0 21711
= 22629 22643
= 232 22590
spec 69 227 363
spec 22645 0 22646
refl 22628
law 22648
subst 22644 234 22176 22647 22649
subst 22630 22631 22594 22642 22650
* 22625 0
+ 232 22635
= 22652 22653
+ 450 8
* 22655 0
+ 22635 62
= 22656 22657
all 22658
spec 83 227 363
spec 22659 226 22660
spec 22654 0 22661
subst 22627 22628 22594 22651 22662
= 22574 67
+ 0 450
= 5118 22665
spec 18 226 363
spec 22666 227 22667
refl 22572
law 22669
subst 22664 228 3148 22668 22670
subst 22623 22624 22594 22663 22671
subst 22622 22572 22594 22672 22587
subst 22576 22612 22595 22620 22673
subst 22576 22595 22592 22611 22674
subst 22593 22573 22592 22675 22587
+ 22590 119
+ 22176 104
+ 22677 22678
+ 22597 227
+ 22596 119
+ 22680 22681
= 22682 0
+ 22176 399
+ 22590 22684
+ 22597 22633
= 22686 22601
* 20 452
+ 22688 11
+ 22688 0
+ 8 22690
= 22689 22691
all 22692
spec 37 22590 363
spec 22693 22176 22694
spec 22687 399 22695
+ 119 22678
+ 22590 22697
+ 227 22681
+ 22597 22699
= 22700 22600
= 22699 0
+ 22176 230
+ 22596 17448
= 22704 22633
refl 22703
law 22706
subst 22705 230 399 22617 22707
+ 227 22633
+ 22596 2735
= 22709 22710
+ 226 11
+ 8 2749
= 22712 22713
all 22714
spec 37 119 363
spec 22715 22176 22716
spec 22711 104 22717
subst 22702 22703 22684 22708 22718
refl 22698
law 22720
subst 22701 22697 22684 22719 22721
+ 22680 0
+ 22597 2735
= 22723 22724
+ 22688 8
+ 22726 0
= 22727 22689
all 22728
spec 26 22590 363
spec 22729 119 22730
spec 22725 22678 22731
subst 22683 22698 22685 22722 22732
subst 22683 22685 22592 22696 22733
+ 22677 235
+ 22680 22569
= 22736 22723
= 22569 22104
refl 235
law 22739
subst 22738 234 22176 22647 22740
refl 22735
law 22742
subst 22737 235 22678 22741 22743
+ 0 22569
= 22570 22745
= 22568 22107
refl 233
law 22748
subst 22747 232 22590 22639 22749
refl 236
law 22751
subst 22746 233 22677 22750 22752
subst 22571 22735 22679 22744 22753
subst 22571 22679 22592 22734 22754
subst 22571 22592 22573 22676 22755
subst 22571 22573 237 22589 22756
intro 22757
intro 22758
gen 22759
gen 22760
gen 22761
gen 22762
gen 22763
gen 22764
gen 22765
mp 247 22567 22766
intro 22767
+ 446 8
= 0 22769
= 22769 0
spec 6 0 363
= 22769 16
refl 220
law 22774
subst 22773 219 1 1522 22775
subst 22771 5 0 22772 22776
subst 22770 220 0 22777 22775
subst 207 0 220 22778 363
intro 22779
gen 22780
gen 22781
gen 22782
mp 225 22768 22783
intro 22784
+ 0 54
spec 18 0 363
spec 17 54 22787
+ 8 54
= 0 22789
= 22789 0
s 2
s 2069
= 22793 176
refl 22792
law 22795
subst 22794 2 0 1506 22796
addS 0 1
law 22798
subst 22791 22792 176 22797 22799
refl 22786
law 22801
subst 22790 22786 176 22800 22802
subst 2913 22786 216 22788 22803
gen 22804
mp 218 22785 22805
intro 22806
= 230 0
= 378 28
refl 386
law 22810
subst 22809 20 0 363 22811
= 230 7909
refl 208
law 22814
subst 22813 104 8 363 22815
subst 22808 386 11 22812 22816
intro 22817
intro 22818
gen 22819
gen 22820
gen 22821
gen 22822
mp 215 22807 22823
intro 22824
imp 3216 86
spec 193 0 363
spec 192 8 22827
imp 113 86
imp 22829 374
spec 189 8 363
spec 22830 0 22831
mp 183 22832 363
mp 187 22828 22833
spec 3210 0 3211
subst 3216 0 8 363 3218
mp 96 22835 22836
mp 100 363 22837
intro 22838
mp 22826 22834 22839
intro 22840
gen 22841
gen 22842
mp 205 22825 22843
intro 22844
= 152 20
imp 22846 86
all 22847
imp 22848 86
spec 164 8 363
= 281 20
imp 22851 86
all 22852
imp 22853 86
imp 100 369
imp 22854 22855
= 259 20
imp 22857 86
all 22858
imp 22859 86
imp 100 6063
imp 22860 22861
all 22862
spec 117 9 363
spec 22863 0 22864
spec 22856 8 22865
imp 302 369
imp 113 22867
spec 193 8 363
spec 22868 0 22869
mp 100 22870 363
mp 170 22871 363
mp 169 22866 22872
mp 187 22873 363
mp 22849 22850 22874
intro 22875
dne 22876
intro 22877
intro 22878
gen 22879
gen 22880
mp 198 22845 22881
intro 22882
mp 175 22547 363
= 259 104
imp 22885 86
all 22886
imp 22887 86
spec 22886 0 363
+ 258 8
= 22890 0
= 0 125
refl 127
law 22893
subst 22892 127 20 363 22894
refl 20
law 22896
subst 337 20 127 22895 22897
= 22890 120
subst 362 8 176 363 2776
+ 54 7909
+ 104 176
+ 119 9
= 0 22903
= 22903 0
+ 104 216
+ 119 1553
= 22907 0
+ 54 105
+ 54 2741
= 22910 216
= 120 22104
spec 18 104 363
spec 22912 0 22913
refl 22909
law 22915
subst 22911 105 7909 22914 22916
+ 119 216
+ 54 120
= 22918 22919
+ 227 11
+ 8 2735
= 22921 22922
all 22923
spec 37 104 363
spec 22924 54 22925
spec 22920 0 22926
subst 22908 22909 22901 22917 22927
= 22903 120
refl 22902
law 22930
subst 22929 176 216 22804 22931
subst 22905 22906 22901 22928 22932
subst 22904 22902 22901 22933 22931
+ 1913 0
+ 6810 8
= 22936 0
+ 6810 0
= 22938 22919
+ 1553 0
+ 54 11
= 22940 22941
all 22942
spec 26 54 363
spec 22943 104 22944
spec 22939 0 22945
subst 22937 22909 22901 22917 22946
= 22890 16
+ 104 54
spec 22912 54 22913
+ 119 54
= 0 22951
= 22951 0
s 5036
s 14735
= 22955 176
refl 22954
law 22957
subst 22956 5036 104 5038 22958
addS 104 1
law 22960
subst 22953 22954 280 22959 22961
refl 22949
law 22963
subst 22952 22949 280 22962 22964
subst 6482 22949 1913 22950 22965
refl 281
law 22967
subst 22948 280 1913 22966 22968
subst 22891 22935 22901 22947 22969
subst 22891 22901 22902 22934 22970
subst 22899 176 8 22900 22971
subst 22891 127 20 22898 22972
mp 22851 22889 22973
intro 22974
mp 22888 363 22975
intro 22976
gen 22977
mp 179 22884 22978
intro 22979
dne 22980
mp 22854 363 22981
intro 22982
= 104 105
= 0 5036
refl 1377
law 22986
subst 22985 1377 20 1379 22987
subst 22984 1 0 22552 22988
subst 1946 28 8 363 22989
mp 40 363 22990
intro 22991
dne 22992
mp 22854 363 22993
intro 22994
mp 175 22983 22995
intro 22996
dne 22997
mp 22854 363 22998
intro 22999
gen 23000
mp 99 363 23001
intro 23002
dne 23003
intro 23004
intro 23005
gen 23006
gen 23007
mp 194 22883 23008
intro 23009
= 11 151
imp 23011 86
all 23012
imp 23013 86
imp 248 23014
all 23015
imp 189 23016
all 23017
imp 94 86
= 11 1
imp 23020 86
all 23021
imp 23022 86
imp 23019 23023
all 23024
ind 189
spec 94 0 363
mp 94 363 23027
intro 23028
dne 23029
intro 23030
gen 23031
mp 23025 23026 23032
= 28 280
imp 23034 86
all 23035
imp 23036 86
= 11 258
imp 23038 86
all 23039
imp 23040 86
spec 158 0 363
spec 157 20 23042
imp 2771 86
imp 23044 3417
spec 23045 0 363
imp 2771 21962
spec 158 20 363
spec 23047 0 23048
mp 113 23049 363
subst 6063 176 8 22900 23050
mp 22854 363 23051
intro 23052
mp 22829 23046 23053
mp 374 23043 23054
subst 23041 176 8 22900 23055
mp 23037 363 23056
intro 23057
gen 23058
mp 179 22884 23059
intro 23060
dne 23061
mp 23014 363 23062
intro 23063
= 11 280
imp 23065 86
all 23066
imp 23067 86
spec 94 9 363
subst 23068 1 0 22552 23069
mp 23014 363 23070
intro 23071
mp 175 23064 23072
intro 23073
dne 23074
intro 23075
gen 23076
intro 23077
gen 23078
mp 23018 23033 23079
mp 190 23010 23080
intro 23081
= 176 1
imp 23083 86
= 9 176
imp 23085 86
all 23086
imp 23087 86
imp 23084 23088
imp 181 23089
all 23090
imp 2663 86
= 1 176
imp 23093 86
all 23094
imp 23095 86
imp 23092 23096
ind 181
mp 2663 363 2669
intro 23099
dne 23100
intro 23101
mp 23097 23098 23102
= 176 176
spec 23086 0 363
refl 176
law 23106
mp 23104 23105 23107
intro 23108
intro 23109
intro 23110
gen 23111
mp 23091 23103 23112
mp 182 23082 23113
intro 23114
mp 169 22866 363
spec 101 8 2780
subst 362 8 0 363 2776
mp 3216 23117 23118
mp 187 23116 23119
mp 22849 22850 23120
intro 23121
intro 23122
gen 23123
gen 23124
mp 173 23115 23125
intro 23126
nz 0
law 23128
+ 8 176
= 23130 2069
+ 0 9
= 23132 2
= 9 1
imp 23133 23134
+ 0 151
= 23136 16
= 151 8
imp 23137 23138
all 23139
spec 49 176 363
spec 23140 1 23141
spec 23135 8 23142
+ 20 9
= 23144 0
+ 151 8
= 23146 0
= 0 1377
refl 2069
law 23149
subst 23148 2069 8 2071 23150
subst 23147 8 2069 23151 363
+ 54 16
= 0 23146
+ 1554 8
= 23155 0
+ 54 21
= 23157 216
= 28 45
spec 18 8 363
spec 23159 0 23160
refl 22941
law 23162
subst 23158 11 16 23161 23163
+ 1554 0
+ 54 28
= 23165 23166
spec 22943 8 22944
spec 23167 0 23168
subst 23156 22941 23153 23164 23169
= 23146 16
spec 23159 54 23160
+ 20 54
= 0 23173
= 23173 0
s 1377
= 23176 176
refl 22793
law 23178
subst 23177 2069 8 2071 23179
addS 8 1
law 23181
subst 23175 22793 9 23180 23182
refl 22789
law 23184
subst 23174 22789 9 23183 23185
subst 1025 22789 1553 23172 23186
refl 10
law 23188
subst 23171 9 1553 23187 23189
subst 23147 22940 23153 23170 23190
subst 23154 10 23153 23191 23189
+ 8 216
+ 20 1553
= 23194 0
+ 20 216
= 23196 23166
+ 104 11
+ 8 105
= 23198 23199
all 23200
spec 37 8 363
spec 23201 54 23202
spec 23197 0 23203
subst 23195 22941 23153 23164 23204
= 23144 28
refl 23130
law 23207
subst 23206 176 216 22804 23208
subst 23145 23193 23153 23205 23209
subst 23145 23153 10 23192 23210
subst 23145 10 2069 23152 23211
mp 23131 23143 23212
mp 23083 23129 23213
mp 86 363 23214
intro 23215
gen 23216
mp 162 363 23217
intro 23218
dne 23219
intro 23220
gen 23221
mp 165 23127 23222
intro 23223
spec 21992 0 363
+ 280 8
= 23226 176
= 0 127
refl 28
law 23229
subst 23228 28 8 363 23230
subst 362 8 28 23231 2776
= 23226 0
+ 54 45
s 28
s 127
= 0 23236
= 23236 0
+ 45 54
+ 8 104
+ 23240 54
= 23241 0
+ 0 1554
= 23193 22941
spec 37 0 363
spec 36 54 23245
spec 23244 20 23246
+ 0 23173
+ 8 22949
= 23249 11
= 105 7909
spec 18 20 363
spec 23251 54 23252
refl 23248
law 23254
subst 23250 23173 1554 23253 23255
+ 23240 0
= 23257 23199
spec 26 0 363
spec 25 20 23259
spec 23258 54 23260
subst 23242 23248 23243 23256 23261
subst 23242 23243 23234 23247 23262
s 45
= 0 23241
+ 45 1
s 23266
+ 23240 1
s 23268
= 23269 176
add0 45
law 23271
refl 23267
law 23273
subst 23270 23266 45 23272 23274
addS 45 1
law 23276
subst 23242 23267 23264 23275 23277
refl 23239
law 23279
subst 23265 23239 23264 23278 23280
= 23236 176
spec 23251 0 23252
refl 23235
law 23284
subst 23282 28 45 23283 23285
subst 23238 23264 23239 23281 23286
subst 23238 23239 23234 23263 23287
subst 23237 23235 23234 23288 23285
+ 1913 8
= 23290 0
+ 54 127
= 23292 216
refl 23166
law 23294
subst 23293 28 45 23283 23295
= 22935 22909
spec 22943 20 22944
spec 23297 0 23298
subst 23291 23166 23234 23296 23299
= 23226 16
= 0 22949
= 22949 0
= 22954 176
refl 23176
law 23305
subst 23304 1377 20 1379 23306
addS 20 1
law 23308
subst 23303 23176 151 23307 23309
refl 23173
law 23311
subst 23302 23173 151 23310 23312
subst 1031 23173 1554 23253 23313
refl 152
law 23315
subst 23301 151 1554 23314 23316
subst 23233 23165 23234 23300 23317
subst 23233 23234 23235 23289 23318
subst 23227 28 8 23232 23319
mp 153 23225 23320
intro 23321
mp 21994 363 23322
intro 23323
gen 23324
mp 99 363 23325
intro 23326
dne 23327
intro 23328
gen 23329
gen 23330
mp 159 23224 23331
intro 23332
* 227 104
+ 23334 0
= 23335 138
imp 23336 86
all 23337
imp 23338 86
* 226 119
+ 23340 0
= 23341 23334
imp 23342 86
all 23343
imp 23344 86
* 8 104
+ 23346 21629
+ 23334 23347
= 23348 138
spec 23343 23347 363
* 20 119
+ 23351 67
+ 23340 23352
= 23353 22147
= 0 2754
refl 3186
law 23356
subst 23355 3186 119 363 23357
subst 22116 119 3186 23358 22118
* 2754 8
+ 23351 23360
+ 23340 23361
* 2754 0
= 23362 23363
= 0 2741
refl 105
law 23366
subst 23365 105 20 363 23367
subst 337 20 105 23368 22897
= 23362 0
* 104 227
+ 23346 23371
+ 22176 23372
+ 67 23373
* 3186 105
* 2754 2741
= 0 23376
= 23376 0
+ 8 227
* 23379 7909
+ 20 226
+ 8 119
* 23381 23382
= 23383 0
+ 67 23346
+ 22176 23371
+ 23385 23386
* 8 20
+ 23388 23351
* 119 226
+ 22596 23390
+ 23389 23391
= 23392 0
+ 23346 23386
+ 67 23394
+ 23351 23391
+ 23388 23396
+ 23388 0
= 23397 23398
+ 23351 22633
+ 23351 0
+ 22596 23401
= 23400 23402
+ 23371 11
+ 23371 0
+ 8 23405
= 23404 23406
all 23407
spec 37 23346 363
spec 23408 22176 23409
spec 23403 23371 23410
refl 23395
law 23412
subst 23399 23394 23373 23411 23413
+ 23389 0
+ 23388 23401
= 23415 23416
* 20 104
+ 23418 8
+ 23419 0
+ 23418 11
= 23420 23421
all 23422
spec 26 67 363
spec 23423 23346 23424
spec 23417 23386 23425
subst 23393 23395 23374 23414 23426
* 8 7909
* 227 7909
+ 23428 23429
* 20 23382
* 226 23382
+ 23431 23432
= 23433 0
+ 23385 23429
+ 23389 23432
= 23436 23415
= 23432 0
+ 234 23334
+ 21693 23340
= 23440 0
+ 22176 23334
+ 22596 23340
= 23443 22633
spec 22645 104 22646
refl 23442
law 23446
subst 23444 23334 23371 23445 23447
+ 0 23340
= 23440 23449
refl 23439
law 23451
subst 23450 234 22176 22647 23452
subst 23441 23442 23386 23448 23453
* 226 11
+ 21693 232
= 23455 23456
* 450 11
+ 21711 22635
= 23458 23459
all 23460
spec 77 227 363
spec 23461 0 23462
spec 23457 104 23463
subst 23438 23439 23386 23454 23464
refl 23435
law 23466
subst 23437 23429 23386 23465 23467
+ 0 23432
= 23433 23469
= 23431 0
+ 62 23346
+ 72 23351
+ 0 23351
= 23473 23474
* 0 20
= 73 23476
spec 69 8 363
spec 23477 0 23478
refl 23472
law 23480
subst 23475 62 67 23479 23481
* 104 11
+ 140 324
= 23483 23484
all 23485
spec 77 8 363
spec 23486 0 23487
spec 75 104 23488
subst 23471 23472 23385 23482 23489
refl 23430
law 23491
subst 23470 23428 23385 23490 23492
subst 23434 23435 23387 23468 23493
* 23381 0
+ 73 232
= 23495 23496
* 127 0
+ 324 62
= 23498 23499
all 23500
spec 83 8 363
spec 23501 227 23502
spec 23497 7909 23503
subst 23384 23430 23387 23494 23504
subst 23384 23387 23374 23427 23505
* 23379 105
* 23381 2741
= 23508 23495
refl 23507
law 23510
subst 23509 105 7909 22914 23511
* 0 2741
= 23376 23513
+ 0 226
= 2749 23515
spec 18 227 363
spec 23516 8 23517
refl 23375
law 23519
subst 23514 3186 23379 23518 23520
subst 23378 23507 23380 23512 23521
subst 23378 23380 23374 23506 23522
subst 23377 23375 23374 23523 23520
+ 22176 23346
+ 67 23525
+ 23371 23526
+ 22596 23351
+ 23388 23528
+ 23390 23529
= 23530 0
+ 23371 23525
+ 67 23532
+ 23390 23528
+ 23388 23534
= 23535 23398
= 23534 0
+ 23371 23346
+ 22176 23538
+ 23390 23351
+ 22596 23540
= 23541 22633
+ 23390 0
+ 0 23390
= 23543 23544
spec 18 23371 363
spec 23545 23346 23546
refl 23539
law 23548
subst 23542 23538 23372 23547 23549
+ 23390 22633
+ 22596 23543
= 23551 23552
* 227 450
+ 23554 11
+ 23554 0
+ 8 23556
= 23555 23557
all 23558
spec 37 23371 363
spec 23559 22176 23560
spec 23553 23346 23561
subst 23537 23539 23373 23550 23562
refl 23533
law 23564
subst 23536 23532 23373 23563 23565
+ 23390 23398
+ 23388 23543
= 23567 23568
spec 23559 67 23560
spec 23569 23525 23570
subst 23531 23533 23374 23566 23571
* 3186 0
+ 23346 23573
+ 23371 23574
+ 23390 23361
= 23576 23543
= 23361 0
+ 67 22176
+ 23346 23579
+ 23388 22596
+ 23351 23581
= 23582 0
+ 23346 22176
+ 67 23584
+ 23351 22596
+ 23388 23586
= 23587 23398
= 23401 23474
spec 18 23346 363
spec 23589 22176 23590
refl 23585
law 23592
subst 23588 23584 23525 23591 23593
+ 23351 23398
= 23595 23416
spec 23408 67 23409
spec 23596 22176 23597
subst 23583 23585 23526 23594 23598
= 23361 23401
= 23360 0
* 23379 0
* 23381 8
= 23603 0
+ 62 234
+ 72 21693
= 23606 0
+ 67 234
+ 23388 21693
= 23609 23398
refl 23608
law 23611
subst 23610 234 22176 22647 23612
+ 0 21693
= 23606 23614
refl 23605
law 23616
subst 23615 62 67 23479 23617
subst 23607 23608 23579 23613 23618
spec 23497 0 23503
subst 23604 23605 23579 23619 23620
= 23360 67
refl 23573
law 23623
subst 23622 3186 23379 23518 23624
subst 23601 23602 23579 23621 23625
refl 23574
law 23627
subst 23600 23573 23579 23626 23628
subst 23578 23580 23526 23599 23629
refl 23575
law 23631
subst 23577 23574 23526 23630 23632
+ 0 23361
= 23362 23634
+ 23334 23574
refl 23636
law 23637
subst 23635 23334 23371 23445 23638
subst 23370 23575 23527 23633 23639
subst 23370 23527 23374 23572 23640
subst 23370 23374 23375 23524 23641
subst 23364 105 20 23369 23642
subst 23354 3186 119 23359 23643
mp 23349 23350 23644
intro 23645
mp 23345 363 23646
intro 23647
gen 23648
mp 108 363 23649
intro 23650
dne 23651
mp 23339 363 23652
intro 23653
gen 23654
mp 123 363 23655
intro 23656
dne 23657
intro 23658
intro 23659
gen 23660
gen 23661
gen 23662
gen 23663
mp 150 23333 23664
intro 23665
= 2701 125
imp 23667 86
all 23668
imp 23669 86
= 2716 1036
imp 23671 86
all 23672
imp 23673 86
+ 1036 11
= 23675 125
spec 23672 11 363
+ 2715 21
= 23678 7909
= 23678 2755
= 23678 0
+ 104 227
+ 8 23682
+ 0 23683
+ 3186 105
+ 2754 2741
= 0 23686
= 23686 0
+ 23379 7909
+ 23381 23382
= 23690 0
+ 0 23682
+ 8 23692
spec 23201 0 23202
spec 35 23682 23694
+ 227 7909
+ 8 23696
+ 226 23382
+ 20 23698
= 23699 28
= 23698 0
+ 0 1036
+ 8 2715
= 23703 11
spec 23516 104 23517
refl 23702
law 23706
subst 23704 1036 23682 23705 23707
+ 450 11
+ 8 5118
= 23709 23710
all 23711
spec 37 227 363
spec 23712 0 23713
spec 22714 104 23714
subst 23701 23702 23692 23708 23715
refl 23697
law 23717
subst 23700 23696 23692 23716 23718
+ 23381 0
+ 20 2749
= 23720 23721
= 2685 23198
all 23723
spec 26 8 363
spec 23724 227 23725
spec 23722 7909 23726
subst 23691 23697 23693 23719 23727
subst 23691 23693 23684 23695 23728
+ 23379 105
+ 23381 2741
= 23731 23720
refl 23730
law 23733
subst 23732 105 7909 22914 23734
+ 0 2741
= 23686 23736
refl 23685
law 23738
subst 23737 3186 23379 23518 23739
subst 23688 23730 23689 23735 23740
subst 23688 23689 23684 23729 23741
subst 23687 23685 23684 23742 23739
+ 23682 16
+ 13055 386
= 23745 0
+ 0 23379
+ 104 23747
+ 8 23381
+ 119 23749
= 23750 0
+ 104 23379
+ 0 23752
+ 119 23381
+ 8 23754
= 23755 11
+ 119 28
+ 20 120
= 23757 23758
spec 22924 8 22925
spec 23759 227 23760
refl 23753
law 23762
subst 23756 23752 23683 23761 23763
+ 119 11
+ 8 120
= 23765 23766
spec 22924 0 22925
spec 23767 23379 23768
subst 23751 23753 23684 23764 23769
+ 227 16
+ 104 23771
+ 226 386
+ 119 23773
= 23774 120
= 23773 0
+ 0 3186
+ 8 2754
= 23778 11
refl 23777
law 23780
subst 23779 3186 23379 23518 23781
spec 22714 8 23714
subst 23776 23777 23747 23782 23783
refl 23772
law 23785
subst 23775 23771 23747 23784 23786
+ 13055 0
+ 119 2749
= 23788 23789
+ 3186 0
= 23791 22921
all 23792
spec 26 104 363
spec 23793 227 23794
spec 23790 16 23795
subst 23746 23772 23748 23787 23796
subst 23746 23748 23684 23770 23797
+ 23682 11
+ 13055 21
= 23800 23788
refl 23799
law 23802
subst 23801 11 16 23161 23803
+ 0 21
= 23678 23805
refl 23675
law 23807
subst 23806 1036 23682 23705 23808
subst 23681 23799 23744 23804 23809
subst 23681 23744 23684 23798 23810
subst 23681 23684 23685 23743 23811
subst 23680 105 20 23369 23812
subst 23679 3186 119 23359 23813
mp 23676 23677 23814
intro 23815
mp 23674 363 23816
intro 23817
gen 23818
mp 108 363 23819
intro 23820
dne 23821
mp 23670 363 23822
intro 23823
gen 23824
mp 123 363 23825
intro 23826
dne 23827
intro 23828
intro 23829
gen 23830
gen 23831
gen 23832
gen 23833
mp 137 23666 23834
intro 23835
= 120 20
imp 23837 86
all 23838
imp 23839 86
= 23765 20
spec 3195 11 363
+ 227 21
= 23843 0
= 23843 16
= 0 119
= 0 1355
refl 2741
law 23848
subst 23847 2741 104 363 23849
refl 104
law 23851
subst 23846 104 2741 23850 23852
+ 0 23382
+ 2741 0
+ 1355 8
= 0 23856
= 23856 0
+ 23382 0
+ 20 227
+ 23860 8
= 23861 0
+ 8 22104
spec 35 119 23694
+ 20 3186
= 23865 28
spec 22615 0 22616
refl 23766
law 23868
subst 23866 120 22104 23867 23869
+ 23860 0
+ 20 2735
= 23871 23872
spec 23724 119 23725
spec 23873 0 23874
subst 23862 23766 23863 23870 23875
subst 23862 23863 23854 23864 23876
= 23856 16
spec 22615 8 22616
refl 23855
law 23880
subst 23878 2741 23382 23879 23881
subst 23858 23859 23854 23877 23882
subst 23857 23855 23854 23883 23881
+ 119 16
+ 227 386
= 23886 0
+ 8 1355
= 23888 11
refl 23736
law 23890
subst 23889 2741 23382 23879 23891
spec 22715 0 22716
spec 22923 8 23893
subst 23887 23736 23854 23892 23894
= 23843 2735
refl 23765
law 23897
subst 23896 11 16 23161 23898
subst 23844 23885 23854 23895 23899
subst 23844 23854 23855 23884 23900
subst 23845 2741 104 23853 23901
subst 23844 105 20 23369 23902
mp 23841 23842 23903
intro 23904
mp 3197 363 23905
intro 23906
gen 23907
mp 108 363 23908
intro 23909
dne 23910
mp 23840 363 23911
intro 23912
gen 23913
mp 108 363 23914
intro 23915
dne 23916
intro 23917
intro 23918
gen 23919
gen 23920
gen 23921
mp 118 23836 23922
intro 23923
= 2069 0
spec 98 1 363
= 1377 0
subst 23927 8 0 363 2071
mp 23925 23926 23928
intro 23929
intro 23930
gen 23931
gen 23932
mp 103 23924 23933
intro 23934
spec 92 0 363
mp 6 23936 22772
intro 23937
gen 23938
mp 95 23935 23939
intro 23940
spec 87 1 363
mp 3 23942 1506
intro 23943
gen 23944
mp 90 23941 23945
intro 23946
* 208 8
= 23948 0
* 0 21
* 8 208
= 23951 0
+ 23476 67
+ 23346 23388
= 23954 0
+ 73 67
+ 140 23388
= 23957 22579
spec 69 0 363
spec 68 8 23959
refl 23956
law 23961
subst 23958 67 62 23960 23962
+ 0 23388
= 23954 23964
spec 68 20 23959
refl 23953
law 23967
subst 23965 23476 73 23966 23968
subst 23955 23956 80 23963 23969
* 8 105
+ 23346 62
= 23971 23972
spec 77 0 363
spec 76 20 23974
spec 23973 8 23975
subst 23952 23953 80 23970 23976
* 208 0
* 0 208
= 23978 23979
spec 69 21 363
spec 23980 0 23981
subst 23949 23950 80 23977 23982
gen 23983
gen 23984
gen 23985
mp 84 23947 23986
intro 23987
* 20 23130
* 20 176
+ 72 23990
= 23989 23991
imp 75 23992
all 23993
* 8 2
* 8 1
+ 62 23996
= 23995 23997
ind 75
* 20 2069
= 24000 0
= 72 0
+ 62 1
+ 72 1
+ 72 0
= 24004 24005
* 20 1
= 0 24007
mul0 8
law 24009
refl 23996
law 24011
subst 24008 23996 1 24010 24012
refl 24003
law 24014
subst 24006 1 23996 24013 24015
= 0 24004
add0 62
law 24018
subst 24017 24003 62 24019 24015
subst 24002 24003 23997 24016 24020
= 24000 73
refl 23995
law 24023
subst 24022 2 0 1506 24024
subst 24001 62 23997 24021 24025
mp 23998 23999 24026
* 104 23144
= 24028 0
* 20 12
s 21
* 104 24031
= 24032 0
+ 71 20
* 104 21
+ 24035 104
= 24036 0
+ 74 20
* 104 20
+ 24039 140
+ 24040 104
= 24041 0
+ 73 20
+ 72 24043
+ 140 104
+ 24039 24045
+ 24039 0
= 24046 24047
* 104 9
= 0 24049
mulS 20 0
law 24051
refl 23990
law 24053
subst 24050 23990 24043 24052 24054
refl 24044
law 24056
subst 24048 24043 23990 24055 24057
+ 24040 0
+ 24039 22579
= 24059 24060
+ 286 8
+ 24062 0
+ 286 11
= 24063 24064
all 24065
spec 26 72 363
spec 24066 73 24067
spec 24061 20 24068
subst 24042 24044 23991 24058 24069
= 24036 7909
refl 24034
law 24072
subst 24071 71 74 363 24073
subst 24037 24038 23991 24070 24074
mulS 20 11
law 24076
subst 24033 24034 23991 24075 24077
= 24028 324
addS 8 0
law 24080
refl 23989
law 24082
subst 24079 23130 12 24081 24083
subst 24029 24030 23991 24078 24084
intro 24085
gen 24086
mp 23994 24027 24087
gen 24088
gen 24089
mp 78 23988 24090
intro 24091
* 8 176
* 176 8
= 24093 24094
imp 68 24095
all 24096
* 0 1
= 24098 51
ind 68
= 23996 0
= 0 465
refl 51
law 24103
subst 24102 51 1 1494 24104
mul0 0
law 24106
subst 24101 1 51 24105 24107
mp 24099 24100 24108
* 20 9
= 24110 0
+ 62 8
+ 72 20
= 24113 0
+ 67 8
* 9 20
= 0 24116
spec 65 0 363
spec 64 8 24118
refl 24094
law 24120
subst 24117 24094 24115 24119 24121
= 24113 45
refl 24112
law 24124
subst 24123 62 67 363 24125
subst 24114 24115 24094 24122 24126
mulS 8 0
law 24128
subst 24111 24112 24094 24127 24129
intro 24130
gen 24131
mp 24097 24109 24132
gen 24133
mp 70 24092 24134
intro 24135
* 9 176
+ 24093 176
= 24137 24138
imp 64 24139
all 24140
* 176 1
+ 24098 1
= 24142 24143
ind 64
* 9 1
= 24146 0
+ 23996 1
= 0 24148
add0 24098
law 24150
refl 24143
law 24152
subst 24149 24143 24098 24151 24153
= 0 23996
refl 24098
law 24156
subst 24155 24098 1 24107 24157
subst 2236 24098 24143 24154 24158
mul0 176
law 24160
subst 24147 1 24143 24159 24161
mp 24144 24145 24162
* 151 9
= 24164 0
+ 61 9
+ 22007 151
= 24167 0
+ 63 9
+ 72 8
+ 24170 151
= 24171 0
+ 63 8
s 24173
+ 24170 20
s 24175
= 24176 0
+ 24112 0
s 24178
+ 24113 8
s 24180
= 24181 0
+ 24112 176
+ 24113 9
= 24184 23132
= 0 24110
refl 24093
law 24187
subst 24186 24093 24112 24129 24188
refl 24183
law 24190
subst 24185 24112 24093 24189 24191
= 0 24184
addS 24112 0
law 24194
subst 24193 24183 24179 24195 24191
subst 24182 24183 24138 24192 24196
= 24176 176
+ 24170 0
+ 24005 8
= 24199 24200
+ 24039 8
+ 24202 0
+ 24047 8
= 24203 24204
all 24205
spec 32 62 363
spec 24206 0 24207
spec 24201 8 24208
refl 24174
law 24210
subst 24198 24173 24178 24209 24211
subst 24177 24179 24138 24197 24212
addS 63 8
law 24214
subst 24172 24174 24138 24213 24215
= 24167 23136
refl 24166
law 24218
subst 24217 61 63 363 24219
subst 24168 24169 24138 24216 24220
mulS 9 0
law 24222
subst 24165 24166 24138 24221 24223
intro 24224
gen 24225
mp 24141 24163 24226
gen 24227
mp 66 24136 24228
intro 24229
* 54 176
= 24231 176
imp 59 24232
all 24233
* 54 1
= 24235 1
ind 59
mul0 54
law 24238
mp 24236 24237 24239
* 54 9
= 24241 0
+ 444 54
= 24243 0
s 13737
+ 444 1
s 24246
= 24247 0
s 58
s 444
= 24250 176
refl 24249
law 24252
subst 24251 58 0 363 24253
= 24247 176
add0 58
law 24256
refl 24245
law 24258
subst 24255 13737 58 24257 24259
subst 24248 24249 176 24254 24260
addS 58 1
law 24262
subst 24244 24245 176 24261 24263
mulS 54 0
law 24265
subst 24242 13739 176 24264 24266
intro 24267
gen 24268
mp 24234 24240 24269
mp 60 24230 24270
intro 24271
* 8 54
= 24273 0
+ 24098 0
+ 23996 8
= 24276 0
= 24276 16
refl 24275
law 24279
subst 24278 24098 1 24107 24280
subst 24277 5 0 22772 24281
mulS 0 1
law 24283
subst 24274 24275 0 24282 24284
gen 24285
mp 57 24272 24286
intro 24287
* 1 176
= 24289 1
imp 52 24290
all 24291
* 1 1
= 24293 1
ind 52
mul0 1
law 24296
mp 24294 24295 24297
* 1 9
= 24299 0
+ 465 1
= 24301 0
add0 51
law 24303
subst 24302 51 1 363 24304
mulS 1 0
law 24306
subst 24300 981 1 24305 24307
intro 24308
gen 24309
mp 24292 24298 24310
mp 53 24288 24311
intro 24312
= 105 28
imp 24314 21638
= 120 11
imp 24316 1349
all 24317
spec 43 20 363
spec 24318 8 24319
spec 24315 0 24320
= 23240 0
spec 17 8 22787
subst 24322 16 11 24323 363
subst 1048 45 11 24324 23283
mp 39 24321 24325
intro 24326
gen 24327
gen 24328
gen 24329
mp 50 24313 24330
intro 24331
+ 20 176
= 24333 23130
imp 24334 40
imp 41 24335
all 24336
= 2069 2
imp 24338 96
ind 41
subst 23927 2 0 1506 363
subst 207 2069 0 24341 23151
intro 24342
mp 24339 24340 24343
= 23235 12
inj 28 11
law 24346
+ 104 9
= 24348 0
subst 24349 23130 12 24081 363
= 0 24348
addS 20 0
law 24352
refl 24333
law 24354
subst 24351 24333 23235 24353 24355
subst 23238 24333 12 24350 24356
mp 24345 24347 24357
mp 39 363 24358
intro 24359
intro 24360
gen 24361
mp 24337 24344 24362
gen 24363
gen 24364
mp 44 24332 24365
intro 24366
+ 104 21
= 24368 0
+ 208 8
= 24370 0
+ 20 105
= 3117 24372
spec 23724 20 23725
spec 24373 0 24374
= 24370 16
spec 23251 8 23252
refl 22
law 24378
subst 24376 21 386 24377 24379
subst 24371 387 34 24375 24380
= 0 24370
+ 208 0
+ 104 28
= 24383 24384
= 23855 23765
all 24386
spec 26 20 363
spec 24387 8 24388
spec 24385 0 24389
subst 24382 22 23 24390 24379
subst 24369 22 34 24381 24391
gen 24392
gen 24393
gen 24394
mp 38 24367 24395
intro 24396
+ 20 16
= 0 2794
spec 24387 0 24388
spec 23723 8 24400
refl 29
law 24402
subst 24399 29 24398 24401 24403
= 24368 105
refl 23
law 24406
subst 24405 11 16 23161 24407
subst 24369 24398 29 24404 24408
subst 24371 23 29 24409 24390
gen 24410
gen 24411
gen 24412
mp 33 24397 24413
intro 24414
+ 21 176
+ 20 23130
= 24416 24417
imp 24 24418
all 24419
+ 11 1
+ 8 2
= 24421 24422
ind 24
+ 21 1
= 24425 0
= 21 28
= 0 2069
refl 2
law 24429
subst 24428 2 0 1506 24430
refl 11
law 24432
subst 24427 0 2 24431 24433
add0 11
law 24435
subst 24426 11 24422 24434 24436
mp 24423 24424 24437
+ 208 9
= 24439 0
s 22
s 24370
= 24442 0
s 23
s 24368
= 24445 0
+ 20 12
+ 104 24031
= 24448 105
= 0 23144
subst 24450 23130 12 24081 23208
refl 24447
law 24452
subst 24449 12 23130 24451 24453
= 0 24448
addS 20 11
law 24456
subst 24455 24447 24444 24457 24453
subst 24446 24447 24417 24454 24458
= 24442 176
refl 24441
law 24461
subst 24460 22 23 363 24462
subst 24443 24444 24417 24459 24463
addS 21 0
law 24465
subst 24440 24441 24417 24464 24466
intro 24467
gen 24468
mp 24420 24438 24469
gen 24470
gen 24471
mp 27 24415 24472
intro 24473
+ 176 8
= 23130 24475
imp 17 24476
all 24477
= 2 5
ind 17
= 0 2063
refl 5
law 24482
subst 24481 5 0 22772 24483
subst 23925 0 5 24484 1506
mp 24479 24480 24485
= 24031 0
s 16
+ 9 20
= 0 24489
spec 14 0 363
spec 13 8 24491
refl 24475
law 24493
subst 24490 24475 24488 24492 24494
= 24031 176
refl 12
law 24497
subst 24496 11 16 363 24498
subst 24487 24488 24475 24495 24499
subst 23145 12 24475 24500 24081
intro 24501
gen 24502
mp 24478 24486 24503
gen 24504
mp 19 24474 24505
intro 24506
+ 9 176
s 23130
= 24508 24509
imp 13 24510
all 24511
+ 176 1
= 24513 22792
ind 13
+ 9 1
= 24516 0
subst 23085 0 2 24431 23107
add0 176
law 24519
subst 24517 176 22792 24518 24520
mp 24514 24515 24521
+ 151 9
= 24523 0
s 10
s 23146
= 24526 0
s 12
s 24031
= 24529 176
refl 24528
law 24531
subst 24530 12 23130 24451 24532
= 24526 176
refl 24525
law 24535
subst 24534 10 12 363 24536
subst 24527 24528 24509 24533 24537
addS 9 0
law 24539
subst 24524 24525 24509 24538 24540
intro 24541
gen 24542
mp 24512 24522 24543
gen 24544
mp 15 24507 24545
intro 24546
+ 1 176
= 24548 176
imp 6 24549
all 24550
ind 6
mp 745 24552 1385
+ 1 9
= 24554 0
s 5
s 2063
= 24557 176
refl 24556
law 24559
subst 24558 5 0 363 24560
addS 1 0
law 24562
subst 24555 24556 176 24561 24563
intro 24564
gen 24565
mp 24551 24553 24566
mp 7 24547 24567
intro 24568
gen 1506
mp 4 24569 24570"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n2) + n9) = n0) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n2) + n9) = n1) → False)) → False) → (((n3 + n4) = n0) → (((n3 + n5) = n1) → (((((n0 = 0) → (n7 = (n4 + n2))) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n0) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((∀ n9 : Nat, ((((n0 * n9) + n7) = (n4 + n2)) → False)) → False) → False)) → False)) → False)) → False) → (((((n1 = 0) → (n8 = (n5 + n2))) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n1) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n1) → False)) → False) → (((∀ n9 : Nat, ((((n1 * n9) + n8) = (n5 + n2)) → False)) → False) → False)) → False)) → False)) → False) → (((n3 + n6) = n2) → (n8 = n7))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n2) + n9) = n0)) → ((∃ n9 : Nat, (((Nat.succ n2) + n9) = n1)) → (((n3 + n4) = n0) → (((n3 + n5) = n1) → ((((n0 = 0) → (n7 = (n4 + n2))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n0)) → ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) ∧ (∃ n9 : Nat, (((n0 * n9) + n7) = (n4 + n2)))))) → ((((n1 = 0) → (n8 = (n5 + n2))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n1)) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n1)) ∧ (∃ n9 : Nat, (((n1 * n9) + n8) = (n5 + n2)))))) → (((n3 + n6) = n2) → (n8 = n7))))))))))))))))) :=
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
