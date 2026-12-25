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
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
s 10
+ 2 11
v n1
= 12 13
imp 9 14
+ 4 2
= 16 0
imp 17 6
all 18
imp 19 6
= 2 13
imp 20 21
imp 22 6
imp 15 23
imp 24 6
s 4
+ 26 2
s 1
= 27 28
imp 29 6
all 30
imp 31 6
= 13 26
= 2 4
imp 33 34
imp 33 6
imp 36 21
imp 37 6
imp 35 38
imp 39 6
imp 32 40
imp 25 41
all 42
all 43
all 44"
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
= 96 8
= 20 0
+ 96 20
= 184 11
imp 183 185
imp 182 186
all 187
all 188
all 189
all 190
+ 54 0
= 147 192
all 193
* 1 20
+ 195 0
= 8 196
imp 88 197
all 198
all 199
all 200
v n6
v n5
+ 202 203
= 204 20
+ 111 96
= 206 8
* 202 0
+ 208 111
* 203 0
+ 210 96
+ 209 211
+ 70 8
= 212 213
imp 207 214
imp 205 215
all 216
all 217
all 218
all 219
all 220
all 221
all 222
imp 166 83
imp 224 158
all 225
all 226
= 8 130
imp 228 83
= 0 8
imp 229 230
= 0 20
imp 228 232
hyp
s 96
+ 235 0
= 236 20
imp 237 83
all 238
imp 239 83
+ 0 54
= 241 8
= 11 96
imp 243 83
all 244
imp 245 83
spec 173 0 234
spec 172 20 247
= 236 8
imp 249 83
all 250
imp 251 83
imp 252 83
s 111
+ 254 0
= 255 8
imp 256 83
all 257
imp 258 83
imp 259 83
= 11 111
imp 261 83
all 262
imp 263 83
imp 260 264
spec 226 20 234
spec 265 0 266
+ 20 235
+ 268 8
s 269
+ 270 0
= 271 269
imp 272 83
all 273
imp 274 83
+ 8 130
+ 276 0
spec 143 277 234
+ 8 54
+ 279 20
+ 280 235
+ 281 0
= 282 269
imp 283 83
all 284
imp 285 83
= 271 281
imp 287 83
all 288
imp 289 83
+ 96 254
+ 291 20
s 292
+ 293 0
+ 20 54
+ 295 96
+ 296 254
= 294 297
imp 298 83
all 299
imp 300 83
+ 297 0
= 302 8
imp 303 83
all 304
imp 305 83
= 294 8
imp 307 83
all 308
imp 309 83
imp 306 310
imp 301 311
s 203
+ 111 313
+ 314 96
s 315
+ 316 0
= 317 20
imp 318 83
all 319
imp 320 83
= 317 8
imp 322 83
all 323
imp 324 83
imp 92 325
imp 321 326
all 327
+ 241 8
+ 329 130
s 277
spec 109 331 234
spec 328 330 332
spec 312 277 333
+ 331 1
= 335 330
spec 288 1 234
+ 270 1
= 338 0
* 54 8
* 54 20
s 54
+ 341 342
+ 340 343
+ 55 344
= 0 281
= 281 0
+ 195 54
+ 340 348
+ 55 349
* 1 8
+ 341 54
+ 351 352
+ 51 353
+ 350 354
+ 349 353
= 356 344
+ 54 1
= 358 54
* 1 96
+ 360 54
+ 341 361
* 54 96
+ 363 54
+ 195 364
+ 362 365
+ 363 342
+ 341 367
= 366 368
+ 55 362
+ 51 365
+ 370 371
+ 55 368
= 372 373
imp 369 374
imp 359 375
* 1 111
+ 377 54
+ 363 378
* 54 111
+ 380 54
+ 360 381
+ 379 382
= 383 8
+ 55 379
+ 51 382
+ 385 386
+ 55 8
= 387 388
imp 384 389
imp 359 390
all 391
= 358 20
* 1 203
+ 394 54
+ 380 395
* 54 203
+ 397 54
+ 377 398
+ 396 399
= 400 8
+ 55 396
+ 51 399
+ 402 403
= 404 213
imp 401 405
imp 393 406
all 407
all 408
* 1 202
+ 410 54
+ 397 411
+ 412 96
= 413 8
+ 55 412
+ 51 96
+ 415 416
= 417 213
imp 414 418
imp 393 419
all 420
all 421
all 422
+ 55 111
+ 424 416
= 425 213
imp 207 426
imp 393 427
all 428
all 429
all 430
all 431
+ 54 203
= 433 20
+ 424 211
= 435 213
imp 207 436
imp 434 437
all 438
all 439
all 440
all 441
all 442
spec 222 54 234
spec 443 1 444
spec 432 349 445
spec 423 353 446
spec 409 54 447
spec 392 344 448
spec 376 0 449
spec 3 54 234
mp 359 450 451
+ 348 352
= 453 343
+ 361 364
= 455 367
+ 55 361
+ 51 364
+ 457 458
+ 55 367
= 459 460
imp 456 461
imp 359 462
+ 378 381
= 464 8
+ 55 378
+ 51 381
+ 466 467
= 468 388
imp 465 469
imp 359 470
all 471
+ 395 398
= 473 8
+ 55 395
+ 51 398
+ 475 476
= 477 213
imp 474 478
imp 393 479
all 480
all 481
+ 411 96
= 483 8
+ 55 411
+ 485 416
= 486 213
imp 484 487
imp 393 488
all 489
all 490
all 491
spec 432 348 445
spec 492 352 493
spec 482 54 494
spec 472 343 495
spec 463 8 496
mp 359 497 451
+ 54 54
= 499 342
+ 1 54
= 501 54
+ 51 54
+ 55 54
+ 503 504
+ 55 342
= 505 506
imp 500 507
imp 502 508
= 499 8
= 505 388
imp 510 511
imp 502 512
all 513
= 501 20
= 505 213
imp 510 516
imp 515 517
all 518
all 519
+ 54 96
= 521 8
+ 55 96
+ 503 523
= 524 213
imp 522 525
imp 515 526
all 527
all 528
all 529
+ 51 111
+ 531 523
= 532 213
imp 207 533
imp 515 534
all 535
all 536
all 537
all 538
+ 1 203
= 540 20
+ 531 211
= 542 213
imp 207 543
imp 541 544
all 545
all 546
all 547
all 548
all 549
spec 222 1 234
spec 550 54 551
spec 539 54 552
spec 530 54 553
spec 520 54 554
spec 514 342 555
spec 509 20 556
spec 6 54 234
mp 502 557 558
= 499 0
s 358
= 561 147
refl 561
law 563
subst 562 358 54 451 564
addS 54 1
law 566
subst 560 561 342 565 567
mp 500 559 568
mp 454 498 569
mp 357 452 570
= 130 354
= 329 350
+ 340 362
= 280 574
= 235 0
+ 574 0
= 281 577
imp 576 578
imp 575 579
= 296 8
= 254 0
= 297 11
imp 582 583
imp 581 584
all 585
+ 96 54
+ 587 111
= 588 8
+ 588 20
= 590 11
imp 183 591
imp 589 592
all 593
all 594
spec 190 329 234
spec 595 130 596
spec 586 350 597
spec 580 354 598
= 280 0
+ 351 348
+ 55 601
+ 195 1
+ 340 603
+ 51 604
+ 602 605
+ 601 604
= 607 349
+ 195 361
+ 360 1
+ 341 610
+ 609 611
= 612 362
+ 55 609
+ 51 611
+ 614 615
= 616 370
imp 613 617
imp 359 618
+ 360 378
+ 377 1
+ 363 621
+ 620 622
= 623 8
+ 55 620
+ 51 622
+ 625 626
= 627 388
imp 624 628
imp 359 629
all 630
+ 377 395
+ 394 1
+ 380 633
+ 632 634
= 635 8
+ 55 632
+ 51 634
+ 637 638
= 639 213
imp 636 640
imp 393 641
all 642
all 643
+ 394 411
+ 645 96
= 646 8
+ 55 645
+ 648 416
= 649 213
imp 647 650
imp 393 651
all 652
all 653
all 654
spec 432 601 445
spec 655 604 656
spec 644 54 657
spec 631 349 658
spec 619 0 659
mp 359 660 451
+ 348 603
= 662 348
+ 361 610
= 664 361
+ 51 361
+ 55 610
+ 666 667
= 668 457
imp 665 669
imp 502 670
+ 378 621
= 672 8
+ 51 378
+ 55 621
+ 674 675
= 676 388
imp 673 677
imp 502 678
all 679
+ 395 633
= 681 8
+ 51 395
+ 55 633
+ 683 684
= 685 213
imp 682 686
imp 515 687
all 688
all 689
+ 51 411
+ 691 523
= 692 213
imp 484 693
imp 515 694
all 695
all 696
all 697
spec 539 348 552
spec 698 603 699
spec 690 54 700
spec 680 348 701
spec 671 8 702
mp 502 703 558
+ 1 1
= 705 1
+ 51 1
+ 503 707
= 708 503
imp 359 709
imp 706 710
= 358 8
+ 51 8
= 708 713
imp 712 714
imp 706 715
all 716
= 705 20
= 708 213
imp 712 719
imp 718 720
all 721
all 722
+ 503 416
= 724 213
imp 522 725
imp 718 726
all 727
all 728
all 729
+ 531 416
= 731 213
imp 207 732
imp 718 733
all 734
all 735
all 736
all 737
spec 550 1 551
spec 738 54 739
spec 730 1 740
spec 723 1 741
spec 717 54 742
spec 711 20 743
spec 3 1 234
mp 706 744 745
mp 359 746 451
mp 663 704 747
mp 608 661 748
= 8 605
= 241 602
+ 340 609
= 279 752
+ 752 0
= 280 754
imp 183 755
imp 753 756
= 295 8
= 96 0
= 296 11
imp 759 760
imp 758 761
all 762
= 587 8
+ 587 20
= 765 11
imp 183 766
imp 764 767
all 768
all 769
spec 190 241 234
spec 770 8 771
spec 763 602 772
spec 757 605 773
= 279 0
+ 351 603
+ 55 776
+ 51 601
+ 777 778
+ 776 601
= 780 601
+ 195 610
+ 782 609
= 783 609
+ 55 782
+ 51 609
+ 785 786
= 787 614
imp 784 788
imp 359 789
+ 360 621
+ 791 620
= 792 8
+ 55 791
+ 51 620
+ 794 795
= 796 388
imp 793 797
imp 359 798
all 799
+ 377 633
+ 801 632
= 802 8
+ 55 801
+ 51 632
+ 804 805
= 806 213
imp 803 807
imp 393 808
all 809
all 810
+ 410 1
+ 394 812
+ 813 96
= 814 8
+ 55 813
+ 816 416
= 817 213
imp 815 818
imp 393 819
all 820
all 821
all 822
spec 432 776 445
spec 823 601 824
spec 811 54 825
spec 800 601 826
spec 790 0 827
mp 359 828 451
+ 603 348
= 830 348
+ 610 361
= 832 361
+ 51 610
+ 834 666
= 835 666
imp 833 836
imp 706 837
+ 621 378
= 839 8
+ 51 621
+ 841 674
= 842 713
imp 840 843
imp 706 844
all 845
+ 633 395
= 847 8
+ 51 633
+ 849 683
= 850 213
imp 848 851
imp 718 852
all 853
all 854
+ 812 96
= 856 8
+ 51 812
+ 858 416
= 859 213
imp 857 860
imp 718 861
all 862
all 863
all 864
spec 738 603 739
spec 865 348 866
spec 855 1 867
spec 846 348 868
spec 838 8 869
mp 706 870 745
+ 707 503
= 872 503
imp 502 873
imp 706 874
= 501 8
= 872 713
imp 876 877
imp 706 878
all 879
= 872 213
imp 876 881
imp 718 882
all 883
all 884
+ 1 96
= 886 8
+ 707 416
= 888 213
imp 887 889
imp 718 890
all 891
all 892
all 893
spec 738 1 739
spec 894 54 895
spec 885 1 896
spec 880 54 897
spec 875 20 898
mp 706 899 745
mp 502 900 558
mp 831 871 901
mp 781 829 902
= 54 778
= 0 777
+ 340 782
= 8 906
= 54 0
+ 906 0
= 279 909
imp 908 910
imp 907 911
= 295 11
imp 908 913
imp 40 914
all 915
spec 190 0 234
spec 189 54 917
spec 916 777 918
spec 912 778 919
= 0 906
= 906 0
add0 0
law 923
+ 0 776
+ 8 782
= 926 11
= 782 0
add0 1
law 929
+ 1 603
+ 1 610
= 932 5
= 610 0
= 610 2
spec 52 20 234
refl 603
law 937
subst 935 195 1 936 938
subst 934 705 1 930 939
refl 931
law 941
subst 933 603 1 940 942
+ 0 610
= 782 944
spec 52 8 234
refl 776
law 947
subst 945 351 1 946 948
subst 928 931 705 943 949
subst 928 705 1 930 950
refl 925
law 952
subst 927 776 1 951 953
+ 0 782
= 906 955
spec 56 0 234
refl 777
law 958
subst 956 55 0 957 959
subst 922 925 2 954 960
subst 922 2 0 924 961
subst 921 777 0 962 959
mp 905 920 963
= 54 601
+ 351 0
= 54 966
imp 908 967
spec 200 0 234
spec 199 54 969
spec 968 601 970
= 54 348
= 54 196
imp 908 973
+ 360 0
= 8 975
imp 88 976
all 977
spec 200 8 234
spec 978 54 979
spec 974 348 980
= 54 54
= 54 975
imp 908 983
+ 377 0
= 8 985
imp 88 986
all 987
spec 200 20 234
spec 988 54 989
spec 984 54 990
refl 54
law 992
mp 982 991 993
mp 972 981 994
mp 965 971 995
mp 904 964 996
subst 775 779 602 903 997
mp 751 774 998
+ 351 611
= 0 1000
= 1000 0
+ 1 8
spec 6 8 234
+ 1 604
+ 1 611
= 1006 5
= 611 0
+ 8 1
add0 8
law 1010
+ 8 603
+ 20 610
= 1013 28
refl 1012
law 1015
subst 1014 603 1 940 1016
= 611 944
spec 56 8 234
refl 604
law 1020
subst 1018 340 8 1019 1021
subst 1008 1012 1009 1017 1022
subst 1008 1009 8 1011 1023
refl 1005
law 1025
subst 1007 604 8 1024 1026
+ 0 611
= 1000 1028
spec 52 0 234
refl 605
law 1031
subst 1029 51 1 1030 1032
subst 1002 1005 1003 1027 1033
subst 1002 1003 8 1004 1034
subst 1001 605 8 1035 1032
mp 750 999 1036
subst 600 606 350 749 1037
mp 573 599 1038
+ 54 20
= 521 0
+ 341 1
+ 351 1042
+ 51 1043
+ 778 1044
+ 601 1043
= 1046 353
+ 363 1
+ 195 1048
+ 609 1049
= 1050 365
+ 51 1049
+ 786 1052
= 1053 371
imp 1051 1054
imp 706 1055
+ 380 1
+ 360 1057
+ 620 1058
= 1059 8
+ 51 1058
+ 795 1061
= 1062 713
imp 1060 1063
imp 706 1064
all 1065
+ 397 1
+ 377 1067
+ 632 1068
= 1069 8
+ 51 1068
+ 805 1071
= 1072 213
imp 1070 1073
imp 718 1074
all 1075
all 1076
+ 51 645
+ 1078 416
= 1079 213
imp 647 1080
imp 718 1081
all 1082
all 1083
all 1084
spec 738 601 739
spec 1085 1043 1086
spec 1077 1 1087
spec 1066 353 1088
spec 1056 0 1089
mp 706 1090 745
+ 348 1042
= 1092 352
+ 361 1048
= 1094 364
+ 51 1048
+ 666 1096
= 1097 458
imp 1095 1098
imp 706 1099
+ 378 1057
= 1101 8
+ 51 1057
+ 674 1103
= 1104 713
imp 1102 1105
imp 706 1106
all 1107
+ 395 1067
= 1109 8
+ 51 1067
+ 683 1111
= 1112 213
imp 1110 1113
imp 718 1114
all 1115
all 1116
+ 691 416
= 1118 213
imp 484 1119
imp 718 1120
all 1121
all 1122
all 1123
spec 738 348 739
spec 1124 1042 1125
spec 1117 1 1126
spec 1108 352 1127
spec 1100 8 1128
mp 706 1129 745
+ 55 1
+ 503 1131
= 1132 504
imp 359 1133
imp 502 1134
= 1132 388
imp 712 1136
imp 502 1137
all 1138
= 1132 213
imp 712 1140
imp 515 1141
all 1142
all 1143
spec 530 1 553
spec 1144 54 1145
spec 1139 54 1146
spec 1135 20 1147
mp 502 1148 558
mp 359 1149 451
mp 1093 1130 1150
mp 1047 1091 1151
= 20 1044
+ 351 609
= 54 1154
+ 1154 0
= 521 1156
imp 759 1157
imp 1155 1158
= 54 8
= 111 0
+ 54 111
= 1162 11
imp 1161 1163
imp 1160 1164
all 1165
= 1040 11
imp 183 1167
imp 1160 1168
all 1169
all 1170
spec 190 54 234
spec 1171 20 1172
spec 1166 778 1173
spec 1159 1044 1174
mp 904 1175 996
+ 351 1049
= 0 1177
= 1177 0
+ 1 20
spec 6 20 234
+ 1 1043
+ 1 1049
= 1183 5
= 1049 0
+ 1 1042
+ 1 1048
= 1187 5
= 1048 0
+ 20 1
add0 20
law 1191
= 1048 2
spec 56 20 234
refl 1042
law 1195
subst 1193 341 20 1194 1196
subst 1189 1190 20 1192 1197
refl 1186
law 1199
subst 1188 1042 20 1198 1200
+ 0 1048
= 1049 1202
refl 1043
law 1204
subst 1203 351 1 946 1205
subst 1185 1186 1180 1201 1206
subst 1185 1180 20 1181 1207
refl 1182
law 1209
subst 1184 1043 20 1208 1210
+ 0 1049
= 1177 1212
refl 1044
law 1214
subst 1213 51 1 1030 1215
subst 1179 1182 1180 1211 1216
subst 1179 1180 20 1181 1217
subst 1178 1044 20 1218 1215
mp 1153 1176 1219
subst 1041 1045 354 1152 1220
spec 193 20 234
subst 576 1040 354 1221 1222
mp 572 1039 1223
subst 347 355 345 571 1224
refl 330
law 1226
subst 346 330 345 1225 1227
+ 51 776
+ 345 1229
+ 344 776
= 1231 344
+ 368 782
= 1233 368
+ 51 782
+ 373 1235
= 1236 373
imp 1234 1237
imp 359 1238
+ 380 342
+ 363 1240
+ 1241 791
= 1242 8
+ 55 1241
+ 51 791
+ 1244 1245
= 1246 388
imp 1243 1247
imp 359 1248
all 1249
+ 397 342
+ 380 1251
+ 1252 801
= 1253 8
+ 55 1252
+ 51 801
+ 1255 1256
= 1257 213
imp 1254 1258
imp 393 1259
all 1260
all 1261
* 54 202
+ 1263 342
+ 397 1264
+ 1265 96
= 1266 8
+ 55 1265
+ 1268 416
= 1269 213
imp 1267 1270
imp 393 1271
all 1272
all 1273
all 1274
spec 432 344 445
spec 1275 776 1276
spec 1262 54 1277
spec 1250 344 1278
spec 1239 0 1279
mp 359 1280 451
+ 343 603
= 1282 343
+ 367 610
= 1284 367
+ 460 834
= 1286 460
imp 1285 1287
imp 359 1288
+ 1240 621
= 1290 8
+ 55 1240
+ 1292 841
= 1293 388
imp 1291 1294
imp 359 1295
all 1296
+ 1251 633
= 1298 8
+ 55 1251
+ 1300 849
= 1301 213
imp 1299 1302
imp 393 1303
all 1304
all 1305
+ 1264 96
= 1307 8
+ 55 1264
+ 1309 416
= 1310 213
imp 1308 1311
imp 393 1312
all 1313
all 1314
all 1315
spec 432 343 445
spec 1316 603 1317
spec 1306 54 1318
spec 1297 343 1319
spec 1289 8 1320
mp 359 1321 451
+ 342 1
= 1323 342
+ 506 707
= 1325 506
imp 1324 1326
imp 359 1327
= 1323 8
= 1325 388
imp 1329 1330
imp 359 1331
all 1332
= 1325 213
imp 1329 1334
imp 393 1335
all 1336
all 1337
+ 342 96
= 1339 8
+ 506 416
= 1341 213
imp 1340 1342
imp 393 1343
all 1344
all 1345
all 1346
spec 432 342 445
spec 1347 1 1348
spec 1338 54 1349
spec 1333 342 1350
spec 1328 20 1351
mp 359 1352 451
spec 3 342 234
mp 1324 1353 1354
mp 1283 1322 1355
mp 1232 1281 1356
= 1 1229
= 331 345
+ 340 368
= 270 1360
= 1 0
+ 1360 0
= 338 1363
imp 1362 1364
imp 1361 1365
= 293 8
+ 293 1
= 1368 11
imp 1362 1369
imp 1367 1370
all 1371
= 316 8
+ 316 20
= 1374 11
imp 183 1375
imp 1373 1376
all 1377
all 1378
spec 190 331 234
spec 1379 1 1380
spec 1372 345 1381
spec 1366 1229 1382
= 270 0
+ 54 277
+ 54 269
= 1386 0
+ 340 352
+ 55 1388
+ 778 1389
+ 601 1388
= 1391 344
+ 341 364
+ 609 1393
= 1394 368
+ 55 1393
+ 786 1396
= 1397 373
imp 1395 1398
imp 502 1399
+ 363 381
+ 620 1401
= 1402 8
+ 55 1401
+ 795 1404
= 1405 388
imp 1403 1406
imp 502 1407
all 1408
+ 380 398
+ 632 1410
= 1411 8
+ 55 1410
+ 805 1413
= 1414 213
imp 1412 1415
imp 515 1416
all 1417
all 1418
+ 1078 523
= 1420 213
imp 647 1421
imp 515 1422
all 1423
all 1424
all 1425
spec 539 601 552
spec 1426 1388 1427
spec 1419 54 1428
spec 1409 344 1429
spec 1400 0 1430
mp 502 1431 558
+ 55 364
+ 666 1433
= 1434 460
imp 456 1435
imp 502 1436
+ 55 381
+ 674 1438
= 1439 388
imp 465 1440
imp 502 1441
all 1442
+ 55 398
+ 683 1444
= 1445 213
imp 474 1446
imp 515 1447
all 1448
all 1449
spec 698 352 699
spec 1450 54 1451
spec 1443 343 1452
spec 1437 8 1453
mp 502 1454 558
mp 454 1455 569
mp 1392 1432 1456
= 277 1389
= 269 0
= 1386 1156
imp 1459 1460
imp 1155 1461
= 292 0
+ 54 292
= 1464 11
imp 1463 1465
imp 1160 1466
all 1467
spec 1171 277 1172
spec 1468 778 1469
spec 1462 1389 1470
mp 904 1471 996
+ 51 1388
+ 1473 777
+ 1388 776
= 1475 1388
+ 1393 782
= 1477 1393
+ 51 1393
+ 1479 785
= 1480 1396
imp 1478 1481
imp 502 1482
+ 1401 791
= 1484 8
+ 51 1401
+ 1486 794
= 1487 388
imp 1485 1488
imp 502 1489
all 1490
+ 1410 801
= 1492 8
+ 51 1410
+ 1494 804
= 1495 213
imp 1493 1496
imp 515 1497
all 1498
all 1499
+ 1263 54
+ 397 1501
+ 1502 96
= 1503 8
+ 51 1502
+ 1505 523
= 1506 213
imp 1504 1507
imp 515 1508
all 1509
all 1510
all 1511
spec 539 1388 552
spec 1512 776 1513
spec 1500 54 1514
spec 1491 1388 1515
spec 1483 0 1516
mp 502 1517 558
+ 352 603
= 1519 352
+ 364 610
= 1521 364
+ 1433 834
= 1523 1433
imp 1522 1524
imp 359 1525
+ 381 621
= 1527 8
+ 1438 841
= 1529 388
imp 1528 1530
imp 359 1531
all 1532
+ 398 633
= 1534 8
+ 1444 849
= 1536 213
imp 1535 1537
imp 393 1538
all 1539
all 1540
+ 1501 96
= 1542 8
+ 55 1501
+ 1544 416
= 1545 213
imp 1543 1546
imp 393 1547
all 1548
all 1549
all 1550
spec 432 352 445
spec 1551 603 1552
spec 1541 54 1553
spec 1533 352 1554
spec 1526 8 1555
mp 359 1556 451
+ 504 707
= 1558 504
imp 359 1559
imp 359 1560
= 1558 388
imp 712 1562
imp 359 1563
all 1564
= 1558 213
imp 712 1566
imp 393 1567
all 1568
all 1569
+ 504 416
= 1571 213
imp 522 1572
imp 393 1573
all 1574
all 1575
all 1576
spec 432 54 445
spec 1577 1 1578
spec 1570 54 1579
spec 1565 54 1580
spec 1561 20 1581
mp 359 1582 451
mp 359 1583 451
mp 1520 1557 1584
mp 1476 1518 1585
= 276 1473
+ 351 1393
= 268 1588
+ 1588 0
= 269 1590
imp 88 1591
imp 1589 1592
= 291 8
= 292 11
imp 183 1595
imp 1594 1596
all 1597
= 314 8
+ 314 20
= 1600 11
imp 183 1601
imp 1599 1602
all 1603
all 1604
spec 190 276 234
spec 1605 0 1606
spec 1598 1473 1607
spec 1593 777 1608
= 268 0
+ 605 354
+ 604 353
= 1612 1388
+ 611 365
= 1614 1393
+ 615 371
= 1616 1479
imp 1615 1617
imp 706 1618
+ 622 382
= 1620 8
+ 626 386
= 1622 713
imp 1621 1623
imp 706 1624
all 1625
+ 634 399
= 1627 8
+ 638 403
= 1629 213
imp 1628 1630
imp 718 1631
all 1632
all 1633
+ 397 812
+ 1635 96
= 1636 8
+ 51 1635
+ 1638 416
= 1639 213
imp 1637 1640
imp 718 1641
all 1642
all 1643
all 1644
spec 738 604 739
spec 1645 353 1646
spec 1634 1 1647
spec 1626 1388 1648
spec 1619 0 1649
mp 706 1650 745
+ 603 352
= 1652 352
+ 610 364
= 1654 364
+ 667 458
= 1656 1433
imp 1655 1657
imp 359 1658
+ 621 381
= 1660 8
+ 675 467
= 1662 388
imp 1661 1663
imp 359 1664
all 1665
+ 633 398
= 1667 8
+ 684 476
= 1669 213
imp 1668 1670
imp 393 1671
all 1672
all 1673
+ 55 812
+ 1675 416
= 1676 213
imp 857 1677
imp 393 1678
all 1679
all 1680
all 1681
spec 432 603 445
spec 1682 352 1683
spec 1674 54 1684
spec 1666 352 1685
spec 1659 8 1686
mp 359 1687 451
+ 707 504
= 1689 504
imp 502 1690
imp 502 1691
= 1689 388
imp 876 1693
imp 502 1694
all 1695
= 1689 213
imp 876 1697
imp 515 1698
all 1699
all 1700
+ 707 523
= 1702 213
imp 887 1703
imp 515 1704
all 1705
all 1706
all 1707
spec 539 1 552
spec 1708 54 1709
spec 1701 54 1710
spec 1696 54 1711
spec 1692 20 1712
mp 502 1713 558
mp 502 1714 558
mp 1653 1688 1715
mp 1613 1651 1716
= 20 1000
+ 1000 0
= 268 1719
imp 576 1720
imp 1718 1721
= 291 11
imp 582 1723
imp 182 1724
all 1725
= 111 8
= 117 11
imp 183 1728
imp 1727 1729
all 1730
all 1731
spec 190 8 234
spec 1732 130 1733
spec 1726 605 1734
spec 1722 354 1735
mp 750 1736 1036
mp 572 1737 1223
subst 1610 1611 1473 1717 1738
mp 1587 1609 1739
mp 905 1740 963
subst 1459 1474 1389 1586 1741
mp 1458 1472 1742
subst 1387 1390 345 1457 1743
spec 193 277 234
subst 1384 1385 345 1744 1745
mp 1359 1383 1746
= 1 776
= 1 966
imp 1362 1749
spec 199 1 969
spec 1750 776 1751
= 1 603
= 1 196
imp 1362 1754
spec 978 1 979
spec 1755 603 1756
= 1 1
= 1 975
imp 1362 1759
spec 988 1 989
spec 1760 1 1761
refl 1
law 1763
mp 1758 1762 1764
mp 1753 1757 1765
mp 1748 1752 1766
mp 1358 1747 1767
subst 339 1230 345 1357 1768
subst 339 345 330 1228 1769
mp 336 337 1770
intro 1771
mp 290 334 1772
+ 280 0
= 1774 268
imp 1775 83
all 1776
imp 1777 83
+ 296 0
= 1779 291
imp 1780 83
all 1781
imp 1782 83
+ 291 8
= 302 1784
imp 1785 83
all 1786
imp 1787 83
imp 259 1788
imp 1783 1789
+ 588 0
= 1791 314
imp 1792 83
all 1793
imp 1794 83
+ 590 0
+ 314 8
= 1796 1797
imp 1798 83
all 1799
imp 1800 83
imp 92 1801
imp 1795 1802
all 1803
+ 111 54
+ 1805 203
+ 1806 0
= 1807 96
imp 1808 83
all 1809
imp 1810 83
+ 1806 20
+ 1812 0
= 1813 119
imp 1814 83
all 1815
imp 1816 83
imp 92 1817
imp 1811 1818
all 1819
all 1820
spec 128 329 234
spec 1821 276 1822
spec 1804 130 1823
spec 1790 0 1824
= 28 235
imp 1826 83
all 1827
imp 1828 83
+ 279 0
= 1830 20
imp 1831 83
all 1832
imp 1833 83
+ 295 0
= 1835 96
imp 1836 83
all 1837
imp 1838 83
= 1779 119
imp 1840 83
all 1841
imp 1842 83
imp 105 1843
imp 1839 1844
+ 587 0
= 1846 111
imp 1847 83
all 1848
imp 1849 83
+ 765 0
+ 111 8
= 1851 1852
imp 1853 83
all 1854
imp 1855 83
imp 92 1856
imp 1850 1857
all 1858
+ 1805 0
= 1860 96
imp 1861 83
all 1862
imp 1863 83
+ 1805 20
+ 1865 0
= 1866 119
imp 1867 83
all 1868
imp 1869 83
imp 92 1870
imp 1864 1871
all 1872
all 1873
spec 128 241 234
spec 1874 8 1875
spec 1859 8 1876
spec 1845 130 1877
= 1835 8
imp 1879 83
all 1880
imp 1881 83
imp 775 1882
spec 94 241 234
spec 1883 8 1884
mp 242 1885 234
mp 1834 1878 1886
imp 183 105
spec 94 8 234
spec 1888 130 1889
mp 228 1890 234
mp 1829 1887 1891
mp 1778 1825 1892
mp 252 1893 234
mp 286 1773 1894
mp 275 278 1895
intro 1896
mp 253 267 1897
mp 246 248 1898
= 10 96
imp 1900 83
all 1901
imp 1902 83
imp 1903 83
spec 226 0 234
spec 225 20 1905
+ 280 96
s 1907
+ 1908 0
= 1909 1907
imp 1910 83
all 1911
imp 1912 83
+ 329 20
spec 143 1914 234
+ 268 9
+ 1916 0
= 1917 1907
imp 1918 83
all 1919
imp 1920 83
= 1909 1916
imp 1922 83
all 1923
imp 1924 83
+ 296 111
s 1926
+ 1927 0
+ 291 130
= 1928 1929
imp 1930 83
all 1931
imp 1932 83
+ 1929 0
= 1934 8
imp 1935 83
all 1936
imp 1937 83
= 1928 8
imp 1939 83
all 1940
imp 1941 83
imp 1938 1942
imp 1933 1943
+ 588 203
s 1945
+ 1946 0
= 1947 20
imp 1948 83
all 1949
imp 1950 83
= 1947 8
imp 1952 83
all 1953
imp 1954 83
imp 92 1955
imp 1951 1956
all 1957
+ 276 147
s 1914
spec 109 1960 234
spec 1958 1959 1961
spec 1944 1914 1962
+ 1960 1
= 1964 1959
spec 1923 1 234
+ 1908 1
= 1967 0
= 0 1916
= 1916 0
+ 1473 602
+ 1388 601
= 1972 344
+ 1393 609
= 1974 368
+ 1479 614
= 1976 373
imp 1975 1977
imp 502 1978
+ 1401 620
= 1980 8
+ 1486 625
= 1982 388
imp 1981 1983
imp 502 1984
all 1985
+ 1410 632
= 1987 8
+ 1494 637
= 1989 213
imp 1988 1990
imp 515 1991
all 1992
all 1993
spec 1512 601 1513
spec 1994 54 1995
spec 1986 344 1996
spec 1979 0 1997
mp 502 1998 558
+ 352 348
= 2000 343
+ 364 361
= 2002 367
+ 1433 666
= 2004 460
imp 2003 2005
imp 359 2006
+ 381 378
= 2008 8
+ 1438 674
= 2010 388
imp 2009 2011
imp 359 2012
all 2013
+ 398 395
= 2015 8
+ 1444 683
= 2017 213
imp 2016 2018
imp 393 2019
all 2020
all 2021
spec 1551 348 1552
spec 2022 54 2023
spec 2014 343 2024
spec 2007 8 2025
mp 359 2026 451
+ 504 503
= 2028 506
imp 500 2029
imp 359 2030
= 2028 388
imp 510 2032
imp 359 2033
all 2034
= 2028 213
imp 510 2036
imp 393 2037
all 2038
all 2039
spec 1577 54 1578
spec 2040 54 2041
spec 2035 342 2042
spec 2031 20 2043
mp 359 2044 451
mp 500 2045 568
mp 2001 2027 2046
mp 1973 1999 2047
= 147 602
= 9 0
= 1916 1590
imp 2050 2051
imp 1589 2052
= 130 0
= 1929 11
imp 2054 2055
imp 1594 2056
all 2057
spec 1605 147 1606
spec 2058 1473 2059
spec 2053 602 2060
mp 1587 2061 1739
+ 54 8
= 2063 0
+ 778 777
+ 601 776
= 2066 601
+ 609 782
= 2068 609
+ 786 785
= 2070 614
imp 2069 2071
imp 502 2072
+ 620 791
= 2074 8
+ 795 794
= 2076 388
imp 2075 2077
imp 502 2078
all 2079
+ 632 801
= 2081 8
+ 805 804
= 2083 213
imp 2082 2084
imp 515 2085
all 2086
all 2087
spec 1426 776 1427
spec 2088 54 2089
spec 2080 601 2090
spec 2073 0 2091
mp 502 2092 558
+ 666 834
= 2094 666
imp 665 2095
imp 706 2096
+ 674 841
= 2098 713
imp 673 2099
imp 706 2100
all 2101
+ 683 849
= 2103 213
imp 682 2104
imp 718 2105
all 2106
all 2107
spec 1124 603 1125
spec 2108 1 2109
spec 2102 348 2110
spec 2097 8 2111
mp 706 2112 745
mp 663 2113 747
mp 2067 2093 2114
= 2063 1156
imp 88 2116
imp 1155 2117
spec 1171 0 1172
spec 1170 778 2119
spec 2118 777 2120
mp 904 2121 996
mp 905 2122 963
subst 2064 2065 602 2115 2123
spec 193 0 234
subst 2050 192 602 2124 2125
mp 2049 2062 2126
subst 1970 1971 345 2048 2127
refl 1959
law 2129
subst 1969 1959 345 2128 2130
= 1960 345
= 1908 1360
= 1967 1363
imp 1362 2134
imp 2133 2135
= 1927 8
+ 1927 1
= 2138 11
imp 1362 2139
imp 2137 2140
all 2141
= 1946 8
+ 1946 20
= 2144 11
imp 183 2145
imp 2143 2146
all 2147
all 2148
spec 190 1960 234
spec 2149 1 2150
spec 2142 345 2151
spec 2136 1229 2152
= 1908 0
+ 54 1914
+ 54 1907
= 2156 0
= 1914 1389
= 1907 0
= 2156 1156
imp 2159 2160
imp 1155 2161
= 1926 0
+ 54 1926
= 2164 11
imp 2163 2165
imp 1160 2166
all 2167
spec 1171 1914 1172
spec 2168 778 2169
spec 2162 1389 2170
mp 904 2171 996
+ 350 1044
+ 349 1043
= 2174 1388
+ 362 1049
= 2176 1393
+ 370 1052
= 2178 1396
imp 2177 2179
imp 359 2180
+ 379 1058
= 2182 8
+ 385 1061
= 2184 388
imp 2183 2185
imp 359 2186
all 2187
+ 396 1068
= 2189 8
+ 402 1071
= 2191 213
imp 2190 2192
imp 393 2193
all 2194
all 2195
spec 423 1043 446
spec 2196 54 2197
spec 2188 1388 2198
spec 2181 0 2199
mp 359 2200 451
+ 457 1096
= 2202 1433
imp 1095 2203
imp 359 2204
+ 466 1103
= 2206 388
imp 1102 2207
imp 359 2208
all 2209
+ 475 1111
= 2211 213
imp 1110 2212
imp 393 2213
all 2214
all 2215
spec 492 1042 493
spec 2216 54 2217
spec 2210 352 2218
spec 2205 8 2219
mp 359 2220 451
mp 1093 2221 1150
mp 2175 2201 2222
= 1907 577
imp 759 2224
imp 575 2225
= 1926 11
imp 1161 2227
imp 581 2228
all 2229
spec 595 20 596
spec 2230 350 2231
spec 2226 1044 2232
mp 573 2233 1038
mp 1153 2234 1219
subst 2159 2173 1389 2223 2235
mp 2158 2172 2236
subst 2157 1390 345 1457 2237
spec 193 1914 234
subst 2154 2155 345 2238 2239
mp 2132 2153 2240
mp 1358 2241 1767
subst 1968 1230 345 1357 2242
subst 1968 345 1959 2131 2243
mp 1965 1966 2244
intro 2245
mp 1925 1963 2246
+ 268 0
= 2248 280
imp 2249 83
all 2250
imp 2251 83
+ 291 0
= 2253 296
imp 2254 83
all 2255
imp 2256 83
+ 296 8
= 1934 2258
imp 2259 83
all 2260
imp 2261 83
imp 166 2262
imp 2257 2263
+ 314 0
= 2265 588
imp 2266 83
all 2267
imp 2268 83
+ 1600 0
+ 588 8
= 2270 2271
imp 2272 83
all 2273
imp 2274 83
imp 92 2275
imp 2269 2276
all 2277
s 202
+ 203 2279
+ 2280 0
= 2281 96
imp 2282 83
all 2283
imp 2284 83
+ 2280 20
+ 2286 0
= 2287 119
imp 2288 83
all 2289
imp 2290 83
imp 92 2291
imp 2285 2292
all 2293
all 2294
spec 128 276 234
spec 2295 329 2296
spec 2278 147 2297
spec 2264 20 2298
= 28 279
imp 2300 83
all 2301
imp 2302 83
= 97 295
imp 2304 83
all 2305
imp 2306 83
+ 295 8
= 2253 2308
imp 2309 83
all 2310
imp 2311 83
imp 259 2312
imp 2307 2313
= 112 587
imp 2315 83
all 2316
imp 2317 83
+ 587 8
= 118 2319
imp 2320 83
all 2321
imp 2322 83
imp 92 2323
imp 2318 2324
all 2325
+ 203 0
= 2327 96
imp 2328 83
all 2329
imp 2330 83
+ 203 20
+ 2332 0
= 2333 119
imp 2334 83
all 2335
imp 2336 83
imp 92 2337
imp 2331 2338
all 2339
all 2340
spec 128 8 234
spec 2341 241 2342
spec 2326 130 2343
spec 2314 8 2344
= 8 241
spec 1888 241 1889
= 0 279
refl 241
law 2349
subst 2348 241 8 234 2350
mp 2346 2347 2351
mp 2303 2345 2352
= 130 8
imp 576 259
spec 94 130 234
spec 2355 8 2356
refl 8
law 2358
subst 232 8 130 234 2359
mp 2354 2357 2360
mp 240 2353 2361
mp 2252 2299 2362
mp 1903 2363 234
mp 1921 2247 2364
mp 1913 1915 2365
intro 2366
mp 1904 1906 2367
mp 105 1899 2368
intro 2369
imp 240 242
= 28 96
imp 2372 83
all 2373
imp 2374 83
imp 2375 230
imp 2376 83
imp 2371 2377
mp 2371 234 234
intro 2379
intro 2380
mp 2378 234 2381
intro 2382
dne 2383
mp 240 2384 234
mp 242 2370 2385
intro 2386
imp 2375 83
imp 105 83
imp 2389 1903
spec 180 8 234
spec 2390 20 2391
+ 20 96
s 2393
+ 2394 0
= 2395 2393
imp 2396 83
all 2397
imp 2398 83
+ 8 20
spec 143 2400 234
+ 235 20
+ 2402 0
= 2403 2393
imp 2404 83
all 2405
imp 2406 83
= 2395 2402
imp 2408 83
all 2409
imp 2410 83
+ 96 111
s 2412
+ 2413 0
+ 254 96
= 2414 2415
imp 2416 83
all 2417
imp 2418 83
+ 2415 0
= 2420 8
imp 2421 83
all 2422
imp 2423 83
= 2414 8
imp 2425 83
all 2426
imp 2427 83
imp 2424 2428
imp 2419 2429
+ 111 203
s 2431
+ 2432 0
= 2433 20
imp 2434 83
all 2435
imp 2436 83
= 2433 8
imp 2438 83
all 2439
imp 2440 83
imp 92 2441
imp 2437 2442
all 2443
+ 130 8
s 2400
spec 109 2446 234
spec 2444 2445 2447
spec 2430 2400 2448
+ 2446 1
= 2450 2445
spec 2409 1 234
+ 2394 1
= 2453 0
= 0 2402
= 2402 0
+ 354 605
+ 353 604
= 2458 1388
+ 365 611
= 2460 1393
+ 371 615
= 2462 1479
imp 2461 2463
imp 706 2464
+ 382 622
= 2466 8
+ 386 626
= 2468 713
imp 2467 2469
imp 706 2470
all 2471
+ 399 634
= 2473 8
+ 403 638
= 2475 213
imp 2474 2476
imp 718 2477
all 2478
all 2479
+ 394 1501
+ 2481 96
= 2482 8
+ 51 2481
+ 2484 416
= 2485 213
imp 2483 2486
imp 718 2487
all 2488
all 2489
all 2490
spec 738 353 739
spec 2491 604 2492
spec 2480 1 2493
spec 2472 1388 2494
spec 2465 0 2495
mp 706 2496 745
+ 458 667
= 2498 1433
imp 1522 2499
imp 502 2500
+ 467 675
= 2502 388
imp 1528 2503
imp 502 2504
all 2505
+ 476 684
= 2507 213
imp 1535 2508
imp 515 2509
all 2510
all 2511
+ 51 1501
+ 2513 523
= 2514 213
imp 1543 2515
imp 515 2516
all 2517
all 2518
all 2519
spec 539 352 552
spec 2520 603 2521
spec 2512 54 2522
spec 2506 352 2523
spec 2501 8 2524
mp 502 2525 558
mp 1520 2526 1584
mp 2459 2497 2527
+ 351 365
= 235 2529
+ 2529 0
= 2402 2531
imp 183 2532
imp 2530 2533
= 254 8
= 2415 11
imp 759 2536
imp 2535 2537
all 2538
= 313 8
+ 313 20
= 2541 11
imp 183 2542
imp 2540 2543
all 2544
all 2545
spec 190 130 234
spec 2546 8 2547
spec 2539 354 2548
spec 2534 605 2549
mp 572 2550 1223
mp 750 2551 1036
subst 2456 2457 1473 2528 2552
refl 2445
law 2554
subst 2455 2445 1473 2553 2555
+ 1473 1229
+ 1479 1235
= 2558 1479
imp 1478 2559
imp 706 2560
+ 1486 1245
= 2562 713
imp 1485 2563
imp 706 2564
all 2565
+ 1494 1256
= 2567 213
imp 1493 2568
imp 718 2569
all 2570
all 2571
+ 1505 416
= 2573 213
imp 1504 2574
imp 718 2575
all 2576
all 2577
all 2578
spec 738 1388 739
spec 2579 776 2580
spec 2572 1 2581
spec 2566 1388 2582
spec 2561 0 2583
mp 706 2584 745
mp 1476 2585 1585
= 2446 1473
= 2394 1588
= 2453 1590
imp 1362 2589
imp 2588 2590
= 2413 8
+ 2413 1
= 2593 11
imp 1362 2594
imp 2592 2595
all 2596
= 2432 8
+ 2432 20
= 2599 11
imp 183 2600
imp 2598 2601
all 2602
all 2603
spec 190 2446 234
spec 2604 1 2605
spec 2597 1473 2606
spec 2591 1229 2607
= 2394 0
+ 54 2400
+ 54 2393
= 2611 0
+ 340 1042
+ 51 2613
+ 778 2614
+ 601 2613
= 2616 1388
+ 341 1048
+ 609 2618
= 2619 1393
+ 51 2618
+ 786 2621
= 2622 1479
imp 2620 2623
imp 706 2624
+ 363 1057
+ 620 2626
= 2627 8
+ 51 2626
+ 795 2629
= 2630 713
imp 2628 2631
imp 706 2632
all 2633
+ 380 1067
+ 632 2635
= 2636 8
+ 51 2635
+ 805 2638
= 2639 213
imp 2637 2640
imp 718 2641
all 2642
all 2643
spec 1085 2613 1086
spec 2644 1 2645
spec 2634 1388 2646
spec 2625 0 2647
mp 706 2648 745
+ 55 1048
+ 666 2650
= 2651 1433
imp 1095 2652
imp 502 2653
+ 55 1057
+ 674 2655
= 2656 388
imp 1102 2657
imp 502 2658
all 2659
+ 55 1067
+ 683 2661
= 2662 213
imp 1110 2663
imp 515 2664
all 2665
all 2666
spec 698 1042 699
spec 2667 54 2668
spec 2660 352 2669
spec 2654 8 2670
mp 502 2671 558
mp 1093 2672 1150
mp 2617 2649 2673
= 2400 2614
= 2393 0
= 2611 1156
imp 2676 2677
imp 1155 2678
= 2412 0
+ 54 2412
= 2681 11
imp 2680 2682
imp 1160 2683
all 2684
spec 1171 2400 1172
spec 2685 778 2686
spec 2679 2614 2687
mp 904 2688 996
+ 605 1044
+ 604 1043
= 2691 2613
+ 611 1049
= 2693 2618
+ 615 1052
= 2695 2621
imp 2694 2696
imp 706 2697
+ 622 1058
= 2699 8
+ 626 1061
= 2701 713
imp 2700 2702
imp 706 2703
all 2704
+ 634 1068
= 2706 8
+ 638 1071
= 2708 213
imp 2707 2709
imp 718 2710
all 2711
all 2712
spec 1645 1043 1646
spec 2713 1 2714
spec 2705 2613 2715
spec 2698 0 2716
mp 706 2717 745
+ 603 1042
= 2719 1042
+ 610 1048
= 2721 1048
+ 667 1096
= 2723 2650
imp 2722 2724
imp 359 2725
+ 621 1057
= 2727 8
+ 675 1103
= 2729 388
imp 2728 2730
imp 359 2731
all 2732
+ 633 1067
= 2734 8
+ 684 1111
= 2736 213
imp 2735 2737
imp 393 2738
all 2739
all 2740
spec 1682 1042 1683
spec 2741 54 2742
spec 2733 1042 2743
spec 2726 8 2744
mp 359 2745 451
+ 707 1131
= 2747 1131
imp 706 2748
imp 502 2749
= 705 8
= 2747 388
imp 2751 2752
imp 502 2753
all 2754
= 2747 213
imp 2751 2756
imp 515 2757
all 2758
all 2759
spec 1708 1 1709
spec 2760 54 2761
spec 2755 1 2762
spec 2750 20 2763
mp 502 2764 558
mp 706 2765 745
mp 2720 2746 2766
mp 2692 2718 2767
= 2393 1719
imp 759 2769
imp 1718 2770
= 2412 11
imp 1161 2772
imp 182 2773
all 2774
spec 1732 20 1733
spec 2775 605 2776
spec 2771 1044 2777
mp 750 2778 1036
mp 1153 2779 1219
subst 2676 2690 2614 2768 2780
mp 2675 2689 2781
subst 2612 2615 1473 2674 2782
spec 193 2400 234
subst 2609 2610 1473 2783 2784
mp 2587 2608 2785
mp 1358 2786 1767
subst 2454 2557 1473 2586 2787
subst 2454 1473 2445 2556 2788
mp 2451 2452 2789
intro 2790
mp 2411 2449 2791
= 255 96
imp 2793 83
all 2794
imp 2795 83
= 2420 119
imp 2797 83
all 2798
imp 2799 83
imp 105 2800
imp 2796 2801
+ 313 0
= 2803 111
imp 2804 83
all 2805
imp 2806 83
+ 2541 0
= 2808 1852
imp 2809 83
all 2810
imp 2811 83
imp 92 2812
imp 2807 2813
all 2814
+ 2279 0
= 2816 96
imp 2817 83
all 2818
imp 2819 83
+ 2279 20
+ 2821 0
= 2822 119
imp 2823 83
all 2824
imp 2825 83
imp 92 2826
imp 2820 2827
all 2828
all 2829
spec 128 130 234
spec 2830 8 2831
spec 2815 8 2832
spec 2802 20 2833
mp 240 2834 2361
mp 2375 2835 234
mp 2407 2792 2836
mp 2399 2401 2837
intro 2838
mp 2388 2392 2839
mp 240 2387 2840
intro 2841
mp 233 234 2842
mp 2376 234 234
intro 2844
intro 2845
mp 2378 234 2846
intro 2847
dne 2848
mp 2375 2849 234
intro 2850
imp 240 83
spec 265 8 266
imp 246 183
imp 105 2854
spec 173 8 234
spec 2855 130 2856
s 235
+ 2858 0
= 2859 20
imp 2860 83
all 2861
imp 2862 83
imp 2863 83
s 254
+ 2865 0
= 2866 8
imp 2867 83
all 2868
imp 2869 83
imp 2870 83
= 11 254
imp 2872 83
all 2873
imp 2874 83
imp 2871 2875
spec 226 130 234
spec 2876 8 2877
+ 2858 20
s 2879
+ 2880 0
= 2881 2879
imp 2882 83
all 2883
imp 2884 83
s 130
+ 2886 8
spec 143 2887 234
+ 130 2858
+ 2889 0
= 2890 2879
imp 2891 83
all 2892
imp 2893 83
= 2881 2889
imp 2895 83
all 2896
imp 2897 83
+ 2865 96
s 2899
+ 2900 0
+ 235 2865
= 2901 2902
imp 2903 83
all 2904
imp 2905 83
+ 2902 0
= 2907 8
imp 2908 83
all 2909
imp 2910 83
= 2901 8
imp 2912 83
all 2913
imp 2914 83
imp 2911 2915
imp 2906 2916
s 313
+ 2918 111
s 2919
+ 2920 0
= 2921 20
imp 2922 83
all 2923
imp 2924 83
= 2921 8
imp 2926 83
all 2927
imp 2928 83
imp 92 2929
imp 2925 2930
all 2931
+ 9 2886
s 2887
spec 109 2934 234
spec 2932 2933 2935
spec 2917 2887 2936
+ 2934 1
= 2938 2933
spec 2896 1 234
+ 2880 1
= 2941 0
s 342
+ 341 2943
+ 340 2944
+ 51 2945
= 0 2889
= 2889 0
+ 51 349
+ 351 343
+ 51 2950
+ 2949 2951
+ 349 2950
= 2953 2945
+ 195 367
+ 362 2955
+ 363 2943
+ 341 2957
= 2956 2958
+ 51 362
+ 51 2955
+ 2960 2961
+ 51 2958
= 2962 2963
imp 2959 2964
imp 706 2965
+ 360 1240
+ 379 2967
= 2968 8
+ 51 379
+ 51 2967
+ 2970 2971
= 2972 713
imp 2969 2973
imp 706 2974
all 2975
+ 377 1251
+ 396 2977
= 2978 8
+ 51 396
+ 51 2977
+ 2980 2981
= 2982 213
imp 2979 2983
imp 718 2984
all 2985
all 2986
+ 51 412
+ 2988 416
= 2989 213
imp 414 2990
imp 718 2991
all 2992
all 2993
all 2994
spec 738 349 739
spec 2995 2950 2996
spec 2987 1 2997
spec 2976 2945 2998
spec 2966 0 2999
mp 706 3000 745
+ 348 343
= 3002 2944
+ 361 367
= 3004 2957
+ 51 367
+ 457 3006
+ 55 2957
= 3007 3008
imp 3005 3009
imp 359 3010
+ 378 1240
= 3012 8
+ 51 1240
+ 466 3014
= 3015 388
imp 3013 3016
imp 359 3017
all 3018
+ 395 1251
= 3020 8
+ 51 1251
+ 475 3022
= 3023 213
imp 3021 3024
imp 393 3025
all 3026
all 3027
spec 492 343 493
spec 3028 54 3029
spec 3019 2944 3030
spec 3011 8 3031
mp 359 3032 451
+ 54 342
= 3034 2943
+ 503 506
+ 55 2943
= 3036 3037
imp 3035 3038
imp 502 3039
= 3034 8
= 3036 388
imp 3041 3042
imp 502 3043
all 3044
= 3036 213
imp 3041 3046
imp 515 3047
all 3048
all 3049
spec 530 342 553
spec 3050 54 3051
spec 3045 2943 3052
spec 3040 20 3053
mp 502 3054 558
= 3034 0
+ 342 54
= 3057 0
s 1323
= 3059 147
refl 3059
law 3061
subst 3060 1323 342 1354 3062
addS 342 1
law 3064
subst 3058 3059 2943 3063 3065
= 192 241
spec 18 54 234
spec 3067 342 3068
subst 3056 3057 2943 3066 3069
mp 3035 3055 3070
mp 3003 3033 3071
mp 2954 3001 3072
= 2886 2951
= 9 2949
+ 351 362
= 130 3076
= 2858 0
+ 3076 0
= 2889 3079
imp 3078 3080
imp 3077 3081
= 235 8
= 2865 0
= 2902 11
imp 3084 3085
imp 3083 3086
all 3087
+ 254 20
= 3089 11
imp 183 3090
imp 2535 3091
all 3092
all 3093
spec 190 9 234
spec 3094 2886 3095
spec 3088 2949 3096
spec 3082 2951 3097
= 1040 0
+ 778 605
+ 786 615
= 3101 2960
imp 613 3102
imp 706 3103
+ 795 626
= 3105 713
imp 624 3106
imp 706 3107
all 3108
+ 805 638
= 3110 213
imp 636 3111
imp 718 3112
all 3113
all 3114
spec 1085 604 1086
spec 3115 1 3116
spec 3109 349 3117
spec 3104 0 3118
mp 706 3119 745
mp 608 3120 748
= 1040 1156
imp 183 3122
imp 1155 3123
= 521 11
imp 759 3125
imp 1160 3126
all 3127
spec 1171 8 1172
spec 3128 778 3129
spec 3124 605 3130
mp 904 3131 996
mp 750 3132 1036
subst 3099 3100 2949 3121 3133
spec 193 8 234
subst 2054 2063 2949 3134 3135
mp 3075 3098 3136
+ 54 130
+ 54 235
= 3139 0
+ 778 354
+ 601 353
= 3142 2950
+ 609 365
= 3144 2955
+ 786 371
= 3146 2961
imp 3145 3147
imp 706 3148
+ 620 382
= 3150 8
+ 795 386
= 3152 713
imp 3151 3153
imp 706 3154
all 3155
+ 632 399
= 3157 8
+ 805 403
= 3159 213
imp 3158 3160
imp 718 3161
all 3162
all 3163
spec 1085 353 1086
spec 3164 1 3165
spec 3156 2950 3166
spec 3149 0 3167
mp 706 3168 745
+ 666 458
= 3170 3006
imp 456 3171
imp 706 3172
+ 674 467
= 3174 713
imp 465 3175
imp 706 3176
all 3177
+ 683 476
= 3179 213
imp 474 3180
imp 718 3181
all 3182
all 3183
spec 1124 352 1125
spec 3184 1 3185
spec 3178 343 3186
spec 3173 8 3187
mp 706 3188 745
mp 454 3189 569
mp 3143 3169 3190
= 3139 1156
imp 576 3192
imp 1155 3193
+ 54 254
= 3195 11
imp 582 3196
imp 1160 3197
all 3198
spec 1171 130 1172
spec 3199 778 3200
spec 3194 354 3201
mp 904 3202 996
mp 572 3203 1223
subst 3140 3141 2951 3191 3204
spec 193 130 234
subst 3078 3138 2951 3205 3206
mp 3074 3137 3207
subst 2948 2952 2946 3073 3208
refl 2933
law 3210
subst 2947 2933 2946 3209 3211
+ 2946 1229
+ 2945 776
= 3214 2945
+ 2958 782
= 3216 2958
+ 2963 1235
= 3218 2963
imp 3217 3219
imp 706 3220
+ 380 2943
+ 363 3222
+ 3223 791
= 3224 8
+ 51 3223
+ 3226 1245
= 3227 713
imp 3225 3228
imp 706 3229
all 3230
+ 397 2943
+ 380 3232
+ 3233 801
= 3234 8
+ 51 3233
+ 3236 1256
= 3237 213
imp 3235 3238
imp 718 3239
all 3240
all 3241
+ 1263 2943
+ 397 3243
+ 3244 96
= 3245 8
+ 51 3244
+ 3247 416
= 3248 213
imp 3246 3249
imp 718 3250
all 3251
all 3252
all 3253
spec 738 2945 739
spec 3254 776 3255
spec 3242 1 3256
spec 3231 2945 3257
spec 3221 0 3258
mp 706 3259 745
+ 2944 603
= 3261 2944
+ 2957 610
= 3263 2957
+ 3008 834
= 3265 3008
imp 3264 3266
imp 359 3267
+ 3222 621
= 3269 8
+ 55 3222
+ 3271 841
= 3272 388
imp 3270 3273
imp 359 3274
all 3275
+ 3232 633
= 3277 8
+ 55 3232
+ 3279 849
= 3280 213
imp 3278 3281
imp 393 3282
all 3283
all 3284
+ 3243 96
= 3286 8
+ 55 3243
+ 3288 416
= 3289 213
imp 3287 3290
imp 393 3291
all 3292
all 3293
all 3294
spec 432 2944 445
spec 3295 603 3296
spec 3285 54 3297
spec 3276 2944 3298
spec 3268 8 3299
mp 359 3300 451
+ 2943 1
= 3302 2943
+ 3037 707
= 3304 3037
imp 3303 3305
imp 359 3306
= 3302 8
= 3304 388
imp 3308 3309
imp 359 3310
all 3311
= 3304 213
imp 3308 3313
imp 393 3314
all 3315
all 3316
+ 2943 96
= 3318 8
+ 3037 416
= 3320 213
imp 3319 3321
imp 393 3322
all 3323
all 3324
all 3325
spec 432 2943 445
spec 3326 1 3327
spec 3317 54 3328
spec 3312 2943 3329
spec 3307 20 3330
mp 359 3331 451
spec 3 2943 234
mp 3303 3332 3333
mp 3262 3301 3334
mp 3215 3260 3335
= 2934 2946
+ 351 2958
= 2880 3338
+ 3338 0
= 2941 3340
imp 1362 3341
imp 3339 3342
= 2900 8
+ 2900 1
= 3345 11
imp 1362 3346
imp 3344 3347
all 3348
= 2920 8
+ 2920 20
= 3351 11
imp 183 3352
imp 3350 3353
all 3354
all 3355
spec 190 2934 234
spec 3356 1 3357
spec 3349 2946 3358
spec 3343 1229 3359
= 2880 0
+ 54 2887
+ 54 2879
= 3363 0
+ 51 344
+ 778 3365
+ 601 344
= 3367 2945
+ 609 368
= 3369 2958
+ 51 368
+ 786 3371
= 3372 2963
imp 3370 3373
imp 706 3374
+ 620 1241
= 3376 8
+ 51 1241
+ 795 3378
= 3379 713
imp 3377 3380
imp 706 3381
all 3382
+ 632 1252
= 3384 8
+ 51 1252
+ 805 3386
= 3387 213
imp 3385 3388
imp 718 3389
all 3390
all 3391
spec 1085 344 1086
spec 3392 1 3393
spec 3383 2945 3394
spec 3375 0 3395
mp 706 3396 745
+ 666 460
= 3398 3008
imp 3005 3399
imp 502 3400
+ 674 1292
= 3402 388
imp 3013 3403
imp 502 3404
all 3405
+ 683 1300
= 3407 213
imp 3021 3408
imp 515 3409
all 3410
all 3411
spec 698 343 699
spec 3412 54 3413
spec 3406 2944 3414
spec 3401 8 3415
mp 502 3416 558
mp 3003 3417 3071
mp 3368 3397 3418
= 2887 3365
= 2879 0
= 3363 1156
imp 3421 3422
imp 1155 3423
= 2899 0
+ 54 2899
= 3426 11
imp 3425 3427
imp 1160 3428
all 3429
spec 1171 2887 1172
spec 3430 778 3431
spec 3424 3365 3432
mp 904 3433 996
+ 2951 605
+ 2950 604
= 3436 344
+ 2955 611
= 3438 368
+ 2961 615
= 3440 3371
imp 3439 3441
imp 706 3442
+ 2967 622
= 3444 8
+ 2971 626
= 3446 713
imp 3445 3447
imp 706 3448
all 3449
+ 2977 634
= 3451 8
+ 2981 638
= 3453 213
imp 3452 3454
imp 718 3455
all 3456
all 3457
+ 394 1264
+ 3459 96
= 3460 8
+ 51 3459
+ 3462 416
= 3463 213
imp 3461 3464
imp 718 3465
all 3466
all 3467
all 3468
spec 738 2950 739
spec 3469 604 3470
spec 3458 1 3471
spec 3450 344 3472
spec 3443 0 3473
mp 706 3474 745
+ 3006 667
= 3476 460
imp 1285 3477
imp 502 3478
+ 3014 675
= 3480 388
imp 1291 3481
imp 502 3482
all 3483
+ 3022 684
= 3485 213
imp 1299 3486
imp 515 3487
all 3488
all 3489
+ 51 1264
+ 3491 523
= 3492 213
imp 1308 3493
imp 515 3494
all 3495
all 3496
all 3497
spec 539 343 552
spec 3498 603 3499
spec 3490 54 3500
spec 3484 343 3501
spec 3479 8 3502
mp 502 3503 558
mp 1283 3504 1355
mp 3437 3475 3505
+ 351 2955
= 2858 3507
+ 3507 0
= 2879 3509
imp 183 3510
imp 3508 3511
= 2865 8
= 2899 11
imp 759 3514
imp 3513 3515
all 3516
= 2918 8
+ 2918 20
= 3519 11
imp 183 3520
imp 3518 3521
all 3522
all 3523
spec 190 2886 234
spec 3524 8 3525
spec 3517 2951 3526
spec 3512 605 3527
mp 3074 3528 3207
mp 750 3529 1036
subst 3421 3435 3365 3506 3530
mp 3420 3434 3531
subst 3364 3366 2946 3419 3532
spec 193 2887 234
subst 3361 3362 2946 3533 3534
mp 3337 3360 3535
mp 1358 3536 1767
subst 2942 3213 2946 3336 3537
subst 2942 2946 2933 3212 3538
mp 2939 2940 3539
intro 3540
mp 2898 2937 3541
= 131 2858
imp 3543 83
all 3544
imp 3545 83
= 236 2865
imp 3547 83
all 3548
imp 3549 83
+ 2865 8
= 2907 3551
imp 3552 83
all 3553
imp 3554 83
imp 2870 3555
imp 3550 3556
= 255 2918
imp 3558 83
all 3559
imp 3560 83
+ 3089 0
+ 2918 8
= 3562 3563
imp 3564 83
all 3565
imp 3566 83
imp 92 3567
imp 3561 3568
all 3569
= 2803 96
imp 3571 83
all 3572
imp 3573 83
= 2808 119
imp 3575 83
all 3576
imp 3577 83
imp 92 3578
imp 3574 3579
all 3580
all 3581
spec 128 9 234
spec 3582 2886 3583
spec 3570 2886 3584
spec 3557 8 3585
mp 3546 3586 234
mp 2863 3587 234
mp 2894 3542 3588
mp 2885 2888 3589
intro 3590
mp 2864 2878 3591
mp 1829 2857 3592
= 131 235
imp 3594 83
all 3595
imp 3596 83
imp 3597 83
imp 253 246
spec 226 8 234
spec 3599 130 3600
s 268
+ 3602 0
= 3603 268
imp 3604 83
all 3605
imp 3606 83
spec 143 276 234
+ 235 130
+ 3609 0
= 3610 268
imp 3611 83
all 3612
imp 3613 83
= 3603 3609
imp 3615 83
all 3616
imp 3617 83
s 291
+ 3619 0
+ 254 235
= 3620 3621
imp 3622 83
all 3623
imp 3624 83
+ 3621 0
= 3626 8
imp 3627 83
all 3628
imp 3629 83
= 3620 8
imp 3631 83
all 3632
imp 3633 83
imp 3630 3634
imp 3625 3635
s 314
+ 3637 0
= 3638 20
imp 3639 83
all 3640
imp 3641 83
= 3638 8
imp 3643 83
all 3644
imp 3645 83
imp 92 3646
imp 3642 3647
all 3648
+ 130 9
s 276
spec 109 3651 234
spec 3649 3650 3652
spec 3636 276 3653
+ 3651 1
= 3655 3650
spec 3616 1 234
+ 3602 1
= 3658 0
= 0 3609
= 3609 0
+ 354 2949
+ 353 349
= 3663 344
+ 365 362
= 3665 368
+ 371 2960
= 3667 3371
imp 3666 3668
imp 706 3669
+ 382 379
= 3671 8
+ 386 2970
= 3673 713
imp 3672 3674
imp 706 3675
all 3676
+ 399 396
= 3678 8
+ 403 2980
= 3680 213
imp 3679 3681
imp 718 3682
all 3683
all 3684
spec 2491 349 2492
spec 3685 1 3686
spec 3677 344 3687
spec 3670 0 3688
mp 706 3689 745
+ 458 457
= 3691 460
imp 2003 3692
imp 502 3693
+ 467 466
= 3695 388
imp 2009 3696
imp 502 3697
all 3698
+ 476 475
= 3700 213
imp 2016 3701
imp 515 3702
all 3703
all 3704
spec 2520 348 2521
spec 3705 54 3706
spec 3699 343 3707
spec 3694 8 3708
mp 502 3709 558
mp 2001 3710 2046
mp 3664 3690 3711
= 3609 2531
imp 2054 3713
imp 2530 3714
= 3621 11
imp 576 3716
imp 2535 3717
all 3718
spec 2546 9 2547
spec 3719 354 3720
spec 3715 2949 3721
mp 572 3722 1223
mp 3075 3723 3136
subst 3661 3662 3365 3712 3724
refl 3650
law 3726
subst 3660 3650 3365 3725 3727
+ 3365 1229
+ 3371 1235
= 3730 3371
imp 1234 3731
imp 706 3732
+ 3378 1245
= 3734 713
imp 1243 3735
imp 706 3736
all 3737
+ 3386 1256
= 3739 213
imp 1254 3740
imp 718 3741
all 3742
all 3743
+ 51 1265
+ 3745 416
= 3746 213
imp 1267 3747
imp 718 3748
all 3749
all 3750
all 3751
spec 738 344 739
spec 3752 776 3753
spec 3744 1 3754
spec 3738 344 3755
spec 3733 0 3756
mp 706 3757 745
mp 1232 3758 1356
= 3651 3365
+ 351 368
= 3602 3761
+ 3761 0
= 3658 3763
imp 1362 3764
imp 3762 3765
= 3619 8
+ 3619 1
= 3768 11
imp 1362 3769
imp 3767 3770
all 3771
= 3637 8
+ 3637 20
= 3774 11
imp 183 3775
imp 3773 3776
all 3777
all 3778
spec 190 3651 234
spec 3779 1 3780
spec 3772 3365 3781
spec 3766 1229 3782
= 3602 0
+ 54 276
+ 54 268
= 3786 0
+ 778 1473
+ 786 1479
= 3789 3371
imp 1395 3790
imp 706 3791
+ 795 1486
= 3793 713
imp 1403 3794
imp 706 3795
all 3796
+ 805 1494
= 3798 213
imp 1412 3799
imp 718 3800
all 3801
all 3802
spec 1085 1388 1086
spec 3803 1 3804
spec 3797 344 3805
spec 3792 0 3806
mp 706 3807 745
mp 1392 3808 1456
= 3786 1156
imp 1610 3810
imp 1155 3811
= 291 0
+ 54 291
= 3814 11
imp 3813 3815
imp 1160 3816
all 3817
spec 1171 276 1172
spec 3818 778 3819
spec 3812 1473 3820
mp 904 3821 996
mp 1587 3822 1739
subst 3787 3788 3365 3809 3823
spec 193 276 234
subst 3784 3785 3365 3824 3825
mp 3760 3783 3826
mp 1358 3827 1767
subst 3659 3729 3365 3759 3828
subst 3659 3365 3650 3728 3829
mp 3656 3657 3830
intro 3831
mp 3618 3654 3832
= 3626 119
imp 3834 83
all 3835
imp 3836 83
imp 252 3837
imp 2796 3838
spec 2815 9 2832
spec 3839 130 3840
mp 240 3841 234
mp 3597 3842 234
mp 3614 3833 3843
mp 3607 3608 3844
intro 3845
mp 3598 3601 3846
mp 240 3593 3847
mp 228 234 3848
intro 3849
mp 2852 2853 3850
mp 2375 2851 3851
intro 3852
mp 231 2843 3853
intro 3854
intro 3855
intro 3856
gen 3857
gen 3858
gen 3859
intro 3860
imp 158 83
spec 180 0 234
spec 179 8 3863
mp 3862 3864 234
mp 166 234 3865
intro 3866
dne 3867
intro 3868
gen 3869
gen 3870
mp 227 3861 3871
intro 3872
v n7
* 3874 8
+ 3875 203
* 202 8
+ 3877 111
+ 3876 3878
= 3879 0
* 204 0
+ 3881 206
+ 3874 202
* 3883 8
+ 203 111
+ 3884 3885
= 3886 0
+ 70 206
* 96 8
+ 3889 3885
+ 3889 0
= 3890 3891
refl 3888
law 3893
subst 3892 206 8 234 3894
+ 64 3885
= 3886 3896
refl 3882
law 3898
subst 3897 204 20 234 3899
subst 3887 3888 213 3895 3900
* 0 203
* 0 202
+ 3903 2412
+ 3902 3904
= 0 3886
+ 3902 3903
+ 3907 2412
* 8 202
* 8 3874
+ 3909 3910
+ 3911 0
+ 3910 0
+ 3909 3913
= 3912 3914
* 20 3874
+ 3916 8
+ 3917 0
+ 3916 11
= 3918 3919
all 3920
spec 26 3902 234
spec 3921 3903 3922
spec 3915 2412 3923
+ 3907 206
+ 3911 3885
= 3926 3912
+ 0 203
= 2327 3928
spec 18 111 234
spec 3929 96 3930
refl 3925
law 3932
subst 3927 206 2412 3931 3933
+ 0 3885
= 3886 3935
= 3884 0
+ 203 202
* 3938 0
+ 202 3874
* 3940 8
= 3941 0
+ 210 208
+ 3877 3875
= 3944 0
+ 3902 208
+ 3909 3875
+ 3909 0
= 3947 3948
* 3874 0
* 0 3874
= 3950 3951
spec 66 202 234
spec 3952 0 3953
refl 3946
law 3955
subst 3949 208 3903 3954 3956
+ 0 3875
= 3944 3958
= 208 3903
spec 66 203 234
spec 3960 0 3961
refl 3943
law 3963
subst 3959 210 3902 3962 3964
subst 3945 3946 3907 3957 3965
* 3940 0
+ 208 3950
= 3967 3968
+ 3874 8
* 3970 0
+ 3950 59
= 3971 3972
all 3973
spec 80 203 234
spec 3974 202 3975
spec 3969 0 3976
subst 3942 3943 3907 3966 3977
= 3884 64
+ 3874 0
+ 0 3874
= 3980 3981
spec 18 202 234
spec 3982 203 3983
refl 3881
law 3985
subst 3979 204 3938 3984 3986
subst 3937 3939 3907 3978 3987
subst 3936 3881 3907 3988 3899
subst 3887 3925 3908 3934 3989
subst 3887 3908 3905 3924 3990
subst 3906 3882 3905 3991 3899
+ 3903 111
+ 3902 96
+ 3993 3994
+ 3910 203
+ 3909 111
+ 3996 3997
= 3998 0
+ 3902 2412
+ 3903 4000
+ 3910 3948
= 4002 3914
v n8
* 20 4004
+ 4005 11
+ 4005 0
+ 8 4007
= 4006 4008
all 4009
spec 37 3903 234
spec 4010 3902 4011
spec 4003 2412 4012
+ 111 3994
+ 3903 4014
+ 203 3997
+ 3910 4016
= 4017 3913
= 4016 0
+ 3902 206
+ 3909 3885
= 4021 3948
refl 4020
law 4023
subst 4022 206 2412 3931 4024
+ 203 3948
+ 3909 2327
= 4026 4027
+ 202 11
+ 202 0
+ 8 4030
= 4029 4031
all 4032
spec 37 111 234
spec 4033 3902 4034
spec 4028 96 4035
subst 4019 4020 4000 4025 4036
refl 4015
law 4038
subst 4018 4014 4000 4037 4039
+ 3996 0
+ 3910 2327
= 4041 4042
+ 4005 8
+ 4044 0
= 4045 4006
all 4046
spec 26 3903 234
spec 4047 111 4048
spec 4043 3994 4049
subst 3999 4015 4001 4040 4050
subst 3999 4001 3905 4013 4051
+ 3993 211
+ 3996 3878
= 4054 4041
+ 0 111
= 3878 4056
refl 211
law 4058
subst 4057 210 3902 3962 4059
refl 4053
law 4061
subst 4055 211 3994 4060 4062
+ 0 3878
= 3879 4064
= 3876 3928
refl 209
law 4067
subst 4066 208 3903 3954 4068
refl 212
law 4070
subst 4065 209 3993 4069 4071
subst 3880 4053 3995 4063 4072
subst 3880 3995 3905 4052 4073
subst 3880 3905 3882 3992 4074
subst 3880 3882 213 3901 4075
intro 4076
intro 4077
gen 4078
gen 4079
gen 4080
gen 4081
gen 4082
gen 4083
gen 4084
mp 223 3873 4085
intro 4086
+ 360 8
= 0 4088
= 4088 0
spec 6 0 234
= 4088 16
refl 196
law 4093
subst 4092 195 1 936 4094
subst 4090 5 0 4091 4095
subst 4089 196 0 4096 4094
subst 183 0 196 4097 234
intro 4098
gen 4099
gen 4100
gen 4101
mp 201 4087 4102
intro 4103
spec 18 0 234
spec 17 54 4105
s 2
s 1009
= 4108 147
refl 4107
law 4110
subst 4109 2 0 924 4111
addS 0 1
law 4113
subst 775 4107 147 4112 4114
subst 2348 241 147 4115 2350
subst 2050 241 192 4106 4116
gen 4117
mp 194 4104 4118
intro 4119
= 206 0
= 2393 28
refl 2400
law 4123
subst 4122 20 0 234 4124
+ 0 96
= 206 4126
refl 184
law 4128
subst 4127 96 8 234 4129
subst 4121 2400 11 4125 4130
intro 4131
intro 4132
gen 4133
gen 4134
gen 4135
gen 4136
mp 191 4120 4137
intro 4138
imp 230 83
spec 169 0 234
spec 168 8 4141
imp 2389 246
spec 160 8 234
spec 4143 0 4144
mp 154 4145 234
mp 158 4142 4146
spec 1888 0 1889
refl 0
law 4149
subst 230 0 8 234 4150
mp 88 4148 4151
mp 92 234 4152
intro 4153
mp 4140 4147 4154
intro 4155
gen 4156
gen 4157
mp 181 4139 4158
intro 4159
= 131 20
imp 4161 83
all 4162
imp 4163 83
spec 143 8 234
imp 92 252
imp 240 4166
= 255 20
imp 4168 83
all 4169
imp 4170 83
imp 92 259
imp 4171 4172
all 4173
spec 109 9 234
spec 4174 0 4175
spec 4167 8 4176
imp 183 83
imp 4178 252
imp 105 4179
spec 169 8 234
spec 4180 0 4181
mp 92 4182 234
mp 162 4183 234
mp 166 4177 4184
mp 158 4185 234
mp 4164 4165 4186
intro 4187
dne 4188
intro 4189
intro 4190
gen 4191
gen 4192
mp 174 4160 4193
intro 4194
spec 152 0 234
mp 146 4196 234
spec 2794 0 234
+ 254 8
= 4199 0
= 0 96
= 0 117
refl 119
law 4203
subst 4202 119 20 234 4204
refl 20
law 4206
subst 4201 20 119 4205 4207
= 4199 112
subst 232 8 147 234 2359
+ 54 4126
+ 96 147
+ 111 9
= 0 4213
= 4213 0
+ 96 192
+ 111 2063
= 4217 0
+ 54 97
+ 54 1852
= 4220 192
= 112 4056
spec 18 96 234
spec 4222 0 4223
refl 4219
law 4225
subst 4221 97 4126 4224 4226
+ 111 192
+ 54 112
= 4228 4229
+ 203 11
+ 8 2327
= 4231 4232
all 4233
spec 37 96 234
spec 4234 54 4235
spec 4230 0 4236
subst 4218 4219 4211 4227 4237
= 4213 112
refl 4212
law 4240
subst 4239 147 192 4117 4241
subst 4215 4216 4211 4238 4242
subst 4214 4212 4211 4243 4241
+ 521 0
+ 1162 8
= 4246 0
+ 1162 0
= 4248 4229
+ 2063 0
+ 54 11
= 4250 4251
all 4252
spec 26 54 234
spec 4253 96 4254
spec 4249 0 4255
subst 4247 4219 4211 4227 4256
= 4199 16
spec 4222 54 4223
= 0 1805
= 1805 0
+ 96 1
s 4262
+ 111 1
s 4264
= 4265 147
add0 96
law 4267
refl 4263
law 4269
subst 4266 4262 96 4268 4270
addS 96 1
law 4272
subst 4261 4263 235 4271 4273
refl 587
law 4275
subst 4260 587 235 4274 4276
subst 582 587 521 4259 4277
refl 236
law 4279
subst 4258 235 521 4278 4280
subst 4200 4245 4211 4257 4281
subst 4200 4211 4212 4244 4282
subst 4209 147 8 4210 4283
subst 4200 119 20 4208 4284
mp 237 4198 4285
intro 4286
mp 2796 234 4287
intro 4288
gen 4289
mp 150 4197 4290
intro 4291
dne 4292
mp 240 234 4293
intro 4294
= 96 97
subst 230 0 1 234 4150
= 0 4262
refl 1190
law 4299
subst 4298 1190 20 1192 4300
subst 4296 1 0 4297 4301
subst 759 28 8 234 4302
mp 40 234 4303
intro 4304
dne 4305
mp 240 234 4306
intro 4307
mp 146 4295 4308
intro 4309
dne 4310
mp 240 234 4311
intro 4312
gen 4313
mp 91 234 4314
intro 4315
dne 4316
intro 4317
intro 4318
gen 4319
gen 4320
mp 170 4195 4321
intro 4322
= 11 130
imp 4324 83
all 4325
imp 4326 83
imp 224 4327
all 4328
imp 160 4329
all 4330
imp 86 83
= 11 1
imp 4333 83
all 4334
imp 4335 83
imp 4332 4336
all 4337
ind 160
spec 86 0 234
mp 86 234 4340
intro 4341
dne 4342
intro 4343
gen 4344
mp 4338 4339 4345
spec 137 0 234
spec 136 20 4347
= 112 8
imp 4349 83
all 4350
imp 4351 83
imp 4352 83
imp 4353 264
spec 4354 0 234
= 255 9
imp 4356 83
all 4357
imp 4358 83
imp 4352 4359
spec 137 20 234
spec 4360 0 4361
mp 105 4362 234
subst 259 147 8 4210 4363
mp 240 234 4364
intro 4365
mp 2389 4355 4366
mp 246 4348 4367
subst 2875 147 8 4210 4368
mp 1829 234 4369
intro 4370
gen 4371
mp 150 4197 4372
intro 4373
dne 4374
mp 4327 234 4375
intro 4376
= 11 235
imp 4378 83
all 4379
imp 4380 83
spec 86 9 234
subst 4381 1 0 4297 4382
mp 4327 234 4383
intro 4384
mp 146 4377 4385
intro 4386
dne 4387
intro 4388
gen 4389
intro 4390
gen 4391
mp 4331 4346 4392
mp 161 4323 4393
intro 4394
= 147 1
imp 4396 83
= 9 147
imp 4398 83
all 4399
imp 4400 83
imp 4397 4401
imp 152 4402
all 4403
imp 1758 83
= 1 147
imp 4406 83
all 4407
imp 4408 83
imp 4405 4409
ind 152
mp 1758 234 1764
intro 4412
dne 4413
intro 4414
mp 4410 4411 4415
= 147 147
spec 4399 0 234
refl 147
law 4419
mp 4417 4418 4420
intro 4421
intro 4422
intro 4423
gen 4424
mp 4404 4416 4425
mp 153 4395 4426
intro 4427
nz 0
law 4429
+ 8 147
= 4431 1009
+ 0 9
= 4433 2
= 9 1
imp 4434 4435
+ 0 130
= 4437 16
imp 4438 2354
all 4439
spec 49 147 234
spec 4440 1 4441
spec 4436 8 4442
+ 20 9
= 4444 0
= 2445 0
= 0 1190
refl 1009
law 4448
subst 4447 1009 8 1011 4449
subst 4446 8 1009 4450 234
+ 54 16
= 0 2445
+ 1040 8
= 4454 0
+ 54 21
= 4456 192
= 28 45
spec 18 8 234
spec 4458 0 4459
refl 4251
law 4461
subst 4457 11 16 4460 4462
+ 1040 0
+ 54 28
= 4464 4465
spec 4253 8 4254
spec 4466 0 4467
subst 4455 4251 4452 4463 4468
= 2445 16
spec 4458 54 4459
= 0 295
= 295 0
s 1190
= 4474 147
refl 4108
law 4476
subst 4475 1009 8 1011 4477
addS 8 1
law 4479
subst 4473 4108 9 4478 4480
refl 279
law 4482
subst 4472 279 9 4481 4483
subst 2054 279 2063 4471 4484
refl 10
law 4486
subst 4470 9 2063 4485 4487
subst 4446 4250 4452 4469 4488
subst 4453 10 4452 4489 4487
+ 8 192
+ 20 2063
= 4492 0
+ 20 192
= 4494 4465
+ 96 11
+ 8 97
= 4496 4497
all 4498
spec 37 8 234
spec 4499 54 4500
spec 4495 0 4501
subst 4493 4251 4452 4463 4502
= 4444 28
refl 4431
law 4505
subst 4504 147 192 4117 4506
subst 4445 4491 4452 4503 4507
subst 4445 4452 10 4490 4508
subst 4445 10 1009 4451 4509
mp 4432 4443 4510
mp 4396 4430 4511
mp 83 234 4512
intro 4513
gen 4514
mp 141 234 4515
intro 4516
dne 4517
intro 4518
gen 4519
mp 144 4428 4520
intro 4521
= 236 130
imp 4523 83
all 4524
imp 4525 83
spec 4524 0 234
+ 235 8
= 4528 147
= 0 119
refl 28
law 4531
subst 4530 28 8 234 4532
subst 232 8 28 4533 2359
= 4528 0
+ 54 45
s 28
s 119
= 0 4538
= 4538 0
+ 45 54
+ 8 96
+ 4542 54
= 4543 0
+ 0 1040
= 4491 4251
spec 37 0 234
spec 36 54 4547
spec 4546 20 4548
+ 0 295
+ 8 587
= 4551 11
= 97 4126
spec 18 20 234
spec 4553 54 4554
refl 4550
law 4556
subst 4552 295 1040 4555 4557
+ 4542 0
= 4559 4497
spec 26 0 234
spec 25 20 4561
spec 4560 54 4562
subst 4544 4550 4545 4558 4563
subst 4544 4545 4536 4549 4564
s 45
= 0 4543
+ 45 1
s 4568
+ 4542 1
s 4570
= 4571 147
add0 45
law 4573
refl 4569
law 4575
subst 4572 4568 45 4574 4576
addS 45 1
law 4578
subst 4544 4569 4566 4577 4579
refl 4541
law 4581
subst 4567 4541 4566 4580 4582
= 4538 147
spec 4553 0 4554
refl 4537
law 4586
subst 4584 28 45 4585 4587
subst 4540 4566 4541 4583 4588
subst 4540 4541 4536 4565 4589
subst 4539 4537 4536 4590 4587
+ 521 8
= 4592 0
+ 54 119
= 4594 192
refl 4465
law 4596
subst 4595 28 45 4585 4597
= 4245 4219
spec 4253 20 4254
spec 4599 0 4600
subst 4593 4465 4536 4598 4601
= 4528 16
= 0 587
= 587 0
= 4263 147
refl 4474
law 4607
subst 4606 1190 20 1192 4608
addS 20 1
law 4610
subst 4605 4474 130 4609 4611
refl 295
law 4613
subst 4604 295 130 4612 4614
subst 576 295 1040 4555 4615
refl 131
law 4617
subst 4603 130 1040 4616 4618
subst 4535 4464 4536 4602 4619
subst 4535 4536 4537 4591 4620
subst 4529 28 8 4534 4621
mp 132 4527 4622
intro 4623
mp 4526 234 4624
intro 4625
gen 4626
mp 91 234 4627
intro 4628
dne 4629
intro 4630
gen 4631
gen 4632
mp 138 4522 4633
intro 4634
+ 203 96
+ 4636 0
= 4637 117
imp 4638 83
all 4639
imp 4640 83
+ 202 111
+ 4642 0
= 4643 4636
imp 4644 83
all 4645
imp 4646 83
+ 4636 11
= 4648 117
spec 4645 11 234
+ 4642 21
= 4651 4126
+ 203 8
= 0 203
+ 202 20
= 0 4655
refl 4653
law 4657
subst 4656 4653 111 234 4658
refl 111
law 4660
subst 4654 111 4653 4659 4661
+ 4655 0
= 4651 4663
= 0 1852
refl 97
law 4666
subst 4665 97 20 234 4667
subst 4201 20 97 4668 4207
= 4651 0
+ 96 203
+ 8 4671
+ 0 4672
+ 4653 97
+ 4655 1852
= 0 4675
= 4675 0
+ 8 203
+ 4678 4126
+ 20 202
+ 8 111
+ 4680 4681
= 4682 0
+ 0 4671
+ 8 4684
spec 4499 0 4500
spec 35 4671 4686
+ 203 4126
+ 8 4688
+ 202 4681
+ 20 4690
= 4691 28
= 4690 0
+ 0 4636
+ 8 4642
= 4695 11
+ 0 202
= 4030 4697
spec 18 203 234
spec 4698 96 4699
refl 4694
law 4701
subst 4696 4636 4671 4700 4702
+ 3874 11
+ 8 3980
= 4704 4705
all 4706
spec 37 203 234
spec 4707 0 4708
spec 4032 96 4709
subst 4693 4694 4684 4703 4710
refl 4689
law 4712
subst 4692 4688 4684 4711 4713
+ 4680 0
+ 20 4030
= 4715 4716
+ 119 0
= 4718 4496
all 4719
spec 26 8 234
spec 4720 203 4721
spec 4717 4126 4722
subst 4683 4689 4685 4714 4723
subst 4683 4685 4673 4687 4724
+ 4678 97
+ 4680 1852
= 4727 4715
refl 4726
law 4729
subst 4728 97 4126 4224 4730
+ 0 1852
= 4675 4732
spec 4698 8 4699
refl 4674
law 4735
subst 4733 4653 4678 4734 4736
subst 4677 4726 4679 4731 4737
subst 4677 4679 4673 4725 4738
subst 4676 4674 4673 4739 4736
+ 4671 16
+ 111 202
+ 4742 2400
= 4743 0
+ 0 4678
+ 96 4745
+ 8 4680
+ 111 4747
= 4748 0
+ 96 4678
+ 0 4750
+ 111 4680
+ 8 4752
= 4753 11
+ 111 28
+ 20 112
= 4755 4756
spec 4234 8 4235
spec 4757 203 4758
refl 4751
law 4760
subst 4754 4750 4672 4759 4761
+ 111 11
+ 8 112
= 4763 4764
spec 4234 0 4235
spec 4765 4678 4766
subst 4749 4751 4673 4762 4767
+ 203 16
+ 96 4769
+ 202 2400
+ 111 4771
= 4772 112
= 4771 0
+ 0 4653
+ 8 4655
= 4776 11
refl 4775
law 4778
subst 4777 4653 4678 4734 4779
spec 4032 8 4709
subst 4774 4775 4745 4780 4781
refl 4770
law 4783
subst 4773 4769 4745 4782 4784
+ 4742 0
+ 111 4030
= 4786 4787
+ 4653 0
= 4789 4231
all 4790
spec 26 96 234
spec 4791 203 4792
spec 4788 16 4793
subst 4744 4770 4746 4785 4794
subst 4744 4746 4673 4768 4795
+ 4671 11
+ 4742 21
= 4798 4786
refl 4797
law 4800
subst 4799 11 16 4460 4801
+ 0 21
= 4651 4803
refl 4648
law 4805
subst 4804 4636 4671 4700 4806
subst 4670 4797 4741 4802 4807
subst 4670 4741 4673 4796 4808
subst 4670 4673 4674 4740 4809
subst 4664 97 20 4669 4810
subst 4652 4653 111 4662 4811
mp 4649 4650 4812
intro 4813
mp 4647 234 4814
intro 4815
gen 4816
mp 100 234 4817
intro 4818
dne 4819
mp 4641 234 4820
intro 4821
gen 4822
mp 115 234 4823
intro 4824
dne 4825
intro 4826
intro 4827
gen 4828
gen 4829
gen 4830
gen 4831
mp 129 4635 4832
intro 4833
= 112 20
imp 4835 83
all 4836
imp 4837 83
= 4763 20
spec 2329 11 234
+ 203 21
= 4841 0
= 4841 16
= 0 111
= 0 2332
refl 1852
law 4846
subst 4845 1852 96 234 4847
refl 96
law 4849
subst 4844 96 1852 4848 4850
+ 0 4681
+ 1852 0
+ 2332 8
= 0 4854
= 4854 0
+ 4681 0
+ 20 203
+ 4858 8
= 4859 0
+ 8 4056
spec 35 111 4686
+ 20 4653
= 4863 28
spec 3929 0 3930
refl 4764
law 4866
subst 4864 112 4056 4865 4867
+ 4858 0
+ 20 2327
= 4869 4870
spec 4720 111 4721
spec 4871 0 4872
subst 4860 4764 4861 4868 4873
subst 4860 4861 4852 4862 4874
= 4854 16
spec 3929 8 3930
refl 4853
law 4878
subst 4876 1852 4681 4877 4879
subst 4856 4857 4852 4875 4880
subst 4855 4853 4852 4881 4879
+ 111 16
+ 203 2400
= 4884 0
+ 8 2332
= 4886 11
refl 4732
law 4888
subst 4887 1852 4681 4877 4889
spec 4033 0 4034
spec 4233 8 4891
subst 4885 4732 4852 4890 4892
= 4841 2327
refl 4763
law 4895
subst 4894 11 16 4460 4896
subst 4842 4883 4852 4893 4897
subst 4842 4852 4853 4882 4898
subst 4843 1852 96 4851 4899
subst 4842 97 20 4669 4900
mp 4839 4840 4901
intro 4902
mp 2331 234 4903
intro 4904
gen 4905
mp 100 234 4906
intro 4907
dne 4908
mp 4838 234 4909
intro 4910
gen 4911
mp 100 234 4912
intro 4913
dne 4914
intro 4915
intro 4916
gen 4917
gen 4918
gen 4919
mp 110 4834 4920
intro 4921
= 1009 0
spec 90 1 234
= 1190 0
subst 4925 8 0 234 1011
mp 4923 4924 4926
intro 4927
intro 4928
gen 4929
gen 4930
mp 95 4922 4931
intro 4932
spec 84 0 234
mp 6 4934 4091
intro 4935
gen 4936
mp 87 4933 4937
intro 4938
* 184 8
= 4940 0
* 0 21
* 8 184
= 4943 0
* 0 20
+ 4945 64
* 8 96
* 8 20
+ 4947 4948
= 4949 0
+ 70 64
+ 3889 4948
= 4952 3891
spec 66 0 234
spec 65 8 4954
refl 4951
law 4956
subst 4953 64 59 4955 4957
+ 0 4948
= 4949 4959
spec 65 20 4954
refl 4946
law 4962
subst 4960 4945 70 4961 4963
subst 4950 4951 77 4958 4964
* 8 97
+ 4947 59
= 4966 4967
spec 74 0 234
spec 73 20 4969
spec 4968 8 4970
subst 4944 4946 77 4965 4971
* 184 0
* 0 184
= 4973 4974
spec 66 21 234
spec 4975 0 4976
subst 4941 4942 77 4972 4977
gen 4978
gen 4979
gen 4980
mp 81 4939 4981
intro 4982
* 20 4431
* 20 147
+ 69 4985
= 4984 4986
imp 72 4987
all 4988
* 8 2
* 8 1
+ 59 4991
= 4990 4992
ind 72
* 20 1009
= 4995 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 4999 5000
* 20 1
= 0 5002
mul0 8
law 5004
refl 4991
law 5006
subst 5003 4991 1 5005 5007
refl 4998
law 5009
subst 5001 1 4991 5008 5010
= 0 4999
add0 59
law 5013
subst 5012 4998 59 5014 5010
subst 4997 4998 4992 5011 5015
= 4995 70
refl 4990
law 5018
subst 5017 2 0 924 5019
subst 4996 59 4992 5016 5020
mp 4993 4994 5021
* 96 4444
= 5023 0
* 20 12
s 21
* 96 5026
= 5027 0
+ 68 20
* 96 21
+ 5030 96
= 5031 0
+ 71 20
* 96 20
+ 5034 3889
+ 5035 96
= 5036 0
+ 70 20
+ 69 5038
+ 3889 96
+ 5034 5040
+ 5034 0
= 5041 5042
* 96 9
= 0 5044
mulS 20 0
law 5046
refl 4985
law 5048
subst 5045 4985 5038 5047 5049
refl 5039
law 5051
subst 5043 5038 4985 5050 5052
+ 5035 0
+ 5034 3891
= 5054 5055
* 111 96
+ 5057 8
+ 5058 0
+ 5057 11
= 5059 5060
all 5061
spec 26 69 234
spec 5062 70 5063
spec 5056 20 5064
subst 5037 5039 4986 5053 5065
= 5031 4126
refl 5029
law 5068
subst 5067 68 71 234 5069
subst 5032 5033 4986 5066 5070
mulS 20 11
law 5072
subst 5028 5029 4986 5071 5073
* 96 0
= 5023 5075
addS 8 0
law 5077
refl 4984
law 5079
subst 5076 4431 12 5078 5080
subst 5024 5025 4986 5074 5081
intro 5082
gen 5083
mp 4989 5022 5084
gen 5085
gen 5086
mp 75 4983 5087
intro 5088
* 8 147
* 147 8
= 5090 5091
imp 65 5092
all 5093
* 0 1
= 5095 51
ind 65
= 4991 0
= 0 351
refl 51
law 5100
subst 5099 51 1 1030 5101
mul0 0
law 5103
subst 5098 1 51 5102 5104
mp 5096 5097 5105
* 20 9
= 5107 0
+ 59 8
+ 69 20
= 5110 0
+ 64 8
* 9 20
= 0 5113
spec 62 0 234
spec 61 8 5115
refl 5091
law 5117
subst 5114 5091 5112 5116 5118
= 5110 45
refl 5109
law 5121
subst 5120 59 64 234 5122
subst 5111 5112 5091 5119 5123
mulS 8 0
law 5125
subst 5108 5109 5091 5124 5126
intro 5127
gen 5128
mp 5094 5106 5129
gen 5130
mp 67 5089 5131
intro 5132
* 9 147
+ 5090 147
= 5134 5135
imp 61 5136
all 5137
* 147 1
+ 5095 1
= 5139 5140
ind 61
* 9 1
= 5143 0
+ 4991 1
= 0 5145
add0 5095
law 5147
refl 5140
law 5149
subst 5146 5140 5095 5148 5150
= 0 4991
refl 5095
law 5153
subst 5152 5095 1 5104 5154
subst 1362 5095 5140 5151 5155
mul0 147
law 5157
subst 5144 1 5140 5156 5158
mp 5141 5142 5159
* 130 9
= 5161 0
+ 58 9
* 130 8
+ 5164 130
= 5165 0
+ 60 9
+ 69 8
+ 5168 130
= 5169 0
+ 60 8
s 5171
+ 5168 20
s 5173
= 5174 0
+ 5109 0
s 5176
+ 5110 8
s 5178
= 5179 0
+ 5109 147
+ 5110 9
= 5182 4433
= 0 5107
refl 5090
law 5185
subst 5184 5090 5109 5126 5186
refl 5181
law 5188
subst 5183 5109 5090 5187 5189
= 0 5182
addS 5109 0
law 5192
subst 5191 5181 5177 5193 5189
subst 5180 5181 5135 5190 5194
= 5174 147
+ 5168 0
+ 5000 8
= 5197 5198
+ 5034 8
+ 5200 0
+ 5042 8
= 5201 5202
all 5203
spec 32 59 234
spec 5204 0 5205
spec 5199 8 5206
refl 5172
law 5208
subst 5196 5171 5176 5207 5209
subst 5175 5177 5135 5195 5210
addS 60 8
law 5212
subst 5170 5172 5135 5211 5213
= 5165 4437
refl 5163
law 5216
subst 5215 58 60 234 5217
subst 5166 5167 5135 5214 5218
mulS 9 0
law 5220
subst 5162 5163 5135 5219 5221
intro 5222
gen 5223
mp 5138 5160 5224
gen 5225
mp 63 5133 5226
intro 5227
* 54 147
= 5229 147
imp 56 5230
all 5231
* 54 1
= 5233 1
ind 56
mul0 54
law 5236
mp 5234 5235 5237
* 54 9
= 5239 0
+ 340 54
= 5241 0
s 1131
+ 340 1
s 5244
= 5245 0
s 55
s 340
= 5248 147
refl 5247
law 5250
subst 5249 55 0 234 5251
= 5245 147
add0 55
law 5254
refl 5243
law 5256
subst 5253 1131 55 5255 5257
subst 5246 5247 147 5252 5258
addS 55 1
law 5260
subst 5242 5243 147 5259 5261
mulS 54 0
law 5263
subst 5240 504 147 5262 5264
intro 5265
gen 5266
mp 5232 5238 5267
mp 57 5228 5268
intro 5269
* 1 147
= 5271 1
imp 52 5272
all 5273
* 1 1
= 5275 1
ind 52
mul0 1
law 5278
mp 5276 5277 5279
* 1 9
= 5281 0
+ 351 1
= 5283 0
add0 51
law 5285
subst 5284 51 1 234 5286
mulS 1 0
law 5288
subst 5282 707 1 5287 5289
intro 5290
gen 5291
mp 5274 5280 5292
mp 53 5270 5293
intro 5294
= 97 28
= 96 20
imp 5296 5297
= 112 11
imp 5299 1727
all 5300
spec 43 20 234
spec 5301 8 5302
spec 5298 0 5303
= 119 0
= 4542 0
spec 17 8 4105
subst 5306 16 11 5307 234
subst 5305 45 11 5308 4585
mp 39 5304 5309
intro 5310
gen 5311
gen 5312
gen 5313
mp 50 5295 5314
intro 5315
+ 20 147
= 5317 4431
imp 5318 40
imp 41 5319
all 5320
= 1009 2
imp 5322 88
ind 41
subst 4925 2 0 924 234
subst 183 1009 0 5325 4450
intro 5326
mp 5323 5324 5327
= 4537 12
inj 28 11
law 5330
+ 96 9
= 5332 0
subst 5333 4431 12 5078 234
= 0 5332
addS 20 0
law 5336
refl 5317
law 5338
subst 5335 5317 4537 5337 5339
subst 4540 5317 12 5334 5340
mp 5329 5331 5341
mp 39 234 5342
intro 5343
intro 5344
gen 5345
mp 5321 5328 5346
gen 5347
gen 5348
mp 44 5316 5349
intro 5350
+ 96 21
= 5352 0
+ 184 8
= 5354 0
+ 2400 0
+ 2393 0
+ 20 97
= 5357 5358
spec 4720 20 4721
spec 5359 0 5360
= 5354 16
spec 4553 8 4554
refl 22
law 5364
subst 5362 21 2400 5363 5365
subst 5355 5356 34 5361 5366
= 0 5354
+ 184 0
+ 96 28
= 5369 5370
= 4853 4763
all 5372
spec 26 20 234
spec 5373 8 5374
spec 5371 0 5375
subst 5368 22 23 5376 5365
subst 5353 22 34 5367 5377
gen 5378
gen 5379
gen 5380
mp 38 5351 5381
intro 5382
+ 20 16
+ 119 20
= 0 5385
spec 5373 0 5374
spec 4719 8 5387
refl 29
law 5389
subst 5386 29 5384 5388 5390
= 5352 97
refl 23
law 5393
subst 5392 11 16 4460 5394
subst 5353 5384 29 5391 5395
subst 5355 23 29 5396 5376
gen 5397
gen 5398
gen 5399
mp 33 5383 5400
intro 5401
+ 21 147
+ 20 4431
= 5403 5404
imp 24 5405
all 5406
+ 11 1
+ 8 2
= 5408 5409
ind 24
+ 21 1
= 5412 0
= 21 28
= 0 1009
refl 2
law 5416
subst 5415 2 0 924 5417
refl 11
law 5419
subst 5414 0 2 5418 5420
add0 11
law 5422
subst 5413 11 5409 5421 5423
mp 5410 5411 5424
+ 184 9
= 5426 0
s 22
s 5354
= 5429 0
s 23
s 5352
= 5432 0
+ 20 12
+ 96 5026
= 5435 97
= 0 4444
subst 5437 4431 12 5078 4506
refl 5434
law 5439
subst 5436 12 4431 5438 5440
= 0 5435
addS 20 11
law 5443
subst 5442 5434 5431 5444 5440
subst 5433 5434 5404 5441 5445
= 5429 147
refl 5428
law 5448
subst 5447 22 23 234 5449
subst 5430 5431 5404 5446 5450
addS 21 0
law 5452
subst 5427 5428 5404 5451 5453
intro 5454
gen 5455
mp 5407 5425 5456
gen 5457
gen 5458
mp 27 5402 5459
intro 5460
+ 147 8
= 4431 5462
imp 17 5463
all 5464
= 2 5
ind 17
= 0 1003
refl 5
law 5469
subst 5468 5 0 4091 5470
subst 4923 0 5 5471 924
mp 5466 5467 5472
= 5026 0
s 16
+ 9 20
= 0 5476
spec 14 0 234
spec 13 8 5478
refl 5462
law 5480
subst 5477 5462 5475 5479 5481
= 5026 147
refl 12
law 5484
subst 5483 11 16 234 5485
subst 5474 5475 5462 5482 5486
subst 4445 12 5462 5487 5078
intro 5488
gen 5489
mp 5465 5473 5490
gen 5491
mp 19 5461 5492
intro 5493
+ 9 147
s 4431
= 5495 5496
imp 13 5497
all 5498
+ 147 1
= 5500 4107
ind 13
+ 9 1
= 5503 0
subst 4398 0 2 5418 4420
add0 147
law 5506
subst 5504 147 4107 5505 5507
mp 5501 5502 5508
= 3650 0
s 10
s 2445
= 5512 0
s 12
s 5026
= 5515 147
refl 5514
law 5517
subst 5516 12 4431 5438 5518
= 5512 147
refl 5511
law 5521
subst 5520 10 12 234 5522
subst 5513 5514 5496 5519 5523
addS 9 0
law 5525
subst 5510 5511 5496 5524 5526
intro 5527
gen 5528
mp 5499 5509 5529
gen 5530
mp 15 5494 5531
intro 5532
+ 1 147
= 5534 147
imp 6 5535
all 5536
ind 6
mp 706 5538 930
+ 1 9
= 5540 0
s 5
s 1003
= 5543 147
refl 5542
law 5545
subst 5544 5 0 234 5546
addS 1 0
law 5548
subst 5541 5542 147 5547 5549
intro 5550
gen 5551
mp 5537 5539 5552
mp 7 5533 5553
intro 5554
gen 924
mp 4 5555 5556"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → ((n2 + (Nat.succ 0)) = n1)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = n1)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ (Nat.succ n0))) → False)) → False) → ((((n1 = (Nat.succ n0)) → (n2 = n0)) → ((((n1 = (Nat.succ n0)) → False) → (n2 = n1)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → ((n2 + (Nat.succ 0)) = n1)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = n1))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ (Nat.succ n0)))) → (((n1 = (Nat.succ n0)) → (n2 = n0)) ∧ (((n1 = (Nat.succ n0)) → False) → (n2 = n1)))))))) :=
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
