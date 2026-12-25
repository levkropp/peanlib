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
  peanis_table% "v n0
z
= 0 1
v n1
s 3
v n2
= 4 5
+ 5 0
= 4 7
imp 6 8
bot
imp 6 10
= 4 4
imp 11 12
imp 13 10
imp 9 14
imp 15 10
imp 2 16
all 17
all 18
all 19"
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
= 9 20
imp 228 83
= 9 9
imp 229 230
= 9 28
imp 228 232
hyp
+ 119 0
= 235 130
imp 236 83
all 237
imp 238 83
= 131 119
imp 240 83
all 241
imp 242 83
s 96
+ 244 0
= 245 8
imp 246 83
all 247
imp 248 83
= 11 244
imp 250 83
all 251
imp 252 83
= 130 0
imp 253 254
imp 249 255
spec 173 9 234
spec 256 28 257
s 119
+ 259 0
= 260 130
imp 261 83
all 262
imp 263 83
imp 264 83
s 117
+ 266 0
= 267 8
imp 268 83
all 269
imp 270 83
imp 271 83
= 11 117
imp 273 83
all 274
imp 275 83
imp 272 276
spec 184 28 234
spec 277 9 278
+ 96 130
s 280
+ 281 0
= 282 280
imp 283 83
all 284
imp 285 83
+ 20 9
spec 143 287 234
+ 130 259
+ 289 0
= 290 280
imp 291 83
all 292
imp 293 83
= 282 289
imp 295 83
all 296
imp 297 83
+ 111 244
s 299
+ 300 0
+ 244 266
= 301 302
imp 303 83
all 304
imp 305 83
+ 302 0
= 307 8
imp 308 83
all 309
imp 310 83
= 301 8
imp 312 83
all 313
imp 314 83
imp 311 315
imp 306 316
s 111
+ 207 318
s 319
+ 320 0
= 321 20
imp 322 83
all 323
imp 324 83
= 321 8
imp 326 83
all 327
imp 328 83
imp 92 329
imp 325 330
all 331
s 28
+ 9 333
s 287
spec 109 335 234
spec 332 334 336
spec 317 287 337
+ 335 0
= 339 334
spec 296 0 234
+ 281 8
= 342 0
* 54 8
* 54 20
s 54
+ 345 346
+ 344 347
+ 55 348
= 0 289
= 289 0
+ 199 54
+ 344 352
+ 51 353
* 1 8
+ 345 54
+ 355 356
+ 55 357
+ 354 358
+ 353 357
= 360 348
+ 1 54
= 362 54
* 1 96
+ 364 54
+ 345 365
* 54 96
+ 367 54
+ 199 368
+ 366 369
+ 367 346
+ 345 371
= 370 372
+ 51 366
+ 55 369
+ 374 375
+ 55 372
= 376 377
imp 373 378
imp 363 379
* 1 111
+ 381 54
+ 367 382
* 54 111
+ 384 54
+ 364 385
+ 383 386
= 387 8
+ 51 383
+ 55 386
+ 389 390
+ 55 8
= 391 392
imp 388 393
imp 363 394
all 395
= 362 20
* 1 207
+ 398 54
+ 384 399
* 54 207
+ 401 54
+ 381 402
+ 400 403
= 404 8
+ 51 400
+ 55 403
+ 406 407
= 408 217
imp 405 409
imp 397 410
all 411
all 412
* 1 206
+ 414 54
+ 401 415
+ 416 96
= 417 8
+ 51 416
+ 55 96
+ 419 420
= 421 217
imp 418 422
imp 397 423
all 424
all 425
all 426
+ 51 111
+ 428 420
= 429 217
imp 211 430
imp 397 431
all 432
all 433
all 434
all 435
+ 1 207
= 437 20
+ 428 215
= 439 217
imp 211 440
imp 438 441
all 442
all 443
all 444
all 445
all 446
spec 226 1 234
spec 447 54 448
spec 436 353 449
spec 427 357 450
spec 413 54 451
spec 396 348 452
spec 380 0 453
spec 6 54 234
mp 363 454 455
+ 352 356
= 457 347
+ 54 1
= 459 54
+ 365 368
= 461 371
+ 55 365
+ 51 368
+ 463 464
+ 55 371
= 465 466
imp 462 467
imp 460 468
+ 382 385
= 470 8
+ 55 382
+ 51 385
+ 472 473
= 474 392
imp 471 475
imp 460 476
all 477
= 459 20
+ 399 402
= 480 8
+ 55 399
+ 51 402
+ 482 483
= 484 217
imp 481 485
imp 479 486
all 487
all 488
+ 415 96
= 490 8
+ 55 415
+ 51 96
+ 492 493
= 494 217
imp 491 495
imp 479 496
all 497
all 498
all 499
+ 55 111
+ 501 493
= 502 217
imp 211 503
imp 479 504
all 505
all 506
all 507
all 508
+ 54 207
= 510 20
+ 501 215
= 512 217
imp 211 513
imp 511 514
all 515
all 516
all 517
all 518
all 519
spec 226 54 234
spec 520 1 521
spec 509 352 522
spec 500 356 523
spec 489 54 524
spec 478 347 525
spec 469 8 526
spec 3 54 234
mp 460 527 528
+ 54 54
= 530 346
+ 51 54
+ 55 54
+ 532 533
+ 55 346
= 534 535
imp 531 536
imp 363 537
= 530 8
= 534 392
imp 539 540
imp 363 541
all 542
= 534 217
imp 539 544
imp 397 545
all 546
all 547
+ 54 96
= 549 8
+ 532 420
= 551 217
imp 550 552
imp 397 553
all 554
all 555
all 556
spec 436 54 449
spec 557 54 558
spec 548 54 559
spec 543 346 560
spec 538 20 561
mp 363 562 455
= 530 0
s 459
= 565 147
refl 565
law 567
subst 566 459 54 528 568
addS 54 1
law 570
subst 564 565 346 569 571
mp 531 563 572
mp 458 529 573
mp 361 456 574
= 333 358
= 9 354
+ 355 366
= 130 578
= 259 0
+ 578 0
= 289 581
imp 580 582
imp 579 583
= 244 8
= 266 0
= 302 11
imp 586 587
imp 585 588
all 589
= 318 8
+ 318 20
= 592 11
imp 187 593
imp 591 594
all 595
all 596
spec 194 9 234
spec 597 333 598
spec 590 354 599
spec 584 358 600
+ 54 8
+ 54 20
= 603 0
+ 355 352
+ 51 605
+ 199 1
+ 344 607
+ 51 608
+ 606 609
+ 605 608
= 611 353
+ 1 1
= 613 1
+ 199 365
+ 364 1
+ 345 616
+ 615 617
= 618 366
+ 51 615
+ 51 617
+ 620 621
= 622 374
imp 619 623
imp 614 624
+ 364 382
+ 381 1
+ 367 627
+ 626 628
= 629 8
+ 51 626
+ 51 628
+ 631 632
+ 51 8
= 633 634
imp 630 635
imp 614 636
all 637
= 613 20
+ 381 399
+ 398 1
+ 384 641
+ 640 642
= 643 8
+ 51 640
+ 51 642
+ 645 646
= 647 217
imp 644 648
imp 639 649
all 650
all 651
+ 398 415
+ 653 96
= 654 8
+ 51 653
+ 656 493
= 657 217
imp 655 658
imp 639 659
all 660
all 661
all 662
+ 428 493
= 664 217
imp 211 665
imp 639 666
all 667
all 668
all 669
all 670
spec 447 1 448
spec 671 605 672
spec 663 608 673
spec 652 1 674
spec 638 353 675
spec 625 0 676
spec 3 1 234
mp 614 677 678
+ 352 607
= 680 352
+ 365 616
= 682 365
+ 51 365
+ 55 616
+ 684 685
= 686 463
imp 683 687
imp 363 688
+ 382 627
= 690 8
+ 51 382
+ 55 627
+ 692 693
= 694 392
imp 691 695
imp 363 696
all 697
+ 399 641
= 699 8
+ 51 399
+ 55 641
+ 701 702
= 703 217
imp 700 704
imp 397 705
all 706
all 707
+ 51 415
+ 709 420
= 710 217
imp 491 711
imp 397 712
all 713
all 714
all 715
spec 436 352 449
spec 716 607 717
spec 708 54 718
spec 698 352 719
spec 689 8 720
mp 363 721 455
+ 51 1
+ 532 723
= 724 532
imp 460 725
imp 614 726
= 459 8
= 724 634
imp 728 729
imp 614 730
all 731
= 724 217
imp 728 733
imp 639 734
all 735
all 736
+ 532 493
= 738 217
imp 550 739
imp 639 740
all 741
all 742
all 743
spec 671 54 672
spec 744 1 745
spec 737 1 746
spec 732 54 747
spec 727 20 748
mp 614 749 678
mp 460 750 528
mp 681 722 751
mp 612 679 752
= 8 609
= 54 606
+ 355 615
= 54 756
+ 756 0
= 603 758
imp 187 759
imp 757 760
= 54 8
= 96 0
= 549 11
imp 763 764
imp 762 765
all 766
= 603 11
imp 187 768
imp 762 769
all 770
all 771
spec 194 54 234
spec 772 8 773
spec 767 606 774
spec 761 609 775
= 54 605
= 54 0
+ 355 0
= 54 779
imp 778 780
spec 204 0 234
spec 203 54 782
spec 781 605 783
= 54 352
= 54 200
imp 778 786
+ 364 0
= 8 788
imp 88 789
all 790
spec 204 8 234
spec 791 54 792
spec 787 352 793
= 54 54
= 54 788
imp 778 796
+ 381 0
= 8 798
imp 88 799
all 800
spec 204 20 234
spec 801 54 802
spec 797 54 803
refl 54
law 805
mp 795 804 806
mp 785 794 807
mp 777 784 808
mp 755 776 809
+ 355 617
= 0 811
= 811 0
+ 1 8
spec 6 8 234
+ 1 608
+ 1 617
= 817 5
= 617 0
+ 8 1
add0 8
law 821
+ 8 607
+ 20 616
= 824 28
= 616 0
add0 1
law 827
= 616 2
spec 52 20 234
refl 607
law 831
subst 829 199 1 830 832
subst 826 613 1 828 833
refl 823
law 835
subst 825 607 1 834 836
+ 0 616
= 617 838
spec 56 8 234
refl 608
law 841
subst 839 344 8 840 842
subst 819 823 820 837 843
subst 819 820 8 822 844
refl 816
law 846
subst 818 608 8 845 847
+ 0 617
= 811 849
spec 52 0 234
refl 609
law 852
subst 850 51 1 851 853
subst 813 816 814 848 854
subst 813 814 8 815 855
subst 812 609 8 856 853
mp 754 810 857
subst 604 610 354 753 858
spec 197 8 234
subst 254 602 354 859 860
mp 577 601 861
+ 54 28
+ 54 119
= 864 0
+ 345 1
+ 355 866
+ 55 867
+ 606 868
+ 605 867
= 870 357
+ 367 1
+ 199 872
+ 615 873
= 874 369
+ 55 873
+ 620 876
= 877 375
imp 875 878
imp 363 879
+ 384 1
+ 364 881
+ 626 882
= 883 8
+ 55 882
+ 631 885
= 886 392
imp 884 887
imp 363 888
all 889
+ 401 1
+ 381 891
+ 640 892
= 893 8
+ 55 892
+ 645 895
= 896 217
imp 894 897
imp 397 898
all 899
all 900
+ 656 420
= 902 217
imp 655 903
imp 397 904
all 905
all 906
all 907
spec 436 605 449
spec 908 867 909
spec 901 54 910
spec 890 357 911
spec 880 0 912
mp 363 913 455
+ 352 866
= 915 356
+ 365 872
= 917 368
+ 51 872
+ 684 919
= 920 464
imp 918 921
imp 614 922
+ 382 881
= 924 8
+ 51 881
+ 692 926
= 927 634
imp 925 928
imp 614 929
all 930
+ 399 891
= 932 8
+ 51 891
+ 701 934
= 935 217
imp 933 936
imp 639 937
all 938
all 939
+ 709 493
= 941 217
imp 491 942
imp 639 943
all 944
all 945
all 946
spec 671 352 672
spec 947 866 948
spec 940 1 949
spec 931 356 950
spec 923 8 951
mp 614 952 678
+ 55 1
+ 532 954
= 955 533
imp 460 956
imp 363 957
= 955 392
imp 728 959
imp 363 960
all 961
= 955 217
imp 728 963
imp 397 964
all 965
all 966
spec 557 1 558
spec 967 54 968
spec 962 54 969
spec 958 20 970
mp 363 971 455
mp 460 972 528
mp 916 953 973
mp 871 914 974
= 28 868
= 119 0
= 864 758
imp 977 978
imp 757 979
= 117 0
+ 54 117
= 982 11
imp 981 983
imp 762 984
all 985
spec 772 28 773
spec 986 606 987
spec 980 868 988
mp 755 989 809
+ 51 867
+ 355 607
+ 55 992
+ 991 993
+ 867 992
= 995 867
+ 199 616
+ 873 997
= 998 873
+ 51 873
+ 55 997
+ 1000 1001
= 1002 876
imp 999 1003
imp 363 1004
+ 364 627
+ 882 1006
= 1007 8
+ 51 882
+ 55 1006
+ 1009 1010
= 1011 392
imp 1008 1012
imp 363 1013
all 1014
+ 381 641
+ 892 1016
= 1017 8
+ 51 892
+ 55 1016
+ 1019 1020
= 1021 217
imp 1018 1022
imp 397 1023
all 1024
all 1025
* 54 206
+ 1027 1
+ 398 1028
+ 1029 96
= 1030 8
+ 51 1029
+ 1032 420
= 1033 217
imp 1031 1034
imp 397 1035
all 1036
all 1037
all 1038
spec 436 867 449
spec 1039 992 1040
spec 1026 54 1041
spec 1015 867 1042
spec 1005 0 1043
mp 363 1044 455
+ 866 607
= 1046 866
+ 872 616
= 1048 872
+ 51 616
+ 919 1050
= 1051 919
imp 1049 1052
imp 614 1053
+ 881 627
= 1055 8
+ 51 627
+ 926 1057
= 1058 634
imp 1056 1059
imp 614 1060
all 1061
+ 891 641
= 1063 8
+ 51 641
+ 934 1065
= 1066 217
imp 1064 1067
imp 639 1068
all 1069
all 1070
+ 1028 96
= 1072 8
+ 51 1028
+ 1074 493
= 1075 217
imp 1073 1076
imp 639 1077
all 1078
all 1079
all 1080
spec 671 866 672
spec 1081 607 1082
spec 1071 1 1083
spec 1062 866 1084
spec 1054 8 1085
mp 614 1086 678
+ 954 723
= 1088 954
imp 614 1089
imp 460 1090
= 613 8
= 1088 392
imp 1092 1093
imp 460 1094
all 1095
= 1088 217
imp 1092 1097
imp 479 1098
all 1099
all 1100
+ 1 96
= 1102 8
+ 954 493
= 1104 217
imp 1103 1105
imp 479 1106
all 1107
all 1108
all 1109
spec 509 1 522
spec 1110 1 1111
spec 1101 54 1112
spec 1096 1 1113
spec 1091 20 1114
mp 460 1115 528
mp 614 1116 678
mp 1047 1087 1117
mp 996 1045 1118
= 0 993
= 20 991
+ 355 873
= 96 1122
+ 1122 0
= 119 1124
imp 88 1125
imp 1123 1126
= 111 8
= 117 11
imp 187 1129
imp 1128 1130
all 1131
= 207 8
+ 207 20
= 1134 11
imp 187 1135
imp 1133 1136
all 1137
all 1138
spec 194 20 234
spec 1139 0 1140
spec 1132 991 1141
spec 1127 993 1142
= 0 1122
= 1122 0
+ 1 20
spec 6 20 234
+ 1 867
+ 1 873
= 1149 5
= 873 0
+ 1 866
+ 1 872
= 1153 5
= 872 0
+ 20 1
add0 20
law 1157
= 872 2
spec 56 20 234
refl 866
law 1161
subst 1159 345 20 1160 1162
subst 1155 1156 20 1158 1163
refl 1152
law 1165
subst 1154 866 20 1164 1166
+ 0 872
= 873 1168
spec 52 8 234
refl 867
law 1171
subst 1169 355 1 1170 1172
subst 1151 1152 1146 1167 1173
subst 1151 1146 20 1147 1174
refl 1148
law 1176
subst 1150 867 20 1175 1177
+ 0 873
= 1122 1179
refl 991
law 1181
subst 1180 51 1 851 1182
subst 1145 1148 1146 1178 1183
subst 1145 1146 20 1147 1184
subst 1144 991 20 1185 1182
mp 1121 1143 1186
+ 344 997
= 0 1188
= 1188 0
add0 0
law 1191
+ 0 992
+ 8 997
= 1194 11
= 997 0
+ 1 607
+ 1 616
= 1198 5
refl 1197
law 1200
subst 1199 607 1 834 1201
= 997 838
refl 992
law 1204
subst 1203 355 1 1170 1205
subst 1196 1197 613 1202 1206
subst 1196 613 1 828 1207
refl 1193
law 1209
subst 1195 992 1 1208 1210
+ 0 997
= 1188 1212
spec 56 0 234
refl 993
law 1215
subst 1213 55 0 1214 1216
subst 1190 1193 2 1211 1217
subst 1190 2 0 1192 1218
subst 1189 993 0 1219 1216
mp 1120 1187 1220
subst 977 994 868 1119 1221
mp 976 990 1222
subst 865 869 358 975 1223
spec 197 28 234
subst 580 863 358 1224 1225
mp 576 862 1226
subst 351 359 349 575 1227
refl 334
law 1229
subst 350 334 349 1228 1230
+ 51 348
+ 1232 993
+ 348 992
= 1234 348
+ 372 997
= 1236 372
+ 51 372
+ 1238 1001
= 1239 377
imp 1237 1240
imp 363 1241
+ 384 346
+ 367 1243
+ 1244 1006
= 1245 8
+ 51 1244
+ 1247 1010
= 1248 392
imp 1246 1249
imp 363 1250
all 1251
+ 401 346
+ 384 1253
+ 1254 1016
= 1255 8
+ 51 1254
+ 1257 1020
= 1258 217
imp 1256 1259
imp 397 1260
all 1261
all 1262
+ 1027 346
+ 401 1264
+ 1265 96
= 1266 8
+ 51 1265
+ 1268 420
= 1269 217
imp 1267 1270
imp 397 1271
all 1272
all 1273
all 1274
spec 436 348 449
spec 1275 992 1276
spec 1263 54 1277
spec 1252 348 1278
spec 1242 0 1279
mp 363 1280 455
+ 347 607
= 1282 347
+ 371 616
= 1284 371
+ 466 1050
= 1286 466
imp 1285 1287
imp 460 1288
+ 1243 627
= 1290 8
+ 55 1243
+ 1292 1057
= 1293 392
imp 1291 1294
imp 460 1295
all 1296
+ 1253 641
= 1298 8
+ 55 1253
+ 1300 1065
= 1301 217
imp 1299 1302
imp 479 1303
all 1304
all 1305
+ 1264 96
= 1307 8
+ 55 1264
+ 1309 493
= 1310 217
imp 1308 1311
imp 479 1312
all 1313
all 1314
all 1315
spec 509 347 522
spec 1316 607 1317
spec 1306 54 1318
spec 1297 347 1319
spec 1289 8 1320
mp 460 1321 528
+ 346 1
= 1323 346
+ 535 723
= 1325 535
imp 1324 1326
imp 460 1327
= 1323 8
= 1325 392
imp 1329 1330
imp 460 1331
all 1332
= 1325 217
imp 1329 1334
imp 479 1335
all 1336
all 1337
+ 346 96
= 1339 8
+ 535 493
= 1341 217
imp 1340 1342
imp 479 1343
all 1344
all 1345
all 1346
spec 509 346 522
spec 1347 1 1348
spec 1338 54 1349
spec 1333 346 1350
spec 1328 20 1351
mp 460 1352 528
spec 3 346 234
mp 1324 1353 1354
mp 1283 1322 1355
mp 1235 1281 1356
= 335 1232
+ 355 372
= 281 1359
+ 1359 0
= 342 1361
imp 88 1362
imp 1360 1363
= 300 8
+ 300 20
= 1366 11
imp 187 1367
imp 1365 1368
all 1369
= 320 8
+ 320 20
= 1372 11
imp 187 1373
imp 1371 1374
all 1375
all 1376
spec 194 335 234
spec 1377 0 1378
spec 1370 1232 1379
spec 1364 993 1380
= 281 0
+ 54 287
+ 54 280
= 1384 0
+ 344 356
+ 51 1386
+ 606 1387
+ 605 1386
= 1389 348
+ 345 368
+ 615 1391
= 1392 372
+ 51 1391
+ 620 1394
= 1395 1238
imp 1393 1396
imp 614 1397
+ 367 385
+ 626 1399
= 1400 8
+ 51 1399
+ 631 1402
= 1403 634
imp 1401 1404
imp 614 1405
all 1406
+ 384 402
+ 640 1408
= 1409 8
+ 51 1408
+ 645 1411
= 1412 217
imp 1410 1413
imp 639 1414
all 1415
all 1416
spec 663 1386 673
spec 1417 1 1418
spec 1407 348 1419
spec 1398 0 1420
mp 614 1421 678
+ 55 368
+ 684 1423
= 1424 466
imp 462 1425
imp 363 1426
+ 55 385
+ 692 1428
= 1429 392
imp 471 1430
imp 363 1431
all 1432
+ 55 402
+ 701 1434
= 1435 217
imp 481 1436
imp 397 1437
all 1438
all 1439
spec 716 356 717
spec 1440 54 1441
spec 1433 347 1442
spec 1427 8 1443
mp 363 1444 455
mp 458 1445 573
mp 1390 1422 1446
= 287 1387
= 280 0
= 1384 758
imp 1449 1450
imp 757 1451
= 299 0
+ 54 299
= 1454 11
imp 1453 1455
imp 762 1456
all 1457
spec 772 287 773
spec 1458 606 1459
spec 1452 1387 1460
mp 755 1461 809
+ 991 354
+ 867 353
= 1464 1386
+ 873 366
= 1466 1391
+ 1000 374
= 1468 1394
imp 1467 1469
imp 614 1470
+ 882 383
= 1472 8
+ 1009 389
= 1474 634
imp 1473 1475
imp 614 1476
all 1477
+ 892 400
= 1479 8
+ 1019 406
= 1481 217
imp 1480 1482
imp 639 1483
all 1484
all 1485
+ 1032 493
= 1487 217
imp 1031 1488
imp 639 1489
all 1490
all 1491
all 1492
spec 671 867 672
spec 1493 353 1494
spec 1486 1 1495
spec 1478 1386 1496
spec 1471 0 1497
mp 614 1498 678
+ 866 352
= 1500 356
+ 872 365
= 1502 368
+ 919 463
= 1504 1423
imp 1503 1505
imp 363 1506
+ 881 382
= 1508 8
+ 926 472
= 1510 392
imp 1509 1511
imp 363 1512
all 1513
+ 891 399
= 1515 8
+ 934 482
= 1517 217
imp 1516 1518
imp 397 1519
all 1520
all 1521
+ 1074 420
= 1523 217
imp 1073 1524
imp 397 1525
all 1526
all 1527
all 1528
spec 436 866 449
spec 1529 352 1530
spec 1522 54 1531
spec 1514 356 1532
spec 1507 8 1533
mp 363 1534 455
+ 954 532
= 1536 533
imp 363 1537
imp 460 1538
= 362 8
= 1536 392
imp 1540 1541
imp 460 1542
all 1543
= 1536 217
imp 1540 1545
imp 479 1546
all 1547
all 1548
spec 1110 54 1111
spec 1549 54 1550
spec 1544 54 1551
spec 1539 20 1552
mp 460 1553 528
mp 363 1554 455
mp 1501 1535 1555
mp 1465 1499 1556
= 280 1124
imp 254 1558
imp 1123 1559
= 244 0
= 299 11
imp 1561 1562
imp 1128 1563
all 1564
spec 1139 9 1140
spec 1565 991 1566
spec 1560 354 1567
mp 1121 1568 1186
mp 577 1569 861
subst 1449 1463 1387 1557 1570
mp 1448 1462 1571
subst 1385 1388 1232 1447 1572
spec 197 287 234
subst 1382 1383 1232 1573 1574
mp 1358 1381 1575
mp 1120 1576 1220
subst 343 1233 349 1357 1577
subst 343 349 334 1231 1578
mp 340 341 1579
intro 1580
mp 298 338 1581
= 131 96
imp 1583 83
all 1584
imp 1585 83
= 245 111
imp 1587 83
all 1588
imp 1589 83
+ 111 8
= 307 1591
imp 1592 83
all 1593
imp 1594 83
imp 271 1595
imp 1590 1596
+ 318 0
= 1598 207
imp 1599 83
all 1600
imp 1601 83
+ 592 0
+ 207 8
= 1603 1604
imp 1605 83
all 1606
imp 1607 83
imp 92 1608
imp 1602 1609
all 1610
s 207
+ 1612 0
= 1613 96
imp 1614 83
all 1615
imp 1616 83
+ 1612 20
+ 1618 0
= 1619 119
imp 1620 83
all 1621
imp 1622 83
imp 92 1623
imp 1617 1624
all 1625
all 1626
spec 128 9 234
spec 1627 20 1628
spec 1611 333 1629
spec 1597 9 1630
imp 254 249
spec 94 9 234
spec 1632 20 1633
mp 228 1634 234
mp 1586 1631 1635
mp 264 1636 234
mp 294 1582 1637
mp 286 288 1638
intro 1639
mp 265 279 1640
mp 243 258 1641
s 130
+ 1643 0
= 1644 119
imp 1645 83
all 1646
imp 1647 83
imp 1648 83
s 244
+ 1650 0
= 1651 8
imp 1652 83
all 1653
imp 1654 83
imp 1655 83
imp 1656 253
spec 184 9 234
spec 1657 28 1658
+ 1 130
+ 1660 119
s 1661
+ 1662 0
= 1663 1661
imp 1664 83
all 1665
imp 1666 83
+ 1 9
+ 1668 28
spec 143 1669 234
+ 8 96
+ 1671 1643
+ 1672 0
= 1673 1661
imp 1674 83
all 1675
imp 1676 83
= 1663 1672
imp 1678 83
all 1679
imp 1680 83
+ 1 244
+ 1682 117
s 1683
+ 1684 0
+ 20 111
+ 1686 1650
= 1685 1687
imp 1688 83
all 1689
imp 1690 83
+ 1687 0
= 1692 8
imp 1693 83
all 1694
imp 1695 83
= 1685 8
imp 1697 83
all 1698
imp 1699 83
imp 1696 1700
imp 1691 1701
+ 1 318
+ 207 96
+ 1703 1704
s 1705
+ 1706 0
= 1707 20
imp 1708 83
all 1709
imp 1710 83
= 1707 8
imp 1712 83
all 1713
imp 1714 83
imp 92 1715
imp 1711 1716
all 1717
s 9
+ 45 1719
s 1669
spec 109 1721 234
spec 1718 1720 1722
spec 1702 1669 1723
+ 1721 1
= 1725 1720
spec 1679 1 234
+ 1662 1
= 1728 0
= 0 1672
= 1672 0
+ 199 346
+ 344 1732
+ 51 1733
+ 868 1734
+ 867 1733
= 1736 348
+ 364 346
+ 345 1738
+ 873 1739
= 1740 372
+ 51 1739
+ 876 1742
= 1743 377
imp 1741 1744
imp 460 1745
+ 381 346
+ 367 1747
+ 882 1748
= 1749 8
+ 51 1748
+ 885 1751
= 1752 392
imp 1750 1753
imp 460 1754
all 1755
+ 398 346
+ 384 1757
+ 892 1758
= 1759 8
+ 51 1758
+ 895 1761
= 1762 217
imp 1760 1763
imp 479 1764
all 1765
all 1766
+ 55 1029
+ 1768 493
= 1769 217
imp 1031 1770
imp 479 1771
all 1772
all 1773
all 1774
spec 509 867 522
spec 1775 1733 1776
spec 1767 54 1777
spec 1756 348 1778
spec 1746 0 1779
mp 460 1780 528
+ 866 1732
= 1782 347
+ 872 1738
= 1784 371
+ 55 1738
+ 919 1786
= 1787 466
imp 1785 1788
imp 363 1789
+ 881 1747
= 1791 8
+ 55 1747
+ 926 1793
= 1794 392
imp 1792 1795
imp 363 1796
all 1797
+ 891 1757
= 1799 8
+ 55 1757
+ 934 1801
= 1802 217
imp 1800 1803
imp 397 1804
all 1805
all 1806
spec 1529 1732 1530
spec 1807 54 1808
spec 1798 347 1809
spec 1790 8 1810
mp 363 1811 455
+ 1 346
= 1813 346
+ 51 346
+ 954 1815
= 1816 535
imp 1814 1817
imp 460 1818
= 1813 8
= 1816 392
imp 1820 1821
imp 460 1822
all 1823
= 1816 217
imp 1820 1825
imp 479 1826
all 1827
all 1828
spec 1110 346 1111
spec 1829 54 1830
spec 1824 346 1831
spec 1819 20 1832
mp 460 1833 528
spec 6 346 234
mp 1814 1834 1835
mp 1783 1812 1836
mp 1737 1781 1837
= 1719 1734
= 45 868
+ 344 873
= 1671 1841
= 1643 0
+ 1841 0
= 1672 1844
imp 1843 1845
imp 1842 1846
= 1686 8
= 1650 0
= 1687 11
imp 1849 1850
imp 1848 1851
all 1852
+ 96 207
= 1854 8
+ 1854 20
= 1856 11
imp 187 1857
imp 1855 1858
all 1859
all 1860
spec 194 45 234
spec 1861 1719 1862
spec 1853 868 1863
spec 1847 1734 1864
= 1671 0
+ 993 991
+ 992 867
= 1868 867
+ 997 873
= 1870 873
+ 1001 1000
= 1872 876
imp 1871 1873
imp 460 1874
+ 1006 882
= 1876 8
+ 1010 1009
= 1878 392
imp 1877 1879
imp 460 1880
all 1881
+ 1016 892
= 1883 8
+ 1020 1019
= 1885 217
imp 1884 1886
imp 479 1887
all 1888
all 1889
+ 414 1
+ 398 1891
+ 1892 96
= 1893 8
+ 55 1892
+ 1895 493
= 1896 217
imp 1894 1897
imp 479 1898
all 1899
all 1900
all 1901
spec 509 992 522
spec 1902 867 1903
spec 1890 54 1904
spec 1882 867 1905
spec 1875 0 1906
mp 460 1907 528
+ 607 866
= 1909 866
+ 616 872
= 1911 872
+ 1050 919
= 1913 919
imp 1912 1914
imp 614 1915
+ 627 881
= 1917 8
+ 1057 926
= 1919 634
imp 1918 1920
imp 614 1921
all 1922
+ 641 891
= 1924 8
+ 1065 934
= 1926 217
imp 1925 1927
imp 639 1928
all 1929
all 1930
+ 1891 96
= 1932 8
+ 51 1891
+ 1934 493
= 1935 217
imp 1933 1936
imp 639 1937
all 1938
all 1939
all 1940
spec 671 607 672
spec 1941 866 1942
spec 1931 1 1943
spec 1923 866 1944
spec 1916 8 1945
mp 614 1946 678
+ 723 954
= 1948 954
imp 614 1949
imp 363 1950
= 1948 392
imp 1092 1952
imp 363 1953
all 1954
= 1948 217
imp 1092 1956
imp 397 1957
all 1958
all 1959
+ 723 420
= 1961 217
imp 1103 1962
imp 397 1963
all 1964
all 1965
all 1966
spec 436 1 449
spec 1967 1 1968
spec 1960 54 1969
spec 1955 1 1970
spec 1951 20 1971
mp 363 1972 455
mp 614 1973 678
mp 1910 1947 1974
mp 1869 1908 1975
= 8 1188
+ 1188 0
= 1671 1978
imp 763 1979
imp 1977 1980
= 111 0
= 1686 11
imp 1982 1983
imp 40 1984
all 1985
spec 194 0 234
spec 193 20 1987
spec 1986 993 1988
spec 1981 991 1989
mp 1120 1990 1220
mp 1121 1991 1186
subst 1866 1867 868 1976 1992
mp 1840 1865 1993
+ 54 9
+ 54 130
= 1996 0
+ 606 354
+ 605 353
= 1999 1733
+ 615 366
= 2001 1739
+ 620 374
= 2003 1742
imp 2002 2004
imp 614 2005
+ 626 383
= 2007 8
+ 631 389
= 2009 634
imp 2008 2010
imp 614 2011
all 2012
+ 640 400
= 2014 8
+ 645 406
= 2016 217
imp 2015 2017
imp 639 2018
all 2019
all 2020
spec 663 353 673
spec 2021 1 2022
spec 2013 1733 2023
spec 2006 0 2024
mp 614 2025 678
+ 352 352
= 2027 1732
+ 365 365
= 2029 1738
+ 684 463
= 2031 1786
imp 2030 2032
imp 363 2033
+ 382 382
= 2035 8
+ 692 472
= 2037 392
imp 2036 2038
imp 363 2039
all 2040
+ 399 399
= 2042 8
+ 701 482
= 2044 217
imp 2043 2045
imp 397 2046
all 2047
all 2048
spec 716 352 717
spec 2049 54 2050
spec 2041 1732 2051
spec 2034 8 2052
mp 363 2053 455
+ 532 532
= 2055 1815
imp 531 2056
imp 614 2057
= 2055 634
imp 539 2059
imp 614 2060
all 2061
= 2055 217
imp 539 2063
imp 639 2064
all 2065
all 2066
spec 744 54 745
spec 2067 1 2068
spec 2062 346 2069
spec 2058 20 2070
mp 614 2071 678
mp 531 2072 572
mp 2028 2054 2073
mp 2000 2026 2074
= 1996 758
imp 254 2076
imp 757 2077
+ 54 244
= 2079 11
imp 1561 2080
imp 762 2081
all 2082
spec 772 9 773
spec 2083 606 2084
spec 2078 354 2085
mp 755 2086 809
mp 577 2087 861
subst 1997 1998 1734 2075 2088
spec 197 9 234
subst 1843 1995 1734 2089 2090
mp 1839 1994 2091
subst 1731 1735 349 1838 2092
refl 1720
law 2094
subst 1730 1720 349 2093 2095
+ 51 992
+ 349 2097
+ 51 997
+ 377 2099
= 2100 377
imp 1237 2101
imp 460 2102
+ 55 1244
+ 51 1006
+ 2104 2105
= 2106 392
imp 1246 2107
imp 460 2108
all 2109
+ 55 1254
+ 51 1016
+ 2111 2112
= 2113 217
imp 1256 2114
imp 479 2115
all 2116
all 2117
+ 55 1265
+ 2119 493
= 2120 217
imp 1267 2121
imp 479 2122
all 2123
all 2124
all 2125
spec 509 348 522
spec 2126 992 2127
spec 2118 54 2128
spec 2110 348 2129
spec 2103 0 2130
mp 460 2131 528
mp 1235 2132 1356
= 1 2097
= 1721 349
+ 344 372
= 1662 2136
= 1 0
+ 2136 0
= 1728 2139
imp 2138 2140
imp 2137 2141
= 1684 8
+ 1684 1
= 2144 11
imp 2138 2145
imp 2143 2146
all 2147
= 1706 8
+ 1706 20
= 2150 11
imp 187 2151
imp 2149 2152
all 2153
all 2154
spec 194 1721 234
spec 2155 1 2156
spec 2148 349 2157
spec 2142 2097 2158
= 1662 0
+ 54 1669
+ 54 1661
= 2162 0
+ 55 1386
+ 606 2164
+ 55 1391
+ 620 2166
= 2167 377
imp 1393 2168
imp 363 2169
+ 55 1399
+ 631 2171
= 2172 392
imp 1401 2173
imp 363 2174
all 2175
+ 55 1408
+ 645 2177
= 2178 217
imp 1410 2179
imp 397 2180
all 2181
all 2182
spec 908 1386 909
spec 2183 54 2184
spec 2176 348 2185
spec 2170 0 2186
mp 363 2187 455
mp 1390 2188 1446
= 1669 2164
= 1661 0
= 2162 758
imp 2191 2192
imp 757 2193
= 1683 0
+ 54 1683
= 2196 11
imp 2195 2197
imp 762 2198
all 2199
spec 772 1669 773
spec 2200 606 2201
spec 2194 2164 2202
mp 755 2203 809
+ 354 868
+ 353 867
= 2206 1386
+ 366 873
= 2208 1391
+ 374 876
= 2210 2166
imp 2209 2211
imp 363 2212
+ 383 882
= 2214 8
+ 389 885
= 2216 392
imp 2215 2217
imp 363 2218
all 2219
+ 400 892
= 2221 8
+ 406 895
= 2223 217
imp 2222 2224
imp 397 2225
all 2226
all 2227
spec 427 867 450
spec 2228 54 2229
spec 2220 1386 2230
spec 2213 0 2231
mp 363 2232 455
+ 463 919
= 2234 1423
imp 918 2235
imp 460 2236
+ 472 926
= 2238 392
imp 925 2239
imp 460 2240
all 2241
+ 482 934
= 2243 217
imp 933 2244
imp 479 2245
all 2246
all 2247
spec 500 866 523
spec 2248 54 2249
spec 2242 356 2250
spec 2237 8 2251
mp 460 2252 528
mp 916 2253 973
mp 2207 2233 2254
= 1668 354
= 1660 578
= 1661 581
imp 977 2258
imp 2257 2259
= 1682 8
= 1683 11
imp 981 2262
imp 2261 2263
all 2264
= 1703 8
+ 1703 20
= 2267 11
imp 187 2268
imp 2266 2269
all 2270
all 2271
spec 194 1668 234
spec 2272 28 2273
spec 2265 354 2274
spec 2260 868 2275
= 1660 0
+ 2097 354
+ 992 353
= 2279 353
+ 997 366
= 2281 366
+ 2099 374
= 2283 374
imp 2282 2284
imp 614 2285
+ 1006 383
= 2287 8
+ 2105 389
= 2289 634
imp 2288 2290
imp 614 2291
all 2292
+ 1016 400
= 2294 8
+ 2112 406
= 2296 217
imp 2295 2297
imp 639 2298
all 2299
all 2300
+ 51 1892
+ 2302 493
= 2303 217
imp 1894 2304
imp 639 2305
all 2306
all 2307
all 2308
spec 671 992 672
spec 2309 353 2310
spec 2301 1 2311
spec 2293 353 2312
spec 2286 0 2313
mp 614 2314 678
+ 607 352
= 2316 352
+ 616 365
= 2318 365
+ 1050 463
= 2320 463
imp 2319 2321
imp 363 2322
+ 627 382
= 2324 8
+ 1057 472
= 2326 392
imp 2325 2327
imp 363 2328
all 2329
+ 641 399
= 2331 8
+ 1065 482
= 2333 217
imp 2332 2334
imp 397 2335
all 2336
all 2337
+ 1934 420
= 2339 217
imp 1933 2340
imp 397 2341
all 2342
all 2343
all 2344
spec 436 607 449
spec 2345 352 2346
spec 2338 54 2347
spec 2330 352 2348
spec 2323 8 2349
mp 363 2350 455
+ 723 532
= 2352 532
imp 363 2353
imp 614 2354
= 2352 634
imp 1540 2356
imp 614 2357
all 2358
= 2352 217
imp 1540 2360
imp 639 2361
all 2362
all 2363
+ 723 493
= 2365 217
imp 1103 2366
imp 639 2367
all 2368
all 2369
all 2370
spec 671 1 672
spec 2371 54 2372
spec 2364 1 2373
spec 2359 54 2374
spec 2355 20 2375
mp 614 2376 678
mp 363 2377 455
mp 2317 2351 2378
mp 2280 2315 2379
+ 355 997
= 1 2381
+ 2381 0
= 1660 2383
imp 254 2384
imp 2382 2385
= 1 8
= 1682 11
imp 1561 2388
imp 2387 2389
all 2390
= 1146 11
imp 187 2392
imp 2387 2393
all 2394
all 2395
spec 194 1 234
spec 2396 9 2397
spec 2391 2097 2398
spec 2386 354 2399
= 1 992
= 1 779
imp 2138 2402
spec 203 1 782
spec 2403 992 2404
= 1 607
= 1 200
imp 2138 2407
spec 791 1 792
spec 2408 607 2409
= 1 1
= 1 788
imp 2138 2412
spec 801 1 802
spec 2413 1 2414
refl 1
law 2416
mp 2411 2415 2417
mp 2406 2410 2418
mp 2401 2405 2419
mp 2134 2400 2420
mp 577 2421 861
subst 2277 2278 354 2380 2422
mp 2256 2276 2423
mp 976 2424 1222
subst 2191 2205 2164 2255 2425
mp 2190 2204 2426
subst 2163 2165 349 2189 2427
spec 197 1669 234
subst 2160 2161 349 2428 2429
mp 2135 2159 2430
mp 2134 2431 2420
subst 1729 2098 349 2133 2432
subst 1729 349 1720 2096 2433
mp 1726 1727 2434
intro 2435
mp 1681 1724 2436
+ 1671 0
= 2438 1660
imp 2439 83
all 2440
imp 2441 83
+ 1686 0
= 2443 1682
imp 2444 83
all 2445
imp 2446 83
+ 1682 8
= 1692 2448
imp 2449 83
all 2450
imp 2451 83
imp 1655 2452
imp 2447 2453
+ 1854 0
= 2455 1703
imp 2456 83
all 2457
imp 2458 83
+ 1856 0
+ 1703 8
= 2460 2461
imp 2462 83
all 2463
imp 2464 83
imp 92 2465
imp 2459 2466
all 2467
+ 111 206
+ 2469 0
= 2470 96
imp 2471 83
all 2472
imp 2473 83
+ 2469 20
+ 2475 0
= 2476 119
imp 2477 83
all 2478
imp 2479 83
imp 92 2480
imp 2474 2481
all 2482
all 2483
spec 128 45 234
spec 2484 1668 2485
spec 2468 1719 2486
spec 2454 28 2487
= 97 130
imp 2489 83
all 2490
imp 2491 83
= 11 1
imp 2493 83
all 2494
imp 2495 83
= 28 1
imp 2497 83
all 2498
imp 2499 83
= 112 8
imp 2501 83
all 2502
imp 2503 83
= 2443 814
imp 2505 83
all 2506
imp 2507 83
imp 2504 2508
imp 2500 2509
= 97 1
imp 2511 83
all 2512
imp 2513 83
+ 188 0
= 2515 814
imp 2516 83
all 2517
imp 2518 83
imp 92 2519
imp 2514 2520
all 2521
spec 128 0 234
spec 127 1 2523
spec 2522 20 2524
spec 2510 9 2525
spec 94 0 234
spec 93 1 2527
mp 145 2528 234
mp 2496 2526 2529
= 20 9
imp 763 2504
spec 94 20 234
spec 2532 9 2533
= 0 130
refl 9
law 2536
subst 2535 9 20 234 2537
mp 2531 2534 2538
mp 2492 2530 2539
mp 2442 2488 2540
mp 1648 2541 234
mp 1677 2437 2542
mp 1667 1670 2543
intro 2544
mp 1649 1659 2545
mp 239 1642 2546
intro 2547
mp 233 234 2548
intro 2537
mp 231 2549 2550
intro 2551
intro 2552
gen 2553
gen 2554
gen 2555
intro 2556
v n7
* 2558 8
+ 2559 207
* 206 8
+ 2561 111
+ 2560 2562
= 2563 0
* 208 0
+ 2565 210
+ 2558 206
* 2567 8
+ 207 111
+ 2568 2569
= 2570 0
+ 70 210
* 96 8
+ 2573 2569
+ 2573 0
= 2574 2575
refl 2572
law 2577
subst 2576 210 8 234 2578
+ 64 2569
= 2570 2580
refl 2566
law 2582
subst 2581 208 20 234 2583
subst 2571 2572 217 2579 2584
* 0 207
* 0 206
+ 96 111
+ 2587 2588
+ 2586 2589
= 0 2570
+ 2586 2587
+ 2592 2588
* 8 206
* 8 2558
+ 2594 2595
+ 2596 0
+ 2595 0
+ 2594 2598
= 2597 2599
* 20 2558
+ 2601 8
+ 2602 0
+ 2601 11
= 2603 2604
all 2605
spec 26 2586 234
spec 2606 2587 2607
spec 2600 2588 2608
+ 2592 210
+ 2596 2569
= 2611 2597
+ 207 0
+ 0 207
= 2613 2614
spec 18 111 234
spec 2615 96 2616
refl 2610
law 2618
subst 2612 210 2588 2617 2619
+ 0 2569
= 2570 2621
= 2568 0
+ 207 206
* 2624 0
+ 206 2558
* 2626 8
= 2627 0
+ 214 212
+ 2561 2559
= 2630 0
+ 2586 212
+ 2594 2559
+ 2594 0
= 2633 2634
* 2558 0
* 0 2558
= 2636 2637
spec 66 206 234
spec 2638 0 2639
refl 2632
law 2641
subst 2635 212 2587 2640 2642
+ 0 2559
= 2630 2644
= 212 2587
spec 66 207 234
spec 2646 0 2647
refl 2629
law 2649
subst 2645 214 2586 2648 2650
subst 2631 2632 2592 2643 2651
* 2626 0
+ 212 2636
= 2653 2654
+ 2558 8
* 2656 0
+ 2636 59
= 2657 2658
all 2659
spec 80 207 234
spec 2660 206 2661
spec 2655 0 2662
subst 2628 2629 2592 2652 2663
= 2568 64
+ 2558 0
+ 0 2558
= 2666 2667
spec 18 206 234
spec 2668 207 2669
refl 2565
law 2671
subst 2665 208 2624 2670 2672
subst 2623 2625 2592 2664 2673
subst 2622 2565 2592 2674 2583
subst 2571 2610 2593 2620 2675
subst 2571 2593 2590 2609 2676
subst 2591 2566 2590 2677 2583
+ 2587 111
+ 2586 96
+ 2679 2680
+ 2595 207
+ 2594 111
+ 2682 2683
= 2684 0
+ 2586 2588
+ 2587 2686
+ 2595 2634
= 2688 2599
v n8
* 20 2690
+ 2691 11
+ 2691 0
+ 8 2693
= 2692 2694
all 2695
spec 37 2587 234
spec 2696 2586 2697
spec 2689 2588 2698
+ 111 2680
+ 2587 2700
+ 207 2683
+ 2595 2702
= 2703 2598
= 2702 0
+ 2586 210
+ 2594 2569
= 2707 2634
refl 2706
law 2709
subst 2708 210 2588 2617 2710
+ 207 2634
+ 2594 2613
= 2712 2713
+ 206 11
+ 206 0
+ 8 2716
= 2715 2717
all 2718
spec 37 111 234
spec 2719 2586 2720
spec 2714 96 2721
subst 2705 2706 2686 2711 2722
refl 2701
law 2724
subst 2704 2700 2686 2723 2725
+ 2682 0
+ 2595 2613
= 2727 2728
+ 2691 8
+ 2730 0
= 2731 2692
all 2732
spec 26 2587 234
spec 2733 111 2734
spec 2729 2680 2735
subst 2685 2701 2687 2726 2736
subst 2685 2687 2590 2699 2737
+ 2679 215
+ 2682 2562
= 2740 2727
+ 0 111
= 2562 2742
refl 215
law 2744
subst 2743 214 2586 2648 2745
refl 2739
law 2747
subst 2741 215 2680 2746 2748
+ 0 2562
= 2563 2750
= 2560 2614
refl 213
law 2753
subst 2752 212 2587 2640 2754
refl 216
law 2756
subst 2751 213 2679 2755 2757
subst 2564 2739 2681 2749 2758
subst 2564 2681 2590 2738 2759
subst 2564 2590 2566 2678 2760
subst 2564 2566 217 2585 2761
intro 2762
intro 2763
gen 2764
gen 2765
gen 2766
gen 2767
gen 2768
gen 2769
gen 2770
mp 227 2557 2771
intro 2772
+ 364 8
= 0 2774
= 2774 0
spec 6 0 234
= 2774 16
refl 200
law 2779
subst 2778 199 1 830 2780
subst 2776 5 0 2777 2781
subst 2775 200 0 2782 2780
subst 187 0 200 2783 234
intro 2784
gen 2785
gen 2786
gen 2787
mp 205 2773 2788
intro 2789
= 9 0
+ 0 54
spec 18 0 234
spec 17 54 2793
+ 8 54
= 0 2795
= 2795 0
s 2
s 820
= 2799 147
refl 2798
law 2801
subst 2800 2 0 1192 2802
addS 0 1
law 2804
subst 2797 2798 147 2803 2805
refl 2792
law 2807
subst 2796 2792 147 2806 2808
subst 2791 2792 196 2794 2809
gen 2810
mp 198 2790 2811
intro 2812
= 210 0
+ 8 20
+ 20 96
= 2816 28
refl 2815
law 2818
subst 2817 20 0 234 2819
+ 0 96
= 210 2821
refl 188
law 2823
subst 2822 96 8 234 2824
subst 2814 2815 11 2820 2825
intro 2826
intro 2827
gen 2828
gen 2829
gen 2830
gen 2831
mp 195 2813 2832
intro 2833
imp 158 83
spec 180 0 234
spec 179 8 2836
mp 2835 2837 234
mp 166 234 2838
intro 2839
dne 2840
intro 2841
gen 2842
gen 2843
mp 185 2834 2844
intro 2845
= 0 8
imp 2847 83
spec 169 0 234
spec 168 8 2849
imp 105 83
= 11 96
imp 2852 83
all 2853
imp 2854 83
imp 2851 2855
spec 160 8 234
spec 2856 0 2857
mp 154 2858 234
mp 158 2850 2859
imp 187 105
spec 94 8 234
spec 2861 0 2862
refl 0
law 2864
subst 2847 0 8 234 2865
mp 88 2863 2866
mp 92 234 2867
intro 2868
mp 2848 2860 2869
intro 2870
gen 2871
gen 2872
mp 181 2846 2873
intro 2874
= 131 20
imp 2876 83
all 2877
imp 2878 83
spec 143 8 234
= 245 20
imp 2881 83
all 2882
imp 2883 83
imp 92 249
imp 2884 2885
= 1598 20
imp 2887 83
all 2888
imp 2889 83
= 1598 8
imp 2891 83
all 2892
imp 2893 83
imp 92 2894
imp 2890 2895
all 2896
spec 109 9 234
spec 2897 0 2898
spec 2886 8 2899
imp 187 83
imp 2901 249
imp 105 2902
spec 169 8 234
spec 2903 0 2904
mp 92 2905 234
mp 162 2906 234
mp 166 2900 2907
mp 158 2908 234
mp 2879 2880 2909
intro 2910
dne 2911
intro 2912
intro 2913
gen 2914
gen 2915
mp 174 2875 2916
intro 2917
spec 152 0 234
mp 146 2919 234
= 1598 96
imp 2921 83
all 2922
imp 2923 83
spec 2922 0 234
+ 318 8
= 2926 0
= 0 96
= 0 117
refl 119
law 2930
subst 2929 119 20 234 2931
refl 20
law 2933
subst 2928 20 119 2932 2934
= 2926 112
= 0 20
refl 8
law 2938
subst 2937 8 147 234 2939
+ 54 2821
+ 96 147
+ 111 9
= 0 2943
= 2943 0
+ 96 196
+ 111 602
= 2947 0
+ 54 97
+ 54 1591
= 2950 196
= 112 2742
spec 18 96 234
spec 2952 0 2953
refl 2949
law 2955
subst 2951 97 2821 2954 2956
+ 111 196
+ 54 112
= 2958 2959
+ 207 11
+ 8 2613
= 2961 2962
all 2963
spec 37 96 234
spec 2964 54 2965
spec 2960 0 2966
subst 2948 2949 2941 2957 2967
= 2943 112
refl 2942
law 2970
subst 2969 147 196 2810 2971
subst 2945 2946 2941 2968 2972
subst 2944 2942 2941 2973 2971
+ 549 0
+ 54 111
+ 2976 8
= 2977 0
+ 2976 0
= 2979 2959
+ 602 0
+ 54 11
= 2981 2982
all 2983
spec 26 54 234
spec 2984 96 2985
spec 2980 0 2986
subst 2978 2949 2941 2957 2987
= 2926 16
= 318 0
+ 96 54
spec 2952 54 2953
+ 111 54
= 0 2993
= 2993 0
+ 96 1
s 2996
+ 111 1
s 2998
= 2999 147
add0 96
law 3001
refl 2997
law 3003
subst 3000 2996 96 3002 3004
addS 96 1
law 3006
subst 2995 2997 244 3005 3007
refl 2991
law 3009
subst 2994 2991 244 3008 3010
subst 2990 2991 549 2992 3011
refl 245
law 3013
subst 2989 244 549 3012 3014
subst 2927 2975 2941 2988 3015
subst 2927 2941 2942 2974 3016
subst 2936 147 8 2940 3017
subst 2927 119 20 2935 3018
mp 2881 2925 3019
intro 3020
mp 2924 234 3021
intro 3022
gen 3023
mp 150 2920 3024
intro 3025
dne 3026
mp 2884 234 3027
intro 3028
= 96 97
subst 2847 0 1 234 2865
= 0 2996
refl 1156
law 3033
subst 3032 1156 20 1158 3034
subst 3030 1 0 3031 3035
subst 763 28 8 234 3036
mp 40 234 3037
intro 3038
dne 3039
mp 2884 234 3040
intro 3041
mp 146 3029 3042
intro 3043
dne 3044
mp 2884 234 3045
intro 3046
gen 3047
mp 91 234 3048
intro 3049
dne 3050
intro 3051
intro 3052
gen 3053
gen 3054
mp 170 2918 3055
intro 3056
= 11 130
imp 3058 83
all 3059
imp 3060 83
imp 182 3061
all 3062
imp 160 3063
all 3064
imp 86 83
imp 3066 2496
all 3067
ind 160
spec 86 0 234
mp 86 234 3070
intro 3071
dne 3072
intro 3073
gen 3074
mp 3068 3069 3075
= 28 244
imp 3077 83
all 3078
imp 3079 83
= 11 318
imp 3081 83
all 3082
imp 3083 83
spec 137 0 234
spec 136 20 3085
imp 2504 83
= 11 111
imp 3088 83
all 3089
imp 3090 83
imp 3087 3091
spec 3092 0 234
= 1598 9
imp 3094 83
all 3095
imp 3096 83
imp 2504 3097
spec 137 20 234
spec 3098 0 3099
mp 105 3100 234
subst 2894 147 8 2940 3101
mp 2884 234 3102
intro 3103
mp 2851 3093 3104
mp 2855 3086 3105
subst 3084 147 8 2940 3106
mp 3080 234 3107
intro 3108
gen 3109
mp 150 2920 3110
intro 3111
dne 3112
mp 3061 234 3113
intro 3114
spec 86 9 234
subst 253 1 0 3031 3116
mp 3061 234 3117
intro 3118
mp 146 3115 3119
intro 3120
dne 3121
intro 3122
gen 3123
intro 3124
gen 3125
mp 3065 3076 3126
mp 161 3057 3127
intro 3128
= 147 1
imp 3130 83
= 9 147
imp 3132 83
all 3133
imp 3134 83
imp 3131 3135
imp 152 3136
all 3137
imp 2411 83
= 1 147
imp 3140 83
all 3141
imp 3142 83
imp 3139 3143
ind 152
mp 2411 234 2417
intro 3146
dne 3147
intro 3148
mp 3144 3145 3149
= 147 147
spec 3133 0 234
refl 147
law 3153
mp 3151 3152 3154
intro 3155
intro 3156
intro 3157
gen 3158
mp 3138 3150 3159
mp 153 3129 3160
intro 3161
nz 0
law 3163
+ 8 147
= 3165 820
+ 0 9
= 3167 2
= 9 1
imp 3168 3169
+ 0 130
= 3171 16
= 130 8
imp 3172 3173
all 3174
spec 49 147 234
spec 3175 1 3176
spec 3170 8 3177
= 287 0
+ 130 8
= 3180 0
= 0 1156
refl 820
law 3183
subst 3182 820 8 822 3184
subst 3181 8 820 3185 234
+ 54 16
= 0 3180
+ 603 8
= 3189 0
+ 54 21
= 3191 196
= 28 45
spec 18 8 234
spec 3193 0 3194
refl 2982
law 3196
subst 3192 11 16 3195 3197
+ 603 0
= 3199 863
spec 2984 8 2985
spec 3200 0 3201
subst 3190 2982 3187 3198 3202
= 3180 16
spec 3193 54 3194
+ 20 54
= 0 3206
= 3206 0
s 1156
= 3209 147
refl 2799
law 3211
subst 3210 820 8 822 3212
addS 8 1
law 3214
subst 3208 2799 9 3213 3215
refl 2795
law 3217
subst 3207 2795 9 3216 3218
subst 254 2795 602 3205 3219
refl 10
law 3221
subst 3204 9 602 3220 3222
subst 3181 2981 3187 3203 3223
subst 3188 10 3187 3224 3222
+ 8 196
+ 20 602
= 3227 0
+ 20 196
= 3229 863
+ 96 11
+ 8 97
= 3231 3232
all 3233
spec 37 8 234
spec 3234 54 3235
spec 3230 0 3236
subst 3228 2982 3187 3198 3237
= 287 28
refl 3165
law 3240
subst 3239 147 196 2810 3241
subst 3179 3226 3187 3238 3242
subst 3179 3187 10 3225 3243
subst 3179 10 820 3186 3244
mp 3166 3178 3245
mp 3130 3164 3246
mp 83 234 3247
intro 3248
gen 3249
mp 141 234 3250
intro 3251
dne 3252
intro 3253
gen 3254
mp 144 3162 3255
intro 3256
= 245 130
imp 3258 83
all 3259
imp 3260 83
spec 3259 0 234
+ 244 8
= 3263 147
= 0 119
refl 28
law 3266
subst 3265 28 8 234 3267
subst 2937 8 28 3268 2939
= 3263 0
+ 54 45
= 0 259
+ 45 54
+ 1671 54
= 3274 0
+ 0 603
= 3226 2982
spec 37 0 234
spec 36 54 3278
spec 3277 20 3279
+ 0 3206
+ 8 2991
= 3282 11
= 97 2821
spec 18 20 234
spec 3284 54 3285
refl 3281
law 3287
subst 3283 3206 603 3286 3288
= 2438 3232
spec 26 0 234
spec 25 20 3291
spec 3290 54 3292
subst 3275 3281 3276 3289 3293
subst 3275 3276 3271 3280 3294
s 45
= 0 3274
+ 45 1
s 3298
+ 1671 1
s 3300
= 3301 147
add0 45
law 3303
refl 3299
law 3305
subst 3302 3298 45 3304 3306
addS 45 1
law 3308
subst 3275 3299 3296 3307 3309
refl 3273
law 3311
subst 3297 3273 3296 3310 3312
= 259 147
spec 3284 0 3285
refl 333
law 3316
subst 3314 28 45 3315 3317
subst 580 3296 3273 3313 3318
subst 580 3273 3271 3295 3319
subst 3272 333 3271 3320 3317
+ 549 8
= 3322 0
= 864 196
refl 863
law 3325
subst 3324 28 45 3315 3326
= 2975 2949
spec 2984 20 2985
spec 3328 0 3329
subst 3323 863 3271 3327 3330
= 3263 16
= 0 2991
= 2991 0
= 2997 147
refl 3209
law 3336
subst 3335 1156 20 1158 3337
addS 20 1
law 3339
subst 3334 3209 130 3338 3340
refl 3206
law 3342
subst 3333 3206 130 3341 3343
subst 1561 3206 603 3286 3344
refl 131
law 3346
subst 3332 130 603 3345 3347
subst 3270 3199 3271 3331 3348
subst 3270 3271 333 3321 3349
subst 3264 28 8 3269 3350
mp 132 3262 3351
intro 3352
mp 3261 234 3353
intro 3354
gen 3355
mp 91 234 3356
intro 3357
dne 3358
intro 3359
gen 3360
gen 3361
mp 138 3257 3362
intro 3363
+ 1704 0
= 3365 117
imp 3366 83
all 3367
imp 3368 83
+ 206 111
+ 3370 0
= 3371 1704
imp 3372 83
all 3373
imp 3374 83
+ 1704 11
= 3376 117
spec 3373 11 234
+ 3370 21
= 3379 2821
= 0 207
+ 206 20
= 0 3382
refl 1604
law 3384
subst 3383 1604 111 234 3385
refl 111
law 3387
subst 3381 111 1604 3386 3388
+ 3382 0
= 3379 3390
= 0 1591
refl 97
law 3393
subst 3392 97 20 234 3394
subst 2928 20 97 3395 2934
= 3379 0
+ 8 1854
+ 0 3398
+ 1604 97
+ 3382 1591
= 0 3401
= 3401 0
+ 8 207
+ 3404 2821
+ 20 206
+ 8 111
+ 3406 3407
= 3408 0
+ 0 1854
+ 8 3410
spec 3234 0 3235
spec 35 1854 3412
+ 207 2821
+ 8 3414
+ 206 3407
+ 20 3416
= 3417 28
= 3416 0
+ 0 1704
+ 8 3370
= 3421 11
+ 0 206
= 2716 3423
spec 18 207 234
spec 3424 96 3425
refl 3420
law 3427
subst 3422 1704 1854 3426 3428
+ 2558 11
+ 8 2666
= 3430 3431
all 3432
spec 37 207 234
spec 3433 0 3434
spec 2718 96 3435
subst 3419 3420 3410 3429 3436
refl 3415
law 3438
subst 3418 3414 3410 3437 3439
+ 3406 0
+ 20 2716
= 3441 3442
= 235 3231
all 3444
spec 26 8 234
spec 3445 207 3446
spec 3443 2821 3447
subst 3409 3415 3411 3440 3448
subst 3409 3411 3399 3413 3449
+ 3404 97
+ 3406 1591
= 3452 3441
refl 3451
law 3454
subst 3453 97 2821 2954 3455
+ 0 1591
= 3401 3457
spec 3424 8 3425
refl 3400
law 3460
subst 3458 1604 3404 3459 3461
subst 3403 3451 3405 3456 3462
subst 3403 3405 3399 3450 3463
subst 3402 3400 3399 3464 3461
+ 1854 16
+ 2469 2815
= 3467 0
+ 0 3404
+ 96 3469
+ 8 3406
+ 111 3471
= 3472 0
+ 96 3404
+ 0 3474
+ 111 3406
+ 8 3476
= 3477 11
+ 111 28
+ 20 112
= 3479 3480
spec 2964 8 2965
spec 3481 207 3482
refl 3475
law 3484
subst 3478 3474 3398 3483 3485
+ 111 11
+ 8 112
= 3487 3488
spec 2964 0 2965
spec 3489 3404 3490
subst 3473 3475 3399 3486 3491
+ 207 16
+ 96 3493
+ 206 2815
+ 111 3495
= 3496 112
= 3495 0
+ 0 1604
+ 8 3382
= 3500 11
refl 3499
law 3502
subst 3501 1604 3404 3459 3503
spec 2718 8 3435
subst 3498 3499 3469 3504 3505
refl 3494
law 3507
subst 3497 3493 3469 3506 3508
+ 111 2716
= 2470 3510
+ 1604 0
= 3512 2961
all 3513
spec 26 96 234
spec 3514 207 3515
spec 3511 16 3516
subst 3468 3494 3470 3509 3517
subst 3468 3470 3399 3492 3518
+ 1854 11
+ 2469 21
= 3521 2470
refl 3520
law 3523
subst 3522 11 16 3195 3524
+ 0 21
= 3379 3526
refl 3376
law 3528
subst 3527 1704 1854 3426 3529
subst 3397 3520 3466 3525 3530
subst 3397 3466 3399 3519 3531
subst 3397 3399 3400 3465 3532
subst 3391 97 20 3396 3533
subst 3380 1604 111 3389 3534
mp 3377 3378 3535
intro 3536
mp 3375 234 3537
intro 3538
gen 3539
mp 100 234 3540
intro 3541
dne 3542
mp 3369 234 3543
intro 3544
gen 3545
mp 115 234 3546
intro 3547
dne 3548
intro 3549
intro 3550
gen 3551
gen 3552
gen 3553
gen 3554
mp 129 3364 3555
intro 3556
= 112 20
imp 3558 83
all 3559
imp 3560 83
= 2613 96
imp 3562 83
all 3563
imp 3564 83
= 3487 20
spec 3563 11 234
+ 207 21
= 3568 0
= 3568 16
= 0 111
= 0 1134
refl 1591
law 3573
subst 3572 1591 96 234 3574
refl 96
law 3576
subst 3571 96 1591 3575 3577
+ 0 3407
+ 1591 0
+ 1134 8
= 0 3581
= 3581 0
+ 3407 0
+ 20 207
+ 3585 8
= 3586 0
+ 8 2742
spec 35 111 3412
+ 20 1604
= 3590 28
spec 2615 0 2616
refl 3488
law 3593
subst 3591 112 2742 3592 3594
+ 3585 0
+ 20 2613
= 3596 3597
spec 3445 111 3446
spec 3598 0 3599
subst 3587 3488 3588 3595 3600
subst 3587 3588 3579 3589 3601
= 3581 16
spec 2615 8 2616
refl 3580
law 3605
subst 3603 1591 3407 3604 3606
subst 3583 3584 3579 3602 3607
subst 3582 3580 3579 3608 3606
+ 111 16
+ 207 2815
= 3611 0
+ 8 1134
= 3613 11
refl 3457
law 3615
subst 3614 1591 3407 3604 3616
spec 2719 0 2720
spec 2963 8 3618
subst 3612 3457 3579 3617 3619
= 3568 2613
refl 3487
law 3622
subst 3621 11 16 3195 3623
subst 3569 3610 3579 3620 3624
subst 3569 3579 3580 3609 3625
subst 3570 1591 96 3578 3626
subst 3569 97 20 3396 3627
mp 3566 3567 3628
intro 3629
mp 3565 234 3630
intro 3631
gen 3632
mp 100 234 3633
intro 3634
dne 3635
mp 3561 234 3636
intro 3637
gen 3638
mp 100 234 3639
intro 3640
dne 3641
intro 3642
intro 3643
gen 3644
gen 3645
gen 3646
mp 110 3557 3647
intro 3648
= 820 0
spec 90 1 234
= 1156 0
subst 3652 8 0 234 822
mp 3650 3651 3653
intro 3654
intro 3655
gen 3656
gen 3657
mp 95 3649 3658
intro 3659
spec 84 0 234
mp 6 3661 2777
intro 3662
gen 3663
mp 87 3660 3664
intro 3665
* 188 8
= 3667 0
* 0 21
* 8 188
= 3670 0
* 0 20
+ 3672 64
* 8 96
* 8 20
+ 3674 3675
= 3676 0
+ 70 64
+ 2573 3675
= 3679 2575
spec 66 0 234
spec 65 8 3681
refl 3678
law 3683
subst 3680 64 59 3682 3684
+ 0 3675
= 3676 3686
spec 65 20 3681
refl 3673
law 3689
subst 3687 3672 70 3688 3690
subst 3677 3678 77 3685 3691
* 8 97
+ 3674 59
= 3693 3694
spec 74 0 234
spec 73 20 3696
spec 3695 8 3697
subst 3671 3673 77 3692 3698
* 188 0
* 0 188
= 3700 3701
spec 66 21 234
spec 3702 0 3703
subst 3668 3669 77 3699 3704
gen 3705
gen 3706
gen 3707
mp 81 3666 3708
intro 3709
* 20 3165
* 20 147
+ 69 3712
= 3711 3713
imp 72 3714
all 3715
* 8 2
* 8 1
+ 59 3718
= 3717 3719
ind 72
* 20 820
= 3722 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3726 3727
* 20 1
= 0 3729
mul0 8
law 3731
refl 3718
law 3733
subst 3730 3718 1 3732 3734
refl 3725
law 3736
subst 3728 1 3718 3735 3737
= 0 3726
add0 59
law 3740
subst 3739 3725 59 3741 3737
subst 3724 3725 3719 3738 3742
= 3722 70
refl 3717
law 3745
subst 3744 2 0 1192 3746
subst 3723 59 3719 3743 3747
mp 3720 3721 3748
* 96 287
= 3750 0
* 20 12
s 21
* 96 3753
= 3754 0
+ 68 20
* 96 21
+ 3757 96
= 3758 0
+ 71 20
* 96 20
+ 3761 2573
+ 3762 96
= 3763 0
+ 70 20
+ 69 3765
+ 2573 96
+ 3761 3767
+ 3761 0
= 3768 3769
* 96 9
= 0 3771
mulS 20 0
law 3773
refl 3712
law 3775
subst 3772 3712 3765 3774 3776
refl 3766
law 3778
subst 3770 3765 3712 3777 3779
+ 3762 0
+ 3761 2575
= 3781 3782
* 111 96
+ 3784 8
+ 3785 0
+ 3784 11
= 3786 3787
all 3788
spec 26 69 234
spec 3789 70 3790
spec 3783 20 3791
subst 3764 3766 3713 3780 3792
= 3758 2821
refl 3756
law 3795
subst 3794 68 71 234 3796
subst 3759 3760 3713 3793 3797
mulS 20 11
law 3799
subst 3755 3756 3713 3798 3800
* 96 0
= 3750 3802
addS 8 0
law 3804
refl 3711
law 3806
subst 3803 3165 12 3805 3807
subst 3751 3752 3713 3801 3808
intro 3809
gen 3810
mp 3716 3749 3811
gen 3812
gen 3813
mp 75 3710 3814
intro 3815
* 8 147
* 147 8
= 3817 3818
imp 65 3819
all 3820
* 0 1
= 3822 51
ind 65
= 3718 0
= 0 355
refl 51
law 3827
subst 3826 51 1 851 3828
mul0 0
law 3830
subst 3825 1 51 3829 3831
mp 3823 3824 3832
* 20 9
= 3834 0
+ 59 8
+ 69 20
= 3837 0
+ 64 8
* 9 20
= 0 3840
spec 62 0 234
spec 61 8 3842
refl 3818
law 3844
subst 3841 3818 3839 3843 3845
= 3837 45
refl 3836
law 3848
subst 3847 59 64 234 3849
subst 3838 3839 3818 3846 3850
mulS 8 0
law 3852
subst 3835 3836 3818 3851 3853
intro 3854
gen 3855
mp 3821 3833 3856
gen 3857
mp 67 3816 3858
intro 3859
* 9 147
+ 3817 147
= 3861 3862
imp 61 3863
all 3864
* 147 1
+ 3822 1
= 3866 3867
ind 61
* 9 1
= 3870 0
+ 3718 1
= 0 3872
add0 3822
law 3874
refl 3867
law 3876
subst 3873 3867 3822 3875 3877
= 0 3718
refl 3822
law 3880
subst 3879 3822 1 3831 3881
subst 2138 3822 3867 3878 3882
mul0 147
law 3884
subst 3871 1 3867 3883 3885
mp 3868 3869 3886
* 130 9
= 3888 0
+ 58 9
* 130 8
+ 3891 130
= 3892 0
+ 60 9
+ 69 8
+ 3895 130
= 3896 0
+ 60 8
s 3898
+ 3895 20
s 3900
= 3901 0
+ 3836 0
s 3903
+ 3837 8
s 3905
= 3906 0
+ 3836 147
+ 3837 9
= 3909 3167
= 0 3834
refl 3817
law 3912
subst 3911 3817 3836 3853 3913
refl 3908
law 3915
subst 3910 3836 3817 3914 3916
= 0 3909
addS 3836 0
law 3919
subst 3918 3908 3904 3920 3916
subst 3907 3908 3862 3917 3921
= 3901 147
+ 3895 0
+ 3727 8
= 3924 3925
+ 3761 8
+ 3927 0
+ 3769 8
= 3928 3929
all 3930
spec 32 59 234
spec 3931 0 3932
spec 3926 8 3933
refl 3899
law 3935
subst 3923 3898 3903 3934 3936
subst 3902 3904 3862 3922 3937
addS 60 8
law 3939
subst 3897 3899 3862 3938 3940
= 3892 3171
refl 3890
law 3943
subst 3942 58 60 234 3944
subst 3893 3894 3862 3941 3945
mulS 9 0
law 3947
subst 3889 3890 3862 3946 3948
intro 3949
gen 3950
mp 3865 3887 3951
gen 3952
mp 63 3860 3953
intro 3954
* 54 147
= 3956 147
imp 56 3957
all 3958
* 54 1
= 3960 1
ind 56
mul0 54
law 3963
mp 3961 3962 3964
* 54 9
= 3966 0
+ 344 54
= 3968 0
s 954
+ 344 1
s 3971
= 3972 0
s 55
s 344
= 3975 147
refl 3974
law 3977
subst 3976 55 0 234 3978
= 3972 147
add0 55
law 3981
refl 3970
law 3983
subst 3980 954 55 3982 3984
subst 3973 3974 147 3979 3985
addS 55 1
law 3987
subst 3969 3970 147 3986 3988
mulS 54 0
law 3990
subst 3967 533 147 3989 3991
intro 3992
gen 3993
mp 3959 3965 3994
mp 57 3955 3995
intro 3996
* 1 147
= 3998 1
imp 52 3999
all 4000
* 1 1
= 4002 1
ind 52
mul0 1
law 4005
mp 4003 4004 4006
* 1 9
= 4008 0
+ 355 1
= 4010 0
add0 51
law 4012
subst 4011 51 1 234 4013
mulS 1 0
law 4015
subst 4009 723 1 4014 4016
intro 4017
gen 4018
mp 4001 4007 4019
mp 53 3997 4020
intro 4021
= 97 28
= 96 20
imp 4023 4024
= 112 11
imp 4026 1128
all 4027
spec 43 20 234
spec 4028 8 4029
spec 4025 0 4030
spec 17 8 2793
subst 1866 16 11 4032 234
subst 977 45 11 4033 3315
mp 39 4031 4034
intro 4035
gen 4036
gen 4037
gen 4038
mp 50 4022 4039
intro 4040
+ 20 147
= 4042 3165
imp 4043 40
imp 41 4044
all 4045
= 820 2
imp 4047 88
ind 41
subst 3652 2 0 1192 234
subst 187 820 0 4050 3185
intro 4051
mp 4048 4049 4052
= 333 12
inj 28 11
law 4055
+ 96 9
= 4057 0
subst 4058 3165 12 3805 234
= 0 4057
addS 20 0
law 4061
refl 4042
law 4063
subst 4060 4042 333 4062 4064
subst 580 4042 12 4059 4065
mp 4054 4056 4066
mp 39 234 4067
intro 4068
intro 4069
gen 4070
mp 4046 4053 4071
gen 4072
gen 4073
mp 44 4041 4074
intro 4075
+ 96 21
= 4077 0
+ 188 8
= 4079 0
+ 2815 0
+ 2816 0
+ 20 97
= 4082 4083
spec 3445 20 3446
spec 4084 0 4085
= 4079 16
spec 3284 8 3285
refl 22
law 4089
subst 4087 21 2815 4088 4090
subst 4080 4081 34 4086 4091
= 0 4079
+ 96 28
= 2515 4094
= 3580 3487
all 4096
spec 26 20 234
spec 4097 8 4098
spec 4095 0 4099
subst 4093 22 23 4100 4090
subst 4078 22 34 4092 4101
gen 4102
gen 4103
gen 4104
mp 38 4076 4105
intro 4106
+ 20 16
+ 119 20
= 0 4109
spec 4097 0 4098
spec 3444 8 4111
refl 29
law 4113
subst 4110 29 4108 4112 4114
= 4077 97
refl 23
law 4117
subst 4116 11 16 3195 4118
subst 4078 4108 29 4115 4119
subst 4080 23 29 4120 4100
gen 4121
gen 4122
gen 4123
mp 33 4107 4124
intro 4125
+ 21 147
+ 20 3165
= 4127 4128
imp 24 4129
all 4130
+ 11 1
+ 8 2
= 4132 4133
ind 24
+ 21 1
= 4136 0
= 21 28
= 0 820
refl 2
law 4140
subst 4139 2 0 1192 4141
refl 11
law 4143
subst 4138 0 2 4142 4144
add0 11
law 4146
subst 4137 11 4133 4145 4147
mp 4134 4135 4148
+ 188 9
= 4150 0
s 22
s 4079
= 4153 0
s 23
s 4077
= 4156 0
+ 20 12
+ 96 3753
= 4159 97
= 0 287
subst 4161 3165 12 3805 3241
refl 4158
law 4163
subst 4160 12 3165 4162 4164
= 0 4159
addS 20 11
law 4167
subst 4166 4158 4155 4168 4164
subst 4157 4158 4128 4165 4169
= 4153 147
refl 4152
law 4172
subst 4171 22 23 234 4173
subst 4154 4155 4128 4170 4174
addS 21 0
law 4176
subst 4151 4152 4128 4175 4177
intro 4178
gen 4179
mp 4131 4149 4180
gen 4181
gen 4182
mp 27 4126 4183
intro 4184
+ 147 8
= 3165 4186
imp 17 4187
all 4188
= 2 5
ind 17
= 0 814
refl 5
law 4193
subst 4192 5 0 2777 4194
subst 3650 0 5 4195 1192
mp 4190 4191 4196
= 3753 0
s 16
+ 9 20
= 0 4200
spec 14 0 234
spec 13 8 4202
refl 4186
law 4204
subst 4201 4186 4199 4203 4205
= 3753 147
refl 12
law 4208
subst 4207 11 16 234 4209
subst 4198 4199 4186 4206 4210
subst 3179 12 4186 4211 3805
intro 4212
gen 4213
mp 4189 4197 4214
gen 4215
mp 19 4185 4216
intro 4217
+ 9 147
s 3165
= 4219 4220
imp 13 4221
all 4222
+ 147 1
= 4224 2798
ind 13
+ 9 1
= 4227 0
subst 3132 0 2 4142 3154
add0 147
law 4230
subst 4228 147 2798 4229 4231
mp 4225 4226 4232
+ 130 9
= 4234 0
s 10
s 3180
= 4237 0
s 12
s 3753
= 4240 147
refl 4239
law 4242
subst 4241 12 3165 4162 4243
= 4237 147
refl 4236
law 4246
subst 4245 10 12 234 4247
subst 4238 4239 4220 4244 4248
addS 9 0
law 4250
subst 4235 4236 4220 4249 4251
intro 4252
gen 4253
mp 4223 4233 4254
gen 4255
mp 15 4218 4256
intro 4257
+ 1 147
= 4259 147
imp 6 4260
all 4261
ind 6
mp 614 4263 828
= 1668 0
s 5
s 814
= 4267 147
refl 4266
law 4269
subst 4268 5 0 234 4270
addS 1 0
law 4272
subst 4265 4266 147 4271 4273
intro 4274
gen 4275
mp 4262 4264 4276
mp 7 4258 4277
intro 4278
gen 1192
mp 4 4279 4280"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n2 = 0) → (((((Nat.succ n1) = n0) → ((Nat.succ n1) = (n0 + n2))) → (((((Nat.succ n1) = n0) → False) → ((Nat.succ n1) = (Nat.succ n1))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n2 = 0) → ((((Nat.succ n1) = n0) → ((Nat.succ n1) = (n0 + n2))) ∧ ((((Nat.succ n1) = n0) → False) → ((Nat.succ n1) = (Nat.succ n1)))))))) :=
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
