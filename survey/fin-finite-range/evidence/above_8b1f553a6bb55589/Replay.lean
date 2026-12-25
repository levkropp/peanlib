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
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
= 2 10
imp 9 11
+ 4 2
= 13 0
imp 14 6
all 15
imp 16 6
s 10
= 2 18
imp 17 19
imp 20 6
imp 12 21
imp 22 6
s 4
+ 24 2
v n4
s 26
s 27
= 25 28
imp 29 6
all 30
imp 31 6
= 3 27
imp 33 6
all 34
imp 35 6
= 0 24
imp 37 6
= 2 24
= 10 4
imp 39 40
imp 40 39
imp 42 6
imp 41 43
imp 44 6
imp 38 45
imp 36 46
imp 32 47
imp 23 48
all 49
all 50
all 51
all 52"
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
= 131 96
imp 228 83
all 229
imp 230 83
= 0 8
imp 231 232
= 0 9
imp 101 234
imp 231 83
s 96
= 0 237
= 8 96
imp 238 239
imp 239 238
imp 241 83
imp 240 242
imp 243 83
hyp
= 112 20
imp 246 83
all 247
imp 248 83
= 28 111
imp 250 83
all 251
imp 252 83
= 11 96
imp 254 83
all 255
imp 256 83
imp 257 187
imp 105 258
spec 173 8 245
spec 259 96 260
s 111
+ 262 0
= 263 20
imp 264 83
all 265
imp 266 83
imp 267 83
s 207
+ 269 0
= 270 8
imp 271 83
all 272
imp 273 83
imp 274 83
= 11 207
imp 276 83
all 277
imp 278 83
imp 275 279
spec 184 96 245
spec 280 8 281
+ 262 20
s 283
+ 284 0
= 285 283
imp 286 83
all 287
imp 288 83
+ 237 8
spec 143 290 245
+ 130 262
+ 292 0
= 293 283
imp 294 83
all 295
imp 296 83
= 285 292
imp 298 83
all 299
imp 300 83
+ 269 96
s 302
+ 303 0
+ 237 269
= 304 305
imp 306 83
all 307
imp 308 83
+ 305 0
= 310 8
imp 311 83
all 312
imp 313 83
= 304 8
imp 315 83
all 316
imp 317 83
imp 314 318
imp 309 319
s 206
+ 321 111
s 322
+ 323 0
= 324 20
imp 325 83
all 326
imp 327 83
= 324 8
imp 329 83
all 330
imp 331 83
imp 92 332
imp 328 333
all 334
+ 9 237
s 290
spec 109 337 245
spec 335 336 338
spec 320 290 339
+ 337 1
= 341 336
spec 299 1 245
+ 284 1
= 344 0
* 54 8
* 54 96
s 54
+ 347 348
+ 199 349
+ 346 350
+ 51 351
= 0 292
= 292 0
* 1 96
+ 355 54
+ 199 356
+ 346 357
+ 51 358
* 1 8
+ 347 54
+ 199 361
+ 360 362
+ 51 363
+ 359 364
+ 358 363
= 366 351
+ 1 1
= 368 1
* 54 20
* 1 111
+ 371 54
+ 355 372
+ 370 373
* 54 111
+ 375 54
+ 355 376
+ 199 377
+ 374 378
+ 375 348
+ 355 380
+ 370 381
= 379 382
+ 51 374
+ 51 378
+ 384 385
+ 51 382
= 386 387
imp 383 388
imp 369 389
* 1 207
+ 391 54
+ 371 392
+ 347 393
* 54 207
+ 395 54
+ 371 396
+ 355 397
+ 394 398
= 399 8
+ 51 394
+ 51 398
+ 401 402
+ 51 8
= 403 404
imp 400 405
imp 369 406
all 407
= 368 20
* 1 206
+ 410 54
+ 391 411
+ 375 412
* 54 206
+ 414 54
+ 391 415
+ 371 416
+ 413 417
= 418 8
+ 51 413
+ 51 417
+ 420 421
= 422 217
imp 419 423
imp 409 424
all 425
all 426
v n7
* 1 428
+ 429 54
+ 410 430
+ 395 431
+ 432 96
= 433 8
+ 51 432
+ 51 96
+ 435 436
= 437 217
imp 434 438
imp 409 439
all 440
all 441
all 442
+ 51 111
+ 444 436
= 445 217
imp 211 446
imp 409 447
all 448
all 449
all 450
all 451
+ 1 207
= 453 20
+ 444 215
= 455 217
imp 211 456
imp 454 457
all 458
all 459
all 460
all 461
all 462
spec 226 1 245
spec 463 1 464
spec 452 358 465
spec 443 363 466
spec 427 1 467
spec 408 351 468
spec 390 0 469
spec 3 1 245
mp 369 470 471
+ 357 362
= 473 350
+ 54 1
= 475 54
+ 373 377
= 477 381
+ 55 373
+ 51 377
+ 479 480
+ 55 381
= 481 482
imp 478 483
imp 476 484
+ 393 397
= 486 8
+ 55 393
+ 51 397
+ 488 489
+ 55 8
= 490 491
imp 487 492
imp 476 493
all 494
= 475 20
+ 412 416
= 497 8
+ 55 412
+ 51 416
+ 499 500
= 501 217
imp 498 502
imp 496 503
all 504
all 505
+ 431 96
= 507 8
+ 55 431
+ 509 436
= 510 217
imp 508 511
imp 496 512
all 513
all 514
all 515
+ 55 111
+ 517 436
= 518 217
imp 211 519
imp 496 520
all 521
all 522
all 523
all 524
+ 54 207
= 526 20
+ 517 215
= 528 217
imp 211 529
imp 527 530
all 531
all 532
all 533
all 534
all 535
spec 226 54 245
spec 536 1 537
spec 525 357 538
spec 516 362 539
spec 506 54 540
spec 495 350 541
spec 485 8 542
spec 3 54 245
mp 476 543 544
+ 356 361
= 546 349
+ 372 376
= 548 380
+ 51 372
+ 51 376
+ 550 551
+ 51 380
= 552 553
imp 549 554
imp 369 555
+ 392 396
= 557 8
+ 51 392
+ 51 396
+ 559 560
= 561 404
imp 558 562
imp 369 563
all 564
+ 411 415
= 566 8
+ 51 411
+ 51 415
+ 568 569
= 570 217
imp 567 571
imp 409 572
all 573
all 574
+ 430 96
= 576 8
+ 51 430
+ 578 436
= 579 217
imp 577 580
imp 409 581
all 582
all 583
all 584
spec 452 356 465
spec 585 361 586
spec 575 1 587
spec 565 349 588
spec 556 20 589
mp 369 590 471
+ 54 54
= 592 348
+ 1 54
= 594 54
+ 51 54
+ 55 54
+ 596 597
+ 55 348
= 598 599
imp 593 600
imp 595 601
= 592 8
= 598 491
imp 603 604
imp 595 605
all 606
= 594 20
= 598 217
imp 603 609
imp 608 610
all 611
all 612
+ 54 96
= 614 8
+ 55 96
+ 596 616
= 617 217
imp 615 618
imp 608 619
all 620
all 621
all 622
+ 444 616
= 624 217
imp 211 625
imp 608 626
all 627
all 628
all 629
all 630
spec 463 54 464
spec 631 54 632
spec 623 54 633
spec 613 54 634
spec 607 348 635
spec 602 96 636
spec 6 54 245
mp 595 637 638
= 592 0
s 475
= 641 147
refl 641
law 643
subst 642 475 54 544 644
addS 54 1
law 646
subst 640 641 348 645 647
mp 593 639 648
mp 547 591 649
mp 474 545 650
mp 367 472 651
= 237 364
= 9 359
+ 360 374
= 130 655
= 262 0
+ 655 0
= 292 658
imp 657 659
imp 656 660
= 237 8
= 269 0
= 305 11
imp 663 664
imp 662 665
all 666
= 262 8
= 283 11
imp 187 669
imp 668 670
all 671
all 672
spec 194 9 245
spec 673 237 674
spec 667 359 675
spec 661 364 676
= 130 0
+ 54 8
+ 54 20
= 680 0
+ 360 357
+ 51 682
+ 355 1
+ 199 684
+ 346 685
+ 51 686
+ 683 687
+ 682 686
= 689 358
+ 199 373
+ 371 1
+ 355 692
+ 370 693
+ 691 694
= 695 374
+ 51 691
+ 51 694
+ 697 698
= 699 384
imp 696 700
imp 369 701
+ 355 393
+ 391 1
+ 371 704
+ 347 705
+ 703 706
= 707 8
+ 51 703
+ 51 706
+ 709 710
= 711 404
imp 708 712
imp 369 713
all 714
+ 371 412
+ 410 1
+ 391 717
+ 375 718
+ 716 719
= 720 8
+ 51 716
+ 51 719
+ 722 723
= 724 217
imp 721 725
imp 409 726
all 727
all 728
+ 391 431
+ 730 96
= 731 8
+ 51 730
+ 733 436
= 734 217
imp 732 735
imp 409 736
all 737
all 738
all 739
spec 452 682 465
spec 740 686 741
spec 729 1 742
spec 715 358 743
spec 702 0 744
mp 369 745 471
+ 357 685
= 747 357
+ 373 693
= 749 373
+ 51 373
+ 55 693
+ 751 752
= 753 479
imp 750 754
imp 595 755
+ 393 705
= 757 8
+ 51 393
+ 55 705
+ 759 760
= 761 491
imp 758 762
imp 595 763
all 764
+ 412 718
= 766 8
+ 51 412
+ 55 718
+ 768 769
= 770 217
imp 767 771
imp 608 772
all 773
all 774
+ 51 431
+ 776 616
= 777 217
imp 508 778
imp 608 779
all 780
all 781
all 782
spec 631 357 632
spec 783 685 784
spec 775 54 785
spec 765 357 786
spec 756 8 787
mp 595 788 638
+ 356 684
= 790 356
+ 372 692
= 792 372
+ 51 692
+ 550 794
= 795 550
imp 793 796
imp 369 797
+ 392 704
= 799 8
+ 51 704
+ 559 801
= 802 404
imp 800 803
imp 369 804
all 805
+ 411 717
= 807 8
+ 51 717
+ 568 809
= 810 217
imp 808 811
imp 409 812
all 813
all 814
spec 585 684 586
spec 815 1 816
spec 806 356 817
spec 798 20 818
mp 369 819 471
+ 51 1
+ 596 821
= 822 596
imp 476 823
imp 369 824
= 475 8
= 822 404
imp 826 827
imp 369 828
all 829
= 822 217
imp 826 831
imp 409 832
all 833
all 834
+ 596 436
= 836 217
imp 615 837
imp 409 838
all 839
all 840
all 841
spec 452 54 465
spec 842 1 843
spec 835 1 844
spec 830 54 845
spec 825 96 846
mp 369 847 471
mp 476 848 544
mp 791 820 849
mp 748 789 850
mp 690 746 851
= 8 687
= 54 683
+ 360 691
= 54 855
+ 855 0
= 680 857
imp 187 858
imp 856 859
= 54 8
= 96 0
= 614 11
imp 862 863
imp 861 864
all 865
= 680 11
imp 187 867
imp 861 868
all 869
all 870
spec 194 54 245
spec 871 8 872
spec 866 683 873
spec 860 687 874
= 54 682
= 54 0
+ 360 0
= 54 878
imp 877 879
spec 204 0 245
spec 203 54 881
spec 880 682 882
= 54 357
= 54 200
imp 877 885
+ 355 0
= 8 887
imp 88 888
all 889
spec 204 8 245
spec 890 54 891
spec 886 357 892
= 54 356
= 54 887
imp 877 895
+ 371 0
= 8 897
imp 88 898
all 899
spec 204 20 245
spec 900 54 901
spec 896 356 902
= 54 54
= 54 897
imp 877 905
+ 391 0
= 8 907
imp 88 908
all 909
spec 204 96 245
spec 910 54 911
spec 906 54 912
refl 54
law 914
mp 904 913 915
mp 894 903 916
mp 884 893 917
mp 876 883 918
mp 854 875 919
+ 360 694
= 0 921
= 921 0
+ 1 8
spec 6 8 245
+ 1 686
+ 1 694
= 927 5
= 694 0
+ 8 1
add0 8
law 931
+ 8 685
+ 20 693
= 934 28
= 693 0
add0 1
law 937
+ 1 684
+ 1 692
= 940 5
= 692 0
= 692 2
spec 52 96 245
refl 684
law 945
subst 943 355 1 944 946
subst 942 368 1 938 947
refl 939
law 949
subst 941 684 1 948 950
+ 0 692
= 693 952
spec 52 20 245
refl 685
law 955
subst 953 199 1 954 956
subst 936 939 368 951 957
subst 936 368 1 938 958
refl 933
law 960
subst 935 685 1 959 961
+ 0 693
= 694 963
spec 56 8 245
refl 686
law 966
subst 964 346 8 965 967
subst 929 933 930 962 968
subst 929 930 8 932 969
refl 926
law 971
subst 928 686 8 970 972
+ 0 694
= 921 974
spec 52 0 245
refl 687
law 977
subst 975 51 1 976 978
subst 923 926 924 973 979
subst 923 924 8 925 980
subst 922 687 8 981 978
mp 853 920 982
subst 681 688 359 852 983
spec 197 8 245
subst 678 679 359 984 985
mp 654 677 986
+ 54 111
= 988 0
+ 347 1
+ 199 990
+ 360 991
+ 51 992
+ 683 993
+ 682 992
= 995 363
+ 375 1
+ 355 997
+ 199 998
+ 691 999
= 1000 378
+ 51 999
+ 697 1002
= 1003 385
imp 1001 1004
imp 369 1005
+ 395 1
+ 371 1007
+ 355 1008
+ 703 1009
= 1010 8
+ 51 1009
+ 709 1012
= 1013 404
imp 1011 1014
imp 369 1015
all 1016
+ 414 1
+ 391 1018
+ 371 1019
+ 716 1020
= 1021 8
+ 51 1020
+ 722 1023
= 1024 217
imp 1022 1025
imp 409 1026
all 1027
all 1028
spec 740 992 741
spec 1029 1 1030
spec 1017 363 1031
spec 1006 0 1032
mp 369 1033 471
+ 357 991
= 1035 362
+ 373 998
= 1037 377
+ 51 998
+ 751 1039
= 1040 480
imp 1038 1041
imp 369 1042
+ 393 1008
= 1044 8
+ 51 1008
+ 759 1046
= 1047 404
imp 1045 1048
imp 369 1049
all 1050
+ 412 1019
= 1052 8
+ 51 1019
+ 768 1054
= 1055 217
imp 1053 1056
imp 409 1057
all 1058
all 1059
+ 776 436
= 1061 217
imp 508 1062
imp 409 1063
all 1064
all 1065
all 1066
spec 452 357 465
spec 1067 991 1068
spec 1060 1 1069
spec 1051 362 1070
spec 1043 8 1071
mp 369 1072 471
+ 356 990
= 1074 361
+ 372 997
= 1076 376
+ 51 997
+ 550 1078
= 1079 551
imp 1077 1080
imp 369 1081
+ 392 1007
= 1083 8
+ 51 1007
+ 559 1085
= 1086 404
imp 1084 1087
imp 369 1088
all 1089
+ 411 1018
= 1091 8
+ 51 1018
+ 568 1093
= 1094 217
imp 1092 1095
imp 409 1096
all 1097
all 1098
spec 585 990 586
spec 1099 1 1100
spec 1090 361 1101
spec 1082 20 1102
mp 369 1103 471
+ 55 1
+ 596 1105
= 1106 597
imp 476 1107
imp 595 1108
= 1106 491
imp 826 1110
imp 595 1111
all 1112
= 1106 217
imp 826 1114
imp 608 1115
all 1116
all 1117
spec 623 1 633
spec 1118 54 1119
spec 1113 54 1120
spec 1109 96 1121
mp 595 1122 638
mp 476 1123 544
mp 1075 1104 1124
mp 1036 1073 1125
mp 996 1034 1126
= 96 993
= 111 0
= 988 857
imp 1129 1130
imp 856 1131
= 207 0
= 526 11
imp 1133 1134
imp 861 1135
all 1136
spec 871 96 872
spec 1137 683 1138
spec 1132 993 1139
mp 854 1140 919
+ 360 999
= 0 1142
= 1142 0
+ 1 96
spec 6 96 245
+ 1 992
+ 1 999
= 1148 5
= 999 0
+ 1 991
+ 1 998
= 1152 5
= 998 0
+ 1 990
+ 1 997
= 1156 5
= 997 0
+ 96 1
add0 96
law 1160
= 997 2
spec 56 96 245
refl 990
law 1164
subst 1162 347 96 1163 1165
subst 1158 1159 96 1161 1166
refl 1155
law 1168
subst 1157 990 96 1167 1169
+ 0 997
= 998 1171
refl 991
law 1173
subst 1172 199 1 954 1174
subst 1154 1155 1145 1170 1175
subst 1154 1145 96 1146 1176
refl 1151
law 1178
subst 1153 991 96 1177 1179
+ 0 998
= 999 1181
spec 52 8 245
refl 992
law 1184
subst 1182 360 1 1183 1185
subst 1150 1151 1145 1180 1186
subst 1150 1145 96 1146 1187
refl 1147
law 1189
subst 1149 992 96 1188 1190
+ 0 999
= 1142 1192
refl 993
law 1194
subst 1193 51 1 976 1195
subst 1144 1147 1145 1191 1196
subst 1144 1145 96 1146 1197
subst 1143 993 96 1198 1195
mp 1128 1141 1199
subst 989 994 364 1127 1200
spec 197 96 245
subst 657 614 364 1201 1202
mp 653 987 1203
subst 354 365 352 652 1204
refl 336
law 1206
subst 353 336 352 1205 1207
+ 360 685
+ 51 1209
+ 352 1210
+ 351 1209
= 1212 351
+ 199 693
+ 382 1214
= 1215 382
+ 51 1214
+ 387 1217
= 1218 387
imp 1216 1219
imp 369 1220
+ 395 348
+ 371 1222
+ 347 1223
+ 355 705
+ 1224 1225
= 1226 8
+ 51 1224
+ 51 1225
+ 1228 1229
= 1230 404
imp 1227 1231
imp 369 1232
all 1233
+ 414 348
+ 391 1235
+ 375 1236
+ 371 718
+ 1237 1238
= 1239 8
+ 51 1237
+ 51 1238
+ 1241 1242
= 1243 217
imp 1240 1244
imp 409 1245
all 1246
all 1247
* 54 428
+ 1249 348
+ 410 1250
+ 395 1251
+ 1252 96
= 1253 8
+ 51 1252
+ 1255 436
= 1256 217
imp 1254 1257
imp 409 1258
all 1259
all 1260
all 1261
spec 452 351 465
spec 1262 1209 1263
spec 1248 1 1264
spec 1234 351 1265
spec 1221 0 1266
mp 369 1267 471
+ 350 685
= 1269 350
+ 381 693
= 1271 381
+ 51 693
+ 482 1273
= 1274 482
imp 1272 1275
imp 476 1276
+ 1223 705
= 1278 8
+ 55 1223
+ 51 705
+ 1280 1281
= 1282 491
imp 1279 1283
imp 476 1284
all 1285
+ 1236 718
= 1287 8
+ 55 1236
+ 51 718
+ 1289 1290
= 1291 217
imp 1288 1292
imp 496 1293
all 1294
all 1295
+ 1251 96
= 1297 8
+ 55 1251
+ 1299 436
= 1300 217
imp 1298 1301
imp 496 1302
all 1303
all 1304
all 1305
spec 525 350 538
spec 1306 685 1307
spec 1296 54 1308
spec 1286 350 1309
spec 1277 8 1310
mp 476 1311 544
+ 349 684
= 1313 349
+ 380 692
= 1315 380
+ 553 794
= 1317 553
imp 1316 1318
imp 369 1319
+ 1222 704
= 1321 8
+ 51 1222
+ 1323 801
= 1324 404
imp 1322 1325
imp 369 1326
all 1327
+ 1235 717
= 1329 8
+ 51 1235
+ 1331 809
= 1332 217
imp 1330 1333
imp 409 1334
all 1335
all 1336
+ 1250 96
= 1338 8
+ 51 1250
+ 1340 436
= 1341 217
imp 1339 1342
imp 409 1343
all 1344
all 1345
all 1346
spec 452 349 465
spec 1347 684 1348
spec 1337 1 1349
spec 1328 349 1350
spec 1320 20 1351
mp 369 1352 471
+ 348 1
= 1354 348
+ 599 821
= 1356 599
imp 1355 1357
imp 476 1358
= 1354 8
= 1356 491
imp 1360 1361
imp 476 1362
all 1363
= 1356 217
imp 1360 1365
imp 496 1366
all 1367
all 1368
+ 348 96
= 1370 8
+ 599 436
= 1372 217
imp 1371 1373
imp 496 1374
all 1375
all 1376
all 1377
spec 525 348 538
spec 1378 1 1379
spec 1369 54 1380
spec 1364 348 1381
spec 1359 96 1382
mp 476 1383 544
spec 3 348 245
mp 1355 1384 1385
mp 1314 1353 1386
mp 1270 1312 1387
mp 1213 1268 1388
= 1 1210
= 337 352
+ 360 382
= 284 1392
= 1 0
+ 1392 0
= 344 1395
imp 1394 1396
imp 1393 1397
= 303 8
+ 303 1
= 1400 11
imp 1394 1401
imp 1399 1402
all 1403
= 323 8
+ 323 20
= 1406 11
imp 187 1407
imp 1405 1408
all 1409
all 1410
spec 194 337 245
spec 1411 1 1412
spec 1404 352 1413
spec 1398 1210 1414
= 284 0
+ 54 290
+ 54 283
= 1418 0
+ 346 362
+ 51 1420
+ 683 1421
+ 682 1420
= 1423 351
+ 370 377
+ 691 1425
= 1426 382
+ 51 1425
+ 697 1428
= 1429 387
imp 1427 1430
imp 369 1431
+ 347 397
+ 703 1433
= 1434 8
+ 51 1433
+ 709 1436
= 1437 404
imp 1435 1438
imp 369 1439
all 1440
+ 375 416
+ 716 1442
= 1443 8
+ 51 1442
+ 722 1445
= 1446 217
imp 1444 1447
imp 409 1448
all 1449
all 1450
spec 740 1420 741
spec 1451 1 1452
spec 1441 351 1453
spec 1432 0 1454
mp 369 1455 471
+ 55 377
+ 751 1457
= 1458 482
imp 478 1459
imp 595 1460
+ 55 397
+ 759 1462
= 1463 491
imp 487 1464
imp 595 1465
all 1466
+ 55 416
+ 768 1468
= 1469 217
imp 498 1470
imp 608 1471
all 1472
all 1473
spec 783 362 784
spec 1474 54 1475
spec 1467 350 1476
spec 1461 8 1477
mp 595 1478 638
mp 474 1479 650
mp 1424 1456 1480
= 290 1421
= 283 0
= 1418 857
imp 1483 1484
imp 856 1485
= 302 0
+ 54 302
= 1488 11
imp 1487 1489
imp 861 1490
all 1491
spec 871 290 872
spec 1492 683 1493
spec 1486 1421 1494
mp 854 1495 919
+ 364 687
+ 363 686
= 1498 1420
+ 378 694
= 1500 1425
+ 385 698
= 1502 1428
imp 1501 1503
imp 369 1504
+ 398 706
= 1506 8
+ 402 710
= 1508 404
imp 1507 1509
imp 369 1510
all 1511
+ 417 719
= 1513 8
+ 421 723
= 1515 217
imp 1514 1516
imp 409 1517
all 1518
all 1519
+ 1249 54
+ 410 1521
+ 391 1522
+ 1523 96
= 1524 8
+ 51 1523
+ 1526 436
= 1527 217
imp 1525 1528
imp 409 1529
all 1530
all 1531
all 1532
spec 452 363 465
spec 1533 686 1534
spec 1520 1 1535
spec 1512 1420 1536
spec 1505 0 1537
mp 369 1538 471
+ 362 685
= 1540 362
+ 377 693
= 1542 377
+ 480 752
= 1544 1457
imp 1543 1545
imp 595 1546
+ 397 705
= 1548 8
+ 489 760
= 1550 491
imp 1549 1551
imp 595 1552
all 1553
+ 416 718
= 1555 8
+ 500 769
= 1557 217
imp 1556 1558
imp 608 1559
all 1560
all 1561
+ 1522 96
= 1563 8
+ 51 1522
+ 1565 616
= 1566 217
imp 1564 1567
imp 608 1568
all 1569
all 1570
all 1571
spec 631 362 632
spec 1572 685 1573
spec 1562 54 1574
spec 1554 362 1575
spec 1547 8 1576
mp 595 1577 638
+ 361 684
= 1579 361
+ 376 692
= 1581 376
+ 551 794
= 1583 551
imp 1582 1584
imp 369 1585
+ 396 704
= 1587 8
+ 560 801
= 1589 404
imp 1588 1590
imp 369 1591
all 1592
+ 415 717
= 1594 8
+ 569 809
= 1596 217
imp 1595 1597
imp 409 1598
all 1599
all 1600
+ 1521 96
= 1602 8
+ 51 1521
+ 1604 436
= 1605 217
imp 1603 1606
imp 409 1607
all 1608
all 1609
all 1610
spec 452 361 465
spec 1611 684 1612
spec 1601 1 1613
spec 1593 361 1614
spec 1586 20 1615
mp 369 1616 471
+ 597 821
= 1618 597
imp 476 1619
imp 476 1620
= 1618 491
imp 826 1622
imp 476 1623
all 1624
= 1618 217
imp 826 1626
imp 496 1627
all 1628
all 1629
+ 597 436
= 1631 217
imp 615 1632
imp 496 1633
all 1634
all 1635
all 1636
spec 525 54 538
spec 1637 1 1638
spec 1630 54 1639
spec 1625 54 1640
spec 1621 96 1641
mp 476 1642 544
mp 476 1643 544
mp 1580 1617 1644
mp 1541 1578 1645
mp 1499 1539 1646
+ 360 378
= 262 1648
+ 1648 0
= 283 1650
imp 187 1651
imp 1649 1652
= 269 8
= 302 11
imp 862 1655
imp 1654 1656
all 1657
= 321 8
+ 321 20
= 1660 11
imp 187 1661
imp 1659 1662
all 1663
all 1664
spec 194 237 245
spec 1665 8 1666
spec 1658 364 1667
spec 1653 687 1668
mp 653 1669 1203
mp 853 1670 982
subst 1483 1497 1421 1647 1671
mp 1482 1496 1672
subst 1419 1422 352 1481 1673
spec 197 290 245
subst 1416 1417 352 1674 1675
mp 1391 1415 1676
= 1 1209
= 1 878
imp 1394 1679
spec 203 1 881
spec 1680 1209 1681
= 1 685
= 1 200
imp 1394 1684
spec 890 1 891
spec 1685 685 1686
= 1 684
= 1 887
imp 1394 1689
spec 900 1 901
spec 1690 684 1691
= 1 1
= 1 897
imp 1394 1694
spec 910 1 911
spec 1695 1 1696
refl 1
law 1698
mp 1693 1697 1699
mp 1688 1692 1700
mp 1683 1687 1701
mp 1678 1682 1702
mp 1390 1677 1703
subst 345 1211 352 1389 1704
subst 345 352 336 1208 1705
mp 342 343 1706
intro 1707
mp 301 340 1708
= 131 262
imp 1710 83
all 1711
imp 1712 83
+ 237 0
= 1714 269
imp 1715 83
all 1716
imp 1717 83
+ 269 8
= 310 1719
imp 1720 83
all 1721
imp 1722 83
imp 274 1723
imp 1718 1724
= 263 321
imp 1726 83
all 1727
imp 1728 83
+ 283 0
+ 321 8
= 1730 1731
imp 1732 83
all 1733
imp 1734 83
imp 92 1735
imp 1729 1736
all 1737
= 270 96
imp 1739 83
all 1740
imp 1741 83
+ 269 20
+ 1743 0
= 1744 119
imp 1745 83
all 1746
imp 1747 83
imp 92 1748
imp 1742 1749
all 1750
all 1751
spec 128 9 245
spec 1752 237 1753
spec 1738 237 1754
spec 1725 8 1755
mp 1713 1756 245
mp 267 1757 245
mp 297 1709 1758
mp 289 291 1759
intro 1760
mp 268 282 1761
mp 253 261 1762
= 131 111
imp 1764 83
all 1765
imp 1766 83
imp 1767 83
= 1714 8
imp 1769 83
all 1770
imp 1771 83
imp 1772 83
imp 1773 257
spec 184 8 245
spec 1774 96 1775
+ 130 8
+ 1777 111
s 1778
+ 1779 0
= 1780 1778
imp 1781 83
all 1782
imp 1783 83
+ 10 96
spec 143 1785 245
+ 8 262
+ 1787 130
+ 1788 0
= 1789 1778
imp 1790 83
all 1791
imp 1792 83
= 1780 1788
imp 1794 83
all 1795
imp 1796 83
+ 237 20
+ 1798 207
s 1799
+ 1800 0
+ 20 269
+ 1802 237
= 1801 1803
imp 1804 83
all 1805
imp 1806 83
+ 1803 0
= 1808 8
imp 1809 83
all 1810
imp 1811 83
= 1801 8
imp 1813 83
all 1814
imp 1815 83
imp 1812 1816
imp 1807 1817
+ 262 96
+ 1819 206
s 1820
+ 1821 0
= 1822 20
imp 1823 83
all 1824
imp 1825 83
= 1822 8
imp 1827 83
all 1828
imp 1829 83
imp 92 1830
imp 1826 1831
all 1832
+ 0 237
+ 1834 9
s 1785
spec 109 1836 245
spec 1833 1835 1837
spec 1818 1785 1838
+ 1836 1
= 1840 1835
spec 1795 1 245
+ 1779 1
= 1843 0
+ 55 351
= 0 1788
= 1788 0
+ 55 363
+ 1848 359
+ 363 358
= 1850 351
+ 378 374
= 1852 382
+ 55 378
+ 1854 384
+ 55 382
= 1855 1856
imp 1853 1857
imp 476 1858
+ 398 394
= 1860 8
+ 55 398
+ 1862 401
= 1863 491
imp 1861 1864
imp 476 1865
all 1866
+ 417 413
= 1868 8
+ 55 417
+ 1870 420
= 1871 217
imp 1869 1872
imp 496 1873
all 1874
all 1875
+ 55 1523
+ 1877 436
= 1878 217
imp 1525 1879
imp 496 1880
all 1881
all 1882
all 1883
spec 525 363 538
spec 1884 358 1885
spec 1876 54 1886
spec 1867 351 1887
spec 1859 0 1888
mp 476 1889 544
+ 362 357
= 1891 350
+ 377 373
= 1893 381
+ 480 479
= 1895 482
imp 1894 1896
imp 595 1897
+ 397 393
= 1899 8
+ 489 488
= 1901 491
imp 1900 1902
imp 595 1903
all 1904
+ 416 412
= 1906 8
+ 500 499
= 1908 217
imp 1907 1909
imp 608 1910
all 1911
all 1912
spec 1572 357 1573
spec 1913 54 1914
spec 1905 350 1915
spec 1898 8 1916
mp 595 1917 638
+ 361 356
= 1919 349
+ 376 372
= 1921 380
+ 551 550
= 1923 553
imp 1922 1924
imp 369 1925
+ 396 392
= 1927 8
+ 560 559
= 1929 404
imp 1928 1930
imp 369 1931
all 1932
+ 415 411
= 1934 8
+ 569 568
= 1936 217
imp 1935 1937
imp 409 1938
all 1939
all 1940
spec 1611 356 1612
spec 1941 1 1942
spec 1933 349 1943
spec 1926 20 1944
mp 369 1945 471
+ 597 596
= 1947 599
imp 593 1948
imp 476 1949
= 1947 491
imp 603 1951
imp 476 1952
all 1953
= 1947 217
imp 603 1955
imp 496 1956
all 1957
all 1958
spec 1637 54 1638
spec 1959 54 1960
spec 1954 348 1961
spec 1950 96 1962
mp 476 1963 544
mp 593 1964 648
mp 1920 1946 1965
mp 1892 1918 1966
mp 1851 1890 1967
= 1834 1848
+ 346 378
= 1787 1970
+ 1970 0
= 1788 1972
imp 678 1973
imp 1971 1974
= 1802 8
= 237 0
= 1803 11
imp 1977 1978
imp 1976 1979
all 1980
+ 96 321
= 1982 8
+ 1982 20
= 1984 11
imp 187 1985
imp 1983 1986
all 1987
all 1988
spec 194 1834 245
spec 1989 9 1990
spec 1981 1848 1991
spec 1975 359 1992
= 1787 0
+ 55 1209
+ 1995 364
+ 1209 363
= 1997 363
+ 1214 378
= 1999 378
+ 55 1214
+ 2001 385
= 2002 1854
imp 2000 2003
imp 476 2004
+ 1225 398
= 2006 8
+ 55 1225
+ 2008 402
= 2009 491
imp 2007 2010
imp 476 2011
all 2012
+ 1238 417
= 2014 8
+ 55 1238
+ 2016 421
= 2017 217
imp 2015 2018
imp 496 2019
all 2020
all 2021
+ 429 1
+ 410 2023
+ 391 2024
+ 2025 96
= 2026 8
+ 55 2025
+ 2028 436
= 2029 217
imp 2027 2030
imp 496 2031
all 2032
all 2033
all 2034
spec 525 1209 538
spec 2035 363 2036
spec 2022 54 2037
spec 2013 363 2038
spec 2005 0 2039
mp 476 2040 544
+ 685 362
= 2042 362
+ 693 377
= 2044 377
+ 1273 480
= 2046 480
imp 2045 2047
imp 369 2048
+ 705 397
= 2050 8
+ 1281 489
= 2052 404
imp 2051 2053
imp 369 2054
all 2055
+ 718 416
= 2057 8
+ 1290 500
= 2059 217
imp 2058 2060
imp 409 2061
all 2062
all 2063
+ 2024 96
= 2065 8
+ 51 2024
+ 2067 436
= 2068 217
imp 2066 2069
imp 409 2070
all 2071
all 2072
all 2073
spec 452 685 465
spec 2074 362 2075
spec 2064 1 2076
spec 2056 362 2077
spec 2049 8 2078
mp 369 2079 471
+ 684 361
= 2081 361
+ 692 376
= 2083 376
+ 794 551
= 2085 551
imp 2084 2086
imp 369 2087
+ 704 396
= 2089 8
+ 801 560
= 2091 404
imp 2090 2092
imp 369 2093
all 2094
+ 717 415
= 2096 8
+ 809 569
= 2098 217
imp 2097 2099
imp 409 2100
all 2101
all 2102
+ 2023 96
= 2104 8
+ 51 2023
+ 2106 436
= 2107 217
imp 2105 2108
imp 409 2109
all 2110
all 2111
all 2112
spec 452 684 465
spec 2113 361 2114
spec 2103 1 2115
spec 2095 361 2116
spec 2088 20 2117
mp 369 2118 471
+ 821 597
= 2120 597
imp 595 2121
imp 595 2122
= 594 8
= 2120 491
imp 2124 2125
imp 595 2126
all 2127
= 2120 217
imp 2124 2129
imp 608 2130
all 2131
all 2132
= 1145 8
+ 821 616
= 2135 217
imp 2134 2136
imp 608 2137
all 2138
all 2139
all 2140
spec 631 1 632
spec 2141 54 2142
spec 2133 54 2143
spec 2128 54 2144
spec 2123 96 2145
mp 595 2146 638
mp 595 2147 638
mp 2082 2119 2148
mp 2043 2080 2149
mp 1998 2041 2150
= 0 1995
+ 346 1214
= 8 2153
+ 2153 0
= 1787 2155
imp 657 2156
imp 2154 2157
= 1802 11
imp 663 2159
imp 40 2160
all 2161
spec 194 0 245
spec 193 237 2163
spec 2162 1995 2164
spec 2158 364 2165
= 0 2153
= 2153 0
add0 0
law 2169
+ 0 1209
+ 8 1214
= 2172 11
= 1214 0
+ 1 685
+ 1 693
= 2176 5
refl 2175
law 2178
subst 2177 685 1 959 2179
= 1214 963
refl 1209
law 2182
subst 2181 360 1 1183 2183
subst 2174 2175 368 2180 2184
subst 2174 368 1 938 2185
refl 2171
law 2187
subst 2173 1209 1 2186 2188
+ 0 1214
= 2153 2190
spec 56 0 245
refl 1995
law 2193
subst 2191 55 0 2192 2194
subst 2168 2171 2 2189 2195
subst 2168 2 0 2170 2196
subst 2167 1995 0 2197 2194
mp 2152 2166 2198
mp 653 2199 1203
subst 1994 1996 1848 2151 2200
mp 1969 1993 2201
mp 654 2202 986
subst 1847 1849 1845 1968 2203
refl 1835
law 2205
subst 1846 1835 1845 2204 2206
+ 1845 1210
+ 1856 1217
= 2209 1856
imp 1216 2210
imp 476 2211
+ 55 1224
+ 2213 1229
= 2214 491
imp 1227 2215
imp 476 2216
all 2217
+ 55 1237
+ 2219 1242
= 2220 217
imp 1240 2221
imp 496 2222
all 2223
all 2224
+ 55 1252
+ 2226 436
= 2227 217
imp 1254 2228
imp 496 2229
all 2230
all 2231
all 2232
spec 525 351 538
spec 2233 1209 2234
spec 2225 54 2235
spec 2218 351 2236
spec 2212 0 2237
mp 476 2238 544
mp 1213 2239 1388
= 1836 1845
+ 346 382
= 1779 2242
+ 2242 0
= 1843 2244
imp 1394 2245
imp 2243 2246
= 1800 8
+ 1800 1
= 2249 11
imp 1394 2250
imp 2248 2251
all 2252
= 1821 8
+ 1821 20
= 2255 11
imp 187 2256
imp 2254 2257
all 2258
all 2259
spec 194 1836 245
spec 2260 1 2261
spec 2253 1845 2262
spec 2247 1210 2263
= 1779 0
+ 54 1785
+ 54 1778
= 2267 0
+ 55 1420
+ 683 2269
+ 55 1425
+ 697 2271
= 2272 1856
imp 1427 2273
imp 595 2274
+ 55 1433
+ 709 2276
= 2277 491
imp 1435 2278
imp 595 2279
all 2280
+ 55 1442
+ 722 2282
= 2283 217
imp 1444 2284
imp 608 2285
all 2286
all 2287
+ 733 616
= 2289 217
imp 732 2290
imp 608 2291
all 2292
all 2293
all 2294
spec 631 682 632
spec 2295 1420 2296
spec 2288 54 2297
spec 2281 351 2298
spec 2275 0 2299
mp 595 2300 638
mp 1424 2301 1480
= 1785 2269
= 1778 0
= 2267 857
imp 2304 2305
imp 856 2306
= 1799 0
+ 54 1799
= 2309 11
imp 2308 2310
imp 861 2311
all 2312
spec 871 1785 872
spec 2313 683 2314
spec 2307 2269 2315
mp 854 2316 919
+ 55 358
+ 2318 993
+ 358 992
= 2320 1420
+ 374 999
= 2322 1425
+ 55 374
+ 2324 1002
= 2325 2271
imp 2323 2326
imp 476 2327
+ 394 1009
= 2329 8
+ 55 394
+ 2331 1012
= 2332 491
imp 2330 2333
imp 476 2334
all 2335
+ 413 1020
= 2337 8
+ 55 413
+ 2339 1023
= 2340 217
imp 2338 2341
imp 496 2342
all 2343
all 2344
+ 55 432
+ 2346 436
= 2347 217
imp 434 2348
imp 496 2349
all 2350
all 2351
all 2352
spec 525 358 538
spec 2353 992 2354
spec 2345 54 2355
spec 2336 1420 2356
spec 2328 0 2357
mp 476 2358 544
+ 479 1039
= 2360 1457
imp 1038 2361
imp 476 2362
+ 488 1046
= 2364 491
imp 1045 2365
imp 476 2366
all 2367
+ 499 1054
= 2369 217
imp 1053 2370
imp 496 2371
all 2372
all 2373
spec 516 991 539
spec 2374 54 2375
spec 2368 362 2376
spec 2363 8 2377
mp 476 2378 544
mp 1036 2379 1125
mp 2321 2359 2380
= 10 2318
+ 346 374
= 1777 2383
+ 2383 0
= 1778 2385
imp 1129 2386
imp 2384 2387
= 1798 8
= 1799 11
imp 1133 2390
imp 2389 2391
all 2392
= 1819 8
+ 1819 20
= 2395 11
imp 187 2396
imp 2394 2397
all 2398
all 2399
spec 194 10 245
spec 2400 96 2401
spec 2393 2318 2402
spec 2388 993 2403
= 1777 0
+ 359 1995
+ 358 1209
= 2407 358
+ 374 1214
= 2409 374
+ 384 2001
= 2411 2324
imp 2410 2412
imp 595 2413
+ 394 1225
= 2415 8
+ 401 2008
= 2417 491
imp 2416 2418
imp 595 2419
all 2420
+ 413 1238
= 2422 8
+ 420 2016
= 2424 217
imp 2423 2425
imp 608 2426
all 2427
all 2428
+ 435 616
= 2430 217
imp 434 2431
imp 608 2432
all 2433
all 2434
all 2435
spec 631 358 632
spec 2436 1209 2437
spec 2429 54 2438
spec 2421 358 2439
spec 2414 0 2440
mp 595 2441 638
+ 479 1273
= 2443 479
imp 750 2444
imp 476 2445
+ 488 1281
= 2447 491
imp 758 2448
imp 476 2449
all 2450
+ 499 1290
= 2452 217
imp 767 2453
imp 496 2454
all 2455
all 2456
spec 516 685 539
spec 2457 54 2458
spec 2451 357 2459
spec 2446 8 2460
mp 476 2461 544
mp 748 2462 850
mp 2408 2442 2463
= 1777 658
imp 88 2465
imp 656 2466
= 1798 11
imp 187 2468
imp 662 2469
all 2470
spec 673 0 674
spec 2471 359 2472
spec 2467 1995 2473
mp 654 2474 986
mp 2152 2475 2198
subst 2405 2406 2318 2464 2476
mp 2382 2404 2477
mp 1128 2478 1199
subst 2304 2319 2269 2381 2479
mp 2303 2317 2480
subst 2268 2270 1845 2302 2481
spec 197 1785 245
subst 2265 2266 1845 2482 2483
mp 2241 2264 2484
mp 1390 2485 1703
subst 1844 2208 1845 2240 2486
subst 1844 1845 1835 2207 2487
mp 1841 1842 2488
intro 2489
mp 1797 1839 2490
+ 1787 0
= 2492 1777
imp 2493 83
all 2494
imp 2495 83
+ 1802 0
= 2497 1798
imp 2498 83
all 2499
imp 2500 83
+ 1798 8
= 1808 2502
imp 2503 83
all 2504
imp 2505 83
imp 1772 2506
imp 2501 2507
+ 1982 0
= 2509 1819
imp 2510 83
all 2511
imp 2512 83
+ 1984 0
+ 1819 8
= 2514 2515
imp 2516 83
all 2517
imp 2518 83
imp 92 2519
imp 2513 2520
all 2521
s 428
+ 111 2523
+ 2524 0
= 2525 96
imp 2526 83
all 2527
imp 2528 83
+ 2524 20
+ 2530 0
= 2531 119
imp 2532 83
all 2533
imp 2534 83
imp 92 2535
imp 2529 2536
all 2537
all 2538
spec 128 1834 245
spec 2539 10 2540
spec 2522 9 2541
spec 2508 96 2542
= 263 8
imp 2544 83
all 2545
imp 2546 83
= 11 130
imp 2548 83
all 2549
imp 2550 83
= 28 237
imp 2552 83
all 2553
imp 2554 83
= 2497 290
imp 2556 83
all 2557
imp 2558 83
imp 274 2559
imp 2555 2560
= 97 262
imp 2562 83
all 2563
imp 2564 83
+ 188 0
+ 262 8
= 2566 2567
imp 2568 83
all 2569
imp 2570 83
imp 92 2571
imp 2565 2572
all 2573
spec 128 0 245
spec 127 9 2575
spec 2574 237 2576
spec 2561 0 2577
spec 94 0 245
spec 93 9 2579
mp 234 2580 245
mp 2551 2578 2581
imp 657 274
spec 94 237 245
spec 2583 0 2584
refl 0
law 2586
subst 232 0 237 245 2587
mp 1977 2585 2588
mp 2547 2582 2589
mp 2496 2543 2590
mp 1767 2591 245
mp 1793 2491 2592
mp 1784 1786 2593
intro 2594
mp 1768 1776 2595
mp 249 1763 2596
intro 2597
mp 240 245 2598
= 11 262
imp 2600 83
all 2601
imp 2602 83
spec 173 0 245
spec 172 237 2604
s 262
+ 2606 0
= 2607 8
imp 2608 83
all 2609
imp 2610 83
imp 2611 83
s 269
+ 2613 0
= 2614 8
imp 2615 83
all 2616
imp 2617 83
imp 2618 83
= 11 269
imp 2620 83
all 2621
imp 2622 83
imp 2619 2623
spec 184 237 245
spec 2624 0 2625
+ 262 130
+ 2627 8
s 2628
+ 2629 0
= 2630 2628
imp 2631 83
all 2632
imp 2633 83
+ 237 9
+ 2635 0
spec 143 2636 245
+ 1777 2606
+ 2638 0
= 2639 2628
imp 2640 83
all 2641
imp 2642 83
= 2630 2638
imp 2644 83
all 2645
imp 2646 83
+ 269 237
+ 2648 20
s 2649
+ 2650 0
+ 1798 2613
= 2651 2652
imp 2653 83
all 2654
imp 2655 83
+ 2652 0
= 2657 8
imp 2658 83
all 2659
imp 2660 83
= 2651 8
imp 2662 83
all 2663
imp 2664 83
imp 2661 2665
imp 2656 2666
+ 321 262
+ 2668 96
s 2669
+ 2670 0
= 2671 20
imp 2672 83
all 2673
imp 2674 83
= 2671 8
imp 2676 83
all 2677
imp 2678 83
imp 92 2679
imp 2675 2680
all 2681
s 237
+ 10 2683
s 2636
spec 109 2685 245
spec 2682 2684 2686
spec 2667 2636 2687
+ 2685 1
= 2689 2684
spec 2645 1 245
+ 2629 1
= 2692 0
s 348
+ 347 2694
+ 199 2695
+ 346 2696
+ 55 2697
= 0 2638
= 2638 0
+ 360 350
+ 51 2701
+ 2318 2702
+ 358 2701
= 2704 2697
+ 199 381
+ 374 2706
+ 375 2694
+ 355 2708
+ 370 2709
= 2707 2710
+ 51 2706
+ 2324 2712
+ 55 2710
= 2713 2714
imp 2711 2715
imp 476 2716
+ 355 1223
+ 394 2718
= 2719 8
+ 51 2718
+ 2331 2721
= 2722 491
imp 2720 2723
imp 476 2724
all 2725
+ 371 1236
+ 413 2727
= 2728 8
+ 51 2727
+ 2339 2730
= 2731 217
imp 2729 2732
imp 496 2733
all 2734
all 2735
spec 2353 2701 2354
spec 2736 54 2737
spec 2726 2697 2738
spec 2717 0 2739
mp 476 2740 544
+ 357 350
= 2742 2696
+ 373 381
= 2744 2709
+ 51 381
+ 479 2746
+ 55 2709
= 2747 2748
imp 2745 2749
imp 476 2750
+ 393 1223
= 2752 8
+ 51 1223
+ 488 2754
= 2755 491
imp 2753 2756
imp 476 2757
all 2758
+ 412 1236
= 2760 8
+ 51 1236
+ 499 2762
= 2763 217
imp 2761 2764
imp 496 2765
all 2766
all 2767
spec 516 350 539
spec 2768 54 2769
spec 2759 2696 2770
spec 2751 8 2771
mp 476 2772 544
+ 356 349
= 2774 2695
+ 372 380
= 2776 2708
+ 550 553
+ 51 2708
= 2778 2779
imp 2777 2780
imp 369 2781
+ 392 1222
= 2783 8
+ 559 1323
= 2785 404
imp 2784 2786
imp 369 2787
all 2788
+ 411 1235
= 2790 8
+ 568 1331
= 2792 217
imp 2791 2793
imp 409 2794
all 2795
all 2796
spec 585 349 586
spec 2797 1 2798
spec 2789 2695 2799
spec 2782 20 2800
mp 369 2801 471
+ 54 348
= 2803 2694
+ 596 599
+ 55 2694
= 2805 2806
imp 2804 2807
imp 595 2808
= 2803 8
= 2805 491
imp 2810 2811
imp 595 2812
all 2813
= 2805 217
imp 2810 2815
imp 608 2816
all 2817
all 2818
spec 623 348 633
spec 2819 54 2820
spec 2814 2694 2821
spec 2809 96 2822
mp 595 2823 638
= 2803 0
+ 348 54
= 2826 0
s 1354
= 2828 147
refl 2828
law 2830
subst 2829 1354 348 1385 2831
addS 348 1
law 2833
subst 2827 2828 2694 2832 2834
+ 0 54
= 196 2836
spec 18 54 245
spec 2837 348 2838
subst 2825 2826 2694 2835 2839
mp 2804 2824 2840
mp 2775 2802 2841
mp 2743 2773 2842
mp 2705 2741 2843
= 2683 2702
= 2606 0
= 2638 2385
imp 2846 2847
imp 2384 2848
= 2613 0
= 2652 11
imp 2850 2851
imp 2389 2852
all 2853
spec 2400 2683 2401
spec 2854 2318 2855
spec 2849 2702 2856
mp 2382 2857 2477
+ 54 237
+ 54 262
= 2860 0
+ 683 364
+ 682 363
= 2863 2701
+ 691 378
= 2865 2706
+ 697 385
= 2867 2712
imp 2866 2868
imp 369 2869
+ 703 398
= 2871 8
+ 709 402
= 2873 404
imp 2872 2874
imp 369 2875
all 2876
+ 716 417
= 2878 8
+ 722 421
= 2880 217
imp 2879 2881
imp 409 2882
all 2883
all 2884
spec 740 363 741
spec 2885 1 2886
spec 2877 2701 2887
spec 2870 0 2888
mp 369 2889 471
+ 751 480
= 2891 2746
imp 478 2892
imp 369 2893
+ 759 489
= 2895 404
imp 487 2896
imp 369 2897
all 2898
+ 768 500
= 2900 217
imp 498 2901
imp 409 2902
all 2903
all 2904
spec 1067 362 1068
spec 2905 1 2906
spec 2899 350 2907
spec 2894 8 2908
mp 369 2909 471
mp 474 2910 650
mp 2864 2890 2911
= 2860 857
imp 657 2913
imp 856 2914
+ 54 269
= 2916 11
imp 663 2917
imp 861 2918
all 2919
spec 871 237 872
spec 2920 683 2921
spec 2915 364 2922
mp 854 2923 919
mp 653 2924 1203
subst 2861 2862 2702 2912 2925
spec 197 237 245
subst 2846 2859 2702 2926 2927
mp 2845 2858 2928
subst 2700 2703 2698 2844 2929
refl 2684
law 2931
subst 2699 2684 2698 2930 2932
+ 2698 1210
+ 2697 1209
= 2935 2697
+ 2710 1214
= 2937 2710
+ 2714 1217
= 2939 2714
imp 2938 2940
imp 476 2941
+ 395 2694
+ 371 2943
+ 347 2944
+ 2945 1225
= 2946 8
+ 55 2945
+ 2948 1229
= 2949 491
imp 2947 2950
imp 476 2951
all 2952
+ 414 2694
+ 391 2954
+ 375 2955
+ 2956 1238
= 2957 8
+ 55 2956
+ 2959 1242
= 2960 217
imp 2958 2961
imp 496 2962
all 2963
all 2964
+ 1249 2694
+ 410 2966
+ 395 2967
+ 2968 96
= 2969 8
+ 55 2968
+ 2971 436
= 2972 217
imp 2970 2973
imp 496 2974
all 2975
all 2976
all 2977
spec 525 2697 538
spec 2978 1209 2979
spec 2965 54 2980
spec 2953 2697 2981
spec 2942 0 2982
mp 476 2983 544
+ 2696 685
= 2985 2696
+ 2709 693
= 2987 2709
+ 2748 1273
= 2989 2748
imp 2988 2990
imp 476 2991
+ 2944 705
= 2993 8
+ 55 2944
+ 2995 1281
= 2996 491
imp 2994 2997
imp 476 2998
all 2999
+ 2955 718
= 3001 8
+ 55 2955
+ 3003 1290
= 3004 217
imp 3002 3005
imp 496 3006
all 3007
all 3008
+ 2967 96
= 3010 8
+ 55 2967
+ 3012 436
= 3013 217
imp 3011 3014
imp 496 3015
all 3016
all 3017
all 3018
spec 525 2696 538
spec 3019 685 3020
spec 3009 54 3021
spec 3000 2696 3022
spec 2992 8 3023
mp 476 3024 544
+ 2695 684
= 3026 2695
+ 2708 692
= 3028 2708
+ 2779 794
= 3030 2779
imp 3029 3031
imp 369 3032
+ 2943 704
= 3034 8
+ 51 2943
+ 3036 801
= 3037 404
imp 3035 3038
imp 369 3039
all 3040
+ 2954 717
= 3042 8
+ 51 2954
+ 3044 809
= 3045 217
imp 3043 3046
imp 409 3047
all 3048
all 3049
+ 2966 96
= 3051 8
+ 51 2966
+ 3053 436
= 3054 217
imp 3052 3055
imp 409 3056
all 3057
all 3058
all 3059
spec 452 2695 465
spec 3060 684 3061
spec 3050 1 3062
spec 3041 2695 3063
spec 3033 20 3064
mp 369 3065 471
+ 2694 1
= 3067 2694
+ 2806 821
= 3069 2806
imp 3068 3070
imp 476 3071
= 3067 8
= 3069 491
imp 3073 3074
imp 476 3075
all 3076
= 3069 217
imp 3073 3078
imp 496 3079
all 3080
all 3081
+ 2694 96
= 3083 8
+ 2806 436
= 3085 217
imp 3084 3086
imp 496 3087
all 3088
all 3089
all 3090
spec 525 2694 538
spec 3091 1 3092
spec 3082 54 3093
spec 3077 2694 3094
spec 3072 96 3095
mp 476 3096 544
spec 3 2694 245
mp 3068 3097 3098
mp 3027 3066 3099
mp 2986 3025 3100
mp 2936 2984 3101
= 2685 2698
+ 346 2710
= 2629 3104
+ 3104 0
= 2692 3106
imp 1394 3107
imp 3105 3108
= 2650 8
+ 2650 1
= 3111 11
imp 1394 3112
imp 3110 3113
all 3114
= 2670 8
+ 2670 20
= 3117 11
imp 187 3118
imp 3116 3119
all 3120
all 3121
spec 194 2685 245
spec 3122 1 3123
spec 3115 2698 3124
spec 3109 1210 3125
= 2629 0
+ 54 2636
+ 54 2628
= 3129 0
+ 683 1845
+ 682 351
= 3132 2697
+ 691 382
= 3134 2710
+ 697 1856
= 3136 2714
imp 3135 3137
imp 595 3138
+ 703 1224
= 3140 8
+ 709 2213
= 3142 491
imp 3141 3143
imp 595 3144
all 3145
+ 716 1237
= 3147 8
+ 722 2219
= 3149 217
imp 3148 3150
imp 608 3151
all 3152
all 3153
spec 2295 351 2296
spec 3154 54 3155
spec 3146 2697 3156
spec 3139 0 3157
mp 595 3158 638
+ 751 482
= 3160 2748
imp 2745 3161
imp 595 3162
+ 759 1280
= 3164 491
imp 2753 3165
imp 595 3166
all 3167
+ 768 1289
= 3169 217
imp 2761 3170
imp 608 3171
all 3172
all 3173
spec 783 350 784
spec 3174 54 3175
spec 3168 2696 3176
spec 3163 8 3177
mp 595 3178 638
mp 2743 3179 2842
mp 3133 3159 3180
= 2636 1845
= 2628 0
= 3129 857
imp 3183 3184
imp 856 3185
= 2649 0
+ 54 2649
= 3188 11
imp 3187 3189
imp 861 3190
all 3191
spec 871 2636 872
spec 3192 683 3193
spec 3186 1845 3194
mp 854 3195 919
+ 352 1995
+ 387 2001
= 3198 1856
imp 1216 3199
imp 595 3200
+ 1228 2008
= 3202 491
imp 1227 3203
imp 595 3204
all 3205
+ 1241 2016
= 3207 217
imp 1240 3208
imp 608 3209
all 3210
all 3211
+ 1255 616
= 3213 217
imp 1254 3214
imp 608 3215
all 3216
all 3217
all 3218
spec 631 351 632
spec 3219 1209 3220
spec 3212 54 3221
spec 3206 351 3222
spec 3201 0 3223
mp 595 3224 638
mp 1213 3225 1388
= 2635 352
= 2627 1392
= 2628 1395
imp 88 3229
imp 3228 3230
= 2648 8
= 2649 11
imp 187 3233
imp 3232 3234
all 3235
= 2668 8
+ 2668 20
= 3238 11
imp 187 3239
imp 3237 3240
all 3241
all 3242
spec 194 2635 245
spec 3243 0 3244
spec 3236 352 3245
spec 3231 1995 3246
= 2627 0
+ 364 359
+ 385 384
= 3250 387
imp 1853 3251
imp 369 3252
+ 402 401
= 3254 404
imp 1861 3255
imp 369 3256
all 3257
+ 421 420
= 3259 217
imp 1869 3260
imp 409 3261
all 3262
all 3263
spec 1533 358 1534
spec 3264 1 3265
spec 3258 351 3266
spec 3253 0 3267
mp 369 3268 471
mp 1851 3269 1967
= 2627 1650
imp 678 3271
imp 1649 3272
= 2648 11
imp 1977 3274
imp 1654 3275
all 3276
spec 1665 9 1666
spec 3277 364 3278
spec 3273 359 3279
mp 653 3280 1203
mp 654 3281 986
subst 3248 3249 352 3270 3282
mp 3227 3247 3283
mp 2152 3284 2198
subst 3183 3197 1845 3226 3285
mp 3182 3196 3286
subst 3130 3131 2698 3181 3287
spec 197 2636 245
subst 3127 3128 2698 3288 3289
mp 3103 3126 3290
mp 1390 3291 1703
subst 2693 2934 2698 3102 3292
subst 2693 2698 2684 2933 3293
mp 2690 2691 3294
intro 3295
mp 2647 2688 3296
+ 1777 0
= 3298 2627
imp 3299 83
all 3300
imp 3301 83
+ 1798 0
= 3303 2648
imp 3304 83
all 3305
imp 3306 83
+ 2648 8
= 2657 3308
imp 3309 83
all 3310
imp 3311 83
imp 2618 3312
imp 3307 3313
+ 1819 0
= 3315 2668
imp 3316 83
all 3317
imp 3318 83
+ 2395 0
+ 2668 8
= 3320 3321
imp 3322 83
all 3323
imp 3324 83
imp 92 3325
imp 3319 3326
all 3327
+ 269 111
+ 3329 0
= 3330 96
imp 3331 83
all 3332
imp 3333 83
+ 3329 20
+ 3335 0
= 3336 119
imp 3337 83
all 3338
imp 3339 83
imp 92 3340
imp 3334 3341
all 3342
all 3343
spec 128 10 245
spec 3344 2635 3345
spec 3328 2683 3346
spec 3314 0 3347
= 3303 1719
imp 3349 83
all 3350
imp 3351 83
imp 92 3352
imp 1718 3353
spec 1738 0 1754
spec 3354 9 3355
mp 1713 3356 245
mp 2551 3357 2581
mp 3302 3348 3358
mp 2611 3359 245
mp 2643 3297 3360
mp 2634 2637 3361
intro 3362
mp 2612 2626 3363
mp 2603 2605 3364
= 10 262
imp 3366 83
all 3367
imp 3368 83
imp 3369 83
spec 184 0 245
spec 183 237 3371
+ 8 20
+ 3373 262
s 3374
+ 3375 0
= 3376 3374
imp 3377 83
all 3378
imp 3379 83
+ 16 237
spec 143 3381 245
+ 130 111
+ 3383 9
+ 3384 0
= 3385 3374
imp 3386 83
all 3387
imp 3388 83
= 3376 3384
imp 3390 83
all 3391
imp 3392 83
+ 20 96
+ 3394 269
s 3395
+ 3396 0
+ 237 207
+ 3398 130
= 3397 3399
imp 3400 83
all 3401
imp 3402 83
+ 3399 0
= 3404 8
imp 3405 83
all 3406
imp 3407 83
= 3397 8
imp 3409 83
all 3410
imp 3411 83
imp 3408 3412
imp 3403 3413
+ 96 111
+ 3415 321
s 3416
+ 3417 0
= 3418 20
imp 3419 83
all 3420
imp 3421 83
= 3418 8
imp 3423 83
all 3424
imp 3425 83
imp 92 3426
imp 3422 3427
all 3428
+ 9 96
+ 3430 147
s 3381
spec 109 3432 245
spec 3429 3431 3433
spec 3414 3381 3434
+ 3432 1
= 3436 3431
spec 3391 1 245
+ 3375 1
= 3439 0
= 0 3384
= 3384 0
+ 55 682
+ 1421 3443
+ 1420 682
= 3445 351
+ 1425 691
= 3447 382
+ 55 691
+ 1428 3449
= 3450 1856
imp 3448 3451
imp 595 3452
+ 1433 703
= 3454 8
+ 55 703
+ 1436 3456
= 3457 491
imp 3455 3458
imp 595 3459
all 3460
+ 1442 716
= 3462 8
+ 55 716
+ 1445 3464
= 3465 217
imp 3463 3466
imp 608 3467
all 3468
all 3469
+ 395 1522
+ 3471 96
= 3472 8
+ 51 3471
+ 3474 616
= 3475 217
imp 3473 3476
imp 608 3477
all 3478
all 3479
all 3480
spec 631 1420 632
spec 3481 682 3482
spec 3470 54 3483
spec 3461 351 3484
spec 3453 0 3485
mp 595 3486 638
+ 1457 751
= 3488 482
imp 1894 3489
imp 476 3490
+ 1462 759
= 3492 491
imp 1900 3493
imp 476 3494
all 3495
+ 1468 768
= 3497 217
imp 1907 3498
imp 496 3499
all 3500
all 3501
+ 55 1522
+ 3503 436
= 3504 217
imp 1564 3505
imp 496 3506
all 3507
all 3508
all 3509
spec 525 362 538
spec 3510 357 3511
spec 3502 54 3512
spec 3496 350 3513
spec 3491 8 3514
mp 476 3515 544
mp 1892 3516 1966
mp 3446 3487 3517
= 147 3443
= 3430 1421
+ 360 1425
= 3383 3521
= 9 0
+ 3521 0
= 3384 3524
imp 3523 3525
imp 3522 3526
= 3398 8
= 3399 11
imp 678 3529
imp 3528 3530
all 3531
+ 262 206
= 3533 8
+ 3533 20
= 3535 11
imp 187 3536
imp 3534 3537
all 3538
all 3539
spec 194 3430 245
spec 3540 147 3541
spec 3532 1421 3542
spec 3527 3443 3543
= 3383 0
+ 359 993
+ 384 1002
= 3547 1428
imp 2323 3548
imp 369 3549
+ 401 1012
= 3551 404
imp 2330 3552
imp 369 3553
all 3554
+ 420 1023
= 3556 217
imp 2338 3557
imp 409 3558
all 3559
all 3560
spec 443 992 466
spec 3561 1 3562
spec 3555 1420 3563
spec 3550 0 3564
mp 369 3565 471
mp 2321 3566 2380
= 3383 658
imp 1129 3568
imp 656 3569
= 3398 11
imp 1133 3571
imp 662 3572
all 3573
spec 673 96 674
spec 3574 359 3575
spec 3570 993 3576
mp 654 3577 986
mp 1128 3578 1199
subst 3545 3546 1421 3567 3579
mp 3520 3544 3580
= 679 0
+ 683 1995
+ 682 1209
= 3584 682
+ 691 1214
= 3586 691
+ 697 2001
= 3588 3449
imp 3587 3589
imp 595 3590
+ 703 1225
= 3592 8
+ 709 2008
= 3594 491
imp 3593 3595
imp 595 3596
all 3597
+ 716 1238
= 3599 8
+ 722 2016
= 3601 217
imp 3600 3602
imp 608 3603
all 3604
all 3605
spec 2295 1209 2296
spec 3606 54 3607
spec 3598 682 3608
spec 3591 0 3609
mp 595 3610 638
+ 751 1273
= 3612 751
imp 750 3613
imp 369 3614
+ 759 1281
= 3616 404
imp 758 3617
imp 369 3618
all 3619
+ 768 1290
= 3621 217
imp 767 3622
imp 409 3623
all 3624
all 3625
spec 1067 685 1068
spec 3626 1 3627
spec 3620 357 3628
spec 3615 8 3629
mp 369 3630 471
mp 748 3631 850
mp 3585 3611 3632
= 679 857
imp 88 3634
imp 856 3635
spec 871 0 872
spec 870 683 3637
spec 3636 1995 3638
mp 854 3639 919
mp 2152 3640 2198
subst 3582 3583 3443 3633 3641
spec 197 0 245
subst 3523 196 3443 3642 3643
mp 3519 3581 3644
subst 3442 3444 1845 3518 3645
refl 3431
law 3647
subst 3441 3431 1845 3646 3648
= 3432 1845
= 3375 2242
= 3439 2244
imp 1394 3652
imp 3651 3653
= 3396 8
+ 3396 1
= 3656 11
imp 1394 3657
imp 3655 3658
all 3659
= 3417 8
+ 3417 20
= 3662 11
imp 187 3663
imp 3661 3664
all 3665
all 3666
spec 194 3432 245
spec 3667 1 3668
spec 3660 1845 3669
spec 3654 1210 3670
= 3375 0
+ 54 3381
+ 54 3374
= 3674 0
= 3381 2269
= 3374 0
= 3674 857
imp 3677 3678
imp 856 3679
= 3395 0
+ 54 3395
= 3682 11
imp 3681 3683
imp 861 3684
all 3685
spec 871 3381 872
spec 3686 683 3687
spec 3680 2269 3688
mp 854 3689 919
+ 55 686
+ 3691 364
+ 686 363
= 3693 1420
+ 694 378
= 3695 1425
+ 55 694
+ 3697 385
= 3698 2271
imp 3696 3699
imp 476 3700
+ 706 398
= 3702 8
+ 55 706
+ 3704 402
= 3705 491
imp 3703 3706
imp 476 3707
all 3708
+ 719 417
= 3710 8
+ 55 719
+ 3712 421
= 3713 217
imp 3711 3714
imp 496 3715
all 3716
all 3717
+ 395 2024
+ 3719 96
= 3720 8
+ 55 3719
+ 3722 436
= 3723 217
imp 3721 3724
imp 496 3725
all 3726
all 3727
all 3728
spec 525 686 538
spec 3729 363 3730
spec 3718 54 3731
spec 3709 1420 3732
spec 3701 0 3733
mp 476 3734 544
+ 752 480
= 3736 1457
imp 2045 3737
imp 476 3738
+ 760 489
= 3740 491
imp 2051 3741
imp 476 3742
all 3743
+ 769 500
= 3745 217
imp 2058 3746
imp 496 3747
all 3748
all 3749
+ 55 2024
+ 3751 436
= 3752 217
imp 2066 3753
imp 496 3754
all 3755
all 3756
all 3757
spec 525 685 538
spec 3758 362 3759
spec 3750 54 3760
spec 3744 362 3761
spec 3739 8 3762
mp 476 3763 544
mp 2043 3764 2149
mp 3694 3735 3765
= 16 3691
+ 346 694
= 3373 3768
+ 3768 0
= 3374 3770
imp 657 3771
imp 3769 3772
= 3394 8
= 3395 11
imp 663 3775
imp 3774 3776
all 3777
= 3415 8
+ 3415 20
= 3780 11
imp 187 3781
imp 3779 3782
all 3783
all 3784
spec 194 16 245
spec 3785 237 3786
spec 3778 3691 3787
spec 3773 364 3788
= 3373 0
+ 1995 687
+ 1209 686
= 3792 686
+ 1214 694
= 3794 694
+ 2001 698
= 3796 3697
imp 3795 3797
imp 476 3798
+ 1225 706
= 3800 8
+ 2008 710
= 3802 491
imp 3801 3803
imp 476 3804
all 3805
+ 1238 719
= 3807 8
+ 2016 723
= 3809 217
imp 3808 3810
imp 496 3811
all 3812
all 3813
spec 2035 686 2036
spec 3814 54 3815
spec 3806 686 3816
spec 3799 0 3817
mp 476 3818 544
+ 685 685
= 3820 685
+ 693 693
= 3822 693
+ 1273 752
= 3824 752
imp 3823 3825
imp 595 3826
+ 705 705
= 3828 8
+ 1281 760
= 3830 491
imp 3829 3831
imp 595 3832
all 3833
+ 718 718
= 3835 8
+ 1290 769
= 3837 217
imp 3836 3838
imp 608 3839
all 3840
all 3841
+ 2067 616
= 3843 217
imp 2066 3844
imp 608 3845
all 3846
all 3847
all 3848
spec 631 685 632
spec 3849 685 3850
spec 3842 54 3851
spec 3834 685 3852
spec 3827 8 3853
mp 595 3854 638
+ 684 684
= 3856 684
+ 692 692
= 3858 692
+ 794 794
= 3860 794
imp 3859 3861
imp 369 3862
+ 704 704
= 3864 8
+ 801 801
= 3866 404
imp 3865 3867
imp 369 3868
all 3869
+ 717 717
= 3871 8
+ 809 809
= 3873 217
imp 3872 3874
imp 409 3875
all 3876
all 3877
spec 2113 684 2114
spec 3878 1 3879
spec 3870 684 3880
spec 3863 20 3881
mp 369 3882 471
+ 821 821
= 3884 821
imp 369 3885
imp 369 3886
= 368 8
= 3884 404
imp 3888 3889
imp 369 3890
all 3891
= 3884 217
imp 3888 3893
imp 409 3894
all 3895
all 3896
+ 821 436
= 3898 217
imp 2134 3899
imp 409 3900
all 3901
all 3902
all 3903
spec 452 1 465
spec 3904 1 3905
spec 3897 1 3906
spec 3892 1 3907
spec 3887 96 3908
mp 369 3909 471
mp 369 3910 471
mp 3857 3883 3911
mp 3821 3855 3912
mp 3793 3819 3913
= 3373 2155
imp 187 3915
imp 2154 3916
= 3394 11
imp 862 3918
imp 40 3919
all 3920
spec 193 8 2163
spec 3921 1995 3922
spec 3917 687 3923
mp 2152 3924 2198
mp 853 3925 982
subst 3790 3791 3691 3914 3926
mp 3767 3789 3927
mp 653 3928 1203
subst 3677 3692 2269 3766 3929
mp 3676 3690 3930
subst 3675 2270 1845 2302 3931
spec 197 3381 245
subst 3672 3673 1845 3932 3933
mp 3650 3671 3934
mp 1390 3935 1703
subst 3440 2208 1845 2240 3936
subst 3440 1845 3431 3649 3937
mp 3437 3438 3938
intro 3939
mp 3393 3435 3940
+ 3383 0
= 3942 3373
imp 3943 83
all 3944
imp 3945 83
+ 3398 0
= 3947 3394
imp 3948 83
all 3949
imp 3950 83
+ 3394 8
= 3404 3952
imp 3953 83
all 3954
imp 3955 83
imp 166 3956
imp 3951 3957
+ 3533 0
= 3959 3415
imp 3960 83
all 3961
imp 3962 83
+ 3535 0
+ 3415 8
= 3964 3965
imp 3966 83
all 3967
imp 3968 83
imp 92 3969
imp 3963 3970
all 3971
+ 269 428
+ 3973 0
= 3974 96
imp 3975 83
all 3976
imp 3977 83
+ 3973 20
+ 3979 0
= 3980 119
imp 3981 83
all 3982
imp 3983 83
imp 92 3984
imp 3978 3985
all 3986
all 3987
spec 128 3430 245
spec 3988 16 3989
spec 3972 147 3990
spec 3958 237 3991
= 1714 20
imp 3993 83
all 3994
imp 3995 83
+ 207 0
= 3997 8
imp 3998 83
all 3999
imp 4000 83
= 3947 21
imp 4002 83
all 4003
imp 4004 83
imp 4001 4005
imp 3996 4006
= 263 96
imp 4008 83
all 4009
imp 4010 83
= 1730 119
imp 4012 83
all 4013
imp 4014 83
imp 92 4015
imp 4011 4016
all 4017
spec 1752 0 1753
spec 4018 96 4019
spec 4007 8 4020
imp 678 1772
spec 94 9 245
spec 4022 0 4023
subst 232 0 9 245 2587
mp 3523 4024 4025
mp 166 4021 4026
imp 1129 4001
spec 94 96 245
spec 4028 8 4029
= 0 20
refl 8
law 4032
subst 4031 8 96 245 4033
mp 186 4030 4034
mp 249 4027 4035
mp 3946 3992 4036
mp 3369 4037 245
mp 3389 3941 4038
mp 3380 3382 4039
intro 4040
mp 3370 3372 4041
mp 2547 3365 4042
intro 4043
mp 241 2599 4044
intro 4045
intro 4046
mp 101 245 245
mp 234 4047 4048
intro 4049
spec 1774 20 1775
mp 236 4051 245
mp 101 4050 4052
mp 244 245 4053
intro 4054
+ 283 8
s 4056
+ 4057 0
= 4058 4056
imp 4059 83
all 4060
imp 4061 83
+ 290 0
spec 143 4063 245
+ 1777 262
+ 4065 0
= 4066 4056
imp 4067 83
all 4068
imp 4069 83
= 4058 4065
imp 4071 83
all 4072
imp 4073 83
+ 302 20
s 4075
+ 4076 0
+ 1798 269
= 4077 4078
imp 4079 83
all 4080
imp 4081 83
+ 4078 0
= 4083 8
imp 4084 83
all 4085
imp 4086 83
= 4077 8
imp 4088 83
all 4089
imp 4090 83
imp 4087 4091
imp 4082 4092
+ 322 96
s 4094
+ 4095 0
= 4096 20
imp 4097 83
all 4098
imp 4099 83
= 4096 8
imp 4101 83
all 4102
imp 4103 83
imp 92 4104
imp 4100 4105
all 4106
+ 10 237
s 4063
spec 109 4109 245
spec 4107 4108 4110
spec 4093 4063 4111
+ 4109 1
= 4113 4108
spec 4072 1 245
+ 4057 1
= 4116 0
= 0 4065
= 4065 0
+ 2318 364
+ 2324 385
= 4121 1856
imp 383 4122
imp 476 4123
+ 2331 402
= 4125 491
imp 400 4126
imp 476 4127
all 4128
+ 2339 421
= 4130 217
imp 419 4131
imp 496 4132
all 4133
all 4134
spec 2353 363 2354
spec 4135 54 4136
spec 4129 351 4137
spec 4124 0 4138
mp 476 4139 544
mp 367 4140 651
= 4065 2385
imp 657 4142
imp 2384 4143
= 4078 11
imp 663 4145
imp 2389 4146
all 4147
spec 2400 237 2401
spec 4148 2318 4149
spec 4144 364 4150
mp 2382 4151 2477
mp 653 4152 1203
subst 4119 4120 1845 4141 4153
refl 4108
law 4155
subst 4118 4108 1845 4154 4156
= 4109 1845
= 4057 2242
= 4116 2244
imp 1394 4160
imp 4159 4161
= 4076 8
+ 4076 1
= 4164 11
imp 1394 4165
imp 4163 4166
all 4167
= 4095 8
+ 4095 20
= 4170 11
imp 187 4171
imp 4169 4172
all 4173
all 4174
spec 194 4109 245
spec 4175 1 4176
spec 4168 1845 4177
spec 4162 1210 4178
= 4057 0
+ 54 4063
+ 54 4056
= 4182 0
= 4063 2269
= 4056 0
= 4182 857
imp 4185 4186
imp 856 4187
= 4075 0
+ 54 4075
= 4190 11
imp 4189 4191
imp 861 4192
all 4193
spec 871 4063 872
spec 4194 683 4195
spec 4188 2269 4196
mp 854 4197 919
+ 1421 1995
+ 1420 1209
= 4200 1420
+ 1425 1214
= 4202 1425
+ 1428 2001
= 4204 2271
imp 4203 4205
imp 595 4206
+ 1433 1225
= 4208 8
+ 1436 2008
= 4210 491
imp 4209 4211
imp 595 4212
all 4213
+ 1442 1238
= 4215 8
+ 1445 2016
= 4217 217
imp 4216 4218
imp 608 4219
all 4220
all 4221
spec 3481 1209 3482
spec 4222 54 4223
spec 4214 1420 4224
spec 4207 0 4225
mp 595 4226 638
+ 1457 1273
= 4228 1457
imp 1543 4229
imp 476 4230
+ 1462 1281
= 4232 491
imp 1549 4233
imp 476 4234
all 4235
+ 1468 1290
= 4237 217
imp 1556 4238
imp 496 4239
all 4240
all 4241
spec 3510 685 3511
spec 4242 54 4243
spec 4236 362 4244
spec 4231 8 4245
mp 476 4246 544
mp 1541 4247 1645
mp 4201 4227 4248
= 283 3521
= 4056 3524
imp 88 4251
imp 4250 4252
= 302 8
= 4075 11
imp 187 4255
imp 4254 4256
all 4257
= 322 8
+ 322 20
= 4260 11
imp 187 4261
imp 4259 4262
all 4263
all 4264
spec 194 290 245
spec 4265 0 4266
spec 4258 1421 4267
spec 4253 1995 4268
mp 1482 4269 1672
mp 2152 4270 2198
subst 4185 4199 2269 4249 4271
mp 4184 4198 4272
subst 4183 2270 1845 2302 4273
spec 197 4063 245
subst 4180 4181 1845 4274 4275
mp 4158 4179 4276
mp 1390 4277 1703
subst 4117 2208 1845 2240 4278
subst 4117 1845 4108 4157 4279
mp 4114 4115 4280
intro 4281
mp 4074 4112 4282
= 3298 283
imp 4284 83
all 4285
imp 4286 83
= 3303 302
imp 4288 83
all 4289
imp 4290 83
+ 302 8
= 4083 4292
imp 4293 83
all 4294
imp 4295 83
imp 274 4296
imp 4291 4297
= 3315 322
imp 4299 83
all 4300
imp 4301 83
+ 322 8
= 3320 4303
imp 4304 83
all 4305
imp 4306 83
imp 92 4307
imp 4302 4308
all 4309
spec 3344 290 3345
spec 4310 237 4311
spec 4298 0 4312
spec 3354 8 3355
mp 1713 4314 245
spec 93 8 2579
mp 232 4316 245
mp 158 4315 4317
mp 4287 4313 4318
mp 2547 4319 2589
mp 4070 4283 4320
mp 4062 4064 4321
intro 4322
mp 1768 1776 4323
mp 249 1763 4324
intro 4325
mp 240 245 4326
= 20 237
= 112 8
imp 4329 83
all 4330
imp 4331 83
= 11 111
imp 4333 83
all 4334
imp 4335 83
imp 4336 862
imp 4332 4337
spec 173 20 245
spec 4338 237 4339
= 2607 96
imp 4341 83
all 4342
imp 4343 83
imp 4344 83
spec 2624 20 2625
+ 2606 96
s 4347
+ 4348 0
= 4349 4347
imp 4350 83
all 4351
imp 4352 83
+ 2683 20
spec 143 4354 245
+ 237 2606
+ 4356 0
= 4357 4347
imp 4358 83
all 4359
imp 4360 83
= 4349 4356
imp 4362 83
all 4363
imp 4364 83
+ 2613 111
s 4366
+ 4367 0
+ 262 2613
= 4368 4369
imp 4370 83
all 4371
imp 4372 83
+ 4369 0
= 4374 8
imp 4375 83
all 4376
imp 4377 83
= 4368 8
imp 4379 83
all 4380
imp 4381 83
imp 4378 4382
imp 4373 4383
s 321
+ 4385 207
s 4386
+ 4387 0
= 4388 20
imp 4389 83
all 4390
imp 4391 83
= 4388 8
imp 4393 83
all 4394
imp 4395 83
imp 92 4396
imp 4392 4397
all 4398
+ 130 2683
s 4354
spec 109 4401 245
spec 4399 4400 4402
spec 4384 4354 4403
+ 4401 1
= 4405 4400
spec 4363 1 245
+ 4348 1
= 4408 0
+ 370 2695
+ 360 4410
+ 51 4411
= 0 4356
= 4356 0
+ 370 356
+ 360 4415
+ 51 4416
+ 4417 2702
+ 4416 2701
= 4419 4411
+ 347 372
+ 199 4421
+ 4422 2706
+ 347 2708
+ 199 4424
= 4423 4425
+ 51 4422
+ 4427 2712
+ 51 4425
= 4428 4429
imp 4426 4430
imp 369 4431
+ 375 392
+ 355 4433
+ 4434 2718
= 4435 8
+ 51 4434
+ 4437 2721
= 4438 404
imp 4436 4439
imp 369 4440
all 4441
+ 395 411
+ 371 4443
+ 4444 2727
= 4445 8
+ 51 4444
+ 4447 2730
= 4448 217
imp 4446 4449
imp 409 4450
all 4451
all 4452
+ 414 430
+ 391 4454
+ 4455 96
= 4456 8
+ 51 4455
+ 4458 436
= 4459 217
imp 4457 4460
imp 409 4461
all 4462
all 4463
all 4464
spec 452 4416 465
spec 4465 2701 4466
spec 4453 1 4467
spec 4442 4411 4468
spec 4432 0 4469
mp 369 4470 471
+ 4415 350
= 4472 4410
+ 4421 381
= 4474 4424
+ 51 4421
+ 4476 2746
+ 51 4424
= 4477 4478
imp 4475 4479
imp 369 4480
+ 4433 1223
= 4482 8
+ 51 4433
+ 4484 2754
= 4485 404
imp 4483 4486
imp 369 4487
all 4488
+ 4443 1236
= 4490 8
+ 51 4443
+ 4492 2762
= 4493 217
imp 4491 4494
imp 409 4495
all 4496
all 4497
+ 4454 96
= 4499 8
+ 51 4454
+ 4501 436
= 4502 217
imp 4500 4503
imp 409 4504
all 4505
all 4506
all 4507
spec 452 4415 465
spec 4508 350 4509
spec 4498 1 4510
spec 4489 4410 4511
spec 4481 8 4512
mp 369 4513 471
+ 55 372
+ 4515 553
+ 55 2708
= 4516 4517
imp 2777 4518
imp 476 4519
+ 55 392
+ 4521 1323
= 4522 491
imp 2784 4523
imp 476 4524
all 4525
+ 55 411
+ 4527 1331
= 4528 217
imp 2791 4529
imp 496 4530
all 4531
all 4532
+ 55 430
+ 4534 436
= 4535 217
imp 577 4536
imp 496 4537
all 4538
all 4539
all 4540
spec 525 356 538
spec 4541 349 4542
spec 4533 54 4543
spec 4526 2695 4544
spec 4520 20 4545
mp 476 4546 544
mp 2775 4547 2841
mp 4473 4514 4548
mp 4420 4471 4549
= 130 4417
+ 360 4422
= 237 4552
+ 4552 0
= 4356 4554
imp 2846 4555
imp 4553 4556
= 4369 11
imp 2850 4558
imp 668 4559
all 4560
= 1743 11
imp 187 4562
imp 1654 4563
all 4564
all 4565
spec 194 130 245
spec 4566 2683 4567
spec 4561 4417 4568
spec 4557 2702 4569
= 614 0
+ 370 684
+ 360 4572
+ 51 4573
+ 683 4574
+ 682 4573
= 4576 4416
+ 347 692
+ 199 4578
+ 691 4579
= 4580 4422
+ 51 4579
+ 697 4582
= 4583 4427
imp 4581 4584
imp 369 4585
+ 375 704
+ 355 4587
+ 703 4588
= 4589 8
+ 51 4588
+ 709 4591
= 4592 404
imp 4590 4593
imp 369 4594
all 4595
+ 395 717
+ 371 4597
+ 716 4598
= 4599 8
+ 51 4598
+ 722 4601
= 4602 217
imp 4600 4603
imp 409 4604
all 4605
all 4606
spec 740 4573 741
spec 4607 1 4608
spec 4596 4416 4609
spec 4586 0 4610
mp 369 4611 471
+ 357 4572
= 4613 4415
+ 373 4578
= 4615 4421
+ 51 4578
+ 751 4617
= 4618 4476
imp 4616 4619
imp 369 4620
+ 393 4587
= 4622 8
+ 51 4587
+ 759 4624
= 4625 404
imp 4623 4626
imp 369 4627
all 4628
+ 412 4597
= 4630 8
+ 51 4597
+ 768 4632
= 4633 217
imp 4631 4634
imp 409 4635
all 4636
all 4637
spec 1067 4572 1068
spec 4638 1 4639
spec 4629 4415 4640
spec 4621 8 4641
mp 369 4642 471
+ 55 692
+ 550 4644
= 4645 4515
imp 793 4646
imp 595 4647
+ 55 704
+ 559 4649
= 4650 491
imp 800 4651
imp 595 4652
all 4653
+ 55 717
+ 568 4655
= 4656 217
imp 808 4657
imp 608 4658
all 4659
all 4660
+ 578 616
= 4662 217
imp 577 4663
imp 608 4664
all 4665
all 4666
all 4667
spec 631 356 632
spec 4668 684 4669
spec 4661 54 4670
spec 4654 356 4671
spec 4648 20 4672
mp 595 4673 638
mp 791 4674 849
mp 4614 4643 4675
mp 4577 4612 4676
= 20 4574
= 614 857
imp 862 4679
imp 856 4680
= 988 11
imp 1129 4682
imp 861 4683
all 4684
spec 871 20 872
spec 4685 683 4686
spec 4681 4574 4687
mp 854 4688 919
+ 360 4579
= 0 4690
= 4690 0
+ 1 20
spec 6 20 245
+ 1 4573
+ 1 4579
= 4696 5
= 4579 0
+ 1 4572
+ 1 4578
= 4700 5
= 4578 0
+ 20 1
add0 20
law 4704
+ 20 684
+ 96 692
= 4707 97
refl 4706
law 4709
subst 4708 684 1 948 4710
= 4578 952
spec 56 20 245
refl 4572
law 4714
subst 4712 370 20 4713 4715
subst 4702 4706 4703 4711 4716
subst 4702 4703 20 4705 4717
refl 4699
law 4719
subst 4701 4572 20 4718 4720
+ 0 4578
= 4579 4722
refl 4573
law 4724
subst 4723 360 1 1183 4725
subst 4698 4699 4693 4721 4726
subst 4698 4693 20 4694 4727
refl 4695
law 4729
subst 4697 4573 20 4728 4730
+ 0 4579
= 4690 4732
refl 4574
law 4734
subst 4733 51 1 976 4735
subst 4692 4695 4693 4731 4736
subst 4692 4693 20 4694 4737
subst 4691 4574 20 4738 4735
mp 4678 4689 4739
subst 4571 4575 4417 4677 4740
spec 197 20 245
subst 1977 680 4417 4741 4742
mp 4551 4570 4743
mp 2845 4744 2928
subst 4414 4418 4412 4550 4745
refl 4400
law 4747
subst 4413 4400 4412 4746 4748
+ 4412 1210
+ 4411 1209
= 4751 4411
+ 4425 1214
= 4753 4425
+ 4429 1217
= 4755 4429
imp 4754 4756
imp 369 4757
+ 375 2943
+ 355 4759
+ 4760 1225
= 4761 8
+ 51 4760
+ 4763 1229
= 4764 404
imp 4762 4765
imp 369 4766
all 4767
+ 395 2954
+ 371 4769
+ 4770 1238
= 4771 8
+ 51 4770
+ 4773 1242
= 4774 217
imp 4772 4775
imp 409 4776
all 4777
all 4778
+ 414 2966
+ 391 4780
+ 4781 96
= 4782 8
+ 51 4781
+ 4784 436
= 4785 217
imp 4783 4786
imp 409 4787
all 4788
all 4789
all 4790
spec 452 4411 465
spec 4791 1209 4792
spec 4779 1 4793
spec 4768 4411 4794
spec 4758 0 4795
mp 369 4796 471
+ 4410 685
= 4798 4410
+ 4424 693
= 4800 4424
+ 4478 1273
= 4802 4478
imp 4801 4803
imp 369 4804
+ 4759 705
= 4806 8
+ 51 4759
+ 4808 1281
= 4809 404
imp 4807 4810
imp 369 4811
all 4812
+ 4769 718
= 4814 8
+ 51 4769
+ 4816 1290
= 4817 217
imp 4815 4818
imp 409 4819
all 4820
all 4821
+ 4780 96
= 4823 8
+ 51 4780
+ 4825 436
= 4826 217
imp 4824 4827
imp 409 4828
all 4829
all 4830
all 4831
spec 452 4410 465
spec 4832 685 4833
spec 4822 1 4834
spec 4813 4410 4835
spec 4805 8 4836
mp 369 4837 471
+ 4517 794
= 4839 4517
imp 3029 4840
imp 476 4841
+ 55 2943
+ 4843 801
= 4844 491
imp 3035 4845
imp 476 4846
all 4847
+ 55 2954
+ 4849 809
= 4850 217
imp 3043 4851
imp 496 4852
all 4853
all 4854
+ 55 2966
+ 4856 436
= 4857 217
imp 3052 4858
imp 496 4859
all 4860
all 4861
all 4862
spec 525 2695 538
spec 4863 684 4864
spec 4855 54 4865
spec 4848 2695 4866
spec 4842 20 4867
mp 476 4868 544
mp 3027 4869 3099
mp 4799 4838 4870
mp 4752 4797 4871
= 4401 4412
+ 360 4425
= 4348 4874
+ 4874 0
= 4408 4876
imp 1394 4877
imp 4875 4878
= 4367 8
+ 4367 1
= 4881 11
imp 1394 4882
imp 4880 4883
all 4884
= 4387 8
+ 4387 20
= 4887 11
imp 187 4888
imp 4886 4889
all 4890
all 4891
spec 194 4401 245
spec 4892 1 4893
spec 4885 4412 4894
spec 4879 1210 4895
= 4348 0
+ 54 4354
+ 54 4347
= 4899 0
+ 370 349
+ 360 4901
+ 51 4902
+ 683 4903
+ 682 4902
= 4905 4411
+ 347 380
+ 199 4907
+ 691 4908
= 4909 4425
+ 51 4908
+ 697 4911
= 4912 4429
imp 4910 4913
imp 369 4914
+ 375 1222
+ 355 4916
+ 703 4917
= 4918 8
+ 51 4917
+ 709 4920
= 4921 404
imp 4919 4922
imp 369 4923
all 4924
+ 395 1235
+ 371 4926
+ 716 4927
= 4928 8
+ 51 4927
+ 722 4930
= 4931 217
imp 4929 4932
imp 409 4933
all 4934
all 4935
spec 740 4902 741
spec 4936 1 4937
spec 4925 4411 4938
spec 4915 0 4939
mp 369 4940 471
+ 357 4901
= 4942 4410
+ 373 4907
= 4944 4424
+ 51 4907
+ 751 4946
= 4947 4478
imp 4945 4948
imp 369 4949
+ 393 4916
= 4951 8
+ 51 4916
+ 759 4953
= 4954 404
imp 4952 4955
imp 369 4956
all 4957
+ 412 4926
= 4959 8
+ 51 4926
+ 768 4961
= 4962 217
imp 4960 4963
imp 409 4964
all 4965
all 4966
spec 1067 4901 1068
spec 4967 1 4968
spec 4958 4410 4969
spec 4950 8 4970
mp 369 4971 471
+ 55 380
+ 550 4973
= 4974 4517
imp 2777 4975
imp 595 4976
+ 55 1222
+ 559 4978
= 4979 491
imp 2784 4980
imp 595 4981
all 4982
+ 55 1235
+ 568 4984
= 4985 217
imp 2791 4986
imp 608 4987
all 4988
all 4989
spec 4668 349 4669
spec 4990 54 4991
spec 4983 2695 4992
spec 4977 20 4993
mp 595 4994 638
mp 2775 4995 2841
mp 4943 4972 4996
mp 4906 4941 4997
= 4354 4903
= 4347 0
= 4899 857
imp 5000 5001
imp 856 5002
= 4366 0
+ 54 4366
= 5005 11
imp 5004 5006
imp 861 5007
all 5008
spec 871 4354 872
spec 5009 683 5010
spec 5003 4903 5011
mp 854 5012 919
+ 2702 4574
+ 2701 4573
= 5015 4902
+ 2706 4579
= 5017 4908
+ 2712 4582
= 5019 4911
imp 5018 5020
imp 369 5021
+ 2718 4588
= 5023 8
+ 2721 4591
= 5025 404
imp 5024 5026
imp 369 5027
all 5028
+ 2727 4598
= 5030 8
+ 2730 4601
= 5032 217
imp 5031 5033
imp 409 5034
all 5035
all 5036
+ 391 1251
+ 5038 96
= 5039 8
+ 51 5038
+ 5041 436
= 5042 217
imp 5040 5043
imp 409 5044
all 5045
all 5046
all 5047
spec 452 2701 465
spec 5048 4573 5049
spec 5037 1 5050
spec 5029 4902 5051
spec 5022 0 5052
mp 369 5053 471
+ 350 4572
= 5055 4901
+ 381 4578
= 5057 4907
+ 2746 4617
= 5059 4946
imp 5058 5060
imp 369 5061
+ 1223 4587
= 5063 8
+ 2754 4624
= 5065 404
imp 5064 5066
imp 369 5067
all 5068
+ 1236 4597
= 5070 8
+ 2762 4632
= 5072 217
imp 5071 5073
imp 409 5074
all 5075
all 5076
+ 51 1251
+ 5078 436
= 5079 217
imp 1298 5080
imp 409 5081
all 5082
all 5083
all 5084
spec 452 350 465
spec 5085 4572 5086
spec 5077 1 5087
spec 5069 4901 5088
spec 5062 8 5089
mp 369 5090 471
+ 553 4644
= 5092 4973
imp 1316 5093
imp 595 5094
+ 1323 4649
= 5096 491
imp 1322 5097
imp 595 5098
all 5099
+ 1331 4655
= 5101 217
imp 1330 5102
imp 608 5103
all 5104
all 5105
+ 1340 616
= 5107 217
imp 1339 5108
imp 608 5109
all 5110
all 5111
all 5112
spec 631 349 632
spec 5113 684 5114
spec 5106 54 5115
spec 5100 349 5116
spec 5095 20 5117
mp 595 5118 638
mp 1314 5119 1386
mp 5056 5091 5120
mp 5016 5054 5121
+ 360 2706
= 2606 5123
+ 5123 0
= 4347 5125
imp 862 5126
imp 5124 5127
= 2613 8
= 4366 11
imp 1129 5130
imp 5129 5131
all 5132
= 4385 8
+ 4385 20
= 5135 11
imp 187 5136
imp 5134 5137
all 5138
all 5139
spec 194 2683 245
spec 5140 20 5141
spec 5133 2702 5142
spec 5128 4574 5143
mp 2845 5144 2928
mp 4678 5145 4739
subst 5000 5014 4903 5122 5146
mp 4999 5013 5147
subst 4900 4904 4412 4998 5148
spec 197 4354 245
subst 4897 4898 4412 5149 5150
mp 4873 4896 5151
mp 1390 5152 1703
subst 4409 4750 4412 4872 5153
subst 4409 4412 4400 4749 5154
mp 4406 4407 5155
intro 5156
mp 4365 4404 5157
= 1714 2606
imp 5159 83
all 5160
imp 5161 83
= 263 2613
imp 5163 83
all 5164
imp 5165 83
+ 2613 8
= 4374 5167
imp 5168 83
all 5169
imp 5170 83
imp 2618 5171
imp 5166 5172
= 270 4385
imp 5174 83
all 5175
imp 5176 83
+ 4385 8
= 1744 5178
imp 5179 83
all 5180
imp 5181 83
imp 92 5182
imp 5177 5183
all 5184
+ 321 0
= 5186 96
imp 5187 83
all 5188
imp 5189 83
+ 1660 0
= 5191 119
imp 5192 83
all 5193
imp 5194 83
imp 92 5195
imp 5190 5196
all 5197
all 5198
spec 128 130 245
spec 5199 2683 5200
spec 5185 2683 5201
spec 5173 20 5202
mp 5162 5203 245
mp 4344 5204 245
mp 4361 5158 5205
mp 4353 4355 5206
intro 5207
mp 4345 4346 5208
mp 2565 4340 5209
= 1714 262
imp 5211 83
all 5212
imp 5213 83
imp 5214 83
imp 2547 83
imp 5216 4336
spec 184 20 245
spec 5217 237 5218
+ 188 262
s 5220
+ 5221 0
= 5222 5220
imp 5223 83
all 5224
imp 5225 83
+ 21 237
spec 143 5227 245
+ 3383 237
+ 5229 0
= 5230 5220
imp 5231 83
all 5232
imp 5233 83
= 5222 5229
imp 5235 83
all 5236
imp 5237 83
+ 210 269
s 5239
+ 5240 0
+ 3398 262
= 5241 5242
imp 5243 83
all 5244
imp 5245 83
+ 5242 0
= 5247 8
imp 5248 83
all 5249
imp 5250 83
= 5241 8
imp 5252 83
all 5253
imp 5254 83
imp 5251 5255
imp 5246 5256
+ 207 111
+ 5258 321
s 5259
+ 5260 0
= 5261 20
imp 5262 83
all 5263
imp 5264 83
= 5261 8
imp 5266 83
all 5267
imp 5268 83
imp 92 5269
imp 5265 5270
all 5271
+ 3430 130
s 5227
spec 109 5274 245
spec 5272 5273 5275
spec 5257 5227 5276
+ 5274 1
= 5278 5273
spec 5236 1 245
+ 5221 1
= 5281 0
+ 346 4901
+ 51 5283
= 0 5229
= 5229 0
+ 1421 4417
+ 1420 4416
= 5288 5283
+ 1425 4422
+ 370 4907
= 5290 5291
+ 1428 4427
+ 51 5291
= 5293 5294
imp 5292 5295
imp 369 5296
+ 1433 4434
= 5298 8
+ 1436 4437
= 5300 404
imp 5299 5301
imp 369 5302
all 5303
+ 1442 4444
= 5305 8
+ 1445 4447
= 5307 217
imp 5306 5308
imp 409 5309
all 5310
all 5311
+ 3474 436
= 5313 217
imp 3473 5314
imp 409 5315
all 5316
all 5317
all 5318
spec 452 1420 465
spec 5319 4416 5320
spec 5312 1 5321
spec 5304 5283 5322
spec 5297 0 5323
mp 369 5324 471
+ 362 4415
= 5326 4901
+ 377 4421
= 5328 4907
+ 1457 4476
+ 55 4907
= 5330 5331
imp 5329 5332
imp 476 5333
+ 397 4433
= 5335 8
+ 1462 4484
= 5337 491
imp 5336 5338
imp 476 5339
all 5340
+ 416 4443
= 5342 8
+ 1468 4492
= 5344 217
imp 5343 5345
imp 496 5346
all 5347
all 5348
spec 3510 4415 3511
spec 5349 54 5350
spec 5341 4901 5351
spec 5334 8 5352
mp 476 5353 544
+ 551 4515
= 5355 4973
imp 1922 5356
imp 595 5357
+ 560 4521
= 5359 491
imp 1928 5360
imp 595 5361
all 5362
+ 569 4527
= 5364 217
imp 1935 5365
imp 608 5366
all 5367
all 5368
+ 1604 616
= 5370 217
imp 1603 5371
imp 608 5372
all 5373
all 5374
all 5375
spec 631 361 632
spec 5376 356 5377
spec 5369 54 5378
spec 5363 349 5379
spec 5358 20 5380
mp 595 5381 638
mp 1920 5382 1965
mp 5327 5354 5383
mp 5289 5325 5384
= 5229 3524
imp 1977 5386
imp 3522 5387
= 5242 11
imp 657 5389
imp 3528 5390
all 5391
spec 3540 130 3541
spec 5392 1421 5393
spec 5388 4417 5394
mp 3520 5395 3580
mp 4551 5396 4743
subst 5286 5287 5284 5385 5397
refl 5273
law 5399
subst 5285 5273 5284 5398 5400
+ 5284 1210
+ 5283 1209
= 5403 5283
+ 5291 1214
= 5405 5291
+ 5294 1217
= 5407 5294
imp 5406 5408
imp 369 5409
+ 347 4916
+ 5411 1225
= 5412 8
+ 51 5411
+ 5414 1229
= 5415 404
imp 5413 5416
imp 369 5417
all 5418
+ 375 4926
+ 5420 1238
= 5421 8
+ 51 5420
+ 5423 1242
= 5424 217
imp 5422 5425
imp 409 5426
all 5427
all 5428
+ 414 1250
+ 395 5430
+ 5431 96
= 5432 8
+ 51 5431
+ 5434 436
= 5435 217
imp 5433 5436
imp 409 5437
all 5438
all 5439
all 5440
spec 452 5283 465
spec 5441 1209 5442
spec 5429 1 5443
spec 5419 5283 5444
spec 5410 0 5445
mp 369 5446 471
+ 4901 685
= 5448 4901
+ 4907 693
= 5450 4907
+ 5331 1273
= 5452 5331
imp 5451 5453
imp 476 5454
+ 4916 705
= 5456 8
+ 55 4916
+ 5458 1281
= 5459 491
imp 5457 5460
imp 476 5461
all 5462
+ 4926 718
= 5464 8
+ 55 4926
+ 5466 1290
= 5467 217
imp 5465 5468
imp 496 5469
all 5470
all 5471
+ 5430 96
= 5473 8
+ 55 5430
+ 5475 436
= 5476 217
imp 5474 5477
imp 496 5478
all 5479
all 5480
all 5481
spec 525 4901 538
spec 5482 685 5483
spec 5472 54 5484
spec 5463 4901 5485
spec 5455 8 5486
mp 476 5487 544
+ 4973 794
= 5489 4973
imp 1316 5490
imp 476 5491
+ 4978 801
= 5493 491
imp 1322 5494
imp 476 5495
all 5496
+ 4984 809
= 5498 217
imp 1330 5499
imp 496 5500
all 5501
all 5502
+ 55 1250
+ 5504 436
= 5505 217
imp 1339 5506
imp 496 5507
all 5508
all 5509
all 5510
spec 525 349 538
spec 5511 684 5512
spec 5503 54 5513
spec 5497 349 5514
spec 5492 20 5515
mp 476 5516 544
mp 1314 5517 1386
mp 5449 5488 5518
mp 5404 5447 5519
= 5274 5284
+ 360 5291
= 5221 5522
+ 5522 0
= 5281 5524
imp 1394 5525
imp 5523 5526
= 5240 8
+ 5240 1
= 5529 11
imp 1394 5530
imp 5528 5531
all 5532
= 5260 8
+ 5260 20
= 5535 11
imp 187 5536
imp 5534 5537
all 5538
all 5539
spec 194 5274 245
spec 5540 1 5541
spec 5533 5284 5542
spec 5527 1210 5543
= 5221 0
+ 54 5227
+ 54 5220
= 5547 0
+ 370 361
+ 346 5549
+ 51 5550
+ 683 5551
+ 682 5550
= 5553 5283
+ 347 376
+ 370 5555
+ 691 5556
= 5557 5291
+ 51 5556
+ 697 5559
= 5560 5294
imp 5558 5561
imp 369 5562
+ 375 396
+ 347 5564
+ 703 5565
= 5566 8
+ 51 5565
+ 709 5568
= 5569 404
imp 5567 5570
imp 369 5571
all 5572
+ 395 415
+ 375 5574
+ 716 5575
= 5576 8
+ 51 5575
+ 722 5578
= 5579 217
imp 5577 5580
imp 409 5581
all 5582
all 5583
spec 740 5550 741
spec 5584 1 5585
spec 5573 5283 5586
spec 5563 0 5587
mp 369 5588 471
+ 357 5549
= 5590 4901
+ 373 5555
= 5592 4907
+ 55 5555
+ 751 5594
= 5595 5331
imp 5593 5596
imp 595 5597
+ 393 5564
= 5599 8
+ 55 5564
+ 759 5601
= 5602 491
imp 5600 5603
imp 595 5604
all 5605
+ 412 5574
= 5607 8
+ 55 5574
+ 768 5609
= 5610 217
imp 5608 5611
imp 608 5612
all 5613
all 5614
spec 783 5549 784
spec 5615 54 5616
spec 5606 4901 5617
spec 5598 8 5618
mp 595 5619 638
+ 55 376
+ 550 5621
= 5622 4973
imp 549 5623
imp 595 5624
+ 55 396
+ 559 5626
= 5627 491
imp 558 5628
imp 595 5629
all 5630
+ 55 415
+ 568 5632
= 5633 217
imp 567 5634
imp 608 5635
all 5636
all 5637
spec 4668 361 4669
spec 5638 54 5639
spec 5631 349 5640
spec 5625 20 5641
mp 595 5642 638
mp 547 5643 649
mp 5591 5620 5644
mp 5554 5589 5645
= 5227 5551
= 5220 0
= 5547 857
imp 5648 5649
imp 856 5650
= 5239 0
+ 54 5239
= 5653 11
imp 5652 5654
imp 861 5655
all 5656
spec 871 5227 872
spec 5657 683 5658
spec 5651 5551 5659
mp 854 5660 919
+ 346 4572
+ 51 5662
+ 5663 364
+ 5662 363
= 5665 5550
+ 370 4578
+ 5667 378
= 5668 5556
+ 51 5667
+ 5670 385
= 5671 5559
imp 5669 5672
imp 369 5673
+ 347 4587
+ 5675 398
= 5676 8
+ 51 5675
+ 5678 402
= 5679 404
imp 5677 5680
imp 369 5681
all 5682
+ 375 4597
+ 5684 417
= 5685 8
+ 51 5684
+ 5687 421
= 5688 217
imp 5686 5689
imp 409 5690
all 5691
all 5692
+ 414 2023
+ 395 5694
+ 5695 96
= 5696 8
+ 51 5695
+ 5698 436
= 5699 217
imp 5697 5700
imp 409 5701
all 5702
all 5703
all 5704
spec 452 5662 465
spec 5705 363 5706
spec 5693 1 5707
spec 5683 5550 5708
spec 5674 0 5709
mp 369 5710 471
+ 4572 362
= 5712 5549
+ 4578 377
= 5714 5555
+ 55 4578
+ 5716 480
= 5717 5594
imp 5715 5718
imp 476 5719
+ 4587 397
= 5721 8
+ 55 4587
+ 5723 489
= 5724 491
imp 5722 5725
imp 476 5726
all 5727
+ 4597 416
= 5729 8
+ 55 4597
+ 5731 500
= 5732 217
imp 5730 5733
imp 496 5734
all 5735
all 5736
+ 5694 96
= 5738 8
+ 55 5694
+ 5740 436
= 5741 217
imp 5739 5742
imp 496 5743
all 5744
all 5745
all 5746
spec 525 4572 538
spec 5747 362 5748
spec 5737 54 5749
spec 5728 5549 5750
spec 5720 8 5751
mp 476 5752 544
+ 4644 551
= 5754 5621
imp 2084 5755
imp 476 5756
+ 4649 560
= 5758 491
imp 2090 5759
imp 476 5760
all 5761
+ 4655 569
= 5763 217
imp 2097 5764
imp 496 5765
all 5766
all 5767
+ 55 2023
+ 5769 436
= 5770 217
imp 2105 5771
imp 496 5772
all 5773
all 5774
all 5775
spec 525 684 538
spec 5776 361 5777
spec 5768 54 5778
spec 5762 361 5779
spec 5757 20 5780
mp 476 5781 544
mp 2082 5782 2148
mp 5713 5753 5783
mp 5666 5711 5784
= 21 5663
+ 360 5667
= 188 5787
+ 5787 0
= 5220 5789
imp 657 5790
imp 5788 5791
= 5239 11
imp 663 5793
imp 211 5794
all 5795
= 5258 8
+ 5258 20
= 5798 11
imp 187 5799
imp 5797 5800
all 5801
all 5802
spec 194 21 245
spec 5803 237 5804
spec 5796 5663 5805
spec 5792 364 5806
= 188 0
+ 4574 687
+ 4573 686
= 5810 5662
+ 4579 694
= 5812 5667
+ 4582 698
= 5814 5670
imp 5813 5815
imp 369 5816
+ 4588 706
= 5818 8
+ 4591 710
= 5820 404
imp 5819 5821
imp 369 5822
all 5823
+ 4598 719
= 5825 8
+ 4601 723
= 5827 217
imp 5826 5828
imp 409 5829
all 5830
all 5831
+ 391 5694
+ 5833 96
= 5834 8
+ 51 5833
+ 5836 436
= 5837 217
imp 5835 5838
imp 409 5839
all 5840
all 5841
all 5842
spec 452 4573 465
spec 5843 686 5844
spec 5832 1 5845
spec 5824 5662 5846
spec 5817 0 5847
mp 369 5848 471
+ 4572 685
= 5850 4572
+ 4578 693
= 5852 4578
+ 4617 752
= 5854 5716
imp 5853 5855
imp 595 5856
+ 4587 705
= 5858 8
+ 4624 760
= 5860 491
imp 5859 5861
imp 595 5862
all 5863
+ 4597 718
= 5865 8
+ 4632 769
= 5867 217
imp 5866 5868
imp 608 5869
all 5870
all 5871
+ 51 5694
+ 5873 616
= 5874 217
imp 5739 5875
imp 608 5876
all 5877
all 5878
all 5879
spec 631 4572 632
spec 5880 685 5881
spec 5872 54 5882
spec 5864 4572 5883
spec 5857 8 5884
mp 595 5885 638
+ 4644 794
= 5887 4644
imp 3859 5888
imp 476 5889
+ 4649 801
= 5891 491
imp 3865 5892
imp 476 5893
all 5894
+ 4655 809
= 5896 217
imp 3872 5897
imp 496 5898
all 5899
all 5900
spec 5776 684 5777
spec 5901 54 5902
spec 5895 684 5903
spec 5890 20 5904
mp 476 5905 544
mp 3857 5906 3911
mp 5851 5886 5907
mp 5811 5849 5908
= 96 4690
+ 4690 0
= 188 5911
imp 187 5912
imp 5910 5913
= 111 8
= 210 11
imp 862 5916
imp 5915 5917
all 5918
= 207 8
+ 207 20
= 5921 11
imp 187 5922
imp 5920 5923
all 5924
all 5925
spec 194 20 245
spec 5926 8 5927
spec 5919 4574 5928
spec 5914 687 5929
mp 4678 5930 4739
mp 853 5931 982
subst 5808 5809 5663 5909 5932
mp 5786 5807 5933
mp 653 5934 1203
subst 5648 5664 5551 5785 5935
mp 5647 5661 5936
subst 5548 5552 5284 5646 5937
spec 197 5227 245
subst 5545 5546 5284 5938 5939
mp 5521 5544 5940
mp 1390 5941 1703
subst 5282 5402 5284 5520 5942
subst 5282 5284 5273 5401 5943
mp 5279 5280 5944
intro 5945
mp 5238 5277 5946
= 3942 188
imp 5948 83
all 5949
imp 5950 83
= 3947 210
imp 5952 83
all 5953
imp 5954 83
+ 210 8
= 5247 5956
imp 5957 83
all 5958
imp 5959 83
imp 2547 5960
imp 5955 5961
= 3959 5258
imp 5963 83
all 5964
imp 5965 83
+ 5258 8
= 3964 5967
imp 5968 83
all 5969
imp 5970 83
imp 92 5971
imp 5966 5972
all 5973
spec 3988 21 3989
spec 5974 130 5975
spec 5962 237 5976
= 1714 111
imp 5978 83
all 5979
imp 5980 83
+ 111 8
= 3947 5982
imp 5983 83
all 5984
imp 5985 83
imp 4001 5986
imp 5981 5987
= 263 207
imp 5989 83
all 5990
imp 5991 83
+ 207 8
= 1730 5993
imp 5994 83
all 5995
imp 5996 83
imp 92 5997
imp 5992 5998
all 5999
spec 1752 20 1753
spec 6000 96 6001
spec 5988 8 6002
mp 231 6003 245
mp 249 6004 4035
mp 5951 5977 6005
mp 5214 6006 245
mp 5234 5947 6007
mp 5226 5228 6008
intro 6009
mp 5215 5219 6010
mp 4011 5210 6011
mp 4328 245 6012
intro 6013
dne 6014
intro 6015
mp 241 4327 6016
intro 6017
intro 6018
mp 231 245 245
mp 232 6019 6020
mp 244 245 6021
intro 6022
mp 236 4055 6023
intro 6024
dne 6025
intro 6026
imp 235 83
imp 233 6028
mp 235 245 245
intro 6030
intro 6031
mp 6029 245 6032
intro 6033
dne 6034
mp 235 6027 6035
intro 6036
mp 233 245 245
intro 6038
intro 6039
mp 6029 245 6040
intro 6041
dne 6042
mp 233 6037 6043
intro 6044
intro 6045
intro 6046
intro 6047
gen 6048
gen 6049
gen 6050
gen 6051
intro 6052
* 428 8
+ 6054 207
* 206 8
+ 6056 111
+ 6055 6057
= 6058 0
* 208 0
+ 6060 210
+ 428 206
* 6062 8
+ 6063 5258
= 6064 0
+ 70 210
* 96 8
+ 6067 5258
+ 6067 0
= 6068 6069
refl 6066
law 6071
subst 6070 210 8 245 6072
+ 64 5258
= 6064 6074
refl 6061
law 6076
subst 6075 208 20 245 6077
subst 6065 6066 217 6073 6078
* 0 207
* 0 206
+ 6081 3415
+ 6080 6082
= 0 6064
+ 6080 6081
+ 6085 3415
* 8 206
* 8 428
+ 6087 6088
+ 6089 0
+ 6088 0
+ 6087 6091
= 6090 6092
* 20 428
+ 6094 8
+ 6095 0
+ 6094 11
= 6096 6097
all 6098
spec 26 6080 245
spec 6099 6081 6100
spec 6093 3415 6101
+ 6085 210
+ 6089 5258
= 6104 6090
+ 0 207
= 3997 6106
spec 18 111 245
spec 6107 96 6108
refl 6103
law 6110
subst 6105 210 3415 6109 6111
+ 0 5258
= 6064 6113
= 6063 0
+ 207 206
* 6116 0
+ 206 428
* 6118 8
= 6119 0
+ 214 212
+ 6056 6054
= 6122 0
+ 6080 212
+ 6087 6054
+ 6087 0
= 6125 6126
* 428 0
* 0 428
= 6128 6129
spec 66 206 245
spec 6130 0 6131
refl 6124
law 6133
subst 6127 212 6081 6132 6134
+ 0 6054
= 6122 6136
= 212 6081
spec 66 207 245
spec 6138 0 6139
refl 6121
law 6141
subst 6137 214 6080 6140 6142
subst 6123 6124 6085 6135 6143
* 6118 0
+ 212 6128
= 6145 6146
+ 428 8
* 6148 0
+ 6128 59
= 6149 6150
all 6151
spec 80 207 245
spec 6152 206 6153
spec 6147 0 6154
subst 6120 6121 6085 6144 6155
= 6063 64
+ 428 0
+ 0 428
= 6158 6159
spec 18 206 245
spec 6160 207 6161
refl 6060
law 6163
subst 6157 208 6116 6162 6164
subst 6115 6117 6085 6156 6165
subst 6114 6060 6085 6166 6077
subst 6065 6103 6086 6112 6167
subst 6065 6086 6083 6102 6168
subst 6084 6061 6083 6169 6077
+ 6081 111
+ 6080 96
+ 6171 6172
+ 6088 207
+ 6087 111
+ 6174 6175
= 6176 0
+ 6080 3415
+ 6081 6178
+ 6088 6126
= 6180 6092
v n8
* 20 6182
+ 6183 11
+ 6183 0
+ 8 6185
= 6184 6186
all 6187
spec 37 6081 245
spec 6188 6080 6189
spec 6181 3415 6190
+ 111 6172
+ 6081 6192
+ 207 6175
+ 6088 6194
= 6195 6091
= 6194 0
+ 6080 210
+ 6087 5258
= 6199 6126
refl 6198
law 6201
subst 6200 210 3415 6109 6202
+ 207 6126
+ 6087 3997
= 6204 6205
+ 206 11
+ 206 0
+ 8 6208
= 6207 6209
all 6210
spec 37 111 245
spec 6211 6080 6212
spec 6206 96 6213
subst 6197 6198 6178 6203 6214
refl 6193
law 6216
subst 6196 6192 6178 6215 6217
+ 6174 0
+ 6088 3997
= 6219 6220
+ 6183 8
+ 6222 0
= 6223 6184
all 6224
spec 26 6081 245
spec 6225 111 6226
spec 6221 6172 6227
subst 6177 6193 6179 6218 6228
subst 6177 6179 6083 6191 6229
+ 6171 215
+ 6174 6057
= 6232 6219
+ 0 111
= 6057 6234
refl 215
law 6236
subst 6235 214 6080 6140 6237
refl 6231
law 6239
subst 6233 215 6172 6238 6240
+ 0 6057
= 6058 6242
= 6055 6106
refl 213
law 6245
subst 6244 212 6081 6132 6246
refl 216
law 6248
subst 6243 213 6171 6247 6249
subst 6059 6231 6173 6241 6250
subst 6059 6173 6083 6230 6251
subst 6059 6083 6061 6170 6252
subst 6059 6061 217 6079 6253
intro 6254
intro 6255
gen 6256
gen 6257
gen 6258
gen 6259
gen 6260
gen 6261
gen 6262
mp 227 6053 6263
intro 6264
+ 355 8
= 0 6266
= 6266 0
spec 6 0 245
= 6266 16
refl 200
law 6271
subst 6270 199 1 954 6272
subst 6268 5 0 6269 6273
subst 6267 200 0 6274 6272
subst 187 0 200 6275 245
intro 6276
gen 6277
gen 6278
gen 6279
mp 205 6265 6280
intro 6281
spec 18 0 245
spec 17 54 6283
+ 8 54
= 0 6285
= 6285 0
s 2
s 930
= 6289 147
refl 6288
law 6291
subst 6290 2 0 2170 6292
addS 0 1
law 6294
subst 6287 6288 147 6293 6295
refl 2836
law 6297
subst 6286 2836 147 6296 6298
subst 3523 2836 196 6284 6299
gen 6300
mp 198 6282 6301
intro 6302
= 210 0
= 3394 28
refl 3373
law 6306
subst 6305 20 0 245 6307
+ 0 96
= 210 6309
refl 188
law 6311
subst 6310 96 8 245 6312
subst 6304 3373 11 6308 6313
intro 6314
intro 6315
gen 6316
gen 6317
gen 6318
gen 6319
mp 195 6303 6320
intro 6321
imp 158 83
spec 180 0 245
spec 179 8 6324
mp 6323 6325 245
mp 166 245 6326
intro 6327
dne 6328
intro 6329
gen 6330
gen 6331
mp 185 6322 6332
intro 6333
imp 232 83
spec 169 0 245
spec 168 8 6336
imp 105 83
imp 6338 257
spec 160 8 245
spec 6339 0 6340
mp 154 6341 245
mp 158 6337 6342
imp 187 105
spec 94 8 245
spec 6344 0 6345
subst 232 0 8 245 2587
mp 88 6346 6347
mp 92 245 6348
intro 6349
mp 6335 6343 6350
intro 6351
gen 6352
gen 6353
mp 181 6334 6354
intro 6355
= 131 20
imp 6357 83
all 6358
imp 6359 83
spec 143 8 245
imp 92 1772
imp 3996 6362
imp 92 2547
imp 267 6364
all 6365
spec 109 9 245
spec 6366 0 6367
spec 6363 8 6368
imp 187 83
imp 6370 1772
imp 105 6371
spec 169 8 245
spec 6372 0 6373
mp 92 6374 245
mp 162 6375 245
mp 166 6369 6376
mp 158 6377 245
mp 6360 6361 6378
intro 6379
dne 6380
intro 6381
intro 6382
gen 6383
gen 6384
mp 174 6356 6385
intro 6386
spec 152 0 245
mp 146 6388 245
spec 4009 0 245
= 2567 0
= 0 96
= 0 117
refl 119
law 6394
subst 6393 119 20 245 6395
refl 20
law 6397
subst 6392 20 119 6396 6398
= 2567 112
subst 4031 8 147 245 4033
+ 54 6309
+ 96 147
+ 111 9
= 0 6404
= 6404 0
+ 96 196
+ 111 679
= 6408 0
+ 54 97
+ 54 5982
= 6411 196
= 112 6234
spec 18 96 245
spec 6413 0 6414
refl 6410
law 6416
subst 6412 97 6309 6415 6417
+ 111 196
+ 54 112
= 6419 6420
+ 207 11
+ 8 3997
= 6422 6423
all 6424
spec 37 96 245
spec 6425 54 6426
spec 6421 0 6427
subst 6409 6410 6402 6418 6428
= 6404 112
refl 6403
law 6431
subst 6430 147 196 6300 6432
subst 6406 6407 6402 6429 6433
subst 6405 6403 6402 6434 6432
+ 614 0
+ 988 8
= 6437 0
+ 988 0
= 6439 6420
+ 679 0
+ 54 11
= 6441 6442
all 6443
spec 26 54 245
spec 6444 96 6445
spec 6440 0 6446
subst 6438 6410 6402 6418 6447
= 2567 16
+ 96 54
spec 6413 54 6414
+ 111 54
= 0 6452
= 6452 0
s 1159
+ 111 1
s 6456
= 6457 147
refl 6455
law 6459
subst 6458 1159 96 1161 6460
addS 96 1
law 6462
subst 6454 6455 237 6461 6463
refl 6450
law 6465
subst 6453 6450 237 6464 6466
subst 657 6450 614 6451 6467
refl 1714
law 6469
subst 6449 237 614 6468 6470
subst 6391 6436 6402 6448 6471
subst 6391 6402 6403 6435 6472
subst 6400 147 8 6401 6473
subst 6391 119 20 6399 6474
mp 3993 6390 6475
intro 6476
mp 4011 245 6477
intro 6478
gen 6479
mp 150 6389 6480
intro 6481
dne 6482
mp 3996 245 6483
intro 6484
= 96 97
subst 232 0 1 245 2587
= 0 1159
refl 4703
law 6489
subst 6488 4703 20 4705 6490
subst 6486 1 0 6487 6491
subst 862 28 8 245 6492
mp 40 245 6493
intro 6494
dne 6495
mp 3996 245 6496
intro 6497
mp 146 6485 6498
intro 6499
dne 6500
mp 3996 245 6501
intro 6502
gen 6503
mp 91 245 6504
intro 6505
dne 6506
intro 6507
intro 6508
gen 6509
gen 6510
mp 170 6387 6511
intro 6512
imp 182 2551
all 6514
imp 160 6515
all 6516
imp 86 83
= 11 1
imp 6519 83
all 6520
imp 6521 83
imp 6518 6522
all 6523
ind 160
spec 86 0 245
mp 86 245 6526
intro 6527
dne 6528
intro 6529
gen 6530
mp 6524 6525 6531
spec 137 0 245
spec 136 20 6533
imp 4332 83
imp 6535 4336
spec 6536 0 245
= 263 9
imp 6538 83
all 6539
imp 6540 83
imp 4332 6541
spec 137 20 245
spec 6542 0 6543
mp 105 6544 245
subst 2547 147 8 6401 6545
mp 3996 245 6546
intro 6547
mp 6338 6537 6548
mp 257 6534 6549
subst 2603 147 8 6401 6550
mp 2555 245 6551
intro 6552
gen 6553
mp 150 6389 6554
intro 6555
dne 6556
mp 2551 245 6557
intro 6558
= 11 237
imp 6560 83
all 6561
imp 6562 83
spec 86 9 245
subst 6563 1 0 6487 6564
mp 2551 245 6565
intro 6566
mp 146 6559 6567
intro 6568
dne 6569
intro 6570
gen 6571
intro 6572
gen 6573
mp 6517 6532 6574
mp 161 6513 6575
intro 6576
= 147 1
imp 6578 83
= 9 147
imp 6580 83
all 6581
imp 6582 83
imp 6579 6583
imp 152 6584
all 6585
imp 1693 83
= 1 147
imp 6588 83
all 6589
imp 6590 83
imp 6587 6591
ind 152
mp 1693 245 1699
intro 6594
dne 6595
intro 6596
mp 6592 6593 6597
= 147 147
spec 6581 0 245
refl 147
law 6601
mp 6599 6600 6602
intro 6603
intro 6604
intro 6605
gen 6606
mp 6586 6598 6607
mp 153 6577 6608
intro 6609
nz 0
law 6611
+ 8 147
= 6613 930
+ 0 9
= 6615 2
= 9 1
imp 6616 6617
+ 0 130
= 6619 16
= 130 8
imp 6620 6621
all 6622
spec 49 147 245
spec 6623 1 6624
spec 6618 8 6625
+ 20 9
= 6627 0
= 0 4703
refl 930
law 6630
subst 6629 930 8 932 6631
subst 2405 8 930 6632 245
+ 54 16
= 0 1777
+ 680 8
= 6636 0
+ 54 21
= 6638 196
= 28 45
spec 18 8 245
spec 6640 0 6641
refl 6442
law 6643
subst 6639 11 16 6642 6644
+ 680 0
+ 54 28
= 6646 6647
spec 6444 8 6445
spec 6648 0 6649
subst 6637 6442 6634 6645 6650
= 1777 16
spec 6640 54 6641
+ 20 54
= 0 6654
= 6654 0
s 4703
= 6657 147
refl 6289
law 6659
subst 6658 930 8 932 6660
addS 8 1
law 6662
subst 6656 6289 9 6661 6663
refl 6285
law 6665
subst 6655 6285 9 6664 6666
subst 678 6285 679 6653 6667
refl 10
law 6669
subst 6652 9 679 6668 6670
subst 2405 6441 6634 6651 6671
subst 6635 10 6634 6672 6670
+ 8 196
+ 20 679
= 6675 0
+ 20 196
= 6677 6647
+ 96 11
+ 8 97
= 6679 6680
all 6681
spec 37 8 245
spec 6682 54 6683
spec 6678 0 6684
subst 6676 6442 6634 6645 6685
= 6627 28
refl 6613
law 6688
subst 6687 147 196 6300 6689
subst 6628 6674 6634 6686 6690
subst 6628 6634 10 6673 6691
subst 6628 10 930 6633 6692
mp 6614 6626 6693
mp 6578 6612 6694
mp 83 245 6695
intro 6696
gen 6697
mp 141 245 6698
intro 6699
dne 6700
intro 6701
gen 6702
mp 144 6610 6703
intro 6704
= 1714 130
imp 6706 83
all 6707
imp 6708 83
spec 6707 0 245
= 290 147
= 0 119
refl 28
law 6713
subst 6712 28 8 245 6714
subst 4031 8 28 6715 4033
= 290 0
+ 54 45
s 28
s 119
= 0 6720
= 6720 0
+ 45 54
+ 8 96
+ 6724 54
= 6725 0
+ 0 680
= 6674 6442
spec 37 0 245
spec 36 54 6729
spec 6728 20 6730
+ 0 6654
+ 8 6450
= 6733 11
= 97 6309
spec 18 20 245
spec 6735 54 6736
refl 6732
law 6738
subst 6734 6654 680 6737 6739
+ 6724 0
= 6741 6680
spec 26 0 245
spec 25 20 6743
spec 6742 54 6744
subst 6726 6732 6727 6740 6745
subst 6726 6727 6718 6731 6746
s 45
= 0 6725
+ 45 1
s 6750
+ 6724 1
s 6752
= 6753 147
add0 45
law 6755
refl 6751
law 6757
subst 6754 6750 45 6756 6758
addS 45 1
law 6760
subst 6726 6751 6748 6759 6761
refl 6723
law 6763
subst 6749 6723 6748 6762 6764
= 6720 147
spec 6735 0 6736
refl 6719
law 6768
subst 6766 28 45 6767 6769
subst 6722 6748 6723 6765 6770
subst 6722 6723 6718 6747 6771
subst 6721 6719 6718 6772 6769
+ 614 8
= 6774 0
+ 54 119
= 6776 196
refl 6647
law 6778
subst 6777 28 45 6767 6779
= 6436 6410
spec 6444 20 6445
spec 6781 0 6782
subst 6775 6647 6718 6780 6783
= 290 16
= 0 6450
= 6450 0
= 6455 147
refl 6657
law 6789
subst 6788 4703 20 4705 6790
addS 20 1
law 6792
subst 6787 6657 130 6791 6793
refl 6654
law 6795
subst 6786 6654 130 6794 6796
subst 1977 6654 680 6737 6797
refl 131
law 6799
subst 6785 130 680 6798 6800
subst 6717 6646 6718 6784 6801
subst 6717 6718 6719 6773 6802
subst 6711 28 8 6716 6803
mp 132 6710 6804
intro 6805
mp 6709 245 6806
intro 6807
gen 6808
mp 91 245 6809
intro 6810
dne 6811
intro 6812
gen 6813
gen 6814
mp 138 6705 6815
intro 6816
+ 207 96
+ 6818 0
= 6819 117
imp 6820 83
all 6821
imp 6822 83
+ 206 111
+ 6824 0
= 6825 6818
imp 6826 83
all 6827
imp 6828 83
+ 6818 11
= 6830 117
spec 6827 11 245
+ 6824 21
= 6833 6309
= 0 207
+ 206 20
= 0 6836
refl 5993
law 6838
subst 6837 5993 111 245 6839
refl 111
law 6841
subst 6835 111 5993 6840 6842
+ 6836 0
= 6833 6844
= 0 5982
refl 97
law 6847
subst 6846 97 20 245 6848
subst 6392 20 97 6849 6398
= 6833 0
+ 96 207
+ 8 6852
+ 0 6853
+ 5993 97
+ 6836 5982
= 0 6856
= 6856 0
+ 8 207
+ 6859 6309
+ 20 206
+ 8 111
+ 6861 6862
= 6863 0
+ 0 6852
+ 8 6865
spec 6682 0 6683
spec 35 6852 6867
+ 207 6309
+ 8 6869
+ 206 6862
+ 20 6871
= 6872 28
= 6871 0
+ 0 6818
+ 8 6824
= 6876 11
+ 0 206
= 6208 6878
spec 18 207 245
spec 6879 96 6880
refl 6875
law 6882
subst 6877 6818 6852 6881 6883
+ 428 11
+ 8 6158
= 6885 6886
all 6887
spec 37 207 245
spec 6888 0 6889
spec 6210 96 6890
subst 6874 6875 6865 6884 6891
refl 6870
law 6893
subst 6873 6869 6865 6892 6894
+ 6861 0
+ 20 6208
= 6896 6897
+ 119 0
= 6899 6679
all 6900
spec 26 8 245
spec 6901 207 6902
spec 6898 6309 6903
subst 6864 6870 6866 6895 6904
subst 6864 6866 6854 6868 6905
+ 6859 97
+ 6861 5982
= 6908 6896
refl 6907
law 6910
subst 6909 97 6309 6415 6911
+ 0 5982
= 6856 6913
spec 6879 8 6880
refl 6855
law 6916
subst 6914 5993 6859 6915 6917
subst 6858 6907 6860 6912 6918
subst 6858 6860 6854 6906 6919
subst 6857 6855 6854 6920 6917
+ 6852 16
+ 111 206
+ 6923 3373
= 6924 0
+ 0 6859
+ 96 6926
+ 8 6861
+ 111 6928
= 6929 0
+ 96 6859
+ 0 6931
+ 111 6861
+ 8 6933
= 6934 11
+ 111 28
+ 20 112
= 6936 6937
spec 6425 8 6426
spec 6938 207 6939
refl 6932
law 6941
subst 6935 6931 6853 6940 6942
+ 111 11
+ 8 112
= 6944 6945
spec 6425 0 6426
spec 6946 6859 6947
subst 6930 6932 6854 6943 6948
+ 207 16
+ 96 6950
+ 206 3373
+ 111 6952
= 6953 112
= 6952 0
+ 0 5993
+ 8 6836
= 6957 11
refl 6956
law 6959
subst 6958 5993 6859 6915 6960
spec 6210 8 6890
subst 6955 6956 6926 6961 6962
refl 6951
law 6964
subst 6954 6950 6926 6963 6965
+ 6923 0
+ 111 6208
= 6967 6968
+ 5993 0
= 6970 6422
all 6971
spec 26 96 245
spec 6972 207 6973
spec 6969 16 6974
subst 6925 6951 6927 6966 6975
subst 6925 6927 6854 6949 6976
+ 6852 11
+ 6923 21
= 6979 6967
refl 6978
law 6981
subst 6980 11 16 6642 6982
+ 0 21
= 6833 6984
refl 6830
law 6986
subst 6985 6818 6852 6881 6987
subst 6851 6978 6922 6983 6988
subst 6851 6922 6854 6977 6989
subst 6851 6854 6855 6921 6990
subst 6845 97 20 6850 6991
subst 6834 5993 111 6843 6992
mp 6831 6832 6993
intro 6994
mp 6829 245 6995
intro 6996
gen 6997
mp 100 245 6998
intro 6999
dne 7000
mp 6823 245 7001
intro 7002
gen 7003
mp 115 245 7004
intro 7005
dne 7006
intro 7007
intro 7008
gen 7009
gen 7010
gen 7011
gen 7012
mp 129 6817 7013
intro 7014
= 3997 96
imp 7016 83
all 7017
imp 7018 83
= 6944 20
spec 7017 11 245
+ 207 21
= 7022 0
= 7022 16
= 0 111
= 0 5921
refl 5982
law 7027
subst 7026 5982 96 245 7028
refl 96
law 7030
subst 7025 96 5982 7029 7031
+ 0 6862
+ 5982 0
+ 5921 8
= 0 7035
= 7035 0
+ 6862 0
+ 20 207
+ 7039 8
= 7040 0
+ 8 6234
spec 35 111 6867
+ 20 5993
= 7044 28
spec 6107 0 6108
refl 6945
law 7047
subst 7045 112 6234 7046 7048
+ 7039 0
+ 20 3997
= 7050 7051
spec 6901 111 6902
spec 7052 0 7053
subst 7041 6945 7042 7049 7054
subst 7041 7042 7033 7043 7055
= 7035 16
spec 6107 8 6108
refl 7034
law 7059
subst 7057 5982 6862 7058 7060
subst 7037 7038 7033 7056 7061
subst 7036 7034 7033 7062 7060
+ 111 16
+ 207 3373
= 7065 0
+ 8 5921
= 7067 11
refl 6913
law 7069
subst 7068 5982 6862 7058 7070
spec 6211 0 6212
spec 6424 8 7072
subst 7066 6913 7033 7071 7073
= 7022 3997
refl 6944
law 7076
subst 7075 11 16 6642 7077
subst 7023 7064 7033 7074 7078
subst 7023 7033 7034 7063 7079
subst 7024 5982 96 7032 7080
subst 7023 97 20 6850 7081
mp 7020 7021 7082
intro 7083
mp 7019 245 7084
intro 7085
gen 7086
mp 100 245 7087
intro 7088
dne 7089
mp 249 245 7090
intro 7091
gen 7092
mp 100 245 7093
intro 7094
dne 7095
intro 7096
intro 7097
gen 7098
gen 7099
gen 7100
mp 110 7015 7101
intro 7102
= 930 0
spec 90 1 245
= 4703 0
subst 7106 8 0 245 932
mp 7104 7105 7107
intro 7108
intro 7109
gen 7110
gen 7111
mp 95 7103 7112
intro 7113
spec 84 0 245
mp 6 7115 6269
intro 7116
gen 7117
mp 87 7114 7118
intro 7119
* 188 8
= 7121 0
* 0 21
* 8 188
= 7124 0
* 0 20
+ 7126 64
* 8 96
* 8 20
+ 7128 7129
= 7130 0
+ 70 64
+ 6067 7129
= 7133 6069
spec 66 0 245
spec 65 8 7135
refl 7132
law 7137
subst 7134 64 59 7136 7138
+ 0 7129
= 7130 7140
spec 65 20 7135
refl 7127
law 7143
subst 7141 7126 70 7142 7144
subst 7131 7132 77 7139 7145
* 8 97
+ 7128 59
= 7147 7148
spec 74 0 245
spec 73 20 7150
spec 7149 8 7151
subst 7125 7127 77 7146 7152
* 188 0
* 0 188
= 7154 7155
spec 66 21 245
spec 7156 0 7157
subst 7122 7123 77 7153 7158
gen 7159
gen 7160
gen 7161
mp 81 7120 7162
intro 7163
* 20 6613
* 20 147
+ 69 7166
= 7165 7167
imp 72 7168
all 7169
* 8 2
* 8 1
+ 59 7172
= 7171 7173
ind 72
* 20 930
= 7176 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 7180 7181
* 20 1
= 0 7183
mul0 8
law 7185
refl 7172
law 7187
subst 7184 7172 1 7186 7188
refl 7179
law 7190
subst 7182 1 7172 7189 7191
= 0 7180
add0 59
law 7194
subst 7193 7179 59 7195 7191
subst 7178 7179 7173 7192 7196
= 7176 70
refl 7171
law 7199
subst 7198 2 0 2170 7200
subst 7177 59 7173 7197 7201
mp 7174 7175 7202
* 96 6627
= 7204 0
* 20 12
s 21
* 96 7207
= 7208 0
+ 68 20
* 96 21
+ 7211 96
= 7212 0
+ 71 20
* 96 20
+ 7215 6067
+ 7216 96
= 7217 0
+ 70 20
+ 69 7219
+ 6067 96
+ 7215 7221
+ 7215 0
= 7222 7223
* 96 9
= 0 7225
mulS 20 0
law 7227
refl 7166
law 7229
subst 7226 7166 7219 7228 7230
refl 7220
law 7232
subst 7224 7219 7166 7231 7233
+ 7216 0
+ 7215 6069
= 7235 7236
* 111 96
+ 7238 8
+ 7239 0
+ 7238 11
= 7240 7241
all 7242
spec 26 69 245
spec 7243 70 7244
spec 7237 20 7245
subst 7218 7220 7167 7234 7246
= 7212 6309
refl 7210
law 7249
subst 7248 68 71 245 7250
subst 7213 7214 7167 7247 7251
mulS 20 11
law 7253
subst 7209 7210 7167 7252 7254
* 96 0
= 7204 7256
addS 8 0
law 7258
refl 7165
law 7260
subst 7257 6613 12 7259 7261
subst 7205 7206 7167 7255 7262
intro 7263
gen 7264
mp 7170 7203 7265
gen 7266
gen 7267
mp 75 7164 7268
intro 7269
* 8 147
* 147 8
= 7271 7272
imp 65 7273
all 7274
* 0 1
= 7276 51
ind 65
= 7172 0
= 0 360
refl 51
law 7281
subst 7280 51 1 976 7282
mul0 0
law 7284
subst 7279 1 51 7283 7285
mp 7277 7278 7286
* 20 9
= 7288 0
+ 59 8
+ 69 20
= 7291 0
+ 64 8
* 9 20
= 0 7294
spec 62 0 245
spec 61 8 7296
refl 7272
law 7298
subst 7295 7272 7293 7297 7299
= 7291 45
refl 7290
law 7302
subst 7301 59 64 245 7303
subst 7292 7293 7272 7300 7304
mulS 8 0
law 7306
subst 7289 7290 7272 7305 7307
intro 7308
gen 7309
mp 7275 7287 7310
gen 7311
mp 67 7270 7312
intro 7313
* 9 147
+ 7271 147
= 7315 7316
imp 61 7317
all 7318
* 147 1
+ 7276 1
= 7320 7321
ind 61
* 9 1
= 7324 0
+ 7172 1
= 0 7326
add0 7276
law 7328
refl 7321
law 7330
subst 7327 7321 7276 7329 7331
= 0 7172
refl 7276
law 7334
subst 7333 7276 1 7285 7335
subst 1394 7276 7321 7332 7336
mul0 147
law 7338
subst 7325 1 7321 7337 7339
mp 7322 7323 7340
* 130 9
= 7342 0
+ 58 9
* 130 8
+ 7345 130
= 7346 0
+ 60 9
+ 69 8
+ 7349 130
= 7350 0
+ 60 8
s 7352
+ 7349 20
s 7354
= 7355 0
+ 7290 0
s 7357
+ 7291 8
s 7359
= 7360 0
+ 7290 147
+ 7291 9
= 7363 6615
= 0 7288
refl 7271
law 7366
subst 7365 7271 7290 7307 7367
refl 7362
law 7369
subst 7364 7290 7271 7368 7370
= 0 7363
addS 7290 0
law 7373
subst 7372 7362 7358 7374 7370
subst 7361 7362 7316 7371 7375
= 7355 147
+ 7349 0
+ 7181 8
= 7378 7379
+ 7215 8
+ 7381 0
+ 7223 8
= 7382 7383
all 7384
spec 32 59 245
spec 7385 0 7386
spec 7380 8 7387
refl 7353
law 7389
subst 7377 7352 7357 7388 7390
subst 7356 7358 7316 7376 7391
addS 60 8
law 7393
subst 7351 7353 7316 7392 7394
= 7346 6619
refl 7344
law 7397
subst 7396 58 60 245 7398
subst 7347 7348 7316 7395 7399
mulS 9 0
law 7401
subst 7343 7344 7316 7400 7402
intro 7403
gen 7404
mp 7319 7341 7405
gen 7406
mp 63 7314 7407
intro 7408
* 54 147
= 7410 147
imp 56 7411
all 7412
* 54 1
= 7414 1
ind 56
mul0 54
law 7417
mp 7415 7416 7418
* 54 9
= 7420 0
+ 346 54
= 7422 0
s 1105
+ 346 1
s 7425
= 7426 0
s 55
s 346
= 7429 147
refl 7428
law 7431
subst 7430 55 0 245 7432
= 7426 147
add0 55
law 7435
refl 7424
law 7437
subst 7434 1105 55 7436 7438
subst 7427 7428 147 7433 7439
addS 55 1
law 7441
subst 7423 7424 147 7440 7442
mulS 54 0
law 7444
subst 7421 597 147 7443 7445
intro 7446
gen 7447
mp 7413 7419 7448
mp 57 7409 7449
intro 7450
* 1 147
= 7452 1
imp 52 7453
all 7454
* 1 1
= 7456 1
ind 52
mul0 1
law 7459
mp 7457 7458 7460
* 1 9
= 7462 0
+ 360 1
= 7464 0
add0 51
law 7466
subst 7465 51 1 245 7467
mulS 1 0
law 7469
subst 7463 821 1 7468 7470
intro 7471
gen 7472
mp 7455 7461 7473
mp 53 7451 7474
intro 7475
= 97 28
= 96 20
imp 7477 7478
= 112 11
imp 7480 5915
all 7481
spec 43 20 245
spec 7482 8 7483
spec 7479 0 7484
= 119 0
= 6724 0
spec 17 8 6283
subst 7487 16 11 7488 245
subst 7486 45 11 7489 6767
mp 39 7485 7490
intro 7491
gen 7492
gen 7493
gen 7494
mp 50 7476 7495
intro 7496
+ 20 147
= 7498 6613
imp 7499 40
imp 41 7500
all 7501
= 930 2
imp 7503 88
ind 41
subst 7106 2 0 2170 245
subst 187 930 0 7506 6632
intro 7507
mp 7504 7505 7508
= 6719 12
inj 28 11
law 7511
+ 96 9
= 7513 0
subst 7514 6613 12 7259 245
= 0 7513
addS 20 0
law 7517
refl 7498
law 7519
subst 7516 7498 6719 7518 7520
subst 6722 7498 12 7515 7521
mp 7510 7512 7522
mp 39 245 7523
intro 7524
intro 7525
gen 7526
mp 7502 7509 7527
gen 7528
gen 7529
mp 44 7497 7530
intro 7531
+ 96 21
= 7533 0
+ 188 8
= 7535 0
+ 3373 0
+ 3394 0
+ 20 97
= 7538 7539
spec 6901 20 6902
spec 7540 0 7541
= 7535 16
spec 6735 8 6736
refl 22
law 7545
subst 7543 21 3373 7544 7546
subst 7536 7537 34 7542 7547
= 0 7535
+ 96 28
= 2566 7550
= 7034 6944
all 7552
spec 26 20 245
spec 7553 8 7554
spec 7551 0 7555
subst 7549 22 23 7556 7546
subst 7534 22 34 7548 7557
gen 7558
gen 7559
gen 7560
mp 38 7532 7561
intro 7562
+ 20 16
+ 119 20
= 0 7565
spec 7553 0 7554
spec 6900 8 7567
refl 29
law 7569
subst 7566 29 7564 7568 7570
= 7533 97
refl 23
law 7573
subst 7572 11 16 6642 7574
subst 7534 7564 29 7571 7575
subst 7536 23 29 7576 7556
gen 7577
gen 7578
gen 7579
mp 33 7563 7580
intro 7581
+ 21 147
+ 20 6613
= 7583 7584
imp 24 7585
all 7586
+ 11 1
+ 8 2
= 7588 7589
ind 24
+ 21 1
= 7592 0
= 21 28
= 0 930
refl 2
law 7596
subst 7595 2 0 2170 7597
refl 11
law 7599
subst 7594 0 2 7598 7600
add0 11
law 7602
subst 7593 11 7589 7601 7603
mp 7590 7591 7604
+ 188 9
= 7606 0
s 22
s 7535
= 7609 0
s 23
s 7533
= 7612 0
+ 20 12
+ 96 7207
= 7615 97
= 0 6627
subst 7617 6613 12 7259 6689
refl 7614
law 7619
subst 7616 12 6613 7618 7620
= 0 7615
addS 20 11
law 7623
subst 7622 7614 7611 7624 7620
subst 7613 7614 7584 7621 7625
= 7609 147
refl 7608
law 7628
subst 7627 22 23 245 7629
subst 7610 7611 7584 7626 7630
addS 21 0
law 7632
subst 7607 7608 7584 7631 7633
intro 7634
gen 7635
mp 7587 7605 7636
gen 7637
gen 7638
mp 27 7582 7639
intro 7640
+ 147 8
= 6613 7642
imp 17 7643
all 7644
= 2 5
ind 17
= 0 924
refl 5
law 7649
subst 7648 5 0 6269 7650
subst 7104 0 5 7651 2170
mp 7646 7647 7652
= 7207 0
s 16
+ 9 20
= 0 7656
spec 14 0 245
spec 13 8 7658
refl 7642
law 7660
subst 7657 7642 7655 7659 7661
= 7207 147
refl 12
law 7664
subst 7663 11 16 245 7665
subst 7654 7655 7642 7662 7666
subst 6628 12 7642 7667 7259
intro 7668
gen 7669
mp 7645 7653 7670
gen 7671
mp 19 7641 7672
intro 7673
+ 9 147
s 6613
= 7675 7676
imp 13 7677
all 7678
+ 147 1
= 7680 6288
ind 13
+ 9 1
= 7683 0
subst 6580 0 2 7598 6602
add0 147
law 7686
subst 7684 147 6288 7685 7687
mp 7681 7682 7688
+ 130 9
= 7690 0
s 10
s 1777
= 7693 0
s 12
s 7207
= 7696 147
refl 7695
law 7698
subst 7697 12 6613 7618 7699
= 7693 147
refl 7692
law 7702
subst 7701 10 12 245 7703
subst 7694 7695 7676 7700 7704
addS 9 0
law 7706
subst 7691 7692 7676 7705 7707
intro 7708
gen 7709
mp 7679 7689 7710
gen 7711
mp 15 7674 7712
intro 7713
+ 1 147
= 7715 147
imp 6 7716
all 7717
ind 6
mp 369 7719 938
+ 1 9
= 7721 0
s 5
s 924
= 7724 147
refl 7723
law 7726
subst 7725 5 0 245 7727
addS 1 0
law 7729
subst 7722 7723 147 7728 7730
intro 7731
gen 7732
mp 7718 7720 7733
mp 7 7714 7734
intro 7735
gen 2170
mp 4 7736 7737"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n1) → False)) → False) → (n3 = n2)) → ((((∀ n4 : Nat, (((n1 + n4) = n2) → False)) → False) → (n3 = (Nat.succ n2))) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ (Nat.succ n0))) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ n0)) → False)) → False) → (((n1 = (Nat.succ n0)) → False) → ((((n3 = (Nat.succ n0)) → (n2 = n0)) → (((n2 = n0) → (n3 = (Nat.succ n0))) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n2) + n4) = n1)) → (n3 = n2)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n2)) → (n3 = (Nat.succ n2)))) → ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ (Nat.succ n0)))) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ n0))) → (((n1 = (Nat.succ n0)) → False) → (((n3 = (Nat.succ n0)) → (n2 = n0)) ∧ ((n2 = n0) → (n3 = (Nat.succ n0)))))))))))) :=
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
