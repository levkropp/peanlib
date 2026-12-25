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
z
= 0 24
imp 25 6
= 2 24
= 10 24
imp 27 28
imp 28 27
imp 30 6
imp 29 31
imp 32 6
imp 26 33
imp 23 34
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
= 131 96
imp 228 83
all 229
imp 230 83
= 0 8
imp 231 232
= 0 9
imp 101 234
imp 231 83
= 8 1
imp 145 237
imp 237 145
imp 239 83
imp 238 240
imp 241 83
hyp
= 5 20
imp 244 83
all 245
imp 246 83
= 28 1
imp 248 83
all 249
imp 250 83
= 11 96
imp 252 83
all 253
imp 254 83
imp 255 187
imp 105 256
spec 173 8 243
spec 257 1 258
= 196 20
imp 260 83
all 261
imp 262 83
imp 263 83
= 196 8
imp 265 83
all 266
imp 267 83
imp 268 83
= 11 1
imp 270 83
all 271
imp 272 83
imp 269 273
spec 184 1 243
spec 274 8 275
+ 8 1
s 277
+ 278 0
= 279 277
imp 280 83
all 281
imp 282 83
spec 143 2 243
+ 130 8
+ 285 0
= 286 277
imp 287 83
all 288
imp 289 83
= 279 285
imp 291 83
all 292
imp 293 83
+ 20 1
s 295
+ 296 0
s 96
+ 298 20
= 297 299
imp 300 83
all 301
imp 302 83
+ 299 0
= 304 8
imp 305 83
all 306
imp 307 83
= 297 8
imp 309 83
all 310
imp 311 83
imp 308 312
imp 303 313
+ 96 1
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
s 2
spec 109 329 243
spec 328 10 330
spec 314 2 331
+ 329 8
= 333 10
spec 292 8 243
+ 278 20
= 336 0
* 54 8
+ 199 54
+ 338 339
+ 55 340
= 0 285
= 285 0
+ 51 340
* 1 8
+ 199 1
+ 345 346
+ 55 347
+ 344 348
+ 340 347
= 350 340
+ 1 54
= 352 54
* 54 20
* 1 96
+ 355 54
+ 354 356
+ 355 1
+ 199 358
+ 357 359
= 360 357
+ 51 357
+ 55 359
+ 362 363
+ 55 357
= 364 365
imp 361 366
imp 353 367
* 54 96
* 1 111
+ 370 54
+ 369 371
+ 370 1
+ 355 373
+ 372 374
= 375 8
+ 51 372
+ 55 374
+ 377 378
+ 55 8
= 379 380
imp 376 381
imp 353 382
all 383
= 352 20
* 54 111
* 1 207
+ 387 54
+ 386 388
+ 387 1
+ 370 390
+ 389 391
= 392 8
+ 51 389
+ 55 391
+ 394 395
= 396 217
imp 393 397
imp 385 398
all 399
all 400
* 54 207
* 1 206
+ 403 54
+ 402 404
+ 405 96
= 406 8
+ 51 405
+ 55 96
+ 408 409
= 410 217
imp 407 411
imp 385 412
all 413
all 414
all 415
+ 51 111
+ 417 409
= 418 217
imp 211 419
imp 385 420
all 421
all 422
all 423
all 424
+ 1 207
= 426 20
+ 417 215
= 428 217
imp 211 429
imp 427 430
all 431
all 432
all 433
all 434
all 435
spec 226 1 243
spec 436 54 437
spec 425 340 438
spec 416 347 439
spec 401 54 440
spec 384 340 441
spec 368 0 442
spec 6 54 243
mp 353 443 444
+ 339 346
= 446 339
+ 54 1
= 448 54
+ 356 358
= 450 356
+ 55 356
+ 51 358
+ 452 453
= 454 452
imp 451 455
imp 449 456
+ 371 373
= 458 8
+ 55 371
+ 51 373
+ 460 461
= 462 380
imp 459 463
imp 449 464
all 465
= 448 20
+ 388 390
= 468 8
+ 55 388
+ 51 390
+ 470 471
= 472 217
imp 469 473
imp 467 474
all 475
all 476
+ 404 96
= 478 8
+ 55 404
+ 51 96
+ 480 481
= 482 217
imp 479 483
imp 467 484
all 485
all 486
all 487
+ 55 111
+ 489 481
= 490 217
imp 211 491
imp 467 492
all 493
all 494
all 495
all 496
+ 54 207
= 498 20
+ 489 215
= 500 217
imp 211 501
imp 499 502
all 503
all 504
all 505
all 506
all 507
spec 226 54 243
spec 508 1 509
spec 497 339 510
spec 488 346 511
spec 477 54 512
spec 466 339 513
spec 457 8 514
spec 3 54 243
mp 449 515 516
+ 1 1
= 518 1
+ 51 54
+ 51 1
+ 520 521
= 522 520
imp 449 523
imp 519 524
= 448 8
+ 51 8
= 522 527
imp 526 528
imp 519 529
all 530
= 518 20
= 522 217
imp 526 533
imp 532 534
all 535
all 536
+ 54 96
= 538 8
+ 520 481
= 540 217
imp 539 541
imp 532 542
all 543
all 544
all 545
+ 417 481
= 547 217
imp 211 548
imp 532 549
all 550
all 551
all 552
all 553
spec 436 1 437
spec 554 54 555
spec 546 1 556
spec 537 1 557
spec 531 54 558
spec 525 20 559
spec 3 1 243
mp 519 560 561
mp 449 562 516
mp 447 517 563
mp 351 445 564
= 0 348
= 9 344
+ 345 357
= 130 568
+ 568 0
= 285 570
imp 88 571
imp 569 572
= 298 8
= 299 11
imp 187 575
imp 574 576
all 577
s 111
= 579 8
+ 579 20
= 581 11
imp 187 582
imp 580 583
all 584
all 585
spec 194 9 243
spec 586 0 587
spec 578 344 588
spec 573 348 589
= 130 0
+ 54 8
+ 54 20
= 593 0
+ 345 339
+ 51 595
+ 338 346
+ 51 597
+ 596 598
+ 595 597
= 600 340
+ 199 356
+ 354 358
+ 602 603
= 604 357
+ 51 602
+ 51 603
+ 606 607
= 608 362
imp 605 609
imp 519 610
+ 355 371
+ 369 373
+ 612 613
= 614 8
+ 51 612
+ 51 613
+ 616 617
= 618 527
imp 615 619
imp 519 620
all 621
+ 370 388
+ 386 390
+ 623 624
= 625 8
+ 51 623
+ 51 624
+ 627 628
= 629 217
imp 626 630
imp 532 631
all 632
all 633
+ 387 404
+ 635 96
= 636 8
+ 51 635
+ 638 481
= 639 217
imp 637 640
imp 532 641
all 642
all 643
all 644
spec 554 595 555
spec 645 597 646
spec 634 1 647
spec 622 340 648
spec 611 0 649
mp 519 650 561
+ 51 356
+ 55 358
+ 652 653
= 654 452
imp 451 655
imp 353 656
+ 51 371
+ 55 373
+ 658 659
= 660 380
imp 459 661
imp 353 662
all 663
+ 51 388
+ 55 390
+ 665 666
= 667 217
imp 469 668
imp 385 669
all 670
all 671
+ 51 404
+ 673 409
= 674 217
imp 479 675
imp 385 676
all 677
all 678
all 679
spec 425 339 438
spec 680 346 681
spec 672 54 682
spec 664 339 683
spec 657 8 684
mp 353 685 444
mp 447 686 563
mp 601 651 687
= 8 598
= 54 596
+ 345 602
= 54 691
+ 691 0
= 593 693
imp 187 694
imp 692 695
= 54 8
= 96 0
= 538 11
imp 698 699
imp 697 700
all 701
= 593 11
imp 187 703
imp 697 704
all 705
all 706
spec 194 54 243
spec 707 8 708
spec 702 596 709
spec 696 598 710
= 54 595
= 54 0
+ 345 0
= 54 714
imp 713 715
spec 204 0 243
spec 203 54 717
spec 716 595 718
= 54 339
= 54 200
imp 713 721
+ 355 0
= 8 723
imp 88 724
all 725
spec 204 8 243
spec 726 54 727
spec 722 339 728
= 54 54
= 54 723
imp 713 731
+ 370 0
= 8 733
imp 88 734
all 735
spec 204 20 243
spec 736 54 737
spec 732 54 738
refl 54
law 740
mp 730 739 741
mp 720 729 742
mp 712 719 743
mp 690 711 744
+ 345 603
= 0 746
= 746 0
+ 1 8
spec 6 8 243
+ 1 597
+ 1 603
= 752 5
= 603 0
add0 8
law 755
+ 8 346
+ 20 358
= 758 28
= 358 0
add0 1
law 761
= 358 2
spec 52 20 243
refl 346
law 765
subst 763 199 1 764 766
subst 760 518 1 762 767
refl 757
law 769
subst 759 346 1 768 770
+ 0 358
= 603 772
spec 56 8 243
refl 597
law 775
subst 773 338 8 774 776
subst 754 757 277 771 777
subst 754 277 8 756 778
refl 751
law 780
subst 753 597 8 779 781
+ 0 603
= 746 783
spec 52 0 243
refl 598
law 786
subst 784 51 1 785 787
subst 748 751 749 782 788
subst 748 749 8 750 789
subst 747 598 8 790 787
mp 689 745 791
subst 594 599 344 688 792
spec 197 8 243
subst 591 592 344 793 794
mp 567 590 795
+ 338 359
= 0 797
= 797 0
add0 0
law 800
+ 0 347
+ 8 359
= 803 11
= 359 0
+ 1 346
+ 1 358
= 807 5
refl 806
law 809
subst 808 346 1 768 810
= 359 772
spec 52 8 243
refl 347
law 814
subst 812 345 1 813 815
subst 805 806 518 811 816
subst 805 518 1 762 817
refl 802
law 819
subst 804 347 1 818 820
+ 0 359
= 797 822
spec 56 0 243
refl 348
law 825
subst 823 55 0 824 826
subst 799 802 2 821 827
subst 799 2 0 801 828
subst 798 348 0 829 826
mp 566 796 830
subst 343 349 341 565 831
refl 10
law 833
subst 342 10 341 832 834
+ 55 595
+ 836 598
+ 55 602
+ 838 607
= 839 365
imp 605 840
imp 449 841
+ 55 612
+ 843 617
= 844 380
imp 615 845
imp 449 846
all 847
+ 55 623
+ 849 628
= 850 217
imp 626 851
imp 467 852
all 853
all 854
+ 55 635
+ 856 481
= 857 217
imp 637 858
imp 467 859
all 860
all 861
all 862
spec 497 595 510
spec 863 597 864
spec 855 54 865
spec 848 340 866
spec 842 0 867
mp 449 868 516
mp 601 869 687
= 329 836
+ 338 602
= 278 872
+ 872 0
= 336 874
imp 187 875
imp 873 876
= 296 8
+ 296 96
= 879 11
imp 698 880
imp 878 881
all 882
= 316 8
+ 316 20
= 885 11
imp 187 886
imp 884 887
all 888
all 889
spec 194 329 243
spec 890 8 891
spec 883 836 892
spec 877 598 893
= 278 0
+ 54 2
+ 54 277
= 897 0
+ 596 348
+ 595 347
= 900 595
+ 602 359
= 902 602
+ 606 363
= 904 838
imp 903 905
imp 353 906
+ 612 374
= 908 8
+ 616 378
= 910 380
imp 909 911
imp 353 912
all 913
+ 623 391
= 915 8
+ 627 395
= 917 217
imp 916 918
imp 385 919
all 920
all 921
+ 638 409
= 923 217
imp 637 924
imp 385 925
all 926
all 927
all 928
spec 425 595 438
spec 929 347 930
spec 922 54 931
spec 914 595 932
spec 907 0 933
mp 353 934 444
+ 652 453
= 936 652
imp 451 937
imp 519 938
+ 658 461
= 940 527
imp 459 941
imp 519 942
all 943
+ 665 471
= 945 217
imp 469 946
imp 532 947
all 948
all 949
+ 673 481
= 951 217
imp 479 952
imp 532 953
all 954
all 955
all 956
spec 554 339 555
spec 957 346 958
spec 950 1 959
spec 944 339 960
spec 939 8 961
mp 519 962 561
mp 447 963 563
mp 901 935 964
= 2 348
= 277 0
= 897 693
imp 967 968
imp 692 969
= 295 0
+ 54 295
= 972 11
imp 971 973
imp 697 974
all 975
spec 707 2 708
spec 976 596 977
spec 970 348 978
mp 690 979 744
+ 51 347
+ 348 981
+ 347 347
= 983 347
+ 359 359
= 985 359
+ 51 359
+ 363 987
= 988 363
imp 986 989
imp 449 990
+ 374 374
= 992 8
+ 51 374
+ 378 994
= 995 380
imp 993 996
imp 449 997
all 998
+ 391 391
= 1000 8
+ 51 391
+ 395 1002
= 1003 217
imp 1001 1004
imp 467 1005
all 1006
all 1007
+ 403 1
+ 387 1009
+ 1010 96
= 1011 8
+ 55 1010
+ 1013 481
= 1014 217
imp 1012 1015
imp 467 1016
all 1017
all 1018
all 1019
spec 497 347 510
spec 1020 347 1021
spec 1008 54 1022
spec 999 347 1023
spec 991 0 1024
mp 449 1025 516
+ 346 346
= 1027 346
+ 358 358
= 1029 358
+ 453 453
= 1031 453
imp 1030 1032
imp 519 1033
+ 373 373
= 1035 8
+ 461 461
= 1037 527
imp 1036 1038
imp 519 1039
all 1040
+ 390 390
= 1042 8
+ 471 471
= 1044 217
imp 1043 1045
imp 532 1046
all 1047
all 1048
+ 1009 96
= 1050 8
+ 51 1009
+ 1052 481
= 1053 217
imp 1051 1054
imp 532 1055
all 1056
all 1057
all 1058
spec 554 346 555
spec 1059 346 1060
spec 1049 1 1061
spec 1041 346 1062
spec 1034 8 1063
mp 519 1064 561
+ 521 521
= 1066 521
imp 519 1067
imp 519 1068
= 518 8
= 1066 527
imp 1070 1071
imp 519 1072
all 1073
= 1066 217
imp 1070 1075
imp 532 1076
all 1077
all 1078
+ 1 96
= 1080 8
+ 521 481
= 1082 217
imp 1081 1083
imp 532 1084
all 1085
all 1086
all 1087
spec 554 1 555
spec 1088 1 1089
spec 1079 1 1090
spec 1074 1 1091
spec 1069 20 1092
mp 519 1093 561
mp 519 1094 561
mp 1028 1065 1095
mp 984 1026 1096
= 1 981
= 8 797
= 1 0
+ 797 0
= 277 1101
imp 1100 1102
imp 1099 1103
= 295 11
imp 1100 1105
imp 40 1106
all 1107
spec 194 0 243
spec 193 1 1109
spec 1108 348 1110
spec 1104 981 1111
mp 566 1112 830
= 1 347
= 1 714
imp 1100 1115
spec 203 1 717
spec 1116 347 1117
= 1 346
= 1 200
imp 1100 1120
spec 726 1 727
spec 1121 346 1122
= 1 1
= 1 723
imp 1100 1125
spec 736 1 737
spec 1126 1 1127
refl 1
law 1129
mp 1124 1128 1130
mp 1119 1123 1131
mp 1114 1118 1132
mp 1098 1113 1133
subst 967 982 348 1097 1134
mp 966 980 1135
subst 898 899 836 965 1136
spec 197 2 243
subst 895 896 836 1137 1138
mp 871 894 1139
mp 689 1140 791
subst 337 837 341 870 1141
subst 337 341 10 835 1142
mp 334 335 1143
intro 1144
mp 294 332 1145
+ 298 0
= 1147 20
imp 1148 83
all 1149
imp 1150 83
= 304 21
imp 1152 83
all 1153
imp 1154 83
imp 92 1155
imp 1151 1156
+ 579 0
= 1158 96
imp 1159 83
all 1160
imp 1161 83
+ 581 0
= 1163 119
imp 1164 83
all 1165
imp 1166 83
imp 92 1167
imp 1162 1168
all 1169
s 207
+ 1171 0
= 1172 96
imp 1173 83
all 1174
imp 1175 83
+ 1171 20
+ 1177 0
= 1178 119
imp 1179 83
all 1180
imp 1181 83
imp 92 1182
imp 1176 1183
all 1184
all 1185
spec 128 9 243
spec 1186 0 1187
spec 1170 0 1188
spec 1157 1 1189
= 9 0
= 1147 8
imp 1192 83
all 1193
imp 1194 83
imp 591 1195
spec 94 9 243
spec 1196 0 1197
refl 0
law 1199
subst 232 0 9 243 1200
mp 1191 1198 1201
mp 166 1190 1202
spec 94 0 243
spec 93 1 1204
mp 145 1205 243
mp 273 1203 1206
mp 290 1146 1207
mp 283 284 1208
intro 1209
mp 264 276 1210
mp 251 259 1211
= 131 1
imp 1213 83
all 1214
imp 1215 83
imp 1216 83
imp 1195 83
imp 1218 255
spec 184 8 243
spec 1219 1 1220
= 196 1
imp 1222 83
all 1223
imp 1224 83
spec 143 1 243
= 196 130
imp 1227 83
all 1228
imp 1229 83
= 196 298
imp 1231 83
all 1232
imp 1233 83
imp 1195 268
imp 1234 1235
imp 92 268
imp 263 1237
all 1238
spec 109 54 243
spec 1239 9 1240
spec 1236 1 1241
= 592 9
spec 1228 8 243
= 0 130
refl 9
law 1246
subst 1245 9 344 795 1247
= 448 0
+ 596 981
+ 606 987
= 1251 606
imp 903 1252
imp 519 1253
+ 616 994
= 1255 527
imp 909 1256
imp 519 1257
all 1258
+ 627 1002
= 1260 217
imp 916 1261
imp 532 1262
all 1263
all 1264
spec 645 347 646
spec 1265 1 1266
spec 1259 595 1267
spec 1254 0 1268
mp 519 1269 561
mp 901 1270 964
= 448 693
imp 1100 1272
imp 692 1273
= 448 11
imp 1100 1275
imp 697 1276
all 1277
spec 707 1 708
spec 1278 596 1279
spec 1274 981 1280
mp 690 1281 744
mp 1098 1282 1133
subst 1249 1250 596 1271 1283
spec 197 1 243
subst 713 448 596 1284 1285
mp 690 711 1286
mp 689 1287 791
subst 594 599 344 688 1288
subst 594 344 9 1248 1289
mp 1243 1244 1290
intro 1291
mp 1230 1242 1292
mp 1216 1293 243
mp 1225 1226 1294
intro 1295
mp 1217 1221 1296
mp 247 1212 1297
intro 1298
mp 238 243 1299
= 20 1
= 5 96
imp 1302 83
all 1303
imp 1304 83
= 97 1
imp 1306 83
all 1307
imp 1308 83
= 112 8
imp 1310 83
all 1311
imp 1312 83
= 11 111
imp 1314 83
all 1315
imp 1316 83
imp 1317 698
imp 1313 1318
spec 173 20 243
spec 1319 1 1320
= 196 96
imp 1322 83
all 1323
imp 1324 83
imp 1325 83
spec 274 20 275
+ 295 96
s 1328
+ 1329 0
= 1330 1328
imp 1331 83
all 1332
imp 1333 83
+ 277 20
spec 143 1335 243
+ 188 54
+ 1337 0
= 1338 1328
imp 1339 83
all 1340
imp 1341 83
= 1330 1337
imp 1343 83
all 1344
imp 1345 83
+ 315 111
s 1347
+ 1348 0
+ 210 54
= 1349 1350
imp 1351 83
all 1352
imp 1353 83
+ 1350 0
= 1355 8
imp 1356 83
all 1357
imp 1358 83
= 1349 8
imp 1360 83
all 1361
imp 1362 83
imp 1359 1363
imp 1354 1364
+ 111 1
+ 1366 207
s 1367
+ 1368 0
= 1369 20
imp 1370 83
all 1371
imp 1372 83
= 1369 8
imp 1374 83
all 1375
imp 1376 83
imp 92 1377
imp 1373 1378
all 1379
+ 21 54
s 1335
spec 109 1382 243
spec 1380 1381 1383
spec 1365 1335 1384
+ 1382 1
= 1386 1381
spec 1344 1 243
+ 1329 1
= 1389 0
+ 354 54
+ 338 1391
+ 51 1392
= 0 1337
= 1337 0
+ 354 1
+ 338 1396
+ 51 1397
+ 1398 596
+ 1397 595
= 1400 1392
+ 369 1
+ 354 1402
+ 1403 602
+ 369 54
+ 354 1405
= 1404 1406
+ 51 1403
+ 1408 606
+ 51 1406
= 1409 1410
imp 1407 1411
imp 519 1412
+ 386 1
+ 369 1414
+ 1415 612
= 1416 8
+ 51 1415
+ 1418 616
= 1419 527
imp 1417 1420
imp 519 1421
all 1422
+ 402 1
+ 386 1424
+ 1425 623
= 1426 8
+ 51 1425
+ 1428 627
= 1429 217
imp 1427 1430
imp 532 1431
all 1432
all 1433
* 54 206
+ 1435 1
+ 402 1436
+ 1437 96
= 1438 8
+ 51 1437
+ 1440 481
= 1441 217
imp 1439 1442
imp 532 1443
all 1444
all 1445
all 1446
spec 554 1397 555
spec 1447 595 1448
spec 1434 1 1449
spec 1423 1392 1450
spec 1413 0 1451
mp 519 1452 561
+ 1396 339
= 1454 1391
+ 1402 356
= 1456 1405
+ 55 1402
+ 1458 652
+ 55 1405
= 1459 1460
imp 1457 1461
imp 449 1462
+ 1414 371
= 1464 8
+ 55 1414
+ 1466 658
= 1467 380
imp 1465 1468
imp 449 1469
all 1470
+ 1424 388
= 1472 8
+ 55 1424
+ 1474 665
= 1475 217
imp 1473 1476
imp 467 1477
all 1478
all 1479
+ 1436 96
= 1481 8
+ 55 1436
+ 1483 481
= 1484 217
imp 1482 1485
imp 467 1486
all 1487
all 1488
all 1489
spec 497 1396 510
spec 1490 339 1491
spec 1480 54 1492
spec 1471 1391 1493
spec 1463 8 1494
mp 449 1495 516
+ 55 1
+ 1497 520
+ 55 54
= 1498 1499
imp 353 1500
imp 449 1501
= 352 8
= 1498 380
imp 1503 1504
imp 449 1505
all 1506
= 1498 217
imp 1503 1508
imp 467 1509
all 1510
all 1511
+ 1497 481
= 1513 217
imp 1081 1514
imp 467 1515
all 1516
all 1517
all 1518
spec 497 1 510
spec 1519 54 1520
spec 1512 54 1521
spec 1507 54 1522
spec 1502 20 1523
mp 449 1524 516
mp 353 1525 444
mp 1455 1496 1526
mp 1401 1453 1527
= 21 1398
+ 345 1403
= 188 1530
+ 1530 0
= 1337 1532
imp 713 1533
imp 1531 1534
= 1350 11
imp 713 1536
imp 211 1537
all 1538
+ 207 111
= 1540 8
+ 1540 20
= 1542 11
imp 187 1543
imp 1541 1544
all 1545
all 1546
spec 194 21 243
spec 1547 54 1548
spec 1539 1398 1549
spec 1535 596 1550
= 188 0
+ 345 1396
+ 51 1553
+ 1554 598
+ 1553 597
= 1556 1397
+ 199 1402
+ 1558 603
= 1559 1403
+ 51 1558
+ 1561 607
= 1562 1408
imp 1560 1563
imp 519 1564
+ 355 1414
+ 1566 613
= 1567 8
+ 51 1566
+ 1569 617
= 1570 527
imp 1568 1571
imp 519 1572
all 1573
+ 370 1424
+ 1575 624
= 1576 8
+ 51 1575
+ 1578 628
= 1579 217
imp 1577 1580
imp 532 1581
all 1582
all 1583
+ 387 1436
+ 1585 96
= 1586 8
+ 51 1585
+ 1588 481
= 1589 217
imp 1587 1590
imp 532 1591
all 1592
all 1593
all 1594
spec 554 1553 555
spec 1595 597 1596
spec 1584 1 1597
spec 1574 1397 1598
spec 1565 0 1599
mp 519 1600 561
+ 1396 346
= 1602 1396
+ 1402 358
= 1604 1402
+ 51 1402
+ 1606 653
= 1607 1458
imp 1605 1608
imp 353 1609
+ 1414 373
= 1611 8
+ 51 1414
+ 1613 659
= 1614 380
imp 1612 1615
imp 353 1616
all 1617
+ 1424 390
= 1619 8
+ 51 1424
+ 1621 666
= 1622 217
imp 1620 1623
imp 385 1624
all 1625
all 1626
+ 51 1436
+ 1628 409
= 1629 217
imp 1482 1630
imp 385 1631
all 1632
all 1633
all 1634
spec 425 1396 438
spec 1635 346 1636
spec 1627 54 1637
spec 1618 1396 1638
spec 1610 8 1639
mp 353 1640 444
+ 1497 521
= 1642 1497
imp 519 1643
imp 449 1644
= 1642 380
imp 1070 1646
imp 449 1647
all 1648
= 1642 217
imp 1070 1650
imp 467 1651
all 1652
all 1653
spec 1519 1 1520
spec 1654 54 1655
spec 1649 1 1656
spec 1645 20 1657
mp 449 1658 516
mp 519 1659 561
mp 1603 1641 1660
mp 1557 1601 1661
= 20 1554
+ 345 1558
= 96 1664
+ 1664 0
= 188 1666
imp 187 1667
imp 1665 1668
= 111 8
= 210 11
imp 698 1671
imp 1670 1672
all 1673
= 207 8
+ 207 20
= 1676 11
imp 187 1677
imp 1675 1678
all 1679
all 1680
spec 194 20 243
spec 1681 8 1682
spec 1674 1554 1683
spec 1669 598 1684
= 0 1664
= 1664 0
+ 1 20
spec 6 20 243
+ 1 1553
+ 1 1558
= 1691 5
= 1558 0
+ 1 1396
+ 1 1402
= 1695 5
= 1402 0
add0 20
law 1698
= 1402 2
spec 56 20 243
refl 1396
law 1702
subst 1700 354 20 1701 1703
subst 1697 295 20 1699 1704
refl 1694
law 1706
subst 1696 1396 20 1705 1707
+ 0 1402
= 1558 1709
refl 1553
law 1711
subst 1710 345 1 813 1712
subst 1693 1694 1688 1708 1713
subst 1693 1688 20 1689 1714
refl 1690
law 1716
subst 1692 1553 20 1715 1717
+ 0 1558
= 1664 1719
refl 1554
law 1721
subst 1720 51 1 785 1722
subst 1687 1690 1688 1718 1723
subst 1687 1688 20 1689 1724
subst 1686 1554 20 1725 1722
mp 1663 1685 1726
mp 689 1727 791
subst 1552 1555 1398 1662 1728
mp 1529 1551 1729
mp 690 1730 1286
subst 1395 1399 1393 1528 1731
refl 1381
law 1733
subst 1394 1381 1393 1732 1734
+ 1393 981
+ 1392 347
= 1737 1392
+ 1406 359
= 1739 1406
+ 1410 987
= 1741 1410
imp 1740 1742
imp 519 1743
+ 386 54
+ 369 1745
+ 1746 374
= 1747 8
+ 51 1746
+ 1749 994
= 1750 527
imp 1748 1751
imp 519 1752
all 1753
+ 402 54
+ 386 1755
+ 1756 391
= 1757 8
+ 51 1756
+ 1759 1002
= 1760 217
imp 1758 1761
imp 532 1762
all 1763
all 1764
+ 1435 54
+ 402 1766
+ 1767 96
= 1768 8
+ 51 1767
+ 1770 481
= 1771 217
imp 1769 1772
imp 532 1773
all 1774
all 1775
all 1776
spec 554 1392 555
spec 1777 347 1778
spec 1765 1 1779
spec 1754 1392 1780
spec 1744 0 1781
mp 519 1782 561
+ 1391 346
= 1784 1391
+ 1405 358
= 1786 1405
+ 1460 453
= 1788 1460
imp 1787 1789
imp 449 1790
+ 1745 373
= 1792 8
+ 55 1745
+ 1794 461
= 1795 380
imp 1793 1796
imp 449 1797
all 1798
+ 1755 390
= 1800 8
+ 55 1755
+ 1802 471
= 1803 217
imp 1801 1804
imp 467 1805
all 1806
all 1807
+ 1766 96
= 1809 8
+ 55 1766
+ 1811 481
= 1812 217
imp 1810 1813
imp 467 1814
all 1815
all 1816
all 1817
spec 497 1391 510
spec 1818 346 1819
spec 1808 54 1820
spec 1799 1391 1821
spec 1791 8 1822
mp 449 1823 516
+ 1499 521
= 1825 1499
imp 449 1826
imp 449 1827
= 1825 380
imp 526 1829
imp 449 1830
all 1831
= 1825 217
imp 526 1833
imp 467 1834
all 1835
all 1836
+ 1499 481
= 1838 217
imp 539 1839
imp 467 1840
all 1841
all 1842
all 1843
spec 497 54 510
spec 1844 1 1845
spec 1837 54 1846
spec 1832 54 1847
spec 1828 20 1848
mp 449 1849 516
mp 449 1850 516
mp 1785 1824 1851
mp 1738 1783 1852
= 1382 1393
+ 345 1406
= 1329 1855
+ 1855 0
= 1389 1857
imp 1100 1858
imp 1856 1859
= 1348 8
+ 1348 1
= 1862 11
imp 1100 1863
imp 1861 1864
all 1865
= 1368 8
+ 1368 20
= 1868 11
imp 187 1869
imp 1867 1870
all 1871
all 1872
spec 194 1382 243
spec 1873 1 1874
spec 1866 1393 1875
spec 1860 981 1876
= 1329 0
+ 54 1335
+ 54 1328
= 1880 0
+ 596 1398
+ 595 1397
= 1883 1392
+ 602 1403
= 1885 1406
+ 606 1408
= 1887 1410
imp 1886 1888
imp 519 1889
+ 612 1415
= 1891 8
+ 616 1418
= 1893 527
imp 1892 1894
imp 519 1895
all 1896
+ 623 1425
= 1898 8
+ 627 1428
= 1900 217
imp 1899 1901
imp 532 1902
all 1903
all 1904
spec 645 1397 646
spec 1905 1 1906
spec 1897 1392 1907
spec 1890 0 1908
mp 519 1909 561
+ 339 1396
= 1911 1391
+ 356 1402
= 1913 1405
+ 652 1458
= 1915 1460
imp 1914 1916
imp 353 1917
+ 371 1414
= 1919 8
+ 658 1466
= 1921 380
imp 1920 1922
imp 353 1923
all 1924
+ 388 1424
= 1926 8
+ 665 1474
= 1928 217
imp 1927 1929
imp 385 1930
all 1931
all 1932
spec 680 1396 681
spec 1933 54 1934
spec 1925 1391 1935
spec 1918 8 1936
mp 353 1937 444
+ 520 1497
= 1939 1499
imp 449 1940
imp 353 1941
= 1939 380
imp 526 1943
imp 353 1944
all 1945
= 1939 217
imp 526 1947
imp 385 1948
all 1949
all 1950
+ 520 409
= 1952 217
imp 539 1953
imp 385 1954
all 1955
all 1956
all 1957
spec 425 54 438
spec 1958 1 1959
spec 1951 54 1960
spec 1946 54 1961
spec 1942 20 1962
mp 353 1963 444
mp 449 1964 516
mp 1912 1938 1965
mp 1884 1910 1966
= 1335 1398
= 1328 0
= 1880 693
imp 1969 1970
imp 692 1971
= 1347 0
+ 54 1347
= 1974 11
imp 1973 1975
imp 697 1976
all 1977
spec 707 1335 708
spec 1978 596 1979
spec 1972 1398 1980
mp 690 1981 744
+ 598 1554
+ 597 1553
= 1984 1397
+ 603 1558
= 1986 1403
+ 607 1561
= 1988 1408
imp 1987 1989
imp 519 1990
+ 613 1566
= 1992 8
+ 617 1569
= 1994 527
imp 1993 1995
imp 519 1996
all 1997
+ 624 1575
= 1999 8
+ 628 1578
= 2001 217
imp 2000 2002
imp 532 2003
all 2004
all 2005
+ 402 1009
+ 2007 96
= 2008 8
+ 51 2007
+ 2010 481
= 2011 217
imp 2009 2012
imp 532 2013
all 2014
all 2015
all 2016
spec 554 597 555
spec 2017 1553 2018
spec 2006 1 2019
spec 1998 1397 2020
spec 1991 0 2021
mp 519 2022 561
+ 346 1396
= 2024 1396
+ 358 1402
= 2026 1402
+ 653 1606
= 2028 1458
imp 2027 2029
imp 449 2030
+ 373 1414
= 2032 8
+ 659 1613
= 2034 380
imp 2033 2035
imp 449 2036
all 2037
+ 390 1424
= 2039 8
+ 666 1621
= 2041 217
imp 2040 2042
imp 467 2043
all 2044
all 2045
+ 55 1009
+ 2047 481
= 2048 217
imp 1051 2049
imp 467 2050
all 2051
all 2052
all 2053
spec 497 346 510
spec 2054 1396 2055
spec 2046 54 2056
spec 2038 1396 2057
spec 2031 8 2058
mp 449 2059 516
+ 521 1497
= 2061 1497
imp 519 2062
imp 353 2063
= 2061 380
imp 1070 2065
imp 353 2066
all 2067
= 2061 217
imp 1070 2069
imp 385 2070
all 2071
all 2072
+ 521 409
= 2074 217
imp 1081 2075
imp 385 2076
all 2077
all 2078
all 2079
spec 425 1 438
spec 2080 1 2081
spec 2073 54 2082
spec 2068 1 2083
spec 2064 20 2084
mp 353 2085 444
mp 519 2086 561
mp 2025 2060 2087
mp 1985 2023 2088
= 277 598
= 295 746
+ 746 0
= 1328 2092
imp 698 2093
imp 2091 2094
= 315 8
= 111 0
= 1347 11
imp 2097 2098
imp 2096 2099
all 2100
= 1366 8
+ 1366 20
= 2103 11
imp 187 2104
imp 2102 2105
all 2106
all 2107
spec 194 277 243
spec 2108 20 2109
spec 2101 598 2110
spec 2095 1554 2111
+ 598 981
+ 597 347
= 2114 597
+ 603 359
= 2116 603
+ 607 987
= 2118 607
imp 2117 2119
imp 519 2120
+ 613 374
= 2122 8
+ 617 994
= 2124 527
imp 2123 2125
imp 519 2126
all 2127
+ 624 391
= 2129 8
+ 628 1002
= 2131 217
imp 2130 2132
imp 532 2133
all 2134
all 2135
spec 2017 347 2018
spec 2136 1 2137
spec 2128 597 2138
spec 2121 0 2139
mp 519 2140 561
+ 653 453
= 2142 653
imp 1030 2143
imp 449 2144
+ 659 461
= 2146 380
imp 1036 2147
imp 449 2148
all 2149
+ 666 471
= 2151 217
imp 1043 2152
imp 467 2153
all 2154
all 2155
spec 2054 346 2055
spec 2156 54 2157
spec 2150 346 2158
spec 2145 8 2159
mp 449 2160 516
mp 1028 2161 1095
mp 2115 2141 2162
= 20 746
= 295 2092
imp 1100 2165
imp 2164 2166
= 315 11
imp 1100 2168
imp 186 2169
all 2170
= 117 11
imp 187 2172
imp 1670 2173
all 2174
all 2175
spec 194 8 243
spec 2176 1 2177
spec 2171 598 2178
spec 2167 981 2179
mp 689 2180 791
mp 1098 2181 1133
subst 971 2113 598 2163 2182
mp 2090 2112 2183
mp 1663 2184 1726
subst 1969 1983 1398 2089 2185
mp 1968 1982 2186
subst 1881 1882 1393 1967 2187
spec 197 1335 243
subst 1878 1879 1393 2188 2189
mp 1854 1877 2190
mp 1098 2191 1133
subst 1390 1736 1393 1853 2192
subst 1390 1393 1381 1735 2193
mp 1387 1388 2194
intro 2195
mp 1346 1385 2196
+ 188 0
= 2198 295
imp 2199 83
all 2200
imp 2201 83
+ 210 0
= 2203 315
imp 2204 83
all 2205
imp 2206 83
+ 315 8
= 1355 2208
imp 2209 83
all 2210
imp 2211 83
imp 268 2212
imp 2207 2213
+ 1540 0
= 2215 1366
imp 2216 83
all 2217
imp 2218 83
+ 1542 0
+ 1366 8
= 2220 2221
imp 2222 83
all 2223
imp 2224 83
imp 92 2225
imp 2219 2226
all 2227
+ 208 0
= 2229 96
imp 2230 83
all 2231
imp 2232 83
+ 208 20
+ 2234 0
= 2235 119
imp 2236 83
all 2237
imp 2238 83
imp 92 2239
imp 2233 2240
all 2241
all 2242
spec 128 21 243
spec 2243 277 2244
spec 2228 54 2245
spec 2214 20 2246
= 2203 119
imp 2248 83
all 2249
imp 2250 83
imp 105 2251
imp 116 2252
+ 207 0
= 2254 111
imp 2255 83
all 2256
imp 2257 83
+ 1676 0
+ 111 8
= 2259 2260
imp 2261 83
all 2262
imp 2263 83
imp 92 2264
imp 2258 2265
all 2266
+ 206 0
= 2268 96
imp 2269 83
all 2270
imp 2271 83
+ 206 20
+ 2273 0
= 2274 119
imp 2275 83
all 2276
imp 2277 83
imp 92 2278
imp 2272 2279
all 2280
all 2281
spec 128 20 243
spec 2282 8 2283
spec 2267 8 2284
spec 2253 1 2285
mp 101 2286 243
imp 187 105
spec 94 8 243
spec 2288 1 2289
mp 237 2290 243
mp 251 2287 2291
mp 2202 2247 2292
mp 1325 2293 243
mp 1342 2197 2294
mp 1334 1336 2295
intro 2296
mp 1326 1327 2297
mp 1309 1321 2298
= 1147 1
imp 2300 83
all 2301
imp 2302 83
imp 2303 83
= 1158 8
imp 2305 83
all 2306
imp 2307 83
imp 2308 83
imp 2309 1317
spec 184 20 243
spec 2310 1 2311
= 196 579
imp 2313 83
all 2314
imp 2315 83
imp 2308 268
imp 2316 2317
spec 1239 130 1240
spec 2318 1 2319
= 593 130
spec 1232 20 243
= 538 0
+ 345 1391
+ 51 2324
= 0 298
= 298 0
+ 596 1554
+ 595 1553
= 2329 2324
+ 602 1558
+ 199 1405
= 2331 2332
+ 606 1561
+ 51 2332
= 2334 2335
imp 2333 2336
imp 519 2337
+ 612 1566
= 2339 8
+ 616 1569
= 2341 527
imp 2340 2342
imp 519 2343
all 2344
+ 623 1575
= 2346 8
+ 627 1578
= 2348 217
imp 2347 2349
imp 532 2350
all 2351
all 2352
spec 645 1553 646
spec 2353 1 2354
spec 2345 2324 2355
spec 2338 0 2356
mp 519 2357 561
+ 652 1606
+ 51 1405
= 2359 2360
imp 1914 2361
imp 519 2362
+ 658 1613
= 2364 527
imp 1920 2365
imp 519 2366
all 2367
+ 665 1621
= 2369 217
imp 1927 2370
imp 532 2371
all 2372
all 2373
spec 957 1396 958
spec 2374 1 2375
spec 2368 1391 2376
spec 2363 8 2377
mp 519 2378 561
mp 1912 2379 1965
mp 2330 2358 2380
= 538 693
imp 698 2382
imp 692 2383
+ 54 111
= 2385 11
imp 2097 2386
imp 697 2387
all 2388
spec 707 20 708
spec 2389 596 2390
spec 2384 1554 2391
mp 690 2392 744
mp 1663 2393 1726
subst 2323 2328 2325 2381 2394
spec 197 20 243
subst 2327 593 2325 2395 2396
refl 130
law 2398
subst 2326 130 2325 2397 2399
mp 690 2392 1286
mp 1663 2401 1726
subst 2323 2328 2325 2381 2402
subst 2323 2325 130 2400 2403
mp 2321 2322 2404
intro 2405
mp 1234 2320 2406
mp 2303 2407 243
mp 1225 1226 2408
intro 2409
mp 2304 2312 2410
mp 1305 2299 2411
mp 1301 243 2412
intro 2413
dne 2414
intro 2415
mp 239 1300 2416
intro 2417
intro 2418
mp 101 243 243
mp 234 2419 2420
intro 2421
spec 1219 20 1220
mp 236 2423 243
mp 101 2422 2424
mp 242 243 2425
intro 2426
+ 1382 0
= 2428 1335
imp 2429 83
all 2430
imp 2431 83
+ 2 8
spec 143 2433 243
+ 1381 0
= 2435 1335
imp 2436 83
all 2437
imp 2438 83
= 2428 1381
imp 2440 83
all 2441
imp 2442 83
= 1338 8
imp 2444 83
all 2445
imp 2446 83
= 1330 8
imp 2448 83
all 2449
imp 2450 83
imp 2447 2451
imp 1346 2452
= 1349 20
imp 2454 83
all 2455
imp 2456 83
imp 92 1363
imp 2457 2458
all 2459
+ 11 54
s 2433
spec 109 2462 243
spec 2460 2461 2463
spec 2453 2433 2464
+ 2462 1
= 2466 2461
spec 2441 1 243
= 1386 0
= 0 1381
= 1381 0
+ 55 597
+ 2472 596
+ 597 595
= 2474 340
+ 603 602
= 2476 357
+ 55 603
+ 2478 606
= 2479 365
imp 2477 2480
imp 449 2481
+ 613 612
= 2483 8
+ 55 613
+ 2485 616
= 2486 380
imp 2484 2487
imp 449 2488
all 2489
+ 624 623
= 2491 8
+ 55 624
+ 2493 627
= 2494 217
imp 2492 2495
imp 467 2496
all 2497
all 2498
+ 55 2007
+ 2500 481
= 2501 217
imp 2009 2502
imp 467 2503
all 2504
all 2505
all 2506
spec 497 597 510
spec 2507 595 2508
spec 2499 54 2509
spec 2490 340 2510
spec 2482 0 2511
mp 449 2512 516
+ 346 339
= 2514 339
+ 358 356
= 2516 356
+ 653 652
= 2518 452
imp 2517 2519
imp 449 2520
+ 373 371
= 2522 8
+ 659 658
= 2524 380
imp 2523 2525
imp 449 2526
all 2527
+ 390 388
= 2529 8
+ 666 665
= 2531 217
imp 2530 2532
imp 467 2533
all 2534
all 2535
spec 2054 339 2055
spec 2536 54 2537
spec 2528 339 2538
spec 2521 8 2539
mp 449 2540 516
+ 521 520
= 2542 520
imp 353 2543
imp 519 2544
= 2542 527
imp 1503 2546
imp 519 2547
all 2548
= 2542 217
imp 1503 2550
imp 532 2551
all 2552
all 2553
spec 1088 54 1089
spec 2554 1 2555
spec 2549 54 2556
spec 2545 20 2557
mp 519 2558 561
mp 353 2559 444
mp 2515 2541 2560
mp 2475 2513 2561
= 11 2472
+ 338 603
= 21 2564
+ 2564 0
= 1381 2566
imp 713 2567
imp 2565 2568
= 188 8
= 1337 11
imp 713 2571
imp 2570 2572
all 2573
+ 210 20
= 2575 11
imp 187 2576
imp 211 2577
all 2578
all 2579
spec 194 11 243
spec 2580 54 2581
spec 2574 2472 2582
spec 2569 596 2583
= 21 0
+ 598 348
+ 607 363
= 2587 2478
imp 2117 2588
imp 353 2589
+ 617 378
= 2591 380
imp 2123 2592
imp 353 2593
all 2594
+ 628 395
= 2596 217
imp 2130 2597
imp 385 2598
all 2599
all 2600
+ 2010 409
= 2602 217
imp 2009 2603
imp 385 2604
all 2605
all 2606
all 2607
spec 425 597 438
spec 2608 347 2609
spec 2601 54 2610
spec 2595 597 2611
spec 2590 0 2612
mp 353 2613 444
mp 2115 2614 2162
= 21 2092
imp 88 2616
imp 2164 2617
spec 2176 0 2177
spec 192 598 2619
spec 2618 348 2620
mp 689 2621 791
mp 566 2622 830
subst 2585 2586 2472 2615 2623
mp 2563 2584 2624
mp 690 2625 1286
subst 2471 2473 341 2562 2626
refl 2461
law 2628
subst 2470 2461 341 2627 2629
+ 341 981
+ 365 987
= 2632 365
imp 361 2633
imp 449 2634
+ 55 372
+ 2636 994
= 2637 380
imp 376 2638
imp 449 2639
all 2640
+ 55 389
+ 2642 1002
= 2643 217
imp 393 2644
imp 467 2645
all 2646
all 2647
+ 55 405
+ 2649 481
= 2650 217
imp 407 2651
imp 467 2652
all 2653
all 2654
all 2655
spec 497 340 510
spec 2656 347 2657
spec 2648 54 2658
spec 2641 340 2659
spec 2635 0 2660
mp 449 2661 516
mp 351 2662 564
= 2462 341
+ 338 357
= 1382 2665
+ 2665 0
= 1386 2667
imp 1100 2668
imp 2666 2669
= 1329 8
= 1389 11
imp 1100 2672
imp 2671 2673
all 2674
+ 1348 20
= 2676 11
imp 187 2677
imp 1861 2678
all 2679
all 2680
spec 194 2462 243
spec 2681 1 2682
spec 2675 341 2683
spec 2670 981 2684
= 1382 0
+ 54 2433
= 1879 0
+ 596 2472
+ 606 2478
= 2690 365
imp 605 2691
imp 353 2692
+ 616 2485
= 2694 380
imp 615 2695
imp 353 2696
all 2697
+ 627 2493
= 2699 217
imp 626 2700
imp 385 2701
all 2702
all 2703
spec 929 597 930
spec 2704 54 2705
spec 2698 340 2706
spec 2693 0 2707
mp 353 2708 444
mp 601 2709 687
= 2433 2472
= 1335 0
= 1879 693
imp 2712 2713
imp 692 2714
= 1880 11
imp 1969 2716
imp 697 2717
all 2718
spec 707 2433 708
spec 2719 596 2720
spec 2715 2472 2721
mp 690 2722 744
+ 348 598
+ 347 597
= 2725 597
+ 359 603
= 2727 603
+ 363 607
= 2729 2478
imp 2728 2730
imp 449 2731
+ 374 613
= 2733 8
+ 378 617
= 2735 380
imp 2734 2736
imp 449 2737
all 2738
+ 391 624
= 2740 8
+ 395 628
= 2742 217
imp 2741 2743
imp 467 2744
all 2745
all 2746
spec 1020 597 1021
spec 2747 54 2748
spec 2739 597 2749
spec 2732 0 2750
mp 449 2751 516
+ 453 653
= 2753 653
imp 1030 2754
imp 353 2755
+ 461 659
= 2757 380
imp 1036 2758
imp 353 2759
all 2760
+ 471 666
= 2762 217
imp 1043 2763
imp 385 2764
all 2765
all 2766
+ 1052 409
= 2768 217
imp 1051 2769
imp 385 2770
all 2771
all 2772
all 2773
spec 425 346 438
spec 2774 346 2775
spec 2767 54 2776
spec 2761 346 2777
spec 2756 8 2778
mp 353 2779 444
mp 1028 2780 1095
mp 2726 2752 2781
= 277 797
= 1335 1101
imp 187 2784
imp 2783 2785
= 295 8
= 1328 11
imp 698 2788
imp 2787 2789
all 2790
+ 315 20
= 2792 11
imp 187 2793
imp 2096 2794
all 2795
all 2796
spec 194 2 243
spec 2797 8 2798
spec 2791 348 2799
spec 2786 598 2800
mp 966 2801 1135
mp 689 2802 791
subst 2712 2724 2472 2782 2803
mp 2711 2723 2804
subst 2688 2689 341 2710 2805
spec 197 2433 243
subst 2686 2687 341 2806 2807
mp 2664 2685 2808
mp 1098 2809 1133
subst 2469 2631 341 2663 2810
subst 2469 341 2461 2630 2811
mp 2467 2468 2812
intro 2813
mp 2443 2465 2814
= 22 277
imp 2816 83
all 2817
imp 2818 83
+ 295 8
= 1338 2820
imp 2821 83
all 2822
imp 2823 83
imp 268 2824
imp 2202 2825
+ 2575 0
= 2827 2208
imp 2828 83
all 2829
imp 2830 83
imp 92 2831
imp 2207 2832
all 2833
= 2215 96
imp 2835 83
all 2836
imp 2837 83
= 2220 119
imp 2839 83
all 2840
imp 2841 83
imp 92 2842
imp 2838 2843
all 2844
all 2845
spec 128 11 243
spec 2846 2 2847
spec 2834 54 2848
spec 2826 8 2849
= 2198 21
imp 2851 83
all 2852
imp 2853 83
imp 92 2854
imp 101 2855
= 2254 96
imp 2857 83
all 2858
imp 2859 83
= 2259 119
imp 2861 83
all 2862
imp 2863 83
imp 92 2864
imp 2860 2865
all 2866
all 2867
spec 128 8 243
spec 2868 0 2869
spec 126 0 2870
spec 2856 1 2871
spec 2288 0 2289
subst 232 0 8 243 1200
mp 88 2873 2874
mp 92 2872 2875
mp 273 2876 1206
mp 2819 2850 2877
mp 263 2878 243
mp 2439 2815 2879
mp 2432 2434 2880
intro 2881
mp 264 276 2882
mp 251 259 2883
mp 247 2884 1297
intro 2885
mp 238 243 2886
spec 173 0 243
spec 172 1 2888
spec 274 0 275
s 2820
+ 2891 0
= 2892 2820
imp 2893 83
all 2894
imp 2895 83
+ 277 0
spec 143 2897 243
+ 8 20
+ 2899 54
+ 2900 0
= 2901 2820
imp 2902 83
all 2903
imp 2904 83
= 2892 2900
imp 2906 83
all 2907
imp 2908 83
s 2792
+ 2910 0
+ 20 96
+ 2912 54
= 2911 2913
imp 2914 83
all 2915
imp 2916 83
+ 2913 0
= 2918 8
imp 2919 83
all 2920
imp 2921 83
= 2911 8
imp 2923 83
all 2924
imp 2925 83
imp 2922 2926
imp 2917 2927
+ 1366 96
s 2929
+ 2930 0
= 2931 20
imp 2932 83
all 2933
imp 2934 83
= 2931 8
imp 2936 83
all 2937
imp 2938 83
imp 92 2939
imp 2935 2940
all 2941
+ 16 54
s 2897
spec 109 2944 243
spec 2942 2943 2945
spec 2928 2897 2946
+ 2944 1
= 2948 2943
spec 2907 1 243
+ 2891 1
= 2951 0
= 0 2900
= 2900 0
= 16 2472
= 2899 2564
= 2900 2566
imp 713 2957
imp 2956 2958
= 2912 8
= 2913 11
imp 713 2961
imp 2960 2962
all 2963
+ 96 111
= 2965 8
+ 2965 20
= 2967 11
imp 187 2968
imp 2966 2969
all 2970
all 2971
spec 194 16 243
spec 2972 54 2973
spec 2964 2472 2974
spec 2959 596 2975
= 2899 0
= 2899 1101
imp 187 2978
imp 1099 2979
= 2912 11
imp 698 2981
imp 40 2982
all 2983
spec 193 8 1109
spec 2984 348 2985
spec 2980 598 2986
mp 566 2987 830
mp 689 2988 791
subst 2977 2724 2472 2782 2989
mp 2955 2976 2990
mp 690 2991 1286
subst 2954 2473 341 2562 2992
refl 2943
law 2994
subst 2953 2943 341 2993 2995
= 2944 341
= 2891 2665
= 2951 2667
imp 1100 2999
imp 2998 3000
= 2910 8
+ 2910 1
= 3003 11
imp 1100 3004
imp 3002 3005
all 3006
= 2930 8
+ 2930 20
= 3009 11
imp 187 3010
imp 3008 3011
all 3012
all 3013
spec 194 2944 243
spec 3014 1 3015
spec 3007 341 3016
spec 3001 981 3017
= 2891 0
+ 54 2897
+ 54 2820
= 3021 0
= 2897 2472
= 2820 0
= 3021 693
imp 3024 3025
imp 692 3026
= 2792 0
+ 54 2792
= 3029 11
imp 3028 3030
imp 697 3031
all 3032
spec 707 2897 708
spec 3033 596 3034
spec 3027 2472 3035
mp 690 3036 744
= 2820 2092
imp 88 3038
imp 2091 3039
spec 2108 0 2109
spec 2796 598 3041
spec 3040 348 3042
mp 2090 3043 2183
mp 566 3044 830
subst 3024 2586 2472 2615 3045
mp 3023 3037 3046
subst 3022 2689 341 2710 3047
spec 197 2897 243
subst 3019 3020 341 3048 3049
mp 2997 3018 3050
mp 1098 3051 1133
subst 2952 2631 341 2663 3052
subst 2952 341 2943 2996 3053
mp 2949 2950 3054
intro 3055
mp 2909 2947 3056
+ 2899 0
= 3058 295
imp 3059 83
all 3060
imp 3061 83
+ 2912 0
= 3063 315
imp 3064 83
all 3065
imp 3066 83
= 2918 2208
imp 3068 83
all 3069
imp 3070 83
imp 268 3071
imp 3067 3072
+ 2965 0
= 3074 1366
imp 3075 83
all 3076
imp 3077 83
+ 2967 0
= 3079 2221
imp 3080 83
all 3081
imp 3082 83
imp 92 3083
imp 3078 3084
all 3085
+ 111 207
+ 3087 0
= 3088 96
imp 3089 83
all 3090
imp 3091 83
+ 3087 20
+ 3093 0
= 3094 119
imp 3095 83
all 3096
imp 3097 83
imp 92 3098
imp 3092 3099
all 3100
all 3101
spec 128 16 243
spec 3102 277 3103
spec 3086 54 3104
spec 3073 0 3105
= 28 96
imp 3107 83
all 3108
imp 3109 83
= 3063 119
imp 3111 83
all 3112
imp 3113 83
imp 105 3114
imp 3110 3115
= 97 111
imp 3117 83
all 3118
imp 3119 83
= 2198 2260
imp 3121 83
all 3122
imp 3123 83
imp 92 3124
imp 3120 3125
all 3126
spec 128 0 243
spec 127 8 3128
spec 3127 8 3129
spec 3116 1 3130
spec 93 8 1204
mp 232 3132 243
mp 158 3131 3133
mp 251 3134 2291
mp 3062 3106 3135
mp 268 3136 243
mp 2905 3057 3137
mp 2896 2898 3138
intro 3139
mp 269 2890 3140
mp 273 2889 3141
= 10 1
imp 3143 83
all 3144
imp 3145 83
imp 3146 83
spec 184 0 243
spec 183 1 3148
= 196 9
imp 3150 83
all 3151
imp 3152 83
imp 166 268
imp 1230 3154
spec 1239 147 1240
spec 3155 1 3156
= 196 147
spec 3151 0 243
= 592 0
= 592 693
imp 88 3161
imp 692 3162
spec 707 0 708
spec 706 596 3164
spec 3163 348 3165
mp 690 3166 744
mp 566 3167 830
subst 3160 899 836 965 3168
spec 197 0 243
subst 1191 196 836 3169 3170
refl 147
law 3172
subst 234 147 836 3171 3173
mp 690 3166 1286
mp 566 3175 830
subst 3160 899 836 965 3176
subst 3160 836 147 3174 3177
mp 3158 3159 3178
intro 3179
mp 3153 3157 3180
mp 3146 3181 243
mp 1225 1226 3182
intro 3183
mp 3147 3149 3184
mp 86 3142 3185
intro 3186
mp 239 2887 3187
intro 3188
intro 3189
mp 231 243 243
mp 232 3190 3191
mp 242 243 3192
intro 3193
mp 236 2427 3194
intro 3195
dne 3196
intro 3197
imp 235 83
imp 233 3199
mp 235 243 243
intro 3201
intro 3202
mp 3200 243 3203
intro 3204
dne 3205
mp 235 3198 3206
intro 3207
mp 233 243 243
intro 3209
intro 3210
mp 3200 243 3211
intro 3212
dne 3213
mp 233 3208 3214
intro 3215
intro 3216
gen 3217
gen 3218
gen 3219
intro 3220
v n7
* 3222 8
+ 3223 207
* 206 8
+ 3225 111
+ 3224 3226
= 3227 0
* 208 0
+ 3229 210
+ 3222 206
* 3231 8
+ 3232 1540
= 3233 0
+ 70 210
* 96 8
+ 3236 1540
+ 3236 0
= 3237 3238
refl 3235
law 3240
subst 3239 210 8 243 3241
+ 64 1540
= 3233 3243
refl 3230
law 3245
subst 3244 208 20 243 3246
subst 3234 3235 217 3242 3247
* 0 207
* 0 206
+ 3250 2965
+ 3249 3251
= 0 3233
+ 3249 3250
+ 3254 2965
* 8 206
* 8 3222
+ 3256 3257
+ 3258 0
+ 3257 0
+ 3256 3260
= 3259 3261
* 20 3222
+ 3263 8
+ 3264 0
+ 3263 11
= 3265 3266
all 3267
spec 26 3249 243
spec 3268 3250 3269
spec 3262 2965 3270
+ 3254 210
+ 3258 1540
= 3273 3259
+ 0 207
= 2254 3275
spec 18 111 243
spec 3276 96 3277
refl 3272
law 3279
subst 3274 210 2965 3278 3280
+ 0 1540
= 3233 3282
= 3232 0
+ 207 206
* 3285 0
+ 206 3222
* 3287 8
= 3288 0
+ 214 212
+ 3225 3223
= 3291 0
+ 3249 212
+ 3256 3223
+ 3256 0
= 3294 3295
* 3222 0
* 0 3222
= 3297 3298
spec 66 206 243
spec 3299 0 3300
refl 3293
law 3302
subst 3296 212 3250 3301 3303
+ 0 3223
= 3291 3305
= 212 3250
spec 66 207 243
spec 3307 0 3308
refl 3290
law 3310
subst 3306 214 3249 3309 3311
subst 3292 3293 3254 3304 3312
* 3287 0
+ 212 3297
= 3314 3315
+ 3222 8
* 3317 0
+ 3297 59
= 3318 3319
all 3320
spec 80 207 243
spec 3321 206 3322
spec 3316 0 3323
subst 3289 3290 3254 3313 3324
= 3232 64
+ 3222 0
+ 0 3222
= 3327 3328
spec 18 206 243
spec 3329 207 3330
refl 3229
law 3332
subst 3326 208 3285 3331 3333
subst 3284 3286 3254 3325 3334
subst 3283 3229 3254 3335 3246
subst 3234 3272 3255 3281 3336
subst 3234 3255 3252 3271 3337
subst 3253 3230 3252 3338 3246
+ 3250 111
+ 3249 96
+ 3340 3341
+ 3257 207
+ 3256 111
+ 3343 3344
= 3345 0
+ 3249 2965
+ 3250 3347
+ 3257 3295
= 3349 3261
v n8
* 20 3351
+ 3352 11
+ 3352 0
+ 8 3354
= 3353 3355
all 3356
spec 37 3250 243
spec 3357 3249 3358
spec 3350 2965 3359
+ 111 3341
+ 3250 3361
+ 207 3344
+ 3257 3363
= 3364 3260
= 3363 0
+ 3249 210
+ 3256 1540
= 3368 3295
refl 3367
law 3370
subst 3369 210 2965 3278 3371
+ 207 3295
+ 3256 2254
= 3373 3374
+ 206 11
+ 8 2268
= 3376 3377
all 3378
spec 37 111 243
spec 3379 3249 3380
spec 3375 96 3381
subst 3366 3367 3347 3372 3382
refl 3362
law 3384
subst 3365 3361 3347 3383 3385
+ 3343 0
+ 3257 2254
= 3387 3388
+ 3352 8
+ 3390 0
= 3391 3353
all 3392
spec 26 3250 243
spec 3393 111 3394
spec 3389 3341 3395
subst 3346 3362 3348 3386 3396
subst 3346 3348 3252 3360 3397
+ 3340 215
+ 3343 3226
= 3400 3387
+ 0 111
= 3226 3402
refl 215
law 3404
subst 3403 214 3249 3309 3405
refl 3399
law 3407
subst 3401 215 3341 3406 3408
+ 0 3226
= 3227 3410
= 3224 3275
refl 213
law 3413
subst 3412 212 3250 3301 3414
refl 216
law 3416
subst 3411 213 3340 3415 3417
subst 3228 3399 3342 3409 3418
subst 3228 3342 3252 3398 3419
subst 3228 3252 3230 3339 3420
subst 3228 3230 217 3248 3421
intro 3422
intro 3423
gen 3424
gen 3425
gen 3426
gen 3427
gen 3428
gen 3429
gen 3430
mp 227 3221 3431
intro 3432
+ 355 8
= 0 3434
= 3434 0
spec 6 0 243
= 3434 16
refl 200
law 3439
subst 3438 199 1 764 3440
subst 3436 5 0 3437 3441
subst 3435 200 0 3442 3440
subst 187 0 200 3443 243
intro 3444
gen 3445
gen 3446
gen 3447
mp 205 3433 3448
intro 3449
+ 0 54
spec 18 0 243
spec 17 54 3452
+ 8 54
= 0 3454
= 3454 0
= 278 147
refl 329
law 3458
subst 3457 2 0 801 3459
addS 0 1
law 3461
subst 3456 329 147 3460 3462
refl 3451
law 3464
subst 3455 3451 147 3463 3465
subst 1191 3451 196 3453 3466
gen 3467
mp 198 3450 3468
intro 3469
= 210 0
= 2912 28
refl 2899
law 3473
subst 3472 20 0 243 3474
+ 0 96
= 210 3476
refl 188
law 3478
subst 3477 96 8 243 3479
subst 3471 2899 11 3475 3480
intro 3481
intro 3482
gen 3483
gen 3484
gen 3485
gen 3486
mp 195 3470 3487
intro 3488
imp 158 83
spec 180 0 243
spec 179 8 3491
mp 3490 3492 243
mp 166 243 3493
intro 3494
dne 3495
intro 3496
gen 3497
gen 3498
mp 185 3489 3499
intro 3500
imp 232 83
spec 169 0 243
spec 168 8 3503
imp 105 83
imp 3505 255
spec 160 8 243
spec 3506 0 3507
mp 154 3508 243
mp 158 3504 3509
mp 92 243 2875
intro 3511
mp 3502 3510 3512
intro 3513
gen 3514
gen 3515
mp 181 3501 3516
intro 3517
= 131 20
imp 3519 83
all 3520
imp 3521 83
spec 143 8 243
imp 92 1195
imp 1151 3524
= 1158 20
imp 3526 83
all 3527
imp 3528 83
imp 92 2308
imp 3529 3530
all 3531
spec 109 9 243
spec 3532 0 3533
spec 3525 8 3534
imp 187 83
imp 3536 1195
imp 105 3537
spec 169 8 243
spec 3538 0 3539
mp 92 3540 243
mp 162 3541 243
mp 166 3535 3542
mp 158 3543 243
mp 3522 3523 3544
intro 3545
dne 3546
intro 3547
intro 3548
gen 3549
gen 3550
mp 174 3518 3551
intro 3552
spec 152 0 243
mp 146 3554 243
spec 1160 0 243
+ 579 8
= 3557 0
= 0 96
= 0 117
refl 119
law 3561
subst 3560 119 20 243 3562
refl 20
law 3564
subst 3559 20 119 3563 3565
= 3557 112
= 0 20
refl 8
law 3569
subst 3568 8 147 243 3570
+ 54 3476
+ 96 147
+ 111 9
= 0 3574
= 3574 0
+ 96 196
+ 111 592
= 3578 0
+ 54 97
+ 54 2260
= 3581 196
= 112 3402
spec 18 96 243
spec 3583 0 3584
refl 3580
law 3586
subst 3582 97 3476 3585 3587
+ 111 196
+ 54 112
= 3589 3590
+ 207 11
+ 8 2254
= 3592 3593
all 3594
spec 37 96 243
spec 3595 54 3596
spec 3591 0 3597
subst 3579 3580 3572 3588 3598
= 3574 112
refl 3573
law 3601
subst 3600 147 196 3467 3602
subst 3576 3577 3572 3599 3603
subst 3575 3573 3572 3604 3602
+ 538 0
+ 2385 8
= 3607 0
+ 2385 0
= 3609 3590
+ 592 0
+ 54 11
= 3611 3612
all 3613
spec 26 54 243
spec 3614 96 3615
spec 3610 0 3616
subst 3608 3580 3572 3588 3617
= 3557 16
= 579 0
+ 96 54
spec 3583 54 3584
+ 111 54
= 0 3623
= 3623 0
s 1366
= 3626 147
add0 96
law 3628
refl 316
law 3630
subst 3627 315 96 3629 3631
addS 96 1
law 3633
subst 3625 316 298 3632 3634
refl 3621
law 3636
subst 3624 3621 298 3635 3637
subst 3620 3621 538 3622 3638
refl 1147
law 3640
subst 3619 298 538 3639 3641
subst 3558 3606 3572 3618 3642
subst 3558 3572 3573 3605 3643
subst 3567 147 8 3571 3644
subst 3558 119 20 3566 3645
mp 1148 3556 3646
intro 3647
mp 1162 243 3648
intro 3649
gen 3650
mp 150 3555 3651
intro 3652
dne 3653
mp 1151 243 3654
intro 3655
= 96 97
subst 232 0 1 243 1200
= 0 315
refl 295
law 3660
subst 3659 295 20 1699 3661
subst 3657 1 0 3658 3662
subst 698 28 8 243 3663
mp 40 243 3664
intro 3665
dne 3666
mp 1151 243 3667
intro 3668
mp 146 3656 3669
intro 3670
dne 3671
mp 1151 243 3672
intro 3673
gen 3674
mp 91 243 3675
intro 3676
dne 3677
intro 3678
intro 3679
gen 3680
gen 3681
mp 170 3553 3682
intro 3683
= 11 130
imp 3685 83
all 3686
imp 3687 83
imp 182 3688
all 3689
imp 160 3690
all 3691
imp 86 83
imp 3693 273
all 3694
ind 160
spec 86 0 243
mp 86 243 3697
intro 3698
dne 3699
intro 3700
gen 3701
mp 3695 3696 3702
= 28 298
imp 3704 83
all 3705
imp 3706 83
= 11 579
imp 3708 83
all 3709
imp 3710 83
spec 137 0 243
spec 136 20 3712
imp 1313 83
imp 3714 1317
spec 3715 0 243
= 1158 9
imp 3717 83
all 3718
imp 3719 83
imp 1313 3720
spec 137 20 243
spec 3721 0 3722
mp 105 3723 243
subst 2308 147 8 3571 3724
mp 1151 243 3725
intro 3726
mp 3505 3716 3727
mp 255 3713 3728
subst 3711 147 8 3571 3729
mp 3707 243 3730
intro 3731
gen 3732
mp 150 3555 3733
intro 3734
dne 3735
mp 3688 243 3736
intro 3737
= 11 298
imp 3739 83
all 3740
imp 3741 83
spec 86 9 243
subst 3742 1 0 3658 3743
mp 3688 243 3744
intro 3745
mp 146 3738 3746
intro 3747
dne 3748
intro 3749
gen 3750
intro 3751
gen 3752
mp 3692 3703 3753
mp 161 3684 3754
intro 3755
= 147 1
imp 3757 83
= 9 147
imp 3759 83
all 3760
imp 3761 83
imp 3758 3762
imp 152 3763
all 3764
imp 1124 83
= 1 147
imp 3767 83
all 3768
imp 3769 83
imp 3766 3770
ind 152
mp 1124 243 1130
intro 3773
dne 3774
intro 3775
mp 3771 3772 3776
= 147 147
spec 3760 0 243
mp 3778 3779 3173
intro 3780
intro 3781
intro 3782
gen 3783
mp 3765 3777 3784
mp 153 3756 3785
intro 3786
nz 0
law 3788
+ 8 147
= 3790 277
+ 0 9
= 3792 2
= 9 1
imp 3793 3794
+ 0 130
= 3796 16
= 130 8
imp 3797 3798
all 3799
spec 49 147 243
spec 3800 1 3801
spec 3795 8 3802
+ 20 9
= 3804 0
= 0 295
refl 277
law 3807
subst 3806 277 8 756 3808
subst 343 8 277 3809 243
+ 54 16
+ 593 8
= 3812 0
+ 54 21
= 3814 196
= 28 45
spec 18 8 243
spec 3816 0 3817
refl 3612
law 3819
subst 3815 11 16 3818 3820
+ 593 0
+ 54 28
= 3822 3823
spec 3614 8 3615
spec 3824 0 3825
subst 3813 3612 3811 3821 3826
= 285 16
spec 3816 54 3817
+ 20 54
= 0 3830
= 3830 0
= 296 147
refl 278
law 3834
subst 3833 277 8 756 3835
addS 8 1
law 3837
subst 3832 278 9 3836 3838
refl 3454
law 3840
subst 3831 3454 9 3839 3841
subst 591 3454 592 3829 3842
subst 3828 9 592 3843 834
subst 343 3611 3811 3827 3844
subst 342 10 3811 3845 834
+ 8 196
+ 20 592
= 3848 0
+ 20 196
= 3850 3823
+ 96 11
+ 8 97
= 3852 3853
all 3854
spec 37 8 243
spec 3855 54 3856
spec 3851 0 3857
subst 3849 3612 3811 3821 3858
= 3804 28
refl 3790
law 3861
subst 3860 147 196 3467 3862
subst 3805 3847 3811 3859 3863
subst 3805 3811 10 3846 3864
subst 3805 10 277 3810 3865
mp 3791 3803 3866
mp 3757 3789 3867
mp 83 243 3868
intro 3869
gen 3870
mp 141 243 3871
intro 3872
dne 3873
intro 3874
gen 3875
mp 144 3787 3876
intro 3877
= 1147 130
imp 3879 83
all 3880
imp 3881 83
spec 3880 0 243
+ 298 8
= 3884 147
= 0 119
refl 28
law 3887
subst 3886 28 8 243 3888
subst 3568 8 28 3889 3570
= 3884 0
+ 54 45
s 28
s 119
= 0 3894
= 3894 0
+ 45 54
+ 8 96
+ 3898 54
= 3899 0
+ 0 593
= 3847 3612
spec 37 0 243
spec 36 54 3903
spec 3902 20 3904
+ 0 3830
+ 8 3621
= 3907 11
= 97 3476
spec 18 20 243
spec 3909 54 3910
refl 3906
law 3912
subst 3908 3830 593 3911 3913
+ 3898 0
= 3915 3853
spec 26 0 243
spec 25 20 3917
spec 3916 54 3918
subst 3900 3906 3901 3914 3919
subst 3900 3901 3892 3905 3920
s 45
= 0 3899
+ 45 1
s 3924
+ 3898 1
s 3926
= 3927 147
add0 45
law 3929
refl 3925
law 3931
subst 3928 3924 45 3930 3932
addS 45 1
law 3934
subst 3900 3925 3922 3933 3935
refl 3897
law 3937
subst 3923 3897 3922 3936 3938
= 3894 147
spec 3909 0 3910
refl 3893
law 3942
subst 3940 28 45 3941 3943
subst 3896 3922 3897 3939 3944
subst 3896 3897 3892 3921 3945
subst 3895 3893 3892 3946 3943
+ 538 8
= 3948 0
+ 54 119
= 3950 196
refl 3823
law 3952
subst 3951 28 45 3941 3953
= 3606 3580
spec 3614 20 3615
spec 3955 0 3956
subst 3949 3823 3892 3954 3957
= 3884 16
= 0 3621
= 3621 0
= 316 147
refl 296
law 3963
subst 3962 295 20 1699 3964
addS 20 1
law 3966
subst 3961 296 130 3965 3967
refl 3830
law 3969
subst 3960 3830 130 3968 3970
subst 2327 3830 593 3911 3971
refl 131
law 3973
subst 3959 130 593 3972 3974
subst 3891 3822 3892 3958 3975
subst 3891 3892 3893 3947 3976
subst 3885 28 8 3890 3977
mp 132 3883 3978
intro 3979
mp 3882 243 3980
intro 3981
gen 3982
mp 91 243 3983
intro 3984
dne 3985
intro 3986
gen 3987
gen 3988
mp 138 3878 3989
intro 3990
+ 207 96
+ 3992 0
= 3993 117
imp 3994 83
all 3995
imp 3996 83
+ 206 111
+ 3998 0
= 3999 3992
imp 4000 83
all 4001
imp 4002 83
+ 3992 11
= 4004 117
spec 4001 11 243
+ 3998 21
= 4007 3476
+ 207 8
= 0 207
= 0 2273
refl 4009
law 4012
subst 4011 4009 111 243 4013
refl 111
law 4015
subst 4010 111 4009 4014 4016
= 4007 2274
= 0 2260
refl 97
law 4020
subst 4019 97 20 243 4021
subst 3559 20 97 4022 3565
= 4007 0
+ 96 207
+ 8 4025
+ 0 4026
+ 4009 97
+ 2273 2260
= 0 4029
= 4029 0
+ 8 207
+ 4032 3476
+ 20 206
+ 8 111
+ 4034 4035
= 4036 0
+ 0 4025
+ 8 4038
spec 3855 0 3856
spec 35 4025 4040
+ 207 3476
+ 8 4042
+ 206 4035
+ 20 4044
= 4045 28
= 4044 0
+ 0 3992
+ 8 3998
= 4049 11
+ 0 206
= 2268 4051
spec 18 207 243
spec 4052 96 4053
refl 4048
law 4055
subst 4050 3992 4025 4054 4056
+ 3222 11
+ 8 3327
= 4058 4059
all 4060
spec 37 207 243
spec 4061 0 4062
spec 3378 96 4063
subst 4047 4048 4038 4057 4064
refl 4043
law 4066
subst 4046 4042 4038 4065 4067
+ 4034 0
+ 20 2268
= 4069 4070
+ 119 0
= 4072 3852
all 4073
spec 26 8 243
spec 4074 207 4075
spec 4071 3476 4076
subst 4037 4043 4039 4068 4077
subst 4037 4039 4027 4041 4078
+ 4032 97
+ 4034 2260
= 4081 4069
refl 4080
law 4083
subst 4082 97 3476 3585 4084
+ 0 2260
= 4029 4086
spec 4052 8 4053
refl 4028
law 4089
subst 4087 4009 4032 4088 4090
subst 4031 4080 4033 4085 4091
subst 4031 4033 4027 4079 4092
subst 4030 4028 4027 4093 4090
+ 4025 16
+ 111 206
+ 4096 2899
= 4097 0
+ 0 4032
+ 96 4099
+ 8 4034
+ 111 4101
= 4102 0
+ 96 4032
+ 0 4104
+ 111 4034
+ 8 4106
= 4107 11
+ 111 28
+ 20 112
= 4109 4110
spec 3595 8 3596
spec 4111 207 4112
refl 4105
law 4114
subst 4108 4104 4026 4113 4115
+ 111 11
+ 8 112
= 4117 4118
spec 3595 0 3596
spec 4119 4032 4120
subst 4103 4105 4027 4116 4121
+ 207 16
+ 96 4123
+ 206 2899
+ 111 4125
= 4126 112
= 4125 0
+ 0 4009
+ 8 2273
= 4130 11
refl 4129
law 4132
subst 4131 4009 4032 4088 4133
spec 3378 8 4063
subst 4128 4129 4099 4134 4135
refl 4124
law 4137
subst 4127 4123 4099 4136 4138
+ 4096 0
+ 111 2268
= 4140 4141
+ 4009 0
= 4143 3592
all 4144
spec 26 96 243
spec 4145 207 4146
spec 4142 16 4147
subst 4098 4124 4100 4139 4148
subst 4098 4100 4027 4122 4149
+ 4025 11
+ 4096 21
= 4152 4140
refl 4151
law 4154
subst 4153 11 16 3818 4155
+ 0 21
= 4007 4157
refl 4004
law 4159
subst 4158 3992 4025 4054 4160
subst 4024 4151 4095 4156 4161
subst 4024 4095 4027 4150 4162
subst 4024 4027 4028 4094 4163
subst 4018 97 20 4023 4164
subst 4008 4009 111 4017 4165
mp 4005 4006 4166
intro 4167
mp 4003 243 4168
intro 4169
gen 4170
mp 100 243 4171
intro 4172
dne 4173
mp 3997 243 4174
intro 4175
gen 4176
mp 115 243 4177
intro 4178
dne 4179
intro 4180
intro 4181
gen 4182
gen 4183
gen 4184
gen 4185
mp 129 3991 4186
intro 4187
= 112 20
imp 4189 83
all 4190
imp 4191 83
= 4117 20
spec 2858 11 243
+ 207 21
= 4195 0
= 4195 16
= 0 111
= 0 1676
refl 2260
law 4200
subst 4199 2260 96 243 4201
refl 96
law 4203
subst 4198 96 2260 4202 4204
+ 0 4035
+ 2260 0
+ 1676 8
= 0 4208
= 4208 0
+ 4035 0
+ 20 207
+ 4212 8
= 4213 0
+ 8 3402
spec 35 111 4040
+ 20 4009
= 4217 28
spec 3276 0 3277
refl 4118
law 4220
subst 4218 112 3402 4219 4221
+ 4212 0
+ 20 2254
= 4223 4224
spec 4074 111 4075
spec 4225 0 4226
subst 4214 4118 4215 4222 4227
subst 4214 4215 4206 4216 4228
= 4208 16
spec 3276 8 3277
refl 4207
law 4232
subst 4230 2260 4035 4231 4233
subst 4210 4211 4206 4229 4234
subst 4209 4207 4206 4235 4233
+ 111 16
+ 207 2899
= 4238 0
+ 8 1676
= 4240 11
refl 4086
law 4242
subst 4241 2260 4035 4231 4243
spec 3379 0 3380
spec 3594 8 4245
subst 4239 4086 4206 4244 4246
= 4195 2254
refl 4117
law 4249
subst 4248 11 16 3818 4250
subst 4196 4237 4206 4247 4251
subst 4196 4206 4207 4236 4252
subst 4197 2260 96 4205 4253
subst 4196 97 20 4023 4254
mp 4193 4194 4255
intro 4256
mp 2860 243 4257
intro 4258
gen 4259
mp 100 243 4260
intro 4261
dne 4262
mp 4192 243 4263
intro 4264
gen 4265
mp 100 243 4266
intro 4267
dne 4268
intro 4269
intro 4270
gen 4271
gen 4272
gen 4273
mp 110 4188 4274
intro 4275
spec 90 1 243
subst 971 8 0 243 756
mp 967 4277 4278
intro 4279
intro 4280
gen 4281
gen 4282
mp 95 4276 4283
intro 4284
spec 84 0 243
mp 6 4286 3437
intro 4287
gen 4288
mp 87 4285 4289
intro 4290
* 188 8
= 4292 0
* 0 21
* 8 188
= 4295 0
* 0 20
+ 4297 64
* 8 96
* 8 20
+ 4299 4300
= 4301 0
+ 70 64
+ 3236 4300
= 4304 3238
spec 66 0 243
spec 65 8 4306
refl 4303
law 4308
subst 4305 64 59 4307 4309
+ 0 4300
= 4301 4311
spec 65 20 4306
refl 4298
law 4314
subst 4312 4297 70 4313 4315
subst 4302 4303 77 4310 4316
* 8 97
+ 4299 59
= 4318 4319
spec 74 0 243
spec 73 20 4321
spec 4320 8 4322
subst 4296 4298 77 4317 4323
* 188 0
* 0 188
= 4325 4326
spec 66 21 243
spec 4327 0 4328
subst 4293 4294 77 4324 4329
gen 4330
gen 4331
gen 4332
mp 81 4291 4333
intro 4334
* 20 3790
* 20 147
+ 69 4337
= 4336 4338
imp 72 4339
all 4340
* 8 2
* 8 1
+ 59 4343
= 4342 4344
ind 72
* 20 277
= 4347 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 4351 4352
* 20 1
= 0 4354
mul0 8
law 4356
refl 4343
law 4358
subst 4355 4343 1 4357 4359
refl 4350
law 4361
subst 4353 1 4343 4360 4362
= 0 4351
add0 59
law 4365
subst 4364 4350 59 4366 4362
subst 4349 4350 4344 4363 4367
= 4347 70
refl 4342
law 4370
subst 4369 2 0 801 4371
subst 4348 59 4344 4368 4372
mp 4345 4346 4373
* 96 3804
= 4375 0
* 20 12
s 21
* 96 4378
= 4379 0
+ 68 20
* 96 21
+ 4382 96
= 4383 0
+ 71 20
* 96 20
+ 4386 3236
+ 4387 96
= 4388 0
+ 70 20
+ 69 4390
+ 3236 96
+ 4386 4392
+ 4386 0
= 4393 4394
* 96 9
= 0 4396
mulS 20 0
law 4398
refl 4337
law 4400
subst 4397 4337 4390 4399 4401
refl 4391
law 4403
subst 4395 4390 4337 4402 4404
+ 4387 0
+ 4386 3238
= 4406 4407
* 111 96
+ 4409 8
+ 4410 0
+ 4409 11
= 4411 4412
all 4413
spec 26 69 243
spec 4414 70 4415
spec 4408 20 4416
subst 4389 4391 4338 4405 4417
= 4383 3476
refl 4381
law 4420
subst 4419 68 71 243 4421
subst 4384 4385 4338 4418 4422
mulS 20 11
law 4424
subst 4380 4381 4338 4423 4425
* 96 0
= 4375 4427
addS 8 0
law 4429
refl 4336
law 4431
subst 4428 3790 12 4430 4432
subst 4376 4377 4338 4426 4433
intro 4434
gen 4435
mp 4341 4374 4436
gen 4437
gen 4438
mp 75 4335 4439
intro 4440
* 8 147
* 147 8
= 4442 4443
imp 65 4444
all 4445
* 0 1
= 4447 51
ind 65
= 4343 0
= 0 345
refl 51
law 4452
subst 4451 51 1 785 4453
mul0 0
law 4455
subst 4450 1 51 4454 4456
mp 4448 4449 4457
* 20 9
= 4459 0
+ 59 8
+ 69 20
= 4462 0
+ 64 8
* 9 20
= 0 4465
spec 62 0 243
spec 61 8 4467
refl 4443
law 4469
subst 4466 4443 4464 4468 4470
= 4462 45
refl 4461
law 4473
subst 4472 59 64 243 4474
subst 4463 4464 4443 4471 4475
mulS 8 0
law 4477
subst 4460 4461 4443 4476 4478
intro 4479
gen 4480
mp 4446 4458 4481
gen 4482
mp 67 4441 4483
intro 4484
* 9 147
+ 4442 147
= 4486 4487
imp 61 4488
all 4489
* 147 1
+ 4447 1
= 4491 4492
ind 61
* 9 1
= 4495 0
+ 4343 1
= 0 4497
add0 4447
law 4499
refl 4492
law 4501
subst 4498 4492 4447 4500 4502
= 0 4343
refl 4447
law 4505
subst 4504 4447 1 4456 4506
subst 1100 4447 4492 4503 4507
mul0 147
law 4509
subst 4496 1 4492 4508 4510
mp 4493 4494 4511
* 130 9
= 4513 0
+ 58 9
* 130 8
+ 4516 130
= 4517 0
+ 60 9
+ 69 8
+ 4520 130
= 4521 0
+ 60 8
s 4523
+ 4520 20
s 4525
= 4526 0
+ 4461 0
s 4528
+ 4462 8
s 4530
= 4531 0
+ 4461 147
+ 4462 9
= 4534 3792
= 0 4459
refl 4442
law 4537
subst 4536 4442 4461 4478 4538
refl 4533
law 4540
subst 4535 4461 4442 4539 4541
= 0 4534
addS 4461 0
law 4544
subst 4543 4533 4529 4545 4541
subst 4532 4533 4487 4542 4546
= 4526 147
+ 4520 0
+ 4352 8
= 4549 4550
+ 4386 8
+ 4552 0
+ 4394 8
= 4553 4554
all 4555
spec 32 59 243
spec 4556 0 4557
spec 4551 8 4558
refl 4524
law 4560
subst 4548 4523 4528 4559 4561
subst 4527 4529 4487 4547 4562
addS 60 8
law 4564
subst 4522 4524 4487 4563 4565
= 4517 3796
refl 4515
law 4568
subst 4567 58 60 243 4569
subst 4518 4519 4487 4566 4570
mulS 9 0
law 4572
subst 4514 4515 4487 4571 4573
intro 4574
gen 4575
mp 4490 4512 4576
gen 4577
mp 63 4485 4578
intro 4579
* 54 147
= 4581 147
imp 56 4582
all 4583
* 54 1
= 4585 1
ind 56
mul0 54
law 4588
mp 4586 4587 4589
* 54 9
= 4591 0
+ 338 54
= 4593 0
s 1497
+ 338 1
s 4596
= 4597 0
s 55
s 338
= 4600 147
refl 4599
law 4602
subst 4601 55 0 243 4603
= 4597 147
add0 55
law 4606
refl 4595
law 4608
subst 4605 1497 55 4607 4609
subst 4598 4599 147 4604 4610
addS 55 1
law 4612
subst 4594 4595 147 4611 4613
mulS 54 0
law 4615
subst 4592 1499 147 4614 4616
intro 4617
gen 4618
mp 4584 4590 4619
mp 57 4580 4620
intro 4621
* 1 147
= 4623 1
imp 52 4624
all 4625
* 1 1
= 4627 1
ind 52
mul0 1
law 4630
mp 4628 4629 4631
* 1 9
= 4633 0
+ 345 1
= 4635 0
add0 51
law 4637
subst 4636 51 1 243 4638
mulS 1 0
law 4640
subst 4634 521 1 4639 4641
intro 4642
gen 4643
mp 4626 4632 4644
mp 53 4622 4645
intro 4646
= 97 28
= 96 20
imp 4648 4649
= 112 11
imp 4651 1670
all 4652
spec 43 20 243
spec 4653 8 4654
spec 4650 0 4655
= 119 0
= 3898 0
spec 17 8 3452
subst 4658 16 11 4659 243
subst 4657 45 11 4660 3941
mp 39 4656 4661
intro 4662
gen 4663
gen 4664
gen 4665
mp 50 4647 4666
intro 4667
+ 20 147
= 4669 3790
imp 4670 40
imp 41 4671
all 4672
= 277 2
imp 4674 88
ind 41
subst 971 2 0 801 243
subst 187 277 0 4677 3809
intro 4678
mp 4675 4676 4679
= 3893 12
inj 28 11
law 4682
+ 96 9
= 4684 0
subst 4685 3790 12 4430 243
= 0 4684
addS 20 0
law 4688
refl 4669
law 4690
subst 4687 4669 3893 4689 4691
subst 3896 4669 12 4686 4692
mp 4681 4683 4693
mp 39 243 4694
intro 4695
intro 4696
gen 4697
mp 4673 4680 4698
gen 4699
gen 4700
mp 44 4668 4701
intro 4702
+ 96 21
= 4704 0
+ 188 8
= 4706 0
+ 20 97
= 3063 4708
spec 4074 20 4075
spec 4709 0 4710
= 4706 16
spec 3909 8 3910
refl 22
law 4714
subst 4712 21 2899 4713 4715
subst 4707 3058 34 4711 4716
= 0 4706
+ 96 28
= 2198 4719
= 4207 4117
all 4721
spec 26 20 243
spec 4722 8 4723
spec 4720 0 4724
subst 4718 22 23 4725 4715
subst 4705 22 34 4717 4726
gen 4727
gen 4728
gen 4729
mp 38 4703 4730
intro 4731
+ 20 16
+ 119 20
= 0 4734
spec 4722 0 4723
spec 4073 8 4736
refl 29
law 4738
subst 4735 29 4733 4737 4739
= 4704 97
refl 23
law 4742
subst 4741 11 16 3818 4743
subst 4705 4733 29 4740 4744
subst 4707 23 29 4745 4725
gen 4746
gen 4747
gen 4748
mp 33 4732 4749
intro 4750
+ 21 147
+ 20 3790
= 4752 4753
imp 24 4754
all 4755
+ 11 1
+ 8 2
= 4757 4758
ind 24
+ 21 1
= 4761 0
= 21 28
= 0 277
refl 2
law 4765
subst 4764 2 0 801 4766
refl 11
law 4768
subst 4763 0 2 4767 4769
add0 11
law 4771
subst 4762 11 4758 4770 4772
mp 4759 4760 4773
+ 188 9
= 4775 0
s 22
s 4706
= 4778 0
s 23
s 4704
= 4781 0
+ 20 12
+ 96 4378
= 4784 97
= 0 3804
subst 4786 3790 12 4430 3862
refl 4783
law 4788
subst 4785 12 3790 4787 4789
= 0 4784
addS 20 11
law 4792
subst 4791 4783 4780 4793 4789
subst 4782 4783 4753 4790 4794
= 4778 147
refl 4777
law 4797
subst 4796 22 23 243 4798
subst 4779 4780 4753 4795 4799
addS 21 0
law 4801
subst 4776 4777 4753 4800 4802
intro 4803
gen 4804
mp 4756 4774 4805
gen 4806
gen 4807
mp 27 4751 4808
intro 4809
+ 147 8
= 3790 4811
imp 17 4812
all 4813
= 2 5
ind 17
= 0 749
refl 5
law 4818
subst 4817 5 0 3437 4819
subst 967 0 5 4820 801
mp 4815 4816 4821
= 4378 0
s 16
+ 9 20
= 0 4825
spec 14 0 243
spec 13 8 4827
refl 4811
law 4829
subst 4826 4811 4824 4828 4830
= 4378 147
refl 12
law 4833
subst 4832 11 16 243 4834
subst 4823 4824 4811 4831 4835
subst 3805 12 4811 4836 4430
intro 4837
gen 4838
mp 4814 4822 4839
gen 4840
mp 19 4810 4841
intro 4842
+ 9 147
s 3790
= 4844 4845
imp 13 4846
all 4847
+ 147 1
= 4849 329
ind 13
+ 9 1
= 4852 0
subst 3759 0 2 4767 3173
add0 147
law 4855
subst 4853 147 329 4854 4856
mp 4850 4851 4857
+ 130 9
= 4859 0
s 10
s 285
= 4862 0
s 12
s 4378
= 4865 147
refl 4864
law 4867
subst 4866 12 3790 4787 4868
= 4862 147
refl 4861
law 4871
subst 4870 10 12 243 4872
subst 4863 4864 4845 4869 4873
addS 9 0
law 4875
subst 4860 4861 4845 4874 4876
intro 4877
gen 4878
mp 4848 4858 4879
gen 4880
mp 15 4843 4881
intro 4882
+ 1 147
= 4884 147
imp 6 4885
all 4886
ind 6
mp 519 4888 762
+ 1 9
= 4890 0
s 5
s 749
= 4893 147
refl 4892
law 4895
subst 4894 5 0 243 4896
addS 1 0
law 4898
subst 4891 4892 147 4897 4899
intro 4900
gen 4901
mp 4887 4889 4902
mp 7 4883 4903
intro 4904
gen 801
mp 4 4905 4906"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = n1)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → (((n0 = 0) → False) → ((((n2 = 0) → (n1 = 0)) → (((n1 = 0) → (n2 = 0)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = n1)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = (Nat.succ n1)))) → (((n0 = 0) → False) → (((n2 = 0) → (n1 = 0)) ∧ ((n1 = 0) → (n2 = 0)))))))) :=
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
