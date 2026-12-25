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
  peanis_table% "v n8
s 0
v n0
+ 1 2
v n9
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n5
v n7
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
v n4
z
s 26
+ 25 27
= 28 0
imp 9 29
= 25 0
imp 18 31
imp 32 6
imp 30 33
imp 34 6
+ 19 2
= 36 10
imp 37 6
all 38
imp 39 6
v n3
v n6
= 41 42
imp 40 43
+ 10 2
= 45 11
imp 46 6
all 47
imp 48 6
s 42
= 41 50
imp 49 51
imp 52 6
imp 44 53
imp 54 6
s 25
+ 56 2
= 57 42
imp 58 6
all 59
imp 60 6
v n2
= 62 41
imp 61 63
+ 42 2
= 65 25
imp 66 6
all 67
imp 68 6
s 41
= 62 70
imp 69 71
imp 72 6
imp 64 73
imp 74 6
= 36 0
imp 76 6
all 77
imp 78 6
v n1
= 80 42
imp 79 81
+ 0 2
= 83 11
imp 84 6
all 85
imp 86 6
= 80 50
imp 87 88
imp 89 6
imp 82 90
imp 91 6
s 62
+ 93 2
= 94 4
imp 95 6
all 96
imp 97 6
= 2 80
imp 98 99
= 14 62
imp 101 6
all 102
imp 103 6
s 80
= 2 105
imp 104 106
imp 107 6
imp 100 108
imp 109 6
= 62 2
imp 110 111
imp 92 112
imp 75 113
imp 55 114
imp 35 115
imp 24 116
all 117
all 118
all 119
all 120
all 121
all 122
all 123
all 124
all 125"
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
v n8
s 228
+ 229 0
v n9
= 230 231
imp 232 83
all 233
imp 234 83
v n7
= 207 236
imp 235 237
+ 231 0
= 239 228
imp 240 83
all 241
imp 242 83
s 236
= 207 244
imp 243 245
+ 111 54
= 247 228
imp 235 248
= 111 228
imp 243 250
+ 244 0
= 252 207
imp 253 83
all 254
imp 255 83
= 96 206
imp 256 257
+ 207 0
= 259 236
imp 260 83
all 261
imp 262 83
s 206
= 96 264
imp 263 265
s 111
+ 267 0
= 268 206
imp 269 83
all 270
imp 271 83
= 20 96
imp 272 273
+ 206 0
= 275 111
imp 276 83
all 277
imp 278 83
s 96
= 20 280
imp 279 281
= 252 228
imp 283 83
all 284
imp 285 83
= 8 206
imp 286 287
+ 228 0
= 289 236
imp 290 83
all 291
imp 292 83
= 8 264
imp 293 294
= 131 231
imp 296 83
all 297
imp 298 83
= 0 8
imp 299 300
= 239 20
imp 302 83
all 303
imp 304 83
= 0 9
imp 305 306
imp 235 83
hyp
imp 256 83
imp 272 83
= 111 244
= 96 267
= 20 244
= 0 130
= 96 0
imp 315 316
imp 314 317
imp 313 318
imp 312 319
= 207 229
s 207
= 111 322
= 8 229
= 111 0
imp 306 325
imp 324 326
imp 323 327
imp 321 328
all 329
s 231
= 206 331
= 20 264
= 8 331
imp 306 187
imp 334 335
imp 333 336
imp 332 337
all 338
all 339
v n10
s 341
= 96 342
= 8 342
imp 344 335
imp 281 345
imp 343 346
all 347
all 348
all 349
= 8 267
imp 351 335
imp 281 352
imp 313 353
all 354
all 355
all 356
all 357
= 11 96
imp 359 83
all 360
imp 361 83
= 112 8
imp 363 83
all 364
imp 365 83
= 11 111
imp 367 83
all 368
imp 369 83
imp 370 316
imp 366 371
spec 173 20 309
spec 372 0 373
= 10 96
imp 375 83
all 376
imp 377 83
imp 378 83
spec 184 0 309
spec 183 20 380
+ 322 267
+ 382 20
+ 383 8
+ 384 96
s 385
+ 386 0
= 387 385
imp 388 83
all 389
imp 390 83
+ 267 280
+ 392 8
+ 393 0
+ 394 20
spec 143 395 309
+ 210 322
+ 397 130
+ 398 9
+ 399 0
= 400 385
imp 401 83
all 402
imp 403 83
= 387 399
imp 405 83
all 406
imp 407 83
+ 264 322
+ 409 96
+ 410 20
+ 411 111
s 412
+ 413 0
+ 207 111
+ 415 264
+ 416 280
+ 417 130
= 414 418
imp 419 83
all 420
imp 421 83
+ 418 0
= 423 8
imp 424 83
all 425
imp 426 83
= 414 8
imp 428 83
all 429
imp 430 83
imp 427 431
imp 422 432
+ 244 264
+ 434 111
+ 435 96
+ 436 207
s 437
+ 438 0
= 439 20
imp 440 83
all 441
imp 442 83
= 439 8
imp 444 83
all 445
imp 446 83
imp 92 447
imp 443 448
all 449
+ 188 267
+ 451 9
+ 452 147
s 395
spec 109 454 309
spec 450 453 455
spec 433 395 456
+ 454 1
= 458 453
spec 406 1 309
+ 386 1
= 461 0
* 54 8
* 54 20
* 54 96
* 54 111
s 54
s 467
+ 466 468
+ 465 469
+ 464 470
+ 463 471
+ 55 472
= 0 399
= 399 0
+ 466 467
+ 465 476
+ 464 477
+ 463 478
+ 51 479
* 1 8
* 1 96
* 1 111
+ 483 54
+ 482 484
+ 199 485
+ 481 486
+ 55 487
+ 480 488
+ 479 487
= 490 472
+ 1 54
= 492 54
* 54 207
+ 494 467
+ 466 495
+ 465 496
+ 464 497
* 1 207
+ 499 54
+ 483 500
+ 482 501
+ 199 502
+ 498 503
+ 494 468
+ 466 505
+ 465 506
+ 464 507
= 504 508
+ 51 498
+ 55 503
+ 510 511
+ 55 508
= 512 513
imp 509 514
imp 493 515
* 54 206
+ 517 467
+ 494 518
+ 466 519
+ 465 520
* 1 206
+ 522 54
+ 499 523
+ 483 524
+ 482 525
+ 521 526
= 527 8
+ 51 521
+ 55 526
+ 529 530
+ 55 8
= 531 532
imp 528 533
imp 493 534
all 535
= 492 20
* 54 236
+ 538 467
+ 517 539
+ 494 540
+ 466 541
* 1 236
+ 543 54
+ 522 544
+ 499 545
+ 483 546
+ 542 547
= 548 8
+ 51 542
+ 55 547
+ 550 551
= 552 217
imp 549 553
imp 537 554
all 555
all 556
* 54 228
+ 558 467
+ 538 559
+ 517 560
+ 494 561
+ 562 96
= 563 8
+ 51 562
+ 55 96
+ 565 566
= 567 217
imp 564 568
imp 537 569
all 570
all 571
all 572
+ 51 111
+ 574 566
= 575 217
imp 211 576
imp 537 577
all 578
all 579
all 580
all 581
+ 1 207
= 583 20
+ 574 215
= 585 217
imp 211 586
imp 584 587
all 588
all 589
all 590
all 591
all 592
spec 226 1 309
spec 593 54 594
spec 582 479 595
spec 573 487 596
spec 557 54 597
spec 536 472 598
spec 516 0 599
spec 6 54 309
mp 493 600 601
+ 478 486
= 603 471
+ 54 1
= 605 54
+ 497 502
= 607 507
+ 55 497
+ 51 502
+ 609 610
+ 55 507
= 611 612
imp 608 613
imp 606 614
+ 520 525
= 616 8
+ 55 520
+ 51 525
+ 618 619
= 620 532
imp 617 621
imp 606 622
all 623
= 605 20
+ 541 546
= 626 8
+ 55 541
+ 51 546
+ 628 629
= 630 217
imp 627 631
imp 625 632
all 633
all 634
+ 561 96
= 636 8
+ 55 561
+ 51 96
+ 638 639
= 640 217
imp 637 641
imp 625 642
all 643
all 644
all 645
+ 55 111
+ 647 639
= 648 217
imp 211 649
imp 625 650
all 651
all 652
all 653
all 654
+ 54 207
= 656 20
+ 647 215
= 658 217
imp 211 659
imp 657 660
all 661
all 662
all 663
all 664
all 665
spec 226 54 309
spec 666 1 667
spec 655 478 668
spec 646 486 669
spec 635 54 670
spec 624 471 671
spec 615 8 672
spec 3 54 309
mp 606 673 674
+ 477 485
= 676 470
+ 496 501
= 678 506
+ 55 496
+ 51 501
+ 680 681
+ 55 506
= 682 683
imp 679 684
imp 606 685
+ 519 524
= 687 8
+ 55 519
+ 51 524
+ 689 690
= 691 532
imp 688 692
imp 606 693
all 694
+ 540 545
= 696 8
+ 55 540
+ 51 545
+ 698 699
= 700 217
imp 697 701
imp 625 702
all 703
all 704
+ 560 96
= 706 8
+ 55 560
+ 708 639
= 709 217
imp 707 710
imp 625 711
all 712
all 713
all 714
spec 655 477 668
spec 715 485 716
spec 705 54 717
spec 695 470 718
spec 686 20 719
mp 606 720 674
+ 476 484
= 722 469
+ 495 500
= 724 505
+ 55 495
+ 51 500
+ 726 727
+ 55 505
= 728 729
imp 725 730
imp 606 731
+ 518 523
= 733 8
+ 55 518
+ 51 523
+ 735 736
= 737 532
imp 734 738
imp 606 739
all 740
+ 539 544
= 742 8
+ 55 539
+ 51 544
+ 744 745
= 746 217
imp 743 747
imp 625 748
all 749
all 750
+ 559 96
= 752 8
+ 55 559
+ 754 639
= 755 217
imp 753 756
imp 625 757
all 758
all 759
all 760
spec 655 476 668
spec 761 484 762
spec 751 54 763
spec 741 469 764
spec 732 96 765
mp 606 766 674
+ 467 54
= 768 468
+ 55 467
+ 51 54
+ 770 771
+ 55 468
= 772 773
imp 769 774
imp 606 775
= 768 8
= 772 532
imp 777 778
imp 606 779
all 780
= 772 217
imp 777 782
imp 625 783
all 784
all 785
+ 467 96
= 787 8
+ 770 639
= 789 217
imp 788 790
imp 625 791
all 792
all 793
all 794
spec 655 467 668
spec 795 54 796
spec 786 54 797
spec 781 468 798
spec 776 111 799
mp 606 800 674
= 768 0
+ 467 1
s 803
= 804 147
spec 3 467 309
refl 804
law 807
subst 805 803 467 806 808
addS 467 1
law 810
subst 802 804 468 809 811
mp 769 801 812
mp 723 767 813
mp 677 721 814
mp 604 675 815
mp 491 602 816
= 147 488
= 452 480
+ 481 498
= 398 820
= 9 0
+ 820 0
= 399 823
imp 822 824
imp 821 825
= 417 8
= 130 0
= 418 11
imp 828 829
imp 827 830
all 831
+ 208 244
+ 833 267
= 834 8
+ 834 20
= 836 11
imp 187 837
imp 835 838
all 839
all 840
spec 194 452 309
spec 841 147 842
spec 832 480 843
spec 826 488 844
= 398 0
+ 466 54
+ 465 847
+ 464 848
+ 481 849
+ 51 850
+ 463 486
+ 51 852
+ 851 853
+ 850 852
= 855 479
+ 1 1
= 857 1
+ 494 54
+ 466 859
+ 465 860
+ 199 861
+ 464 502
+ 862 863
= 864 498
+ 51 862
+ 51 863
+ 866 867
= 868 510
imp 865 869
imp 858 870
+ 517 54
+ 494 872
+ 466 873
+ 482 874
+ 465 525
+ 875 876
= 877 8
+ 51 875
+ 51 876
+ 879 880
+ 51 8
= 881 882
imp 878 883
imp 858 884
all 885
= 857 20
+ 538 54
+ 517 888
+ 494 889
+ 483 890
+ 466 546
+ 891 892
= 893 8
+ 51 891
+ 51 892
+ 895 896
= 897 217
imp 894 898
imp 887 899
all 900
all 901
+ 558 54
+ 538 903
+ 517 904
+ 499 905
+ 906 96
= 907 8
+ 51 906
+ 909 639
= 910 217
imp 908 911
imp 887 912
all 913
all 914
all 915
+ 574 639
= 917 217
imp 211 918
imp 887 919
all 920
all 921
all 922
all 923
spec 593 1 594
spec 924 850 925
spec 916 852 926
spec 902 1 927
spec 886 479 928
spec 871 0 929
spec 3 1 309
mp 858 930 931
+ 849 486
= 933 478
+ 861 502
= 935 497
+ 51 861
+ 55 502
+ 937 938
= 939 609
imp 936 940
imp 493 941
+ 874 525
= 943 8
+ 51 874
+ 55 525
+ 945 946
= 947 532
imp 944 948
imp 493 949
all 950
+ 890 546
= 952 8
+ 51 890
+ 55 546
+ 954 955
= 956 217
imp 953 957
imp 537 958
all 959
all 960
+ 905 96
= 962 8
+ 51 905
+ 964 566
= 965 217
imp 963 966
imp 537 967
all 968
all 969
all 970
spec 582 849 595
spec 971 486 972
spec 961 54 973
spec 951 478 974
spec 942 8 975
mp 493 976 601
+ 848 485
= 978 477
+ 860 501
= 980 496
+ 55 860
+ 982 681
= 983 680
imp 981 984
imp 606 985
+ 873 524
= 987 8
+ 55 873
+ 989 690
= 990 532
imp 988 991
imp 606 992
all 993
+ 889 545
= 995 8
+ 55 889
+ 997 699
= 998 217
imp 996 999
imp 625 1000
all 1001
all 1002
+ 904 96
= 1004 8
+ 55 904
+ 1006 639
= 1007 217
imp 1005 1008
imp 625 1009
all 1010
all 1011
all 1012
spec 655 848 668
spec 1013 485 1014
spec 1003 54 1015
spec 994 477 1016
spec 986 20 1017
mp 606 1018 674
+ 847 484
= 1020 476
+ 859 500
= 1022 495
+ 55 859
+ 1024 727
= 1025 726
imp 1023 1026
imp 606 1027
+ 872 523
= 1029 8
+ 55 872
+ 1031 736
= 1032 532
imp 1030 1033
imp 606 1034
all 1035
+ 888 544
= 1037 8
+ 55 888
+ 1039 745
= 1040 217
imp 1038 1041
imp 625 1042
all 1043
all 1044
+ 903 96
= 1046 8
+ 55 903
+ 1048 639
= 1049 217
imp 1047 1050
imp 625 1051
all 1052
all 1053
all 1054
spec 655 847 668
spec 1055 484 1056
spec 1045 54 1057
spec 1036 476 1058
spec 1028 96 1059
mp 606 1060 674
+ 54 54
= 1062 467
+ 55 54
+ 1064 771
= 1065 770
imp 1063 1066
imp 606 1067
= 1062 8
= 1065 532
imp 1069 1070
imp 606 1071
all 1072
= 1065 217
imp 1069 1074
imp 625 1075
all 1076
all 1077
+ 54 96
= 1079 8
+ 1064 639
= 1081 217
imp 1080 1082
imp 625 1083
all 1084
all 1085
all 1086
spec 655 54 668
spec 1087 54 1088
spec 1078 54 1089
spec 1073 467 1090
spec 1068 111 1091
mp 606 1092 674
= 1062 0
s 605
= 1095 147
refl 1095
law 1097
subst 1096 605 54 674 1098
addS 54 1
law 1100
subst 1094 1095 467 1099 1101
mp 1063 1093 1102
mp 1021 1061 1103
mp 979 1019 1104
mp 934 977 1105
mp 856 932 1106
= 9 853
= 451 851
+ 481 862
= 397 1110
+ 1110 0
= 398 1112
imp 828 1113
imp 1111 1114
= 416 8
= 280 0
= 417 11
imp 1117 1118
imp 1116 1119
all 1120
= 833 8
+ 833 20
= 1123 11
imp 187 1124
imp 1122 1125
all 1126
all 1127
spec 194 451 309
spec 1128 9 1129
spec 1121 851 1130
spec 1115 853 1131
= 397 0
+ 483 1
+ 465 1134
+ 464 1135
+ 481 1136
+ 51 1137
+ 482 847
+ 199 1139
+ 481 1140
+ 51 1141
+ 1138 1142
+ 1137 1141
= 1144 850
+ 499 1
+ 466 1146
+ 465 1147
+ 199 1148
+ 483 859
+ 482 1150
+ 199 1151
+ 1149 1152
= 1153 862
+ 51 1149
+ 51 1152
+ 1155 1156
= 1157 866
imp 1154 1158
imp 858 1159
+ 522 1
+ 494 1161
+ 466 1162
+ 482 1163
+ 499 872
+ 483 1165
+ 482 1166
+ 1164 1167
= 1168 8
+ 51 1164
+ 51 1167
+ 1170 1171
= 1172 882
imp 1169 1173
imp 858 1174
all 1175
+ 543 1
+ 517 1177
+ 494 1178
+ 483 1179
+ 522 888
+ 499 1181
+ 483 1182
+ 1180 1183
= 1184 8
+ 51 1180
+ 51 1183
+ 1186 1187
= 1188 217
imp 1185 1189
imp 887 1190
all 1191
all 1192
* 1 228
+ 1194 1
+ 538 1195
+ 517 1196
+ 499 1197
+ 1198 96
= 1199 8
+ 51 1198
+ 1201 639
= 1202 217
imp 1200 1203
imp 887 1204
all 1205
all 1206
all 1207
spec 924 1137 925
spec 1208 1141 1209
spec 1193 1 1210
spec 1176 850 1211
spec 1160 0 1212
mp 858 1213 931
+ 1136 1140
= 1215 849
+ 1148 1151
= 1217 861
+ 51 1148
+ 51 1151
+ 1219 1220
= 1221 937
imp 1218 1222
imp 858 1223
+ 1163 1166
= 1225 8
+ 51 1163
+ 51 1166
+ 1227 1228
= 1229 882
imp 1226 1230
imp 858 1231
all 1232
+ 1179 1182
= 1234 8
+ 51 1179
+ 51 1182
+ 1236 1237
= 1238 217
imp 1235 1239
imp 887 1240
all 1241
all 1242
+ 1197 96
= 1244 8
+ 51 1197
+ 1246 639
= 1247 217
imp 1245 1248
imp 887 1249
all 1250
all 1251
all 1252
spec 924 1136 925
spec 1253 1140 1254
spec 1243 1 1255
spec 1233 849 1256
spec 1224 8 1257
mp 858 1258 931
+ 1135 1139
= 1260 848
+ 1147 1150
= 1262 860
+ 55 1147
+ 51 1150
+ 1264 1265
= 1266 982
imp 1263 1267
imp 606 1268
+ 1162 1165
= 1270 8
+ 55 1162
+ 51 1165
+ 1272 1273
= 1274 532
imp 1271 1275
imp 606 1276
all 1277
+ 1178 1181
= 1279 8
+ 55 1178
+ 51 1181
+ 1281 1282
= 1283 217
imp 1280 1284
imp 625 1285
all 1286
all 1287
+ 1196 96
= 1289 8
+ 55 1196
+ 1291 639
= 1292 217
imp 1290 1293
imp 625 1294
all 1295
all 1296
all 1297
spec 655 1135 668
spec 1298 1139 1299
spec 1288 54 1300
spec 1278 848 1301
spec 1269 20 1302
mp 606 1303 674
+ 1134 847
= 1305 847
+ 1146 859
= 1307 859
+ 55 1146
+ 51 859
+ 1309 1310
= 1311 1024
imp 1308 1312
imp 606 1313
+ 1161 872
= 1315 8
+ 55 1161
+ 51 872
+ 1317 1318
= 1319 532
imp 1316 1320
imp 606 1321
all 1322
+ 1177 888
= 1324 8
+ 55 1177
+ 51 888
+ 1326 1327
= 1328 217
imp 1325 1329
imp 625 1330
all 1331
all 1332
+ 1195 96
= 1334 8
+ 55 1195
+ 1336 639
= 1337 217
imp 1335 1338
imp 625 1339
all 1340
all 1341
all 1342
spec 655 1134 668
spec 1343 847 1344
spec 1333 54 1345
spec 1323 847 1346
spec 1314 96 1347
mp 606 1348 674
+ 51 1
+ 1350 1064
= 1351 1064
imp 493 1352
imp 493 1353
= 492 8
= 1351 532
imp 1355 1356
imp 493 1357
all 1358
= 1351 217
imp 1355 1360
imp 537 1361
all 1362
all 1363
+ 1 96
= 1365 8
+ 1350 566
= 1367 217
imp 1366 1368
imp 537 1369
all 1370
all 1371
all 1372
spec 582 1 595
spec 1373 54 1374
spec 1364 54 1375
spec 1359 54 1376
spec 1354 111 1377
mp 493 1378 601
mp 493 1379 601
mp 1306 1349 1380
mp 1261 1304 1381
mp 1216 1259 1382
mp 1145 1214 1383
= 267 1142
= 188 1138
+ 481 1149
= 210 1387
= 322 0
+ 1387 0
= 397 1390
imp 1389 1391
imp 1388 1392
= 415 8
= 264 0
= 416 11
imp 1395 1396
imp 1394 1397
all 1398
= 208 8
+ 208 20
= 1401 11
imp 187 1402
imp 1400 1403
all 1404
all 1405
spec 194 188 309
spec 1406 267 1407
spec 1399 1138 1408
spec 1393 1142 1409
= 210 0
+ 199 1135
+ 481 1412
+ 51 1413
+ 482 1134
+ 464 1415
+ 481 1416
+ 51 1417
+ 1414 1418
+ 1413 1417
= 1420 1137
+ 482 1147
+ 199 1422
+ 483 1146
+ 465 1424
+ 199 1425
+ 1423 1426
= 1427 1149
+ 51 1423
+ 51 1426
+ 1429 1430
= 1431 1155
imp 1428 1432
imp 858 1433
+ 483 1162
+ 482 1435
+ 499 1161
+ 466 1437
+ 482 1438
+ 1436 1439
= 1440 8
+ 51 1436
+ 51 1439
+ 1442 1443
= 1444 882
imp 1441 1445
imp 858 1446
all 1447
+ 499 1178
+ 483 1449
+ 522 1177
+ 494 1451
+ 483 1452
+ 1450 1453
= 1454 8
+ 51 1450
+ 51 1453
+ 1456 1457
= 1458 217
imp 1455 1459
imp 887 1460
all 1461
all 1462
+ 522 1196
+ 499 1464
+ 1465 96
= 1466 8
+ 51 1465
+ 1468 639
= 1469 217
imp 1467 1470
imp 887 1471
all 1472
all 1473
all 1474
spec 924 1413 925
spec 1475 1417 1476
spec 1463 1 1477
spec 1448 1137 1478
spec 1434 0 1479
mp 858 1480 931
+ 1412 1416
= 1482 1136
+ 1422 1425
= 1484 1148
+ 51 1422
+ 51 1425
+ 1486 1487
= 1488 1219
imp 1485 1489
imp 858 1490
+ 1435 1438
= 1492 8
+ 51 1435
+ 51 1438
+ 1494 1495
= 1496 882
imp 1493 1497
imp 858 1498
all 1499
+ 1449 1452
= 1501 8
+ 51 1449
+ 51 1452
+ 1503 1504
= 1505 217
imp 1502 1506
imp 887 1507
all 1508
all 1509
+ 1464 96
= 1511 8
+ 51 1464
+ 1513 639
= 1514 217
imp 1512 1515
imp 887 1516
all 1517
all 1518
all 1519
spec 924 1412 925
spec 1520 1416 1521
spec 1510 1 1522
spec 1500 1136 1523
spec 1491 8 1524
mp 858 1525 931
+ 1135 1415
= 1527 1135
+ 1147 1424
= 1529 1147
+ 51 1147
+ 55 1424
+ 1531 1532
= 1533 1264
imp 1530 1534
imp 493 1535
+ 1162 1437
= 1537 8
+ 51 1162
+ 55 1437
+ 1539 1540
= 1541 532
imp 1538 1542
imp 493 1543
all 1544
+ 1178 1451
= 1546 8
+ 51 1178
+ 55 1451
+ 1548 1549
= 1550 217
imp 1547 1551
imp 537 1552
all 1553
all 1554
+ 51 1196
+ 1556 566
= 1557 217
imp 1290 1558
imp 537 1559
all 1560
all 1561
all 1562
spec 582 1135 595
spec 1563 1415 1564
spec 1555 54 1565
spec 1545 1135 1566
spec 1536 20 1567
mp 493 1568 601
+ 1134 1134
= 1570 1134
+ 1146 1146
= 1572 1146
+ 51 1146
+ 1309 1574
= 1575 1309
imp 1573 1576
imp 606 1577
+ 1161 1161
= 1579 8
+ 51 1161
+ 1317 1581
= 1582 532
imp 1580 1583
imp 606 1584
all 1585
+ 1177 1177
= 1587 8
+ 51 1177
+ 1326 1589
= 1590 217
imp 1588 1591
imp 625 1592
all 1593
all 1594
spec 1343 1134 1344
spec 1595 54 1596
spec 1586 1134 1597
spec 1578 96 1598
mp 606 1599 674
+ 1350 1350
= 1601 1350
imp 858 1602
imp 858 1603
= 857 8
= 1601 882
imp 1605 1606
imp 858 1607
all 1608
= 1601 217
imp 1605 1610
imp 887 1611
all 1612
all 1613
+ 1350 639
= 1615 217
imp 1366 1616
imp 887 1617
all 1618
all 1619
all 1620
spec 924 1 925
spec 1621 1 1622
spec 1614 1 1623
spec 1609 1 1624
spec 1604 111 1625
mp 858 1626 931
mp 858 1627 931
mp 1571 1600 1628
mp 1528 1569 1629
mp 1483 1526 1630
mp 1421 1481 1631
= 20 1418
= 96 1414
+ 481 1423
= 111 1635
+ 1635 0
= 210 1637
imp 316 1638
imp 1636 1639
= 207 8
= 415 11
imp 325 1642
imp 1641 1643
all 1644
= 206 8
+ 206 20
= 1647 11
imp 187 1648
imp 1646 1649
all 1650
all 1651
spec 194 96 309
spec 1652 20 1653
spec 1645 1414 1654
spec 1640 1418 1655
= 0 1635
= 1635 0
spec 6 96 309
+ 1 1413
+ 1 1423
= 1661 5
= 1423 0
+ 1 1412
+ 1 1422
= 1665 5
= 1422 0
+ 1 1135
+ 1 1147
= 1669 5
= 1147 0
+ 96 1
add0 96
law 1673
+ 96 1134
+ 111 1146
= 1676 112
= 1146 0
add0 1
law 1679
= 1146 2
spec 52 111 309
refl 1134
law 1683
subst 1681 483 1 1682 1684
subst 1678 857 1 1680 1685
refl 1675
law 1687
subst 1677 1134 1 1686 1688
+ 0 1146
= 1147 1690
spec 56 96 309
refl 1135
law 1693
subst 1691 465 96 1692 1694
subst 1671 1675 1672 1689 1695
subst 1671 1672 96 1674 1696
refl 1668
law 1698
subst 1670 1135 96 1697 1699
+ 0 1147
= 1422 1701
spec 52 20 309
refl 1412
law 1704
subst 1702 199 1 1703 1705
subst 1667 1668 1365 1700 1706
subst 1667 1365 96 1659 1707
refl 1664
law 1709
subst 1666 1412 96 1708 1710
+ 0 1422
= 1423 1712
spec 52 8 309
refl 1413
law 1715
subst 1713 481 1 1714 1716
subst 1663 1664 1365 1711 1717
subst 1663 1365 96 1659 1718
refl 1660
law 1720
subst 1662 1413 96 1719 1721
+ 0 1423
= 1635 1723
spec 52 0 309
refl 1414
law 1726
subst 1724 51 1 1725 1727
subst 1658 1660 1365 1722 1728
subst 1658 1365 96 1659 1729
subst 1657 1414 96 1730 1727
mp 1634 1656 1731
+ 481 1426
= 0 1733
= 1733 0
+ 1 20
spec 6 20 309
+ 1 1417
+ 1 1426
= 1739 5
= 1426 0
+ 1 1416
+ 1 1425
= 1743 5
= 1425 0
+ 20 1
add0 20
law 1747
+ 20 1415
+ 96 1424
= 1750 97
= 1424 0
+ 1 1134
+ 1 1146
= 1754 5
refl 1753
law 1756
subst 1755 1134 1 1686 1757
= 1424 1690
spec 52 96 309
refl 1415
law 1761
subst 1759 482 1 1760 1762
subst 1752 1753 857 1758 1763
subst 1752 857 1 1680 1764
refl 1749
law 1766
subst 1751 1415 1 1765 1767
+ 0 1424
= 1425 1769
spec 56 20 309
refl 1416
law 1772
subst 1770 464 20 1771 1773
subst 1745 1749 1746 1768 1774
subst 1745 1746 20 1748 1775
refl 1742
law 1777
subst 1744 1416 20 1776 1778
+ 0 1425
= 1426 1780
refl 1417
law 1782
subst 1781 481 1 1714 1783
subst 1741 1742 1736 1779 1784
subst 1741 1736 20 1737 1785
refl 1738
law 1787
subst 1740 1417 20 1786 1788
+ 0 1426
= 1733 1790
refl 1418
law 1792
subst 1791 51 1 1725 1793
subst 1735 1738 1736 1789 1794
subst 1735 1736 20 1737 1795
subst 1734 1418 20 1796 1793
mp 1633 1732 1797
subst 1411 1419 1138 1632 1798
mp 1386 1410 1799
+ 54 111
= 656 0
+ 51 487
+ 466 1
+ 482 1804
+ 199 1805
+ 481 1806
+ 51 1807
+ 1803 1808
+ 487 1807
= 1810 1141
+ 494 1
+ 483 1812
+ 482 1813
+ 199 1814
+ 503 1815
= 1816 1152
+ 51 503
+ 51 1815
+ 1818 1819
= 1820 1156
imp 1817 1821
imp 858 1822
+ 517 1
+ 499 1824
+ 483 1825
+ 482 1826
+ 526 1827
= 1828 8
+ 51 526
+ 51 1827
+ 1830 1831
= 1832 882
imp 1829 1833
imp 858 1834
all 1835
+ 538 1
+ 522 1837
+ 499 1838
+ 483 1839
+ 547 1840
= 1841 8
+ 51 547
+ 51 1840
+ 1843 1844
= 1845 217
imp 1842 1846
imp 887 1847
all 1848
all 1849
+ 1194 54
+ 543 1851
+ 522 1852
+ 499 1853
+ 1854 96
= 1855 8
+ 51 1854
+ 1857 639
= 1858 217
imp 1856 1859
imp 887 1860
all 1861
all 1862
all 1863
spec 924 487 925
spec 1864 1807 1865
spec 1850 1 1866
spec 1836 1141 1867
spec 1823 0 1868
mp 858 1869 931
+ 486 1806
= 1871 1140
+ 502 1814
= 1873 1151
+ 51 1814
+ 610 1875
= 1876 1220
imp 1874 1877
imp 858 1878
+ 525 1826
= 1880 8
+ 51 1826
+ 619 1882
= 1883 882
imp 1881 1884
imp 858 1885
all 1886
+ 546 1839
= 1888 8
+ 51 1839
+ 629 1890
= 1891 217
imp 1889 1892
imp 887 1893
all 1894
all 1895
+ 1853 96
= 1897 8
+ 51 1853
+ 1899 639
= 1900 217
imp 1898 1901
imp 887 1902
all 1903
all 1904
all 1905
spec 924 486 925
spec 1906 1806 1907
spec 1896 1 1908
spec 1887 1140 1909
spec 1879 8 1910
mp 858 1911 931
+ 485 1805
= 1913 1139
+ 501 1813
= 1915 1150
+ 51 1813
+ 681 1917
= 1918 1265
imp 1916 1919
imp 858 1920
+ 524 1825
= 1922 8
+ 51 1825
+ 690 1924
= 1925 882
imp 1923 1926
imp 858 1927
all 1928
+ 545 1838
= 1930 8
+ 51 1838
+ 699 1932
= 1933 217
imp 1931 1934
imp 887 1935
all 1936
all 1937
+ 1852 96
= 1939 8
+ 51 1852
+ 1941 639
= 1942 217
imp 1940 1943
imp 887 1944
all 1945
all 1946
all 1947
spec 924 485 925
spec 1948 1805 1949
spec 1938 1 1950
spec 1929 1139 1951
spec 1921 20 1952
mp 858 1953 931
+ 484 1804
= 1955 847
+ 500 1812
= 1957 859
+ 51 1812
+ 727 1959
= 1960 1310
imp 1958 1961
imp 858 1962
+ 523 1824
= 1964 8
+ 51 1824
+ 736 1966
= 1967 882
imp 1965 1968
imp 858 1969
all 1970
+ 544 1837
= 1972 8
+ 51 1837
+ 745 1974
= 1975 217
imp 1973 1976
imp 887 1977
all 1978
all 1979
+ 1851 96
= 1981 8
+ 51 1851
+ 1983 639
= 1984 217
imp 1982 1985
imp 887 1986
all 1987
all 1988
all 1989
spec 924 484 925
spec 1990 1804 1991
spec 1980 1 1992
spec 1971 847 1993
spec 1963 96 1994
mp 858 1995 931
+ 55 1
+ 771 1997
= 1998 1064
imp 606 1999
imp 493 2000
= 605 8
= 1998 532
imp 2002 2003
imp 493 2004
all 2005
= 1998 217
imp 2002 2007
imp 537 2008
all 2009
all 2010
+ 771 566
= 2012 217
imp 1080 2013
imp 537 2014
all 2015
all 2016
all 2017
spec 582 54 595
spec 2018 1 2019
spec 2011 54 2020
spec 2006 54 2021
spec 2001 111 2022
mp 493 2023 601
mp 606 2024 674
mp 1956 1996 2025
mp 1914 1954 2026
mp 1872 1912 2027
mp 1811 1870 2028
= 111 1808
= 54 1803
+ 481 503
= 54 2032
= 207 0
+ 2032 0
= 656 2035
imp 2034 2036
imp 2033 2037
= 54 8
= 206 0
+ 54 206
= 2041 11
imp 2040 2042
imp 2039 2043
all 2044
+ 54 20
= 2046 11
imp 187 2047
imp 2039 2048
all 2049
all 2050
spec 194 54 309
spec 2051 111 2052
spec 2045 1803 2053
spec 2038 1808 2054
= 54 487
= 54 0
+ 481 0
= 54 2058
imp 2057 2059
spec 204 0 309
spec 203 54 2061
spec 2060 487 2062
= 54 486
= 54 200
imp 2057 2065
+ 482 0
= 8 2067
imp 88 2068
all 2069
spec 204 8 309
spec 2070 54 2071
spec 2066 486 2072
= 54 485
= 54 2067
imp 2057 2075
+ 483 0
= 8 2077
imp 88 2078
all 2079
spec 204 20 309
spec 2080 54 2081
spec 2076 485 2082
= 54 484
= 54 2077
imp 2057 2085
+ 499 0
= 8 2087
imp 88 2088
all 2089
spec 204 96 309
spec 2090 54 2091
spec 2086 484 2092
= 54 54
= 54 2087
imp 2057 2095
+ 522 0
= 8 2097
imp 88 2098
all 2099
spec 204 111 309
spec 2100 54 2101
spec 2096 54 2102
refl 54
law 2104
mp 2094 2103 2105
mp 2084 2093 2106
mp 2074 2083 2107
mp 2064 2073 2108
mp 2056 2063 2109
mp 2031 2055 2110
+ 481 1815
= 0 2112
= 2112 0
+ 1 111
spec 6 111 309
+ 1 1807
+ 1 1815
= 2118 5
= 1815 0
+ 1 1806
+ 1 1814
= 2122 5
= 1814 0
+ 1 1805
+ 1 1813
= 2126 5
= 1813 0
+ 1 1804
+ 1 1812
= 2130 5
= 1812 0
+ 111 1
add0 111
law 2134
= 1812 2
spec 56 111 309
refl 1804
law 2138
subst 2136 466 111 2137 2139
subst 2132 2133 111 2135 2140
refl 2129
law 2142
subst 2131 1804 111 2141 2143
+ 0 1812
= 1813 2145
refl 1805
law 2147
subst 2146 482 1 1760 2148
subst 2128 2129 2115 2144 2149
subst 2128 2115 111 2116 2150
refl 2125
law 2152
subst 2127 1805 111 2151 2153
+ 0 1813
= 1814 2155
refl 1806
law 2157
subst 2156 199 1 1703 2158
subst 2124 2125 2115 2154 2159
subst 2124 2115 111 2116 2160
refl 2121
law 2162
subst 2123 1806 111 2161 2163
+ 0 1814
= 1815 2165
refl 1807
law 2167
subst 2166 481 1 1714 2168
subst 2120 2121 2115 2164 2169
subst 2120 2115 111 2116 2170
refl 2117
law 2172
subst 2119 1807 111 2171 2173
+ 0 1815
= 2112 2175
refl 1808
law 2177
subst 2176 51 1 1725 2178
subst 2114 2117 2115 2174 2179
subst 2114 2115 111 2116 2180
subst 2113 1808 111 2181 2178
mp 2030 2111 2182
subst 1802 1809 1142 2029 2183
spec 197 111 309
subst 1389 1801 1142 2184 2185
mp 1385 1800 2186
subst 1133 1143 851 1384 2187
mp 1109 1132 2188
+ 54 8
= 2046 0
+ 199 1415
+ 463 2192
+ 51 2193
+ 1803 2194
+ 487 2193
= 2196 852
+ 482 1424
+ 464 2198
+ 503 2199
= 2200 863
+ 51 2199
+ 1818 2202
= 2203 867
imp 2201 2204
imp 858 2205
+ 483 1437
+ 465 2207
+ 526 2208
= 2209 8
+ 51 2208
+ 1830 2211
= 2212 882
imp 2210 2213
imp 858 2214
all 2215
+ 499 1451
+ 466 2217
+ 547 2218
= 2219 8
+ 51 2218
+ 1843 2221
= 2222 217
imp 2220 2223
imp 887 2224
all 2225
all 2226
spec 1864 2193 1865
spec 2227 1 2228
spec 2216 852 2229
spec 2206 0 2230
mp 858 2231 931
+ 486 2192
= 2233 486
+ 502 2198
= 2235 502
+ 55 2198
+ 610 2237
= 2238 938
imp 2236 2239
imp 493 2240
+ 525 2207
= 2242 8
+ 55 2207
+ 619 2244
= 2245 532
imp 2243 2246
imp 493 2247
all 2248
+ 546 2217
= 2250 8
+ 55 2217
+ 629 2252
= 2253 217
imp 2251 2254
imp 537 2255
all 2256
all 2257
+ 1899 566
= 2259 217
imp 1898 2260
imp 537 2261
all 2262
all 2263
all 2264
spec 582 486 595
spec 2265 2192 2266
spec 2258 54 2267
spec 2249 486 2268
spec 2241 8 2269
mp 493 2270 601
+ 485 1415
= 2272 485
+ 501 1424
= 2274 501
+ 51 1424
+ 681 2276
= 2277 681
imp 2275 2278
imp 858 2279
+ 524 1437
= 2281 8
+ 51 1437
+ 690 2283
= 2284 882
imp 2282 2285
imp 858 2286
all 2287
+ 545 1451
= 2289 8
+ 51 1451
+ 699 2291
= 2292 217
imp 2290 2293
imp 887 2294
all 2295
all 2296
spec 1948 1415 1949
spec 2297 1 2298
spec 2288 485 2299
spec 2280 20 2300
mp 858 2301 931
+ 484 1134
= 2303 484
+ 500 1146
= 2305 500
+ 727 1574
= 2307 727
imp 2306 2308
imp 858 2309
+ 523 1161
= 2311 8
+ 736 1581
= 2313 882
imp 2312 2314
imp 858 2315
all 2316
+ 544 1177
= 2318 8
+ 745 1589
= 2320 217
imp 2319 2321
imp 887 2322
all 2323
all 2324
spec 1990 1134 1991
spec 2325 1 2326
spec 2317 484 2327
spec 2310 96 2328
mp 858 2329 931
+ 771 1350
= 2331 771
imp 606 2332
imp 858 2333
= 2331 882
imp 2002 2335
imp 858 2336
all 2337
= 2331 217
imp 2002 2339
imp 887 2340
all 2341
all 2342
+ 771 639
= 2344 217
imp 1080 2345
imp 887 2346
all 2347
all 2348
all 2349
spec 924 54 925
spec 2350 1 2351
spec 2343 1 2352
spec 2338 54 2353
spec 2334 111 2354
mp 858 2355 931
mp 606 2356 674
mp 2304 2330 2357
mp 2273 2302 2358
mp 2234 2271 2359
mp 2197 2232 2360
= 8 2194
= 2046 2035
imp 187 2363
imp 2033 2364
= 1079 11
imp 316 2366
imp 2039 2367
all 2368
spec 2051 8 2052
spec 2369 1803 2370
spec 2365 2194 2371
mp 2031 2372 2110
+ 481 2199
= 0 2374
= 2374 0
+ 1 8
spec 6 8 309
+ 1 2193
+ 1 2199
= 2380 5
= 2199 0
+ 8 1
add0 8
law 2384
+ 8 2192
+ 20 2198
= 2387 28
= 2198 0
+ 1 1415
+ 1 1424
= 2391 5
refl 2390
law 2393
subst 2392 1415 1 1765 2394
= 2198 1769
refl 2192
law 2397
subst 2396 199 1 1703 2398
subst 2389 2390 857 2395 2399
subst 2389 857 1 1680 2400
refl 2386
law 2402
subst 2388 2192 1 2401 2403
+ 0 2198
= 2199 2405
spec 56 8 309
refl 2193
law 2408
subst 2406 463 8 2407 2409
subst 2382 2386 2383 2404 2410
subst 2382 2383 8 2385 2411
refl 2379
law 2413
subst 2381 2193 8 2412 2414
+ 0 2199
= 2374 2416
refl 2194
law 2418
subst 2417 51 1 1725 2419
subst 2376 2379 2377 2415 2420
subst 2376 2377 8 2378 2421
subst 2375 2194 8 2422 2419
mp 2362 2373 2423
subst 2191 2195 853 2361 2424
spec 197 8 309
subst 828 2190 853 2425 2426
mp 1108 2189 2427
subst 846 854 480 1107 2428
mp 819 845 2429
= 2190 0
+ 481 2192
+ 55 2432
+ 1803 2433
+ 487 2432
= 2435 487
+ 199 2198
+ 503 2437
= 2438 503
+ 55 2437
+ 1818 2440
= 2441 511
imp 2439 2442
imp 493 2443
+ 482 2207
+ 526 2445
= 2446 8
+ 55 2445
+ 1830 2448
= 2449 532
imp 2447 2450
imp 493 2451
all 2452
+ 483 2217
+ 547 2454
= 2455 8
+ 55 2454
+ 1843 2457
= 2458 217
imp 2456 2459
imp 537 2460
all 2461
all 2462
+ 1857 566
= 2464 217
imp 1856 2465
imp 537 2466
all 2467
all 2468
all 2469
spec 582 487 595
spec 2470 2432 2471
spec 2463 54 2472
spec 2453 487 2473
spec 2444 0 2474
mp 493 2475 601
+ 51 2198
+ 610 2477
= 2478 610
imp 2236 2479
imp 858 2480
+ 51 2207
+ 619 2482
= 2483 882
imp 2243 2484
imp 858 2485
all 2486
+ 51 2217
+ 629 2488
= 2489 217
imp 2251 2490
imp 887 2491
all 2492
all 2493
spec 1906 2192 1907
spec 2494 1 2495
spec 2487 486 2496
spec 2481 8 2497
mp 858 2498 931
mp 2234 2499 2359
mp 2436 2476 2500
= 0 2433
= 2190 2035
imp 88 2503
imp 2033 2504
spec 2051 0 2052
spec 2050 1803 2506
spec 2505 2433 2507
mp 2031 2508 2110
+ 463 2437
= 0 2510
= 2510 0
add0 0
law 2513
+ 0 2432
+ 8 2437
= 2516 11
= 2437 0
+ 1 2192
+ 1 2198
= 2520 5
refl 2519
law 2522
subst 2521 2192 1 2401 2523
= 2437 2405
refl 2432
law 2526
subst 2525 481 1 1714 2527
subst 2518 2519 857 2524 2528
subst 2518 857 1 1680 2529
refl 2515
law 2531
subst 2517 2432 1 2530 2532
+ 0 2437
= 2510 2534
spec 56 0 309
refl 2433
law 2537
subst 2535 55 0 2536 2538
subst 2512 2515 2 2533 2539
subst 2512 2 0 2514 2540
subst 2511 2433 0 2541 2538
mp 2502 2509 2542
subst 2431 2434 488 2501 2543
spec 197 0 309
subst 822 196 488 2544 2545
mp 818 2430 2546
subst 475 489 473 817 2547
refl 453
law 2549
subst 474 453 473 2548 2550
+ 51 2432
+ 473 2552
+ 472 2432
= 2554 472
+ 508 2437
= 2556 508
+ 51 2437
+ 513 2558
= 2559 513
imp 2557 2560
imp 606 2561
+ 517 468
+ 494 2563
+ 466 2564
+ 465 2565
+ 2566 2445
= 2567 8
+ 55 2566
+ 51 2445
+ 2569 2570
= 2571 532
imp 2568 2572
imp 606 2573
all 2574
+ 538 468
+ 517 2576
+ 494 2577
+ 466 2578
+ 2579 2454
= 2580 8
+ 55 2579
+ 51 2454
+ 2582 2583
= 2584 217
imp 2581 2585
imp 625 2586
all 2587
all 2588
+ 558 468
+ 538 2590
+ 517 2591
+ 494 2592
+ 2593 96
= 2594 8
+ 55 2593
+ 2596 639
= 2597 217
imp 2595 2598
imp 625 2599
all 2600
all 2601
all 2602
spec 655 472 668
spec 2603 2432 2604
spec 2589 54 2605
spec 2575 472 2606
spec 2562 0 2607
mp 606 2608 674
+ 471 2192
= 2610 471
+ 507 2198
= 2612 507
+ 612 2477
= 2614 612
imp 2613 2615
imp 606 2616
+ 2565 2207
= 2618 8
+ 55 2565
+ 2620 2482
= 2621 532
imp 2619 2622
imp 606 2623
all 2624
+ 2578 2217
= 2626 8
+ 55 2578
+ 2628 2488
= 2629 217
imp 2627 2630
imp 625 2631
all 2632
all 2633
+ 2592 96
= 2635 8
+ 55 2592
+ 2637 639
= 2638 217
imp 2636 2639
imp 625 2640
all 2641
all 2642
all 2643
spec 655 471 668
spec 2644 2192 2645
spec 2634 54 2646
spec 2625 471 2647
spec 2617 8 2648
mp 606 2649 674
+ 470 1415
= 2651 470
+ 506 1424
= 2653 506
+ 683 2276
= 2655 683
imp 2654 2656
imp 606 2657
+ 2564 1437
= 2659 8
+ 55 2564
+ 2661 2283
= 2662 532
imp 2660 2663
imp 606 2664
all 2665
+ 2577 1451
= 2667 8
+ 55 2577
+ 2669 2291
= 2670 217
imp 2668 2671
imp 625 2672
all 2673
all 2674
+ 2591 96
= 2676 8
+ 55 2591
+ 2678 639
= 2679 217
imp 2677 2680
imp 625 2681
all 2682
all 2683
all 2684
spec 655 470 668
spec 2685 1415 2686
spec 2675 54 2687
spec 2666 470 2688
spec 2658 20 2689
mp 606 2690 674
+ 469 1134
= 2692 469
+ 505 1146
= 2694 505
+ 729 1574
= 2696 729
imp 2695 2697
imp 606 2698
+ 2563 1161
= 2700 8
+ 55 2563
+ 2702 1581
= 2703 532
imp 2701 2704
imp 606 2705
all 2706
+ 2576 1177
= 2708 8
+ 55 2576
+ 2710 1589
= 2711 217
imp 2709 2712
imp 625 2713
all 2714
all 2715
+ 2590 96
= 2717 8
+ 55 2590
+ 2719 639
= 2720 217
imp 2718 2721
imp 625 2722
all 2723
all 2724
all 2725
spec 655 469 668
spec 2726 1134 2727
spec 2716 54 2728
spec 2707 469 2729
spec 2699 96 2730
mp 606 2731 674
+ 468 1
= 2733 468
+ 773 1350
= 2735 773
imp 2734 2736
imp 606 2737
= 2733 8
= 2735 532
imp 2739 2740
imp 606 2741
all 2742
= 2735 217
imp 2739 2744
imp 625 2745
all 2746
all 2747
+ 468 96
= 2749 8
+ 773 639
= 2751 217
imp 2750 2752
imp 625 2753
all 2754
all 2755
all 2756
spec 655 468 668
spec 2757 1 2758
spec 2748 54 2759
spec 2743 468 2760
spec 2738 111 2761
mp 606 2762 674
spec 3 468 309
mp 2734 2763 2764
mp 2693 2732 2765
mp 2652 2691 2766
mp 2611 2650 2767
mp 2555 2609 2768
= 1 2552
= 454 473
+ 463 508
= 386 2772
= 1 0
+ 2772 0
= 461 2775
imp 2774 2776
imp 2773 2777
= 413 8
+ 413 1
= 2780 11
imp 2774 2781
imp 2779 2782
all 2783
= 438 8
+ 438 20
= 2786 11
imp 187 2787
imp 2785 2788
all 2789
all 2790
spec 194 454 309
spec 2791 1 2792
spec 2784 473 2793
spec 2778 2552 2794
= 386 0
+ 54 395
+ 54 385
= 2798 0
+ 55 479
+ 1803 2800
+ 487 479
= 2802 472
+ 503 498
= 2804 508
+ 55 498
+ 1818 2806
= 2807 513
imp 2805 2808
imp 493 2809
+ 526 521
= 2811 8
+ 55 521
+ 1830 2813
= 2814 532
imp 2812 2815
imp 493 2816
all 2817
+ 547 542
= 2819 8
+ 55 542
+ 1843 2821
= 2822 217
imp 2820 2823
imp 537 2824
all 2825
all 2826
spec 2470 479 2471
spec 2827 54 2828
spec 2818 472 2829
spec 2810 0 2830
mp 493 2831 601
+ 486 478
= 2833 471
+ 502 497
= 2835 507
+ 610 609
= 2837 612
imp 2836 2838
imp 493 2839
+ 525 520
= 2841 8
+ 619 618
= 2843 532
imp 2842 2844
imp 493 2845
all 2846
+ 546 541
= 2848 8
+ 629 628
= 2850 217
imp 2849 2851
imp 537 2852
all 2853
all 2854
spec 2265 478 2266
spec 2855 54 2856
spec 2847 471 2857
spec 2840 8 2858
mp 493 2859 601
+ 485 477
= 2861 470
+ 501 496
= 2863 506
+ 681 680
= 2865 683
imp 2864 2866
imp 493 2867
+ 524 519
= 2869 8
+ 690 689
= 2871 532
imp 2870 2872
imp 493 2873
all 2874
+ 545 540
= 2876 8
+ 699 698
= 2878 217
imp 2877 2879
imp 537 2880
all 2881
all 2882
+ 1941 566
= 2884 217
imp 1940 2885
imp 537 2886
all 2887
all 2888
all 2889
spec 582 485 595
spec 2890 477 2891
spec 2883 54 2892
spec 2875 470 2893
spec 2868 20 2894
mp 493 2895 601
+ 484 476
= 2897 469
+ 500 495
= 2899 505
+ 727 726
= 2901 729
imp 2900 2902
imp 493 2903
+ 523 518
= 2905 8
+ 736 735
= 2907 532
imp 2906 2908
imp 493 2909
all 2910
+ 544 539
= 2912 8
+ 745 744
= 2914 217
imp 2913 2915
imp 537 2916
all 2917
all 2918
+ 1983 566
= 2920 217
imp 1982 2921
imp 537 2922
all 2923
all 2924
all 2925
spec 582 484 595
spec 2926 476 2927
spec 2919 54 2928
spec 2911 469 2929
spec 2904 96 2930
mp 493 2931 601
+ 54 467
= 2933 468
+ 771 770
= 2935 773
imp 2934 2936
imp 493 2937
= 2933 8
= 2935 532
imp 2939 2940
imp 493 2941
all 2942
= 2935 217
imp 2939 2944
imp 537 2945
all 2946
all 2947
spec 2018 467 2019
spec 2948 54 2949
spec 2943 468 2950
spec 2938 111 2951
mp 493 2952 601
= 2933 0
+ 0 54
= 196 2955
spec 18 54 309
spec 2956 467 2957
subst 2954 768 468 812 2958
mp 2934 2953 2959
mp 2898 2932 2960
mp 2862 2896 2961
mp 2834 2860 2962
mp 2803 2832 2963
= 395 2800
= 385 0
= 2798 2035
imp 2966 2967
imp 2033 2968
= 412 0
+ 54 412
= 2971 11
imp 2970 2972
imp 2039 2973
all 2974
spec 2051 395 2052
spec 2975 1803 2976
spec 2969 2800 2977
mp 2031 2978 2110
+ 199 477
+ 463 2980
+ 55 2981
+ 2982 1418
+ 2981 1417
= 2984 479
+ 482 496
+ 464 2986
+ 2987 1426
= 2988 498
+ 55 2987
+ 2990 1430
= 2991 2806
imp 2989 2992
imp 606 2993
+ 483 519
+ 465 2995
+ 2996 1439
= 2997 8
+ 55 2996
+ 2999 1443
= 3000 532
imp 2998 3001
imp 606 3002
all 3003
+ 499 540
+ 466 3005
+ 3006 1453
= 3007 8
+ 55 3006
+ 3009 1457
= 3010 217
imp 3008 3011
imp 625 3012
all 3013
all 3014
+ 522 560
+ 494 3016
+ 3017 96
= 3018 8
+ 55 3017
+ 3020 639
= 3021 217
imp 3019 3022
imp 625 3023
all 3024
all 3025
all 3026
spec 655 2981 668
spec 3027 1417 3028
spec 3015 54 3029
spec 3004 479 3030
spec 2994 0 3031
mp 606 3032 674
+ 2980 1416
= 3034 478
+ 2986 1425
= 3036 497
+ 55 2986
+ 3038 1487
= 3039 609
imp 3037 3040
imp 606 3041
+ 2995 1438
= 3043 8
+ 55 2995
+ 3045 1495
= 3046 532
imp 3044 3047
imp 606 3048
all 3049
+ 3005 1452
= 3051 8
+ 55 3005
+ 3053 1504
= 3054 217
imp 3052 3055
imp 625 3056
all 3057
all 3058
+ 3016 96
= 3060 8
+ 55 3016
+ 3062 639
= 3063 217
imp 3061 3064
imp 625 3065
all 3066
all 3067
all 3068
spec 655 2980 668
spec 3069 1416 3070
spec 3059 54 3071
spec 3050 478 3072
spec 3042 8 3073
mp 606 3074 674
+ 477 1415
= 3076 477
+ 496 1424
= 3078 496
+ 51 496
+ 3080 1532
= 3081 680
imp 3079 3082
imp 493 3083
+ 519 1437
= 3085 8
+ 51 519
+ 3087 1540
= 3088 532
imp 3086 3089
imp 493 3090
all 3091
+ 540 1451
= 3093 8
+ 51 540
+ 3095 1549
= 3096 217
imp 3094 3097
imp 537 3098
all 3099
all 3100
+ 51 560
+ 3102 566
= 3103 217
imp 707 3104
imp 537 3105
all 3106
all 3107
all 3108
spec 582 477 595
spec 3109 1415 3110
spec 3101 54 3111
spec 3092 477 3112
spec 3084 20 3113
mp 493 3114 601
+ 476 1134
= 3116 476
+ 495 1146
= 3118 495
+ 726 1574
= 3120 726
imp 3119 3121
imp 606 3122
+ 518 1161
= 3124 8
+ 735 1581
= 3126 532
imp 3125 3127
imp 606 3128
all 3129
+ 539 1177
= 3131 8
+ 744 1589
= 3133 217
imp 3132 3134
imp 625 3135
all 3136
all 3137
spec 761 1134 762
spec 3138 54 3139
spec 3130 476 3140
spec 3123 96 3141
mp 606 3142 674
= 803 467
+ 770 1350
= 3145 770
imp 3144 3146
imp 606 3147
= 803 8
= 3145 532
imp 3149 3150
imp 606 3151
all 3152
= 3145 217
imp 3149 3154
imp 625 3155
all 3156
all 3157
spec 795 1 796
spec 3158 54 3159
spec 3153 467 3160
spec 3148 111 3161
mp 606 3162 674
mp 3144 3163 806
mp 3117 3143 3164
mp 3077 3115 3165
mp 3035 3075 3166
mp 2985 3033 3167
= 394 2982
+ 463 2987
= 384 3170
+ 3170 0
= 385 3172
imp 316 3173
imp 3171 3174
= 411 8
= 412 11
imp 325 3177
imp 3176 3178
all 3179
= 436 8
+ 436 20
= 3182 11
imp 187 3183
imp 3181 3184
all 3185
all 3186
spec 194 394 309
spec 3187 20 3188
spec 3180 2982 3189
spec 3175 1418 3190
= 384 0
+ 51 2981
+ 3193 2433
+ 2981 2432
= 3195 2981
+ 2987 2437
= 3197 2987
+ 51 2987
+ 3199 2440
= 3200 2990
imp 3198 3201
imp 493 3202
+ 2996 2445
= 3204 8
+ 51 2996
+ 3206 2448
= 3207 532
imp 3205 3208
imp 493 3209
all 3210
+ 3006 2454
= 3212 8
+ 51 3006
+ 3214 2457
= 3215 217
imp 3213 3216
imp 537 3217
all 3218
all 3219
+ 51 3017
+ 3221 566
= 3222 217
imp 3019 3223
imp 537 3224
all 3225
all 3226
all 3227
spec 582 2981 595
spec 3228 2432 3229
spec 3220 54 3230
spec 3211 2981 3231
spec 3203 0 3232
mp 493 3233 601
+ 2980 2192
= 3235 2980
+ 2986 2198
= 3237 2986
+ 3038 2477
= 3239 3038
imp 3238 3240
imp 606 3241
+ 2995 2207
= 3243 8
+ 3045 2482
= 3245 532
imp 3244 3246
imp 606 3247
all 3248
+ 3005 2217
= 3250 8
+ 3053 2488
= 3252 217
imp 3251 3253
imp 625 3254
all 3255
all 3256
spec 3069 2192 3070
spec 3257 54 3258
spec 3249 2980 3259
spec 3242 8 3260
mp 606 3261 674
+ 3080 2276
= 3263 3080
imp 3079 3264
imp 858 3265
+ 3087 2283
= 3267 882
imp 3086 3268
imp 858 3269
all 3270
+ 3095 2291
= 3272 217
imp 3094 3273
imp 887 3274
all 3275
all 3276
+ 3102 639
= 3278 217
imp 707 3279
imp 887 3280
all 3281
all 3282
all 3283
spec 924 477 925
spec 3284 1415 3285
spec 3277 1 3286
spec 3271 477 3287
spec 3266 20 3288
mp 858 3289 931
mp 3077 3290 3165
mp 3236 3262 3291
mp 3196 3234 3292
= 393 3193
+ 481 2987
= 383 3295
+ 3295 0
= 384 3297
imp 88 3298
imp 3296 3299
= 410 8
= 411 11
imp 187 3302
imp 3301 3303
all 3304
= 435 8
+ 435 20
= 3307 11
imp 187 3308
imp 3306 3309
all 3310
all 3311
spec 194 393 309
spec 3312 0 3313
spec 3305 3193 3314
spec 3300 2433 3315
= 383 0
+ 481 2980
+ 51 3318
+ 3319 2194
+ 3318 2193
= 3321 2981
+ 199 2986
+ 3323 2199
= 3324 2987
+ 51 3323
+ 3326 2202
= 3327 3199
imp 3325 3328
imp 858 3329
+ 482 2995
+ 3331 2208
= 3332 8
+ 51 3331
+ 3334 2211
= 3335 882
imp 3333 3336
imp 858 3337
all 3338
+ 483 3005
+ 3340 2218
= 3341 8
+ 51 3340
+ 3343 2221
= 3344 217
imp 3342 3345
imp 887 3346
all 3347
all 3348
+ 499 3016
+ 3350 96
= 3351 8
+ 51 3350
+ 3353 639
= 3354 217
imp 3352 3355
imp 887 3356
all 3357
all 3358
all 3359
spec 924 3318 925
spec 3360 2193 3361
spec 3349 1 3362
spec 3339 2981 3363
spec 3330 0 3364
mp 858 3365 931
+ 51 2986
+ 3367 2237
= 3368 3038
imp 3238 3369
imp 493 3370
+ 51 2995
+ 3372 2244
= 3373 532
imp 3244 3374
imp 493 3375
all 3376
+ 51 3005
+ 3378 2252
= 3379 217
imp 3251 3380
imp 537 3381
all 3382
all 3383
+ 51 3016
+ 3385 566
= 3386 217
imp 3061 3387
imp 537 3388
all 3389
all 3390
all 3391
spec 582 2980 595
spec 3392 2192 3393
spec 3384 54 3394
spec 3377 2980 3395
spec 3371 8 3396
mp 493 3397 601
mp 3236 3398 3291
mp 3322 3366 3399
= 392 3319
+ 481 3323
= 382 3402
+ 3402 0
= 383 3404
imp 187 3405
imp 3403 3406
= 409 8
= 410 11
imp 316 3409
imp 3408 3410
all 3411
= 434 8
+ 434 20
= 3414 11
imp 187 3415
imp 3413 3416
all 3417
all 3418
spec 194 392 309
spec 3419 8 3420
spec 3412 3319 3421
spec 3407 2194 3422
= 382 0
+ 465 484
+ 199 3425
+ 481 3426
+ 51 3427
+ 1142 3428
+ 1141 3427
= 3430 3318
+ 466 500
+ 482 3432
+ 199 3433
+ 1152 3434
= 3435 3323
+ 51 3434
+ 1156 3437
= 3438 3326
imp 3436 3439
imp 858 3440
+ 494 523
+ 483 3442
+ 482 3443
+ 1167 3444
= 3445 8
+ 51 3444
+ 1171 3447
= 3448 882
imp 3446 3449
imp 858 3450
all 3451
+ 517 544
+ 499 3453
+ 483 3454
+ 1183 3455
= 3456 8
+ 51 3455
+ 1187 3458
= 3459 217
imp 3457 3460
imp 887 3461
all 3462
all 3463
+ 543 903
+ 522 3465
+ 499 3466
+ 3467 96
= 3468 8
+ 51 3467
+ 3470 639
= 3471 217
imp 3469 3472
imp 887 3473
all 3474
all 3475
all 3476
spec 924 1141 925
spec 3477 3427 3478
spec 3464 1 3479
spec 3452 3318 3480
spec 3441 0 3481
mp 858 3482 931
+ 1140 3426
= 3484 2980
+ 1151 3433
= 3486 2986
+ 51 3433
+ 1220 3488
= 3489 3367
imp 3487 3490
imp 858 3491
+ 1166 3443
= 3493 8
+ 51 3443
+ 1228 3495
= 3496 882
imp 3494 3497
imp 858 3498
all 3499
+ 1182 3454
= 3501 8
+ 51 3454
+ 1237 3503
= 3504 217
imp 3502 3505
imp 887 3506
all 3507
all 3508
+ 3466 96
= 3510 8
+ 51 3466
+ 3512 639
= 3513 217
imp 3511 3514
imp 887 3515
all 3516
all 3517
all 3518
spec 924 1140 925
spec 3519 3426 3520
spec 3509 1 3521
spec 3500 2980 3522
spec 3492 8 3523
mp 858 3524 931
+ 1139 3425
= 3526 477
+ 1150 3432
= 3528 496
+ 51 3432
+ 1265 3530
= 3531 3080
imp 3529 3532
imp 858 3533
+ 1165 3442
= 3535 8
+ 51 3442
+ 1273 3537
= 3538 882
imp 3536 3539
imp 858 3540
all 3541
+ 1181 3453
= 3543 8
+ 51 3453
+ 1282 3545
= 3546 217
imp 3544 3547
imp 887 3548
all 3549
all 3550
+ 3465 96
= 3552 8
+ 51 3465
+ 3554 639
= 3555 217
imp 3553 3556
imp 887 3557
all 3558
all 3559
all 3560
spec 924 1139 925
spec 3561 3425 3562
spec 3551 1 3563
spec 3542 477 3564
spec 3534 20 3565
mp 858 3566 931
+ 55 500
+ 1310 3568
= 3569 726
imp 1023 3570
imp 493 3571
+ 55 523
+ 1318 3573
= 3574 532
imp 1030 3575
imp 493 3576
all 3577
+ 55 544
+ 1327 3579
= 3580 217
imp 1038 3581
imp 537 3582
all 3583
all 3584
+ 51 903
+ 3586 566
= 3587 217
imp 1047 3588
imp 537 3589
all 3590
all 3591
all 3592
spec 582 847 595
spec 3593 484 3594
spec 3585 54 3595
spec 3578 476 3596
spec 3572 96 3597
mp 493 3598 601
mp 1021 3599 1103
mp 3527 3567 3600
mp 3485 3525 3601
mp 3431 3483 3602
= 280 3428
+ 481 1152
= 322 3605
= 267 0
+ 3605 0
= 382 3608
imp 3607 3609
imp 3606 3610
= 264 8
= 409 11
imp 1389 3613
imp 3612 3614
all 3615
= 244 8
+ 244 20
= 3618 11
imp 187 3619
imp 3617 3620
all 3621
all 3622
spec 194 267 309
spec 3623 280 3624
spec 3616 1142 3625
spec 3611 3428 3626
mp 1385 3627 2186
= 1801 0
+ 1803 1414
+ 487 1413
= 3631 3427
+ 503 1423
= 3633 3434
+ 1818 1429
= 3635 3437
imp 3634 3636
imp 858 3637
+ 526 1436
= 3639 8
+ 1830 1442
= 3641 882
imp 3640 3642
imp 858 3643
all 3644
+ 547 1450
= 3646 8
+ 1843 1456
= 3648 217
imp 3647 3649
imp 887 3650
all 3651
all 3652
spec 1864 1413 1865
spec 3653 1 3654
spec 3645 3427 3655
spec 3638 0 3656
mp 858 3657 931
+ 486 1412
= 3659 3426
+ 502 1422
= 3661 3433
+ 610 1486
= 3663 3488
imp 3662 3664
imp 858 3665
+ 525 1435
= 3667 8
+ 619 1494
= 3669 882
imp 3668 3670
imp 858 3671
all 3672
+ 546 1449
= 3674 8
+ 629 1503
= 3676 217
imp 3675 3677
imp 887 3678
all 3679
all 3680
spec 1906 1412 1907
spec 3681 1 3682
spec 3673 3426 3683
spec 3666 8 3684
mp 858 3685 931
+ 485 1135
= 3687 3425
+ 501 1147
= 3689 3432
+ 681 1531
= 3691 3530
imp 3690 3692
imp 858 3693
+ 524 1162
= 3695 8
+ 690 1539
= 3697 882
imp 3696 3698
imp 858 3699
all 3700
+ 545 1178
= 3702 8
+ 699 1548
= 3704 217
imp 3703 3705
imp 887 3706
all 3707
all 3708
spec 1948 1135 1949
spec 3709 1 3710
spec 3701 3425 3711
spec 3694 20 3712
mp 858 3713 931
+ 727 1309
= 3715 3568
imp 2306 3716
imp 493 3717
+ 736 1317
= 3719 532
imp 2312 3720
imp 493 3721
all 3722
+ 745 1326
= 3724 217
imp 2319 3725
imp 537 3726
all 3727
all 3728
spec 2926 1134 2927
spec 3729 54 3730
spec 3723 484 3731
spec 3718 96 3732
mp 493 3733 601
mp 2304 3734 2357
mp 3688 3714 3735
mp 3660 3686 3736
mp 3632 3658 3737
= 1801 2035
imp 325 3739
imp 2033 3740
= 656 11
imp 2034 3742
imp 2039 3743
all 3744
spec 2051 96 2052
spec 3745 1803 3746
spec 3741 1414 3747
mp 2031 3748 2110
mp 1634 3749 1731
subst 3629 3630 3428 3738 3750
spec 197 96 309
subst 3607 1079 3428 3751 3752
mp 3604 3628 3753
subst 3424 3429 3319 3603 3754
mp 3401 3423 3755
mp 2362 3756 2423
subst 3317 3320 3193 3400 3757
mp 3294 3316 3758
mp 2502 3759 2542
subst 3192 3194 2982 3293 3760
mp 3169 3191 3761
mp 1633 3762 1797
subst 2966 2983 2800 3168 3763
mp 2965 2979 3764
subst 2799 2801 473 2964 3765
spec 197 395 309
subst 2796 2797 473 3766 3767
mp 2771 2795 3768
= 1 2432
= 1 2058
imp 2774 3771
spec 203 1 2061
spec 3772 2432 3773
= 1 2192
= 1 200
imp 2774 3776
spec 2070 1 2071
spec 3777 2192 3778
= 1 1415
= 1 2067
imp 2774 3781
spec 2080 1 2081
spec 3782 1415 3783
= 1 1134
= 1 2077
imp 2774 3786
spec 2090 1 2091
spec 3787 1134 3788
= 1 1
= 1 2087
imp 2774 3791
spec 2100 1 2101
spec 3792 1 3793
refl 1
law 3795
mp 3790 3794 3796
mp 3785 3789 3797
mp 3780 3784 3798
mp 3775 3779 3799
mp 3770 3774 3800
mp 2770 3769 3801
subst 462 2553 473 2769 3802
subst 462 473 453 2551 3803
mp 459 460 3804
intro 3805
mp 408 457 3806
+ 398 0
= 3808 384
imp 3809 83
all 3810
imp 3811 83
+ 417 0
= 3813 411
imp 3814 83
all 3815
imp 3816 83
+ 411 8
= 423 3818
imp 3819 83
all 3820
imp 3821 83
imp 166 3822
imp 3817 3823
+ 834 0
= 3825 436
imp 3826 83
all 3827
imp 3828 83
+ 836 0
+ 436 8
= 3830 3831
imp 3832 83
all 3833
imp 3834 83
imp 92 3835
imp 3829 3836
all 3837
+ 236 206
+ 3839 229
+ 3840 322
+ 3841 0
= 3842 96
imp 3843 83
all 3844
imp 3845 83
+ 3841 20
+ 3847 0
= 3848 119
imp 3849 83
all 3850
imp 3851 83
imp 92 3852
imp 3846 3853
all 3854
all 3855
spec 128 452 309
spec 3856 394 3857
spec 3838 147 3858
spec 3824 20 3859
+ 397 0
= 3861 383
imp 3862 83
all 3863
imp 3864 83
+ 416 0
= 3866 410
imp 3867 83
all 3868
imp 3869 83
+ 280 0
= 3871 8
imp 3872 83
all 3873
imp 3874 83
+ 410 8
= 3813 3876
imp 3877 83
all 3878
imp 3879 83
imp 3875 3880
imp 3870 3881
+ 833 0
= 3883 435
imp 3884 83
all 3885
imp 3886 83
+ 1123 0
+ 435 8
= 3888 3889
imp 3890 83
all 3891
imp 3892 83
imp 92 3893
imp 3887 3894
all 3895
+ 3840 0
= 3897 96
imp 3898 83
all 3899
imp 3900 83
+ 3840 20
+ 3902 0
= 3903 119
imp 3904 83
all 3905
imp 3906 83
imp 92 3907
imp 3901 3908
all 3909
all 3910
spec 128 451 309
spec 3911 393 3912
spec 3896 9 3913
spec 3882 0 3914
+ 322 0
= 3916 20
imp 3917 83
all 3918
imp 3919 83
+ 210 0
= 3921 382
imp 3922 83
all 3923
imp 3924 83
+ 415 0
= 3926 409
imp 3927 83
all 3928
imp 3929 83
+ 264 0
= 3931 8
imp 3932 83
all 3933
imp 3934 83
+ 409 8
= 3866 3936
imp 3937 83
all 3938
imp 3939 83
imp 3935 3940
imp 3930 3941
+ 208 0
= 3943 434
imp 3944 83
all 3945
imp 3946 83
+ 1401 0
+ 434 8
= 3948 3949
imp 3950 83
all 3951
imp 3952 83
imp 92 3953
imp 3947 3954
all 3955
+ 3839 0
= 3957 96
imp 3958 83
all 3959
imp 3960 83
+ 3839 20
+ 3962 0
= 3963 119
imp 3964 83
all 3965
imp 3966 83
imp 92 3967
imp 3961 3968
all 3969
all 3970
spec 128 188 309
spec 3971 392 3972
spec 3956 267 3973
spec 3942 8 3974
= 97 267
imp 3976 83
all 3977
imp 3978 83
= 112 322
imp 3980 83
all 3981
imp 3982 83
= 259 264
imp 3984 83
all 3985
imp 3986 83
+ 264 8
= 3926 3988
imp 3989 83
all 3990
imp 3991 83
imp 366 3992
imp 3987 3993
= 275 244
imp 3995 83
all 3996
imp 3997 83
+ 1647 0
+ 244 8
= 3999 4000
imp 4001 83
all 4002
imp 4003 83
imp 92 4004
imp 3998 4005
all 4006
+ 236 0
= 4008 96
imp 4009 83
all 4010
imp 4011 83
+ 236 20
+ 4013 0
= 4014 119
imp 4015 83
all 4016
imp 4017 83
imp 92 4018
imp 4012 4019
all 4020
all 4021
spec 128 96 309
spec 4022 267 4023
spec 4007 20 4024
spec 3994 280 4025
= 259 8
imp 4027 83
all 4028
imp 4029 83
imp 325 4030
spec 94 96 309
spec 4031 267 4032
mp 313 4033 309
mp 3983 4026 4034
imp 316 366
spec 94 20 309
spec 4036 280 4037
mp 281 4038 309
mp 3979 4035 4039
mp 3925 3975 4040
= 267 8
imp 1389 3935
spec 94 267 309
spec 4043 8 4044
= 0 20
refl 8
law 4047
subst 4046 8 267 309 4048
mp 4042 4045 4049
mp 3920 4041 4050
mp 3865 3915 4051
imp 828 3875
spec 94 9 309
spec 4053 0 4054
refl 0
law 4056
subst 300 0 9 309 4057
mp 822 4055 4058
mp 166 4052 4059
mp 3812 3860 4060
mp 378 4061 309
mp 404 3807 4062
mp 391 396 4063
intro 4064
mp 379 381 4065
mp 105 374 4066
imp 3875 83
= 268 8
imp 4069 83
all 4070
imp 4071 83
imp 4072 83
imp 4073 370
spec 184 20 309
spec 4074 0 4075
+ 398 8
s 4077
+ 4078 0
= 4079 4077
imp 4080 83
all 4081
imp 4082 83
+ 452 0
spec 143 4084 309
+ 384 280
+ 4086 0
= 4087 4077
imp 4088 83
all 4089
imp 4090 83
= 4079 4086
imp 4092 83
all 4093
imp 4094 83
+ 417 20
s 4096
+ 4097 0
+ 411 267
= 4098 4099
imp 4100 83
all 4101
imp 4102 83
+ 4099 0
= 4104 8
imp 4105 83
all 4106
imp 4107 83
= 4098 8
imp 4109 83
all 4110
imp 4111 83
imp 4108 4112
imp 4103 4113
+ 834 96
s 4115
+ 4116 0
= 4117 20
imp 4118 83
all 4119
imp 4120 83
= 4117 8
imp 4122 83
all 4123
imp 4124 83
imp 92 4125
imp 4121 4126
all 4127
+ 394 130
s 4084
spec 109 4130 309
spec 4128 4129 4131
spec 4114 4084 4132
+ 4130 1
= 4134 4129
spec 4093 1 309
+ 4078 1
= 4137 0
= 0 4086
= 4086 0
+ 464 485
+ 481 4141
+ 51 4142
+ 2982 4143
+ 2981 4142
= 4145 472
+ 465 501
+ 199 4147
+ 2987 4148
= 4149 508
+ 51 4148
+ 2990 4151
= 4152 513
imp 4150 4153
imp 606 4154
+ 466 524
+ 482 4156
+ 2996 4157
= 4158 8
+ 51 4157
+ 2999 4160
= 4161 532
imp 4159 4162
imp 606 4163
all 4164
+ 494 545
+ 483 4166
+ 3006 4167
= 4168 8
+ 51 4167
+ 3009 4170
= 4171 217
imp 4169 4172
imp 625 4173
all 4174
all 4175
spec 3027 4142 3028
spec 4176 54 4177
spec 4165 472 4178
spec 4155 0 4179
mp 606 4180 674
+ 2980 4141
= 4182 471
+ 2986 4147
= 4184 507
+ 51 4147
+ 3038 4186
= 4187 612
imp 4185 4188
imp 606 4189
+ 2995 4156
= 4191 8
+ 51 4156
+ 3045 4193
= 4194 532
imp 4192 4195
imp 606 4196
all 4197
+ 3005 4166
= 4199 8
+ 51 4166
+ 3053 4201
= 4202 217
imp 4200 4203
imp 625 4204
all 4205
all 4206
spec 3069 4141 3070
spec 4207 54 4208
spec 4198 471 4209
spec 4190 8 4210
mp 606 4211 674
+ 55 501
+ 3080 4213
= 4214 683
imp 679 4215
imp 493 4216
+ 55 524
+ 3087 4218
= 4219 532
imp 688 4220
imp 493 4221
all 4222
+ 55 545
+ 3095 4224
= 4225 217
imp 697 4226
imp 537 4227
all 4228
all 4229
spec 3109 485 3110
spec 4230 54 4231
spec 4223 470 4232
spec 4217 20 4233
mp 493 4234 601
mp 677 4235 814
mp 4183 4212 4236
mp 4146 4181 4237
= 130 4143
= 4086 3172
imp 1117 4240
imp 3171 4241
= 4099 11
imp 3607 4243
imp 3176 4244
all 4245
spec 3187 130 3188
spec 4246 2982 4247
spec 4242 4143 4248
mp 3169 4249 3761
= 1079 0
+ 1803 1418
+ 487 1417
= 4253 4142
+ 503 1426
= 4255 4148
+ 1818 1430
= 4257 4151
imp 4256 4258
imp 858 4259
+ 526 1439
= 4261 8
+ 1830 1443
= 4263 882
imp 4262 4264
imp 858 4265
all 4266
+ 547 1453
= 4268 8
+ 1843 1457
= 4270 217
imp 4269 4271
imp 887 4272
all 4273
all 4274
spec 1864 1417 1865
spec 4275 1 4276
spec 4267 4142 4277
spec 4260 0 4278
mp 858 4279 931
+ 486 1416
= 4281 4141
+ 502 1425
= 4283 4147
+ 610 1487
= 4285 4186
imp 4284 4286
imp 858 4287
+ 525 1438
= 4289 8
+ 619 1495
= 4291 882
imp 4290 4292
imp 858 4293
all 4294
+ 546 1452
= 4296 8
+ 629 1504
= 4298 217
imp 4297 4299
imp 887 4300
all 4301
all 4302
spec 1906 1416 1907
spec 4303 1 4304
spec 4295 4141 4305
spec 4288 8 4306
mp 858 4307 931
+ 681 1532
= 4309 4213
imp 2275 4310
imp 493 4311
+ 690 1540
= 4313 532
imp 2282 4314
imp 493 4315
all 4316
+ 699 1549
= 4318 217
imp 2290 4319
imp 537 4320
all 4321
all 4322
spec 2890 1415 2891
spec 4323 54 4324
spec 4317 485 4325
spec 4312 20 4326
mp 493 4327 601
mp 2273 4328 2358
mp 4282 4308 4329
mp 4254 4280 4330
= 1079 2035
imp 316 4332
imp 2033 4333
= 1801 11
imp 325 4335
imp 2039 4336
all 4337
spec 2051 20 2052
spec 4338 1803 4339
spec 4334 1418 4340
mp 2031 4341 2110
mp 1633 4342 1797
subst 4251 4252 4143 4331 4343
spec 197 20 309
subst 1117 2046 4143 4344 4345
mp 4239 4250 4346
subst 4140 4144 473 4238 4347
refl 4129
law 4349
subst 4139 4129 473 4348 4350
= 4130 473
= 4078 2772
= 4137 2775
imp 2774 4354
imp 4353 4355
= 4097 8
+ 4097 1
= 4358 11
imp 2774 4359
imp 4357 4360
all 4361
= 4116 8
+ 4116 20
= 4364 11
imp 187 4365
imp 4363 4366
all 4367
all 4368
spec 194 4130 309
spec 4369 1 4370
spec 4362 473 4371
spec 4356 2552 4372
= 4078 0
+ 54 4084
+ 54 4077
= 4376 0
= 4084 2800
= 4077 0
= 4376 2035
imp 4379 4380
imp 2033 4381
= 4096 0
+ 54 4096
= 4384 11
imp 4383 4385
imp 2039 4386
all 4387
spec 2051 4084 2052
spec 4388 1803 4389
spec 4382 2800 4390
mp 2031 4391 2110
+ 480 2433
+ 479 2432
= 4394 479
+ 498 2437
= 4396 498
+ 510 2440
= 4398 2806
imp 4397 4399
imp 493 4400
+ 521 2445
= 4402 8
+ 529 2448
= 4404 532
imp 4403 4405
imp 493 4406
all 4407
+ 542 2454
= 4409 8
+ 550 2457
= 4411 217
imp 4410 4412
imp 537 4413
all 4414
all 4415
spec 573 2432 596
spec 4416 54 4417
spec 4408 479 4418
spec 4401 0 4419
mp 493 4420 601
+ 478 2192
= 4422 478
+ 497 2198
= 4424 497
+ 609 2477
= 4426 609
imp 4425 4427
imp 606 4428
+ 520 2207
= 4430 8
+ 618 2482
= 4432 532
imp 4431 4433
imp 606 4434
all 4435
+ 541 2217
= 4437 8
+ 628 2488
= 4439 217
imp 4438 4440
imp 625 4441
all 4442
all 4443
spec 646 2192 669
spec 4444 54 4445
spec 4436 478 4446
spec 4429 8 4447
mp 606 4448 674
+ 680 2276
= 4450 680
imp 3079 4451
imp 606 4452
+ 689 2283
= 4454 532
imp 3086 4455
imp 606 4456
all 4457
+ 698 2291
= 4459 217
imp 3094 4460
imp 625 4461
all 4462
all 4463
spec 715 1415 716
spec 4464 54 4465
spec 4458 477 4466
spec 4453 20 4467
mp 606 4468 674
mp 3077 4469 3165
mp 4423 4449 4470
mp 4395 4421 4471
= 4077 823
imp 88 4473
imp 821 4474
= 4096 11
imp 187 4476
imp 827 4477
all 4478
spec 841 0 842
spec 4479 480 4480
spec 4475 2433 4481
mp 819 4482 2429
mp 2502 4483 2542
subst 4379 4393 2800 4472 4484
mp 4378 4392 4485
subst 4377 2801 473 2964 4486
spec 197 4084 309
subst 4374 4375 473 4487 4488
mp 4352 4373 4489
mp 2770 4490 3801
subst 4138 2553 473 2769 4491
subst 4138 473 4129 4351 4492
mp 4135 4136 4493
intro 4494
mp 4095 4133 4495
+ 384 0
= 4497 398
imp 4498 83
all 4499
imp 4500 83
+ 411 0
= 4502 417
imp 4503 83
all 4504
imp 4505 83
+ 417 8
= 4104 4507
imp 4508 83
all 4509
imp 4510 83
imp 4072 4511
imp 4506 4512
+ 436 0
= 4514 834
imp 4515 83
all 4516
imp 4517 83
+ 3182 0
+ 834 8
= 4519 4520
imp 4521 83
all 4522
imp 4523 83
imp 92 4524
imp 4518 4525
all 4526
+ 229 244
+ 4528 207
+ 4529 111
+ 4530 0
= 4531 96
imp 4532 83
all 4533
imp 4534 83
+ 4530 20
+ 4536 0
= 4537 119
imp 4538 83
all 4539
imp 4540 83
imp 92 4541
imp 4535 4542
all 4543
all 4544
spec 128 394 309
spec 4545 452 4546
spec 4527 130 4547
spec 4513 0 4548
= 11 130
imp 4550 83
all 4551
imp 4552 83
+ 383 0
= 4554 397
imp 4555 83
all 4556
imp 4557 83
+ 410 0
= 4559 416
imp 4560 83
all 4561
imp 4562 83
+ 416 8
= 4502 4564
imp 4565 83
all 4566
imp 4567 83
imp 92 4568
imp 4563 4569
+ 435 0
= 4571 833
imp 4572 83
all 4573
imp 4574 83
+ 3307 0
+ 833 8
= 4576 4577
imp 4578 83
all 4579
imp 4580 83
imp 92 4581
imp 4575 4582
all 4583
+ 4529 0
= 4585 96
imp 4586 83
all 4587
imp 4588 83
+ 4529 20
+ 4590 0
= 4591 119
imp 4592 83
all 4593
imp 4594 83
imp 92 4595
imp 4589 4596
all 4597
all 4598
spec 128 393 309
spec 4599 451 4600
spec 4584 0 4601
spec 4570 9 4602
= 28 322
imp 4604 83
all 4605
imp 4606 83
+ 382 0
= 4608 210
imp 4609 83
all 4610
imp 4611 83
+ 409 0
= 4613 415
imp 4614 83
all 4615
imp 4616 83
+ 415 8
= 4559 4618
imp 4619 83
all 4620
imp 4621 83
imp 105 4622
imp 4617 4623
+ 434 0
= 4625 208
imp 4626 83
all 4627
imp 4628 83
+ 3414 0
+ 208 8
= 4630 4631
imp 4632 83
all 4633
imp 4634 83
imp 92 4635
imp 4629 4636
all 4637
+ 4528 0
= 4639 96
imp 4640 83
all 4641
imp 4642 83
+ 4528 20
+ 4644 0
= 4645 119
imp 4646 83
all 4647
imp 4648 83
imp 92 4649
imp 4643 4650
all 4651
all 4652
spec 128 392 309
spec 4653 188 4654
spec 4638 8 4655
spec 4624 267 4656
= 268 96
imp 4658 83
all 4659
imp 4660 83
= 3916 111
imp 4662 83
all 4663
imp 4664 83
= 3931 207
imp 4666 83
all 4667
imp 4668 83
= 3916 8
imp 4670 83
all 4671
imp 4672 83
+ 207 8
= 4613 4674
imp 4675 83
all 4676
imp 4677 83
imp 4673 4678
imp 4669 4679
= 252 206
imp 4681 83
all 4682
imp 4683 83
+ 3618 0
+ 206 8
= 4685 4686
imp 4687 83
all 4688
imp 4689 83
imp 92 4690
imp 4684 4691
all 4692
= 230 96
imp 4694 83
all 4695
imp 4696 83
+ 229 20
+ 4698 0
= 4699 119
imp 4700 83
all 4701
imp 4702 83
imp 92 4703
imp 4697 4704
all 4705
all 4706
spec 128 267 309
spec 4707 96 4708
spec 4693 280 4709
spec 4680 20 4710
= 267 96
spec 4043 96 4044
= 0 111
refl 96
law 4715
subst 4714 96 267 309 4716
mp 4712 4713 4717
mp 4665 4711 4718
= 280 20
imp 3607 4673
spec 94 280 309
spec 4721 20 4722
= 0 96
refl 20
law 4725
subst 4724 20 280 309 4726
mp 4720 4723 4727
mp 4661 4719 4728
mp 4612 4657 4729
imp 187 105
spec 94 8 309
spec 4731 267 4732
mp 351 4733 309
mp 4607 4730 4734
mp 4558 4603 4735
spec 94 0 309
spec 93 9 4737
mp 306 4738 309
mp 4553 4736 4739
mp 4501 4549 4740
mp 3875 4741 309
mp 4091 4496 4742
mp 4083 4085 4743
intro 4744
mp 4068 4076 4745
mp 362 4067 4746
intro 4747
intro 4748
intro 4749
intro 4750
gen 4751
gen 4752
gen 4753
gen 4754
gen 4755
spec 358 206 4756
spec 350 96 4757
spec 340 20 4758
spec 330 8 4759
spec 320 0 4760
mp 265 4761 309
mp 281 4762 309
mp 294 4763 309
mp 306 4764 309
intro 4765
= 207 231
= 275 228
imp 4768 83
all 4769
imp 4770 83
= 0 244
+ 341 0
= 4773 8
imp 4774 83
all 4775
imp 4776 83
imp 4772 4777
imp 4771 4778
imp 4767 4779
= 8 341
= 28 231
imp 4782 83
all 4783
imp 4784 83
= 0 229
v n11
+ 4787 0
= 4788 8
imp 4789 83
all 4790
imp 4791 83
imp 4786 4792
imp 4785 4793
imp 4781 4794
all 4795
= 8 4787
= 28 96
imp 4798 83
all 4799
imp 4800 83
v n12
+ 4802 0
= 4803 8
imp 4804 83
all 4805
imp 4806 83
imp 315 4807
imp 4801 4808
imp 4797 4809
all 4810
all 4811
= 8 96
imp 315 366
imp 4801 4814
imp 4813 4815
all 4816
all 4817
all 4818
= 10 111
imp 4820 83
all 4821
imp 4822 83
imp 4823 83
spec 183 96 380
+ 20 96
+ 4826 8
+ 4827 111
s 4828
+ 4829 0
= 4830 4828
imp 4831 83
all 4832
imp 4833 83
+ 8 20
+ 4835 0
+ 4836 96
spec 143 4837 309
+ 117 280
+ 4839 9
+ 4840 0
= 4841 4828
imp 4842 83
all 4843
imp 4844 83
= 4830 4840
imp 4846 83
all 4847
imp 4848 83
+ 96 111
+ 4850 20
+ 4851 207
s 4852
+ 4853 0
+ 207 96
+ 4855 267
+ 4856 130
= 4854 4857
imp 4858 83
all 4859
imp 4860 83
+ 4857 0
= 4862 8
imp 4863 83
all 4864
imp 4865 83
= 4854 8
imp 4867 83
all 4868
imp 4869 83
imp 4866 4870
imp 4861 4871
+ 111 207
+ 4873 96
+ 4874 206
s 4875
+ 4876 0
= 4877 20
imp 4878 83
all 4879
imp 4880 83
= 4877 8
imp 4882 83
all 4883
imp 4884 83
imp 92 4885
imp 4881 4886
all 4887
+ 119 130
+ 4889 147
s 4837
spec 109 4891 309
spec 4888 4890 4892
spec 4872 4837 4893
+ 4891 54
= 4895 4890
spec 4847 54 309
+ 4829 54
= 4898 0
+ 465 467
+ 464 4900
+ 463 4901
+ 55 4902
= 0 4840
= 4840 0
+ 465 54
+ 464 4906
+ 463 4907
+ 51 4908
+ 482 54
+ 199 4910
+ 481 4911
+ 55 4912
+ 4909 4913
+ 4908 4912
= 4915 4902
+ 51 849
+ 55 486
+ 4917 4918
+ 55 478
= 4919 4920
imp 934 4921
imp 493 4922
= 935 8
= 939 532
imp 4924 4925
imp 493 4926
all 4927
= 947 217
imp 944 4929
imp 537 4930
all 4931
all 4932
+ 890 96
= 4934 8
+ 954 566
= 4936 217
imp 4935 4937
imp 537 4938
all 4939
all 4940
all 4941
spec 582 4908 595
spec 4942 4912 4943
spec 4933 54 4944
spec 4928 4902 4945
spec 4923 0 4946
mp 493 4947 601
+ 4907 4911
= 4949 4901
+ 55 848
+ 51 485
+ 4951 4952
+ 55 477
= 4953 4954
imp 979 4955
imp 606 4956
= 980 8
= 983 532
imp 4958 4959
imp 606 4960
all 4961
= 990 217
imp 988 4963
imp 625 4964
all 4965
all 4966
+ 889 96
= 4968 8
+ 997 639
= 4970 217
imp 4969 4971
imp 625 4972
all 4973
all 4974
all 4975
spec 655 4907 668
spec 4976 4911 4977
spec 4967 54 4978
spec 4962 4901 4979
spec 4957 8 4980
mp 606 4981 674
+ 4906 4910
= 4983 4900
+ 55 847
+ 51 484
+ 4985 4986
+ 55 476
= 4987 4988
imp 1021 4989
imp 606 4990
= 1022 8
= 1025 532
imp 4992 4993
imp 606 4994
all 4995
= 1032 217
imp 1030 4997
imp 625 4998
all 4999
all 5000
+ 888 96
= 5002 8
+ 1039 639
= 5004 217
imp 5003 5005
imp 625 5006
all 5007
all 5008
all 5009
spec 655 4906 668
spec 5010 4910 5011
spec 5001 54 5012
spec 4996 4900 5013
spec 4991 20 5014
mp 606 5015 674
spec 1068 96 1091
mp 606 5017 674
mp 1063 5018 1102
mp 4984 5016 5019
mp 4950 4982 5020
mp 4916 4948 5021
= 147 4913
= 4889 4909
= 4839 850
+ 850 0
= 4840 5026
imp 822 5027
imp 5025 5028
= 4856 8
= 4857 11
imp 828 5031
imp 5030 5032
all 5033
+ 206 111
+ 5035 322
= 5036 8
+ 5036 20
= 5038 11
imp 187 5039
imp 5037 5040
all 5041
all 5042
spec 194 4889 309
spec 5043 147 5044
spec 5034 4909 5045
spec 5029 4913 5046
= 4839 0
+ 465 1
+ 199 5049
+ 463 5050
+ 51 5051
+ 464 4910
+ 481 5053
+ 51 5054
+ 5052 5055
+ 5051 5054
= 5057 4908
+ 464 1805
+ 5059 3426
= 5060 849
+ 51 5059
+ 51 3426
+ 5062 5063
= 5064 4917
imp 5061 5065
imp 858 5066
+ 465 1813
+ 5068 3433
= 5069 8
+ 51 5068
+ 5071 3488
= 5072 882
imp 5070 5073
imp 858 5074
all 5075
+ 466 1825
+ 5077 3443
= 5078 8
+ 51 5077
+ 5080 3495
= 5081 217
imp 5079 5082
imp 887 5083
all 5084
all 5085
+ 494 1838
+ 5087 96
= 5088 8
+ 51 5087
+ 5090 639
= 5091 217
imp 5089 5092
imp 887 5093
all 5094
all 5095
all 5096
spec 924 5051 925
spec 5097 5054 5098
spec 5086 1 5099
spec 5076 4908 5100
spec 5067 0 5101
mp 858 5102 931
+ 5050 5053
= 5104 4907
+ 1805 3425
= 5106 848
+ 55 1805
+ 51 3425
+ 5108 5109
= 5110 4951
imp 5107 5111
imp 606 5112
+ 1813 3432
= 5114 8
+ 55 1813
+ 5116 3530
= 5117 532
imp 5115 5118
imp 606 5119
all 5120
+ 1825 3442
= 5122 8
+ 55 1825
+ 5124 3537
= 5125 217
imp 5123 5126
imp 625 5127
all 5128
all 5129
+ 1838 96
= 5131 8
+ 55 1838
+ 5133 639
= 5134 217
imp 5132 5135
imp 625 5136
all 5137
all 5138
all 5139
spec 655 5050 668
spec 5140 5053 5141
spec 5130 54 5142
spec 5121 4907 5143
spec 5113 8 5144
mp 606 5145 674
+ 5049 4910
= 5147 4906
+ 1804 484
= 5149 847
+ 51 1804
+ 55 484
+ 5151 5152
= 5153 4985
imp 5150 5154
imp 493 5155
+ 1812 500
= 5157 8
+ 1959 3568
= 5159 532
imp 5158 5160
imp 493 5161
all 5162
+ 1824 523
= 5164 8
+ 1966 3573
= 5166 217
imp 5165 5167
imp 537 5168
all 5169
all 5170
+ 1837 96
= 5172 8
+ 1974 566
= 5174 217
imp 5173 5175
imp 537 5176
all 5177
all 5178
all 5179
spec 582 5049 595
spec 5180 4910 5181
spec 5171 54 5182
spec 5163 4906 5183
spec 5156 20 5184
mp 493 5185 601
+ 1997 771
= 5187 1064
imp 493 5188
imp 606 5189
= 5187 532
imp 1355 5191
imp 606 5192
all 5193
= 5187 217
imp 1355 5195
imp 625 5196
all 5197
all 5198
+ 1997 639
= 5200 217
imp 1366 5201
imp 625 5202
all 5203
all 5204
all 5205
spec 655 1 668
spec 5206 54 5207
spec 5199 54 5208
spec 5194 54 5209
spec 5190 96 5210
mp 606 5211 674
mp 493 5212 601
mp 5148 5186 5213
mp 5105 5146 5214
mp 5058 5103 5215
= 130 5055
= 119 5052
+ 481 5059
= 117 5219
+ 5219 0
= 4839 5221
imp 1117 5222
imp 5220 5223
= 4855 8
= 4856 11
imp 3607 5226
imp 5225 5227
all 5228
= 5035 8
+ 5035 20
= 5231 11
imp 187 5232
imp 5230 5233
all 5234
all 5235
spec 194 119 309
spec 5236 130 5237
spec 5229 5052 5238
spec 5224 5055 5239
= 117 0
+ 481 5050
+ 51 5242
+ 482 1
+ 199 5244
+ 463 5245
+ 51 5246
+ 5243 5247
+ 5242 5246
= 5249 5051
+ 1806 1416
= 5251 5059
+ 51 1806
+ 51 1416
+ 5253 5254
= 5255 5062
imp 5252 5256
imp 858 5257
+ 1814 1425
= 5259 8
+ 1875 1487
= 5261 882
imp 5260 5262
imp 858 5263
all 5264
+ 1826 1438
= 5266 8
+ 1882 1495
= 5268 217
imp 5267 5269
imp 887 5270
all 5271
all 5272
+ 1839 96
= 5274 8
+ 1890 639
= 5276 217
imp 5275 5277
imp 887 5278
all 5279
all 5280
all 5281
spec 924 5242 925
spec 5282 5246 5283
spec 5273 1 5284
spec 5265 5051 5285
spec 5258 0 5286
mp 858 5287 931
+ 5050 5245
= 5289 5050
+ 1805 1415
= 5291 1805
+ 51 1805
+ 55 1415
+ 5293 5294
= 5295 5108
imp 5292 5296
imp 493 5297
+ 1813 1424
= 5299 8
+ 1917 1532
= 5301 532
imp 5300 5302
imp 493 5303
all 5304
+ 1825 1437
= 5306 8
+ 1924 1540
= 5308 217
imp 5307 5309
imp 537 5310
all 5311
all 5312
+ 1932 566
= 5314 217
imp 5132 5315
imp 537 5316
all 5317
all 5318
all 5319
spec 582 5050 595
spec 5320 5245 5321
spec 5313 54 5322
spec 5305 5050 5323
spec 5298 8 5324
mp 493 5325 601
+ 5049 5244
= 5327 5049
+ 1804 1134
= 5329 1804
+ 51 1134
+ 5151 5331
= 5332 5151
imp 5330 5333
imp 858 5334
+ 1812 1146
= 5336 8
+ 1959 1574
= 5338 882
imp 5337 5339
imp 858 5340
all 5341
+ 1824 1161
= 5343 8
+ 1966 1581
= 5345 217
imp 5344 5346
imp 887 5347
all 5348
all 5349
+ 1974 639
= 5351 217
imp 5173 5352
imp 887 5353
all 5354
all 5355
all 5356
spec 924 5049 925
spec 5357 5244 5358
spec 5350 1 5359
spec 5342 5049 5360
spec 5335 20 5361
mp 858 5362 931
+ 1997 1350
= 5364 1997
imp 858 5365
imp 606 5366
= 5364 532
imp 1605 5368
imp 606 5369
all 5370
= 5364 217
imp 1605 5372
imp 625 5373
all 5374
all 5375
spec 5206 1 5207
spec 5376 54 5377
spec 5371 1 5378
spec 5367 96 5379
mp 606 5380 674
mp 858 5381 931
mp 5328 5363 5382
mp 5290 5326 5383
mp 5250 5288 5384
= 8 5247
= 96 5243
= 111 1807
+ 1807 0
= 117 5389
imp 187 5390
imp 5388 5391
= 4855 11
imp 316 5393
imp 1641 5394
all 5395
spec 1652 8 1653
spec 5396 5243 5397
spec 5392 5247 5398
= 0 1807
= 1807 0
+ 1 5242
= 2121 5
= 1806 0
+ 1 5050
= 2125 5
= 1805 0
+ 1 5049
= 2129 5
= 1804 0
= 1804 2
refl 5049
law 5412
subst 5411 465 96 1692 5413
subst 5410 1672 96 1674 5414
refl 5408
law 5416
subst 5409 5049 96 5415 5417
+ 0 1804
= 1805 5419
refl 5050
law 5421
subst 5420 199 1 1703 5422
subst 5407 5408 1365 5418 5423
subst 5407 1365 96 1659 5424
refl 5405
law 5426
subst 5406 5050 96 5425 5427
+ 0 1805
= 1806 5429
refl 5242
law 5431
subst 5430 481 1 1714 5432
subst 5404 5405 1365 5428 5433
subst 5404 1365 96 1659 5434
refl 5402
law 5436
subst 5403 5242 96 5435 5437
+ 0 1806
= 1807 5439
refl 5243
law 5441
subst 5440 51 1 1725 5442
subst 5401 5402 1365 5438 5443
subst 5401 1365 96 1659 5444
subst 5400 5243 96 5445 5442
mp 5387 5399 5446
= 0 1417
= 1417 0
+ 1 5246
= 1742 5
= 1416 0
+ 8 5245
= 1749 28
= 1415 0
+ 1 5244
= 1753 5
= 1134 0
= 1134 2
refl 5244
law 5460
subst 5459 482 1 1760 5461
subst 5458 857 1 1680 5462
refl 5456
law 5464
subst 5457 5244 1 5463 5465
+ 0 1134
= 1415 5467
refl 5245
law 5469
subst 5468 199 1 1703 5470
subst 5455 5456 857 5466 5471
subst 5455 857 1 1680 5472
refl 5453
law 5474
subst 5454 5245 1 5473 5475
+ 0 1415
= 1416 5477
refl 5246
law 5479
subst 5478 463 8 2407 5480
subst 5452 5453 2383 5476 5481
subst 5452 2383 8 2385 5482
refl 5450
law 5484
subst 5451 5246 8 5483 5485
+ 0 1416
= 1417 5487
refl 5247
law 5489
subst 5488 51 1 1725 5490
subst 5449 5450 2377 5486 5491
subst 5449 2377 8 2378 5492
subst 5448 5247 8 5493 5490
mp 5386 5447 5494
subst 5241 5248 5052 5385 5495
mp 5218 5240 5496
+ 51 4912
+ 464 5244
+ 481 5499
+ 51 5500
+ 5498 5501
+ 4912 5500
= 5503 5054
+ 51 486
+ 51 1412
+ 5505 5506
= 5507 5063
imp 3660 5508
imp 858 5509
= 3661 8
= 3663 882
imp 5511 5512
imp 858 5513
all 5514
= 3669 217
imp 3668 5516
imp 887 5517
all 5518
all 5519
+ 546 96
= 5521 8
+ 629 639
= 5523 217
imp 5522 5524
imp 887 5525
all 5526
all 5527
all 5528
spec 924 4912 925
spec 5529 5500 5530
spec 5520 1 5531
spec 5515 5054 5532
spec 5510 0 5533
mp 858 5534 931
+ 4911 5499
= 5536 5053
+ 51 1135
+ 4952 5538
= 5539 5109
imp 3688 5540
imp 858 5541
= 3689 8
= 3691 882
imp 5543 5544
imp 858 5545
all 5546
= 3697 217
imp 3696 5548
imp 887 5549
all 5550
all 5551
+ 545 96
= 5553 8
+ 699 639
= 5555 217
imp 5554 5556
imp 887 5557
all 5558
all 5559
all 5560
spec 924 4911 925
spec 5561 5499 5562
spec 5552 1 5563
spec 5547 5053 5564
spec 5542 8 5565
mp 858 5566 931
+ 4910 5244
= 5568 4910
+ 55 1134
+ 4986 5570
= 5571 5152
imp 2304 5572
imp 493 5573
= 2305 8
= 3715 532
imp 5575 5576
imp 493 5577
all 5578
= 3719 217
imp 2312 5580
imp 537 5581
all 5582
all 5583
+ 544 96
= 5585 8
+ 745 566
= 5587 217
imp 5586 5588
imp 537 5589
all 5590
all 5591
all 5592
spec 582 4910 595
spec 5593 5244 5594
spec 5584 54 5595
spec 5579 4910 5596
spec 5574 20 5597
mp 493 5598 601
spec 2334 96 2354
mp 858 5600 931
mp 606 5601 674
mp 5569 5599 5602
mp 5537 5567 5603
mp 5504 5535 5604
= 20 5501
= 54 5498
+ 487 0
= 1079 5608
imp 316 5609
imp 2056 5610
spec 4338 5498 4339
spec 5611 5501 5612
= 54 4912
spec 2060 4912 2062
= 54 4911
spec 2066 4911 2072
= 54 4910
spec 2076 4910 2082
spec 2086 54 2092
mp 2094 5620 2105
mp 5618 5619 5621
mp 5616 5617 5622
mp 5614 5615 5623
mp 5607 5613 5624
= 0 1413
= 1413 0
+ 1 5500
= 1664 5
= 1412 0
+ 1 5499
= 1668 5
= 1135 0
+ 20 5244
= 1675 97
refl 5634
law 5636
subst 5635 5244 1 5463 5637
= 1135 5467
refl 5499
law 5640
subst 5639 464 20 1771 5641
subst 5633 5634 1746 5638 5642
subst 5633 1746 20 1748 5643
refl 5631
law 5645
subst 5632 5499 20 5644 5646
+ 0 1135
= 1412 5648
refl 5500
law 5650
subst 5649 481 1 1714 5651
subst 5630 5631 1736 5647 5652
subst 5630 1736 20 1737 5653
refl 5628
law 5655
subst 5629 5500 20 5654 5656
+ 0 1412
= 1413 5658
refl 5501
law 5660
subst 5659 51 1 1725 5661
subst 5627 5628 1736 5657 5662
subst 5627 1736 20 1737 5663
subst 5626 5501 20 5664 5661
mp 5606 5625 5665
subst 4251 5502 5055 5605 5666
subst 1117 2046 5055 5667 4345
mp 5217 5497 5668
subst 5048 5056 4909 5216 5669
mp 5024 5047 5670
+ 481 5245
+ 55 5672
+ 5498 5673
+ 4912 5672
= 5675 4912
+ 55 2192
+ 5505 5677
= 5678 4918
imp 2234 5679
imp 493 5680
= 2235 8
= 2238 532
imp 5682 5683
imp 493 5684
all 5685
= 2245 217
imp 2243 5687
imp 537 5688
all 5689
all 5690
+ 629 566
= 5692 217
imp 5522 5693
imp 537 5694
all 5695
all 5696
all 5697
spec 582 4912 595
spec 5698 5672 5699
spec 5691 54 5700
spec 5686 4912 5701
spec 5681 0 5702
mp 493 5703 601
+ 4911 5245
= 5705 4911
+ 51 1415
+ 4952 5707
= 5708 4952
imp 2273 5709
imp 858 5710
= 2274 8
= 2277 882
imp 5712 5713
imp 858 5714
all 5715
= 2284 217
imp 2282 5717
imp 887 5718
all 5719
all 5720
spec 5561 5245 5562
spec 5721 1 5722
spec 5716 4911 5723
spec 5711 8 5724
mp 858 5725 931
+ 4986 5331
= 5727 4986
imp 2304 5728
imp 858 5729
= 2307 882
imp 5575 5731
imp 858 5732
all 5733
= 2313 217
imp 2312 5735
imp 887 5736
all 5737
all 5738
+ 745 639
= 5740 217
imp 5586 5741
imp 887 5742
all 5743
all 5744
all 5745
spec 924 4910 925
spec 5746 5244 5747
spec 5739 1 5748
spec 5734 4910 5749
spec 5730 20 5750
mp 858 5751 931
mp 5569 5752 5602
mp 5706 5726 5753
mp 5676 5704 5754
= 0 5673
= 2190 5608
imp 88 5757
imp 2056 5758
spec 2050 5498 2506
spec 5759 5673 5760
mp 5607 5761 5624
= 0 2193
= 2193 0
+ 0 5672
= 2386 11
= 2192 0
+ 1 5245
= 2390 5
refl 5768
law 5770
subst 5769 5245 1 5473 5771
= 2192 5477
refl 5672
law 5774
subst 5773 481 1 1714 5775
subst 5767 5768 857 5772 5776
subst 5767 857 1 1680 5777
refl 5765
law 5779
subst 5766 5672 1 5778 5780
+ 0 2192
= 2193 5782
refl 5673
law 5784
subst 5783 55 0 2536 5785
subst 5764 5765 2 5781 5786
subst 5764 2 0 2514 5787
subst 5763 5673 0 5788 5785
mp 5756 5762 5789
subst 2431 5674 4913 5755 5790
subst 822 196 4913 5791 2545
mp 5023 5671 5792
subst 4905 4914 4903 5022 5793
refl 4890
law 5795
subst 4904 4890 4903 5794 5796
+ 55 4908
+ 5798 5498
+ 55 849
+ 5800 5505
= 5801 4920
imp 934 5802
imp 606 5803
+ 55 861
+ 5805 610
= 5806 532
imp 4924 5807
imp 606 5808
all 5809
+ 55 874
+ 5811 619
= 5812 217
imp 944 5813
imp 625 5814
all 5815
all 5816
+ 55 890
+ 5818 639
= 5819 217
imp 4935 5820
imp 625 5821
all 5822
all 5823
all 5824
spec 655 4908 668
spec 5825 4912 5826
spec 5817 54 5827
spec 5810 4902 5828
spec 5804 0 5829
mp 606 5830 674
mp 4916 5831 5021
= 4891 5798
+ 463 849
= 4829 5834
+ 5834 0
= 4898 5836
imp 2057 5837
imp 5835 5838
= 4853 8
+ 4853 54
= 5841 11
imp 2057 5842
imp 5840 5843
all 5844
= 4876 8
+ 4876 20
= 5847 11
imp 187 5848
imp 5846 5849
all 5850
all 5851
spec 194 4891 309
spec 5852 54 5853
spec 5845 5798 5854
spec 5839 5498 5855
= 4829 0
+ 54 4837
+ 54 4828
= 5859 0
+ 464 5049
+ 463 5861
+ 55 5862
+ 5498 5863
+ 4912 5862
= 5865 4908
+ 465 1804
+ 464 5867
+ 486 5868
= 5869 849
+ 55 5868
+ 5505 5871
= 5872 5800
imp 5870 5873
imp 493 5874
+ 466 1812
+ 465 5876
+ 502 5877
= 5878 8
+ 55 5877
+ 610 5880
= 5881 532
imp 5879 5882
imp 493 5883
all 5884
+ 494 1824
+ 466 5886
+ 525 5887
= 5888 8
+ 55 5887
+ 619 5890
= 5891 217
imp 5889 5892
imp 537 5893
all 5894
all 5895
spec 5698 5862 5699
spec 5896 54 5897
spec 5885 4908 5898
spec 5875 0 5899
mp 493 5900 601
+ 4911 5861
= 5902 4907
+ 485 5867
= 5904 848
+ 55 5867
+ 4952 5906
= 5907 4951
imp 5905 5908
imp 493 5909
+ 501 5876
= 5911 8
+ 55 5876
+ 681 5913
= 5914 532
imp 5912 5915
imp 493 5916
all 5917
+ 524 5886
= 5919 8
+ 55 5886
+ 690 5921
= 5922 217
imp 5920 5923
imp 537 5924
all 5925
all 5926
+ 699 566
= 5928 217
imp 5554 5929
imp 537 5930
all 5931
all 5932
all 5933
spec 582 4911 595
spec 5934 5861 5935
spec 5927 54 5936
spec 5918 4907 5937
spec 5910 8 5938
mp 493 5939 601
+ 4910 5049
= 5941 4906
+ 55 1804
+ 4986 5943
= 5944 4985
imp 1956 5945
imp 493 5946
= 1957 8
+ 55 1812
+ 727 5949
= 5950 532
imp 5948 5951
imp 493 5952
all 5953
+ 55 1824
+ 736 5955
= 5956 217
imp 1965 5957
imp 537 5958
all 5959
all 5960
spec 5593 5049 5594
spec 5961 54 5962
spec 5954 4906 5963
spec 5947 20 5964
mp 493 5965 601
spec 2001 96 2022
mp 493 5967 601
mp 606 5968 674
mp 5942 5966 5969
mp 5903 5940 5970
mp 5866 5901 5971
= 4837 5863
= 4828 0
= 5859 5608
imp 5974 5975
imp 2056 5976
= 4852 0
+ 54 4852
= 5979 11
imp 5978 5980
imp 2039 5981
all 5982
spec 2051 4837 2052
spec 5983 5498 5984
spec 5977 5863 5985
mp 5607 5986 5624
+ 463 5499
+ 55 5988
+ 5989 5243
+ 5988 5242
= 5991 5862
+ 1136 1806
= 5993 5868
+ 55 1136
+ 5995 5253
= 5996 5871
imp 5994 5997
imp 606 5998
+ 1148 1814
= 6000 8
+ 55 1148
+ 6002 1875
= 6003 532
imp 6001 6004
imp 606 6005
all 6006
+ 1163 1826
= 6008 8
+ 55 1163
+ 6010 1882
= 6011 217
imp 6009 6012
imp 625 6013
all 6014
all 6015
+ 1179 96
= 6017 8
+ 55 1179
+ 6019 639
= 6020 217
imp 6018 6021
imp 625 6022
all 6023
all 6024
all 6025
spec 655 5988 668
spec 6026 5242 6027
spec 6016 54 6028
spec 6007 5862 6029
spec 5999 0 6030
mp 606 6031 674
+ 5499 5050
= 6033 5861
+ 1135 1805
= 6035 5867
+ 55 1135
+ 6037 5293
= 6038 5906
imp 6036 6039
imp 606 6040
+ 1147 1813
= 6042 8
+ 1264 1917
= 6044 532
imp 6043 6045
imp 606 6046
all 6047
+ 1162 1825
= 6049 8
+ 1272 1924
= 6051 217
imp 6050 6052
imp 625 6053
all 6054
all 6055
+ 1178 96
= 6057 8
+ 1281 639
= 6059 217
imp 6058 6060
imp 625 6061
all 6062
all 6063
all 6064
spec 655 5499 668
spec 6065 5050 6066
spec 6056 54 6067
spec 6048 5861 6068
spec 6041 8 6069
mp 606 6070 674
+ 5244 5049
= 6072 5049
+ 1134 1804
= 6074 1804
+ 5570 5151
= 6076 5943
imp 6075 6077
imp 606 6078
+ 1146 1812
= 6080 8
+ 1309 1959
= 6082 532
imp 6081 6083
imp 606 6084
all 6085
+ 1161 1824
= 6087 8
+ 1317 1966
= 6089 217
imp 6088 6090
imp 625 6091
all 6092
all 6093
+ 1177 96
= 6095 8
+ 1326 639
= 6097 217
imp 6096 6098
imp 625 6099
all 6100
all 6101
all 6102
spec 655 5244 668
spec 6103 5049 6104
spec 6094 54 6105
spec 6086 5049 6106
spec 6079 20 6107
mp 606 6108 674
+ 1350 1997
= 6110 1997
imp 858 6111
imp 493 6112
= 6110 532
imp 1605 6114
imp 493 6115
all 6116
= 6110 217
imp 1605 6118
imp 537 6119
all 6120
all 6121
spec 1373 1 1374
spec 6122 54 6123
spec 6117 1 6124
spec 6113 96 6125
mp 493 6126 601
mp 858 6127 931
mp 6073 6109 6128
mp 6034 6071 6129
mp 5992 6032 6130
= 4836 5989
+ 463 1136
= 4827 6133
+ 6133 0
= 4828 6135
imp 325 6136
imp 6134 6137
= 4851 8
= 4852 11
imp 2034 6140
imp 6139 6141
all 6142
= 4874 8
+ 4874 20
= 6145 11
imp 187 6146
imp 6144 6147
all 6148
all 6149
spec 194 4836 309
spec 6150 96 6151
spec 6143 5989 6152
spec 6138 5243 6153
= 4827 0
+ 51 5988
+ 6156 5673
+ 5988 5672
= 6158 5988
+ 1136 2192
= 6160 1136
+ 51 1136
+ 6162 5677
= 6163 5995
imp 6161 6164
imp 493 6165
+ 1148 2198
= 6167 8
+ 1219 2237
= 6169 532
imp 6168 6170
imp 493 6171
all 6172
+ 1163 2207
= 6174 8
+ 1227 2244
= 6176 217
imp 6175 6177
imp 537 6178
all 6179
all 6180
+ 1236 566
= 6182 217
imp 6018 6183
imp 537 6184
all 6185
all 6186
all 6187
spec 582 5988 595
spec 6188 5672 6189
spec 6181 54 6190
spec 6173 5988 6191
spec 6166 0 6192
mp 493 6193 601
+ 5499 5245
= 6195 5499
+ 6037 5707
= 6197 6037
imp 1528 6198
imp 606 6199
= 1529 8
+ 1264 2276
= 6202 532
imp 6201 6203
imp 606 6204
all 6205
+ 1272 2283
= 6207 217
imp 1538 6208
imp 625 6209
all 6210
all 6211
spec 6065 5245 6066
spec 6212 54 6213
spec 6206 5499 6214
spec 6200 8 6215
mp 606 6216 674
+ 5244 5244
= 6218 5244
+ 5570 5331
= 6220 5570
imp 1571 6221
imp 606 6222
= 1572 8
= 1575 532
imp 6224 6225
imp 606 6226
all 6227
= 1582 217
imp 1580 6229
imp 625 6230
all 6231
all 6232
spec 6103 5244 6104
spec 6233 54 6234
spec 6228 5244 6235
spec 6223 20 6236
mp 606 6237 674
spec 1604 96 1625
mp 858 6239 931
mp 858 6240 931
mp 6219 6238 6241
mp 6196 6217 6242
mp 6159 6194 6243
= 4835 6156
= 4826 1137
+ 1137 0
= 4827 6247
imp 88 6248
imp 6246 6249
= 4850 8
= 4851 11
imp 187 6252
imp 6251 6253
all 6254
= 4873 8
+ 4873 20
= 6257 11
imp 187 6258
imp 6256 6259
all 6260
all 6261
spec 194 4835 309
spec 6262 0 6263
spec 6255 6156 6264
spec 6250 5673 6265
= 4826 0
+ 5247 5501
+ 5246 5500
= 6269 5988
+ 1416 1412
= 6271 1136
+ 5254 5506
= 6273 6162
imp 6272 6274
imp 858 6275
+ 1425 1422
= 6277 8
+ 1487 1486
= 6279 882
imp 6278 6280
imp 858 6281
all 6282
+ 1438 1435
= 6284 8
+ 1495 1494
= 6286 217
imp 6285 6287
imp 887 6288
all 6289
all 6290
+ 1452 96
= 6292 8
+ 1504 639
= 6294 217
imp 6293 6295
imp 887 6296
all 6297
all 6298
all 6299
spec 924 5246 925
spec 6300 5500 6301
spec 6291 1 6302
spec 6283 5988 6303
spec 6276 0 6304
mp 858 6305 931
+ 5245 5499
= 6307 5499
+ 1415 1135
= 6309 1135
+ 5294 5538
= 6311 6037
imp 6310 6312
imp 606 6313
+ 1424 1147
= 6315 8
+ 1532 1531
= 6317 532
imp 6316 6318
imp 606 6319
all 6320
+ 1437 1162
= 6322 8
+ 1540 1539
= 6324 217
imp 6323 6325
imp 625 6326
all 6327
all 6328
+ 1451 96
= 6330 8
+ 1549 639
= 6332 217
imp 6331 6333
imp 625 6334
all 6335
all 6336
all 6337
spec 655 5245 668
spec 6338 5499 6339
spec 6329 54 6340
spec 6321 5499 6341
spec 6314 8 6342
mp 606 6343 674
+ 5331 5570
= 6345 5570
imp 1571 6346
imp 493 6347
+ 1574 1309
= 6349 532
imp 6224 6350
imp 493 6351
all 6352
+ 1581 1317
= 6354 217
imp 1580 6355
imp 537 6356
all 6357
all 6358
+ 1589 566
= 6360 217
imp 6096 6361
imp 537 6362
all 6363
all 6364
all 6365
spec 582 5244 595
spec 6366 5244 6367
spec 6359 54 6368
spec 6353 5244 6369
spec 6348 20 6370
mp 493 6371 601
mp 6219 6372 6241
mp 6308 6344 6373
mp 6270 6306 6374
= 20 1417
+ 1417 0
= 4826 6377
imp 316 6378
imp 6376 6379
= 4850 11
imp 325 6381
imp 186 6382
all 6383
= 111 8
= 117 11
imp 187 6386
imp 6385 6387
all 6388
all 6389
spec 194 8 309
spec 6390 20 6391
spec 6384 5247 6392
spec 6380 5501 6393
mp 5386 6394 5494
mp 5606 6395 5665
subst 6267 6268 6156 6375 6396
mp 6245 6266 6397
mp 5756 6398 5789
subst 6155 6157 5989 6244 6399
mp 6132 6154 6400
mp 5387 6401 5446
subst 5974 5990 5863 6131 6402
mp 5973 5987 6403
subst 5860 5864 5798 5972 6404
spec 197 4837 309
subst 5857 5858 5798 6405 6406
mp 5833 5856 6407
mp 5607 6408 5624
subst 4899 5799 4903 5832 6409
subst 4899 4903 4890 5797 6410
mp 4896 4897 6411
intro 6412
mp 4849 4894 6413
+ 4839 0
= 6415 4827
imp 6416 83
all 6417
imp 6418 83
+ 4856 0
= 6420 4851
imp 6421 83
all 6422
imp 6423 83
+ 4851 8
= 4862 6425
imp 6426 83
all 6427
imp 6428 83
imp 166 6429
imp 6424 6430
+ 5036 0
= 6432 4874
imp 6433 83
all 6434
imp 6435 83
+ 5038 0
+ 4874 8
= 6437 6438
imp 6439 83
all 6440
imp 6441 83
imp 92 6442
imp 6436 6443
all 6444
+ 236 207
+ 6446 264
+ 6447 0
= 6448 96
imp 6449 83
all 6450
imp 6451 83
+ 6447 20
+ 6453 0
= 6454 119
imp 6455 83
all 6456
imp 6457 83
imp 92 6458
imp 6452 6459
all 6460
all 6461
spec 128 4889 309
spec 6462 4836 6463
spec 6445 147 6464
spec 6431 96 6465
= 118 4826
imp 6467 83
all 6468
imp 6469 83
+ 4855 0
= 6471 4850
imp 6472 83
all 6473
imp 6474 83
+ 4850 8
= 6420 6476
imp 6477 83
all 6478
imp 6479 83
imp 4072 6480
imp 6475 6481
+ 5035 0
= 6483 4873
imp 6484 83
all 6485
imp 6486 83
+ 5231 0
+ 4873 8
= 6488 6489
imp 6490 83
all 6491
imp 6492 83
imp 92 6493
imp 6487 6494
all 6495
+ 6446 0
= 6497 96
imp 6498 83
all 6499
imp 6500 83
+ 6446 20
+ 6502 0
= 6503 119
imp 6504 83
all 6505
imp 6506 83
imp 92 6507
imp 6501 6508
all 6509
all 6510
spec 128 119 309
spec 6511 4835 6512
spec 6496 130 6513
spec 6482 0 6514
= 112 20
imp 6516 83
all 6517
imp 6518 83
= 259 96
imp 6520 83
all 6521
imp 6522 83
= 6471 119
imp 6524 83
all 6525
imp 6526 83
imp 105 6527
imp 6523 6528
+ 111 8
= 3999 6530
imp 6531 83
all 6532
imp 6533 83
imp 92 6534
imp 279 6535
all 6536
spec 4022 8 4023
spec 6537 8 6538
spec 6529 20 6539
spec 4031 8 4032
subst 4046 8 96 309 4048
mp 186 6541 6542
mp 6519 6540 6543
mp 4801 6544 309
mp 6470 6515 6545
imp 1117 4072
spec 94 130 309
spec 6547 0 6548
subst 300 0 130 309 4057
mp 828 6549 6550
mp 3875 6546 6551
mp 6419 6466 6552
mp 4823 6553 309
mp 4845 6414 6554
mp 4834 4838 6555
intro 6556
mp 4824 4825 6557
intro 6558
intro 6559
intro 6560
gen 6561
gen 6562
gen 6563
gen 6564
spec 4819 228 6565
spec 4812 206 6566
spec 4796 111 6567
spec 4780 8 6568
mp 250 6569 309
mp 263 6570 309
mp 294 6571 309
mp 305 309 6572
mp 306 4766 6573
intro 6574
= 206 229
= 4008 8
imp 6577 83
all 6578
imp 6579 83
imp 6580 243
imp 4772 6581
imp 6576 6582
= 4773 231
imp 6584 83
all 6585
imp 6586 83
imp 92 6587
imp 4786 6588
imp 334 6589
all 6590
= 4788 96
imp 6592 83
all 6593
imp 6594 83
imp 92 6595
imp 315 6596
imp 344 6597
all 6598
all 6599
= 8 280
imp 92 116
imp 315 6602
imp 6601 6603
all 6604
all 6605
all 6606
= 3871 111
imp 6608 83
all 6609
imp 6610 83
imp 6611 83
spec 4074 96 4075
+ 20 280
+ 6614 8
+ 6615 111
s 6616
+ 6617 0
= 6618 6616
imp 6619 83
all 6620
imp 6621 83
+ 8 130
+ 6623 0
+ 6624 96
spec 143 6625 309
+ 267 8
+ 6627 20
+ 6628 280
+ 6629 0
= 6630 6616
imp 6631 83
all 6632
imp 6633 83
= 6618 6629
imp 6635 83
all 6636
imp 6637 83
+ 96 267
+ 6639 20
+ 6640 207
s 6641
+ 6642 0
+ 322 20
+ 6644 96
+ 6645 267
= 6643 6646
imp 6647 83
all 6648
imp 6649 83
+ 6646 0
= 6651 8
imp 6652 83
all 6653
imp 6654 83
= 6643 8
imp 6656 83
all 6657
imp 6658 83
imp 6655 6659
imp 6650 6660
+ 111 322
+ 6662 96
+ 6663 206
s 6664
+ 6665 0
= 6666 20
imp 6667 83
all 6668
imp 6669 83
= 6666 8
imp 6671 83
all 6672
imp 6673 83
imp 92 6674
imp 6670 6675
all 6676
+ 3871 8
+ 6678 130
s 6625
spec 109 6680 309
spec 6677 6679 6681
spec 6661 6625 6682
+ 6680 1
= 6684 6679
spec 6636 1 309
+ 6617 1
= 6687 0
= 0 6629
= 6629 0
+ 199 4906
+ 463 6691
+ 55 6692
+ 6693 5055
+ 6692 5054
= 6695 4902
+ 464 1139
+ 6697 3426
= 6698 478
+ 55 6697
+ 6700 5063
= 6701 4920
imp 6699 6702
imp 606 6703
+ 465 1150
+ 6705 3433
= 6706 8
+ 55 6705
+ 6708 3488
= 6709 532
imp 6707 6710
imp 606 6711
all 6712
+ 466 1165
+ 6714 3443
= 6715 8
+ 55 6714
+ 6717 3495
= 6718 217
imp 6716 6719
imp 625 6720
all 6721
all 6722
+ 494 1181
+ 6724 96
= 6725 8
+ 55 6724
+ 6727 639
= 6728 217
imp 6726 6729
imp 625 6730
all 6731
all 6732
all 6733
spec 655 6692 668
spec 6734 5054 6735
spec 6723 54 6736
spec 6713 4902 6737
spec 6704 0 6738
mp 606 6739 674
+ 6691 5053
= 6741 4901
+ 55 1139
+ 6743 5109
= 6744 4954
imp 3527 6745
imp 606 6746
= 3528 8
+ 55 1150
+ 6749 3530
= 6750 532
imp 6748 6751
imp 606 6752
all 6753
+ 55 1165
+ 6755 3537
= 6756 217
imp 3536 6757
imp 625 6758
all 6759
all 6760
+ 1181 96
= 6762 8
+ 55 1181
+ 6764 639
= 6765 217
imp 6763 6766
imp 625 6767
all 6768
all 6769
all 6770
spec 655 6691 668
spec 6771 5053 6772
spec 6761 54 6773
spec 6754 4901 6774
spec 6747 8 6775
mp 606 6776 674
+ 51 847
+ 6778 5152
= 6779 4988
imp 1021 6780
imp 493 6781
= 3569 532
imp 4992 6783
imp 493 6784
all 6785
= 3574 217
imp 1030 6787
imp 537 6788
all 6789
all 6790
+ 1327 566
= 6792 217
imp 5003 6793
imp 537 6794
all 6795
all 6796
all 6797
spec 582 4906 595
spec 6798 4910 6799
spec 6791 54 6800
spec 6786 4900 6801
spec 6782 20 6802
mp 493 6803 601
mp 4984 6804 5019
mp 6742 6777 6805
mp 6696 6740 6806
= 6678 6693
+ 463 6697
= 6628 6809
+ 6809 0
= 6629 6811
imp 1117 6812
imp 6810 6813
= 6645 8
= 6646 11
imp 3607 6816
imp 6815 6817
all 6818
+ 264 96
+ 6820 111
= 6821 8
+ 6821 20
= 6823 11
imp 187 6824
imp 6822 6825
all 6826
all 6827
spec 194 6678 309
spec 6828 130 6829
spec 6819 6693 6830
spec 6814 5055 6831
= 6628 0
+ 481 6691
+ 55 6834
+ 6835 5247
+ 6834 5246
= 6837 6692
+ 1140 1416
= 6839 6697
+ 55 1140
+ 6841 5254
= 6842 6700
imp 6840 6843
imp 606 6844
+ 1151 1425
= 6846 8
+ 55 1151
+ 6848 1487
= 6849 532
imp 6847 6850
imp 606 6851
all 6852
+ 1166 1438
= 6854 8
+ 55 1166
+ 6856 1495
= 6857 217
imp 6855 6858
imp 625 6859
all 6860
all 6861
+ 1182 96
= 6863 8
+ 55 1182
+ 6865 639
= 6866 217
imp 6864 6867
imp 625 6868
all 6869
all 6870
all 6871
spec 655 6834 668
spec 6872 5246 6873
spec 6862 54 6874
spec 6853 6692 6875
spec 6845 0 6876
mp 606 6877 674
+ 6691 5245
= 6879 6691
+ 1139 1415
= 6881 1139
+ 51 1139
+ 6883 5294
= 6884 6743
imp 6882 6885
imp 493 6886
+ 1150 1424
= 6888 8
+ 1265 1532
= 6890 532
imp 6889 6891
imp 493 6892
all 6893
+ 1165 1437
= 6895 8
+ 1273 1540
= 6897 217
imp 6896 6898
imp 537 6899
all 6900
all 6901
+ 1282 566
= 6903 217
imp 6763 6904
imp 537 6905
all 6906
all 6907
all 6908
spec 582 6691 595
spec 6909 5245 6910
spec 6902 54 6911
spec 6894 6691 6912
spec 6887 8 6913
mp 493 6914 601
+ 4906 5244
= 6916 4906
+ 847 1134
= 6918 847
+ 6778 5331
= 6920 6778
imp 6919 6921
imp 858 6922
+ 859 1146
= 6924 8
+ 1310 1574
= 6926 882
imp 6925 6927
imp 858 6928
all 6929
+ 872 1161
= 6931 8
+ 1318 1581
= 6933 217
imp 6932 6934
imp 887 6935
all 6936
all 6937
+ 1327 639
= 6939 217
imp 5003 6940
imp 887 6941
all 6942
all 6943
all 6944
spec 924 4906 925
spec 6945 5244 6946
spec 6938 1 6947
spec 6930 4906 6948
spec 6923 20 6949
mp 858 6950 931
+ 1064 1350
= 6952 1064
imp 606 6953
imp 606 6954
= 6952 532
imp 2002 6956
imp 606 6957
all 6958
= 6952 217
imp 2002 6960
imp 625 6961
all 6962
all 6963
spec 1087 1 1088
spec 6964 54 6965
spec 6959 54 6966
spec 6955 96 6967
mp 606 6968 674
mp 606 6969 674
mp 6917 6951 6970
mp 6880 6915 6971
mp 6838 6878 6972
= 3871 6835
+ 463 1140
= 6627 6975
+ 6975 0
= 6628 6977
imp 187 6978
imp 6976 6979
= 6644 8
= 6645 11
imp 316 6982
imp 6981 6983
all 6984
= 6820 8
+ 6820 20
= 6987 11
imp 187 6988
imp 6986 6989
all 6990
all 6991
spec 194 3871 309
spec 6992 8 6993
spec 6985 6835 6994
spec 6980 5247 6995
= 6627 0
+ 51 6834
+ 6998 5673
+ 6834 5672
= 7000 6834
+ 1140 2192
= 7002 1140
+ 51 1140
+ 7004 5677
= 7005 6841
imp 7003 7006
imp 493 7007
+ 1151 2198
= 7009 8
+ 1220 2237
= 7011 532
imp 7010 7012
imp 493 7013
all 7014
+ 1166 2207
= 7016 8
+ 1228 2244
= 7018 217
imp 7017 7019
imp 537 7020
all 7021
all 7022
+ 1237 566
= 7024 217
imp 6864 7025
imp 537 7026
all 7027
all 7028
all 7029
spec 582 6834 595
spec 7030 5672 7031
spec 7023 54 7032
spec 7015 6834 7033
spec 7008 0 7034
mp 493 7035 601
+ 6883 5707
= 7037 6883
imp 6882 7038
imp 858 7039
+ 1265 2276
= 7041 882
imp 6889 7042
imp 858 7043
all 7044
+ 1273 2283
= 7046 217
imp 6896 7047
imp 887 7048
all 7049
all 7050
+ 1282 639
= 7052 217
imp 6763 7053
imp 887 7054
all 7055
all 7056
all 7057
spec 924 6691 925
spec 7058 5245 7059
spec 7051 1 7060
spec 7045 6691 7061
spec 7040 8 7062
mp 858 7063 931
mp 6880 7064 6971
mp 7001 7036 7065
= 280 6998
= 267 1141
+ 1141 0
= 6627 7069
imp 88 7070
imp 7068 7071
= 322 8
= 6644 11
imp 187 7074
imp 7073 7075
all 7076
+ 264 20
= 7078 11
imp 187 7079
imp 3612 7080
all 7081
all 7082
spec 194 280 309
spec 7083 0 7084
spec 7077 6998 7085
spec 7072 5673 7086
+ 5498 5243
+ 4912 5242
= 7089 6834
+ 5505 5253
= 7091 7004
imp 1872 7092
imp 858 7093
= 1873 8
= 1876 882
imp 7095 7096
imp 858 7097
all 7098
= 1883 217
imp 1881 7100
imp 887 7101
all 7102
all 7103
spec 5529 5242 5530
spec 7104 1 7105
spec 7099 6834 7106
spec 7094 0 7107
mp 858 7108 931
+ 4911 5050
= 7110 6691
+ 4952 5293
= 7112 6883
imp 1914 7113
imp 858 7114
= 1915 8
= 1918 882
imp 7116 7117
imp 858 7118
all 7119
= 1925 217
imp 1923 7121
imp 887 7122
all 7123
all 7124
spec 5561 5050 5562
spec 7125 1 7126
spec 7120 6691 7127
spec 7115 8 7128
mp 858 7129 931
+ 4986 5151
= 7131 6778
imp 1956 7132
imp 858 7133
= 1960 882
imp 5948 7135
imp 858 7136
all 7137
= 1967 217
imp 1965 7139
imp 887 7140
all 7141
all 7142
spec 5746 5049 5747
spec 7143 1 7144
spec 7138 4906 7145
spec 7134 20 7146
mp 858 7147 931
mp 5942 7148 5969
mp 7111 7130 7149
mp 7090 7109 7150
= 1801 5608
imp 325 7152
imp 2056 7153
spec 3745 5498 3746
spec 7154 5243 7155
mp 5607 7156 5624
mp 5387 7157 5446
subst 3629 7088 6998 7151 7158
subst 3607 1079 6998 7159 3752
mp 7067 7087 7160
mp 5756 7161 5789
subst 6997 6999 6835 7066 7162
mp 6974 6996 7163
mp 5386 7164 5494
subst 6833 6836 6693 6973 7165
mp 6808 6832 7166
mp 5217 7167 5668
subst 6690 6694 4903 6807 7168
refl 6679
law 7170
subst 6689 6679 4903 7169 7171
+ 51 5672
+ 4903 7173
+ 4902 5672
= 7175 4902
+ 51 2192
+ 4920 7177
= 7178 4920
imp 4423 7179
imp 606 7180
= 4424 8
= 4426 532
imp 7182 7183
imp 606 7184
all 7185
= 4432 217
imp 4431 7187
imp 625 7188
all 7189
all 7190
+ 541 96
= 7192 8
+ 628 639
= 7194 217
imp 7193 7195
imp 625 7196
all 7197
all 7198
all 7199
spec 655 4902 668
spec 7200 5672 7201
spec 7191 54 7202
spec 7186 4902 7203
spec 7181 0 7204
mp 606 7205 674
+ 4901 5245
= 7207 4901
+ 4954 5707
= 7209 4954
imp 3077 7210
imp 606 7211
= 3078 8
= 4450 532
imp 7213 7214
imp 606 7215
all 7216
= 4454 217
imp 3086 7218
imp 625 7219
all 7220
all 7221
+ 540 96
= 7223 8
+ 698 639
= 7225 217
imp 7224 7226
imp 625 7227
all 7228
all 7229
all 7230
spec 655 4901 668
spec 7231 5245 7232
spec 7222 54 7233
spec 7217 4901 7234
spec 7212 8 7235
mp 606 7236 674
+ 4900 5244
= 7238 4900
+ 4988 5331
= 7240 4988
imp 3117 7241
imp 606 7242
= 3118 8
= 3120 532
imp 7244 7245
imp 606 7246
all 7247
= 3126 217
imp 3125 7249
imp 625 7250
all 7251
all 7252
+ 539 96
= 7254 8
+ 744 639
= 7256 217
imp 7255 7257
imp 625 7258
all 7259
all 7260
all 7261
spec 655 4900 668
spec 7262 5244 7263
spec 7253 54 7264
spec 7248 4900 7265
spec 7243 20 7266
mp 606 7267 674
spec 3148 96 3161
mp 606 7269 674
mp 3144 7270 806
mp 7239 7268 7271
mp 7208 7237 7272
mp 7176 7206 7273
= 1 7173
= 6680 4903
= 6617 479
+ 479 0
= 6687 7278
imp 2774 7279
imp 7277 7280
= 6642 8
+ 6642 1
= 7283 11
imp 2774 7284
imp 7282 7285
all 7286
= 6665 8
+ 6665 20
= 7289 11
imp 187 7290
imp 7288 7291
all 7292
all 7293
spec 194 6680 309
spec 7294 1 7295
spec 7287 4903 7296
spec 7281 7173 7297
= 6617 0
+ 54 6625
+ 54 6616
= 7301 0
+ 5498 5798
+ 4912 4908
= 7304 4902
+ 486 849
= 7306 478
+ 5505 5800
= 7308 4920
imp 7307 7309
imp 493 7310
+ 502 861
= 7312 8
+ 610 5805
= 7314 532
imp 7313 7315
imp 493 7316
all 7317
+ 525 874
= 7319 8
+ 619 5811
= 7321 217
imp 7320 7322
imp 537 7323
all 7324
all 7325
spec 5698 4908 5699
spec 7326 54 7327
spec 7318 4902 7328
spec 7311 0 7329
mp 493 7330 601
+ 4911 4907
= 7332 4901
+ 485 848
= 7334 477
+ 4952 4951
= 7336 4954
imp 7335 7337
imp 493 7338
+ 501 860
= 7340 8
+ 681 982
= 7342 532
imp 7341 7343
imp 493 7344
all 7345
+ 524 873
= 7347 8
+ 690 989
= 7349 217
imp 7348 7350
imp 537 7351
all 7352
all 7353
spec 5934 4907 5935
spec 7354 54 7355
spec 7346 4901 7356
spec 7339 8 7357
mp 493 7358 601
+ 4910 4906
= 7360 4900
+ 484 847
= 7362 476
+ 4986 4985
= 7364 4988
imp 7363 7365
imp 493 7366
+ 500 859
= 7368 8
+ 727 1024
= 7370 532
imp 7369 7371
imp 493 7372
all 7373
+ 523 872
= 7375 8
+ 736 1031
= 7377 217
imp 7376 7378
imp 537 7379
all 7380
all 7381
spec 5593 4906 5594
spec 7382 54 7383
spec 7374 4900 7384
spec 7367 20 7385
mp 493 7386 601
+ 771 1064
= 7388 770
imp 1063 7389
imp 493 7390
= 7388 532
imp 1069 7392
imp 493 7393
all 7394
= 7388 217
imp 1069 7396
imp 537 7397
all 7398
all 7399
spec 2018 54 2019
spec 7400 54 7401
spec 7395 467 7402
spec 7391 96 7403
mp 493 7404 601
mp 1063 7405 1102
mp 7361 7387 7406
mp 7333 7359 7407
mp 7305 7331 7408
= 6625 5798
= 6616 0
= 7301 5608
imp 7411 7412
imp 2056 7413
= 6641 0
+ 54 6641
= 7416 11
imp 7415 7417
imp 2039 7418
all 7419
spec 2051 6625 2052
spec 7420 5498 7421
spec 7414 5798 7422
mp 5607 7423 5624
+ 463 5053
+ 55 7425
+ 7426 5243
+ 7425 5242
= 7428 4908
+ 464 3425
+ 7430 1806
= 7431 849
+ 55 7430
+ 7433 5253
= 7434 5800
imp 7432 7435
imp 606 7436
+ 465 3432
+ 7438 1814
= 7439 8
+ 55 7438
+ 7441 1875
= 7442 532
imp 7440 7443
imp 606 7444
all 7445
+ 466 3442
+ 7447 1826
= 7448 8
+ 55 7447
+ 7450 1882
= 7451 217
imp 7449 7452
imp 625 7453
all 7454
all 7455
+ 494 3453
+ 7457 96
= 7458 8
+ 55 7457
+ 7460 639
= 7461 217
imp 7459 7462
imp 625 7463
all 7464
all 7465
all 7466
spec 655 7425 668
spec 7467 5242 7468
spec 7456 54 7469
spec 7446 4908 7470
spec 7437 0 7471
mp 606 7472 674
+ 5053 5050
= 7474 4907
+ 3425 1805
= 7476 848
+ 55 3425
+ 7478 5293
= 7479 4951
imp 7477 7480
imp 606 7481
+ 3432 1813
= 7483 8
+ 55 3432
+ 7485 1917
= 7486 532
imp 7484 7487
imp 606 7488
all 7489
+ 3442 1825
= 7491 8
+ 55 3442
+ 7493 1924
= 7494 217
imp 7492 7495
imp 625 7496
all 7497
all 7498
+ 3453 96
= 7500 8
+ 55 3453
+ 7502 639
= 7503 217
imp 7501 7504
imp 625 7505
all 7506
all 7507
all 7508
spec 655 5053 668
spec 7509 5050 7510
spec 7499 54 7511
spec 7490 4907 7512
spec 7482 8 7513
mp 606 7514 674
+ 5152 5151
= 7516 4985
imp 1956 7517
imp 606 7518
+ 3568 1959
= 7520 532
imp 5948 7521
imp 606 7522
all 7523
+ 3573 1966
= 7525 217
imp 1965 7526
imp 625 7527
all 7528
all 7529
+ 3579 639
= 7531 217
imp 5586 7532
imp 625 7533
all 7534
all 7535
all 7536
spec 655 4910 668
spec 7537 5049 7538
spec 7530 54 7539
spec 7524 4906 7540
spec 7519 20 7541
mp 606 7542 674
mp 5942 7543 5969
mp 7475 7515 7544
mp 7429 7473 7545
= 6624 7426
+ 463 7430
= 6615 7548
+ 7548 0
= 6616 7550
imp 325 7551
imp 7549 7552
= 6640 8
= 6641 11
imp 2034 7555
imp 7554 7556
all 7557
= 6663 8
+ 6663 20
= 7560 11
imp 187 7561
imp 7559 7562
all 7563
all 7564
spec 194 6624 309
spec 7565 96 7566
spec 7558 7426 7567
spec 7553 5243 7568
= 6615 0
+ 51 7425
+ 7571 5673
+ 7425 5672
= 7573 7425
+ 7430 2192
= 7575 7430
+ 51 7430
+ 7577 5677
= 7578 7433
imp 7576 7579
imp 493 7580
+ 7438 2198
= 7582 8
+ 51 7438
+ 7584 2237
= 7585 532
imp 7583 7586
imp 493 7587
all 7588
+ 7447 2207
= 7590 8
+ 51 7447
+ 7592 2244
= 7593 217
imp 7591 7594
imp 537 7595
all 7596
all 7597
+ 51 7457
+ 7599 566
= 7600 217
imp 7459 7601
imp 537 7602
all 7603
all 7604
all 7605
spec 582 7425 595
spec 7606 5672 7607
spec 7598 54 7608
spec 7589 7425 7609
spec 7581 0 7610
mp 493 7611 601
+ 5053 5245
= 7613 5053
+ 3425 1415
= 7615 3425
+ 7478 5707
= 7617 7478
imp 7616 7618
imp 606 7619
+ 3432 1424
= 7621 8
+ 7485 2276
= 7623 532
imp 7622 7624
imp 606 7625
all 7626
+ 3442 1437
= 7628 8
+ 7493 2283
= 7630 217
imp 7629 7631
imp 625 7632
all 7633
all 7634
spec 7509 5245 7510
spec 7635 54 7636
spec 7627 5053 7637
spec 7620 8 7638
mp 606 7639 674
+ 5152 5331
= 7641 5152
imp 2304 7642
imp 606 7643
+ 3568 1574
= 7645 532
imp 5575 7646
imp 606 7647
all 7648
+ 3573 1581
= 7650 217
imp 2312 7651
imp 625 7652
all 7653
all 7654
spec 7537 5244 7538
spec 7655 54 7656
spec 7649 4910 7657
spec 7644 20 7658
mp 606 7659 674
mp 5569 7660 5602
mp 7614 7640 7661
mp 7574 7612 7662
= 6623 7571
+ 481 7430
= 6614 7665
+ 7665 0
= 6615 7667
imp 88 7668
imp 7666 7669
= 6639 8
= 6640 11
imp 187 7672
imp 7671 7673
all 7674
= 6662 8
+ 6662 20
= 7677 11
imp 187 7678
imp 7676 7679
all 7680
all 7681
spec 194 6623 309
spec 7682 0 7683
spec 7675 7571 7684
spec 7670 5673 7685
= 6614 0
+ 5247 5055
+ 5246 5054
= 7689 7425
+ 1416 3426
= 7691 7430
+ 5254 5063
= 7693 7577
imp 7692 7694
imp 858 7695
+ 1425 3433
= 7697 8
+ 1487 3488
= 7699 882
imp 7698 7700
imp 858 7701
all 7702
+ 1438 3443
= 7704 8
+ 1495 3495
= 7706 217
imp 7705 7707
imp 887 7708
all 7709
all 7710
spec 6300 5054 6301
spec 7711 1 7712
spec 7703 7425 7713
spec 7696 0 7714
mp 858 7715 931
+ 5245 5053
= 7717 5053
+ 1415 3425
= 7719 3425
+ 5294 5109
= 7721 7478
imp 7720 7722
imp 606 7723
+ 1424 3432
= 7725 8
+ 1532 3530
= 7727 532
imp 7726 7728
imp 606 7729
all 7730
+ 1437 3442
= 7732 8
+ 1540 3537
= 7734 217
imp 7733 7735
imp 625 7736
all 7737
all 7738
spec 6338 5053 6339
spec 7739 54 7740
spec 7731 5053 7741
spec 7724 8 7742
mp 606 7743 674
+ 5244 4910
= 7745 4910
+ 1134 484
= 7747 484
+ 5331 5152
= 7749 5152
imp 7748 7750
imp 493 7751
+ 1146 500
= 7753 8
+ 1574 3568
= 7755 532
imp 7754 7756
imp 493 7757
all 7758
+ 1161 523
= 7760 8
+ 1581 3573
= 7762 217
imp 7761 7763
imp 537 7764
all 7765
all 7766
spec 6366 4910 6367
spec 7767 54 7768
spec 7759 4910 7769
spec 7752 20 7770
mp 493 7771 601
+ 1350 771
= 7773 771
imp 493 7774
imp 858 7775
= 7773 882
imp 1355 7777
imp 858 7778
all 7779
= 7773 217
imp 1355 7781
imp 887 7782
all 7783
all 7784
spec 1621 54 1622
spec 7785 1 7786
spec 7780 54 7787
spec 7776 96 7788
mp 858 7789 931
mp 493 7790 601
mp 7746 7772 7791
mp 7718 7744 7792
mp 7690 7716 7793
= 6614 6377
imp 1117 7795
imp 6376 7796
= 6639 11
imp 3607 7798
imp 186 7799
all 7800
spec 6390 130 6391
spec 7801 5247 7802
spec 7797 5055 7803
mp 5386 7804 5494
mp 5217 7805 5668
subst 7687 7688 7571 7794 7806
mp 7664 7686 7807
mp 5756 7808 5789
subst 7570 7572 7426 7663 7809
mp 7547 7569 7810
mp 5387 7811 5446
subst 7411 7427 5798 7546 7812
mp 7410 7424 7813
subst 7302 7303 4903 7409 7814
spec 197 6625 309
subst 7299 7300 4903 7815 7816
mp 7276 7298 7817
= 1 5672
spec 3772 5672 3773
= 1 5245
spec 3777 5245 3778
= 1 5244
spec 3782 5244 3783
spec 3787 1 3788
mp 3790 7825 3796
mp 7823 7824 7826
mp 7821 7822 7827
mp 7819 7820 7828
mp 7275 7818 7829
subst 6688 7174 4903 7274 7830
subst 6688 4903 6679 7172 7831
mp 6685 6686 7832
intro 7833
mp 6638 6683 7834
+ 6628 0
= 7836 6615
imp 7837 83
all 7838
imp 7839 83
+ 6645 0
= 7841 6640
imp 7842 83
all 7843
imp 7844 83
+ 6640 8
= 6651 7846
imp 7847 83
all 7848
imp 7849 83
imp 4072 7850
imp 7845 7851
+ 6821 0
= 7853 6663
imp 7854 83
all 7855
imp 7856 83
+ 6823 0
+ 6663 8
= 7858 7859
imp 7860 83
all 7861
imp 7862 83
imp 92 7863
imp 7857 7864
all 7865
+ 244 111
+ 7867 207
+ 7868 0
= 7869 96
imp 7870 83
all 7871
imp 7872 83
+ 7868 20
+ 7874 0
= 7875 119
imp 7876 83
all 7877
imp 7878 83
imp 92 7879
imp 7873 7880
all 7881
all 7882
spec 128 6678 309
spec 7883 6624 7884
spec 7866 130 7885
spec 7852 96 7886
+ 6627 0
= 7888 6614
imp 7889 83
all 7890
imp 7891 83
+ 6644 0
= 7893 6639
imp 7894 83
all 7895
imp 7896 83
+ 6639 8
= 7841 7898
imp 7899 83
all 7900
imp 7901 83
imp 105 7902
imp 7897 7903
+ 6820 0
= 7905 6662
imp 7906 83
all 7907
imp 7908 83
+ 6987 0
+ 6662 8
= 7910 7911
imp 7912 83
all 7913
imp 7914 83
imp 92 7915
imp 7909 7916
all 7917
+ 7867 0
= 7919 96
imp 7920 83
all 7921
imp 7922 83
+ 7867 20
+ 7924 0
= 7925 119
imp 7926 83
all 7927
imp 7928 83
imp 92 7929
imp 7923 7930
all 7931
all 7932
spec 128 3871 309
spec 7933 6623 7934
spec 7918 8 7935
spec 7904 0 7936
= 11 280
imp 7938 83
all 7939
imp 7940 83
= 268 20
imp 7942 83
all 7943
imp 7944 83
= 3916 96
imp 7946 83
all 7947
imp 7948 83
= 7893 119
imp 7950 83
all 7951
imp 7952 83
imp 92 7953
imp 7949 7954
= 3931 111
imp 7956 83
all 7957
imp 7958 83
+ 7078 0
= 7960 6530
imp 7961 83
all 7962
imp 7963 83
imp 92 7964
imp 7959 7965
all 7966
= 252 96
imp 7968 83
all 7969
imp 7970 83
= 4685 119
imp 7972 83
all 7973
imp 7974 83
imp 92 7975
imp 7971 7976
all 7977
all 7978
spec 128 280 309
spec 7979 8 7980
spec 7967 0 7981
spec 7955 130 7982
= 280 8
spec 4721 8 4722
subst 4046 8 280 309 4048
mp 7984 7985 7986
mp 7945 7983 7987
spec 93 130 4737
mp 315 7989 309
mp 7941 7988 7990
mp 7892 7937 7991
mp 92 7992 309
mp 7840 7887 7993
mp 6611 7994 309
mp 6634 7835 7995
mp 6622 6626 7996
intro 7997
mp 6612 6613 7998
intro 7999
intro 8000
intro 8001
gen 8002
gen 8003
gen 8004
gen 8005
spec 6607 236 8006
spec 6600 206 8007
spec 6591 207 8008
spec 6583 96 8009
mp 245 8010 309
mp 265 8011 309
mp 279 8012 309
mp 293 309 8013
mp 294 6575 8014
intro 8015
mp 279 309 309
mp 281 8016 8017
intro 8018
imp 4673 83
= 11 207
imp 8021 83
all 8022
imp 8023 83
imp 8020 8024
spec 184 96 309
spec 8025 207 8026
mp 311 8027 309
mp 279 8019 8028
mp 187 309 8029
intro 8030
= 96 111
= 20 236
imp 8033 317
imp 8032 8034
imp 312 8035
= 111 207
= 8 228
imp 8038 326
imp 8037 8039
imp 321 8040
all 8041
= 20 206
= 8 231
imp 8044 335
imp 8043 8045
imp 332 8046
all 8047
all 8048
imp 4781 335
imp 273 8050
imp 343 8051
all 8052
all 8053
all 8054
= 8 111
imp 8056 335
imp 273 8057
imp 313 8058
all 8059
all 8060
all 8061
all 8062
+ 322 111
+ 8064 20
+ 8065 8
+ 8066 96
s 8067
+ 8068 0
= 8069 8067
imp 8070 83
all 8071
imp 8072 83
+ 267 96
+ 8074 8
+ 8075 0
+ 8076 20
spec 143 8077 309
+ 210 207
+ 8079 130
+ 8080 9
+ 8081 0
= 8082 8067
imp 8083 83
all 8084
imp 8085 83
= 8069 8081
imp 8087 83
all 8088
imp 8089 83
+ 264 207
+ 8091 96
+ 8092 20
+ 8093 111
s 8094
+ 8095 0
+ 415 206
+ 8097 280
+ 8098 130
= 8096 8099
imp 8100 83
all 8101
imp 8102 83
+ 8099 0
= 8104 8
imp 8105 83
all 8106
imp 8107 83
= 8096 8
imp 8109 83
all 8110
imp 8111 83
imp 8108 8112
imp 8103 8113
+ 244 206
+ 8115 111
+ 8116 96
+ 8117 207
s 8118
+ 8119 0
= 8120 20
imp 8121 83
all 8122
imp 8123 83
= 8120 8
imp 8125 83
all 8126
imp 8127 83
imp 92 8128
imp 8124 8129
all 8130
+ 188 111
+ 8132 9
+ 8133 147
s 8077
spec 109 8135 309
spec 8131 8134 8136
spec 8114 8077 8137
+ 8135 1
= 8139 8134
spec 8088 1 309
+ 8068 1
= 8142 0
= 0 8081
= 8081 0
+ 51 5834
+ 8146 488
+ 5834 487
= 8148 479
+ 464 861
+ 8150 503
= 8151 498
+ 51 8150
+ 8153 511
= 8154 2806
imp 8152 8155
imp 493 8156
+ 465 874
+ 8158 526
= 8159 8
+ 51 8158
+ 8161 530
= 8162 532
imp 8160 8163
imp 493 8164
all 8165
+ 466 890
+ 8167 547
= 8168 8
+ 51 8167
+ 8170 551
= 8171 217
imp 8169 8172
imp 537 8173
all 8174
all 8175
+ 494 905
+ 8177 96
= 8178 8
+ 51 8177
+ 8180 566
= 8181 217
imp 8179 8182
imp 537 8183
all 8184
all 8185
all 8186
spec 582 5834 595
spec 8187 487 8188
spec 8176 54 8189
spec 8166 479 8190
spec 8157 0 8191
mp 493 8192 601
= 5806 609
imp 936 8194
imp 606 8195
= 5812 532
imp 944 8197
imp 606 8198
all 8199
+ 5818 629
= 8201 217
imp 953 8202
imp 625 8203
all 8204
all 8205
+ 55 905
+ 8207 639
= 8208 217
imp 963 8209
imp 625 8210
all 8211
all 8212
all 8213
spec 655 849 668
spec 8214 486 8215
spec 8206 54 8216
spec 8200 478 8217
spec 8196 8 8218
mp 606 8219 674
mp 934 8220 1105
mp 8149 8193 8221
= 8133 8146
+ 481 8150
= 8080 8224
+ 8224 0
= 8081 8226
imp 822 8227
imp 8225 8228
= 8098 8
= 8099 11
imp 828 8231
imp 8230 8232
all 8233
+ 208 236
+ 8235 267
= 8236 8
+ 8236 20
= 8238 11
imp 187 8239
imp 8237 8240
all 8241
all 8242
spec 194 8133 309
spec 8243 147 8244
spec 8234 8146 8245
spec 8229 488 8246
= 8080 0
+ 481 5868
+ 51 8249
+ 8250 853
+ 8249 852
= 8252 5834
+ 199 5877
+ 8254 863
= 8255 8150
+ 51 8254
+ 8257 867
= 8258 8153
imp 8256 8259
imp 858 8260
+ 482 5887
+ 8262 876
= 8263 8
+ 51 8262
+ 8265 880
= 8266 882
imp 8264 8267
imp 858 8268
all 8269
+ 517 1837
+ 494 8271
+ 483 8272
+ 8273 892
= 8274 8
+ 51 8273
+ 8276 896
= 8277 217
imp 8275 8278
imp 887 8279
all 8280
all 8281
+ 558 1
+ 538 8283
+ 517 8284
+ 499 8285
+ 8286 96
= 8287 8
+ 51 8286
+ 8289 639
= 8290 217
imp 8288 8291
imp 887 8292
all 8293
all 8294
all 8295
spec 924 8249 925
spec 8296 852 8297
spec 8282 1 8298
spec 8270 5834 8299
spec 8261 0 8300
mp 858 8301 931
+ 5868 486
= 8303 849
+ 5877 502
= 8305 861
+ 51 5877
+ 8307 938
= 8308 5805
imp 8306 8309
imp 493 8310
+ 5887 525
= 8312 8
+ 51 5887
+ 8314 946
= 8315 532
imp 8313 8316
imp 493 8317
all 8318
+ 8272 546
= 8320 8
+ 51 8272
+ 8322 955
= 8323 217
imp 8321 8324
imp 537 8325
all 8326
all 8327
+ 8285 96
= 8329 8
+ 51 8285
+ 8331 566
= 8332 217
imp 8330 8333
imp 537 8334
all 8335
all 8336
all 8337
spec 582 5868 595
spec 8338 486 8339
spec 8328 54 8340
spec 8319 849 8341
spec 8311 8 8342
mp 493 8343 601
+ 5867 485
= 8345 848
+ 5876 501
= 8347 860
+ 5913 681
= 8349 982
imp 8348 8350
imp 606 8351
+ 5886 524
= 8353 8
+ 5921 690
= 8355 532
imp 8354 8356
imp 606 8357
all 8358
+ 8271 545
= 8360 8
+ 55 8271
+ 8362 699
= 8363 217
imp 8361 8364
imp 625 8365
all 8366
all 8367
+ 8284 96
= 8369 8
+ 55 8284
+ 8371 639
= 8372 217
imp 8370 8373
imp 625 8374
all 8375
all 8376
all 8377
spec 655 5867 668
spec 8378 485 8379
spec 8368 54 8380
spec 8359 848 8381
spec 8352 20 8382
mp 606 8383 674
= 5157 859
+ 5949 727
= 8386 1024
imp 8385 8387
imp 606 8388
+ 5955 736
= 8390 532
imp 5165 8391
imp 606 8392
all 8393
+ 1837 544
= 8395 8
+ 55 1837
+ 8397 745
= 8398 217
imp 8396 8399
imp 625 8400
all 8401
all 8402
+ 8283 96
= 8404 8
+ 55 8283
+ 8406 639
= 8407 217
imp 8405 8408
imp 625 8409
all 8410
all 8411
all 8412
spec 655 1804 668
spec 8413 484 8414
spec 8403 54 8415
spec 8394 847 8416
spec 8389 96 8417
mp 606 8418 674
spec 5190 111 5210
mp 606 8420 674
mp 493 8421 601
mp 5150 8419 8422
mp 8346 8384 8423
mp 8304 8344 8424
mp 8253 8302 8425
= 8132 8250
+ 481 8254
= 8079 8428
+ 8428 0
= 8080 8430
imp 828 8431
imp 8429 8432
= 8097 8
= 8098 11
imp 1117 8435
imp 8434 8436
all 8437
= 8235 8
+ 8235 20
= 8440 11
imp 187 8441
imp 8439 8442
all 8443
all 8444
spec 194 8132 309
spec 8445 9 8446
spec 8438 8250 8447
spec 8433 853 8448
= 8079 0
+ 1138 1808
+ 1137 1807
= 8452 8249
+ 1149 1815
= 8454 8254
+ 1155 1819
= 8456 8257
imp 8455 8457
imp 858 8458
+ 1164 1827
= 8460 8
+ 1170 1831
= 8462 882
imp 8461 8463
imp 858 8464
all 8465
+ 1180 1840
= 8467 8
+ 1186 1844
= 8469 217
imp 8468 8470
imp 887 8471
all 8472
all 8473
spec 1208 1807 1209
spec 8474 1 8475
spec 8466 8249 8476
spec 8459 0 8477
mp 858 8478 931
= 6000 5877
+ 1219 1875
= 8481 8307
imp 8480 8482
imp 858 8483
+ 1227 1882
= 8485 882
imp 6009 8486
imp 858 8487
all 8488
+ 1179 1839
= 8490 8
+ 1236 1890
= 8492 217
imp 8491 8493
imp 887 8494
all 8495
all 8496
spec 1253 1806 1254
spec 8497 1 8498
spec 8489 5868 8499
spec 8484 8 8500
mp 858 8501 931
= 6042 5876
= 6044 5913
imp 8503 8504
imp 606 8505
= 6051 532
imp 6050 8507
imp 606 8508
all 8509
+ 1178 1838
= 8511 8
+ 1281 1932
= 8513 217
imp 8512 8514
imp 625 8515
all 8516
all 8517
spec 1298 1805 1299
spec 8518 54 8519
spec 8510 5867 8520
spec 8506 20 8521
mp 606 8522 674
= 6080 1812
= 6082 5949
imp 8524 8525
imp 606 8526
= 6089 532
imp 6088 8528
imp 606 8529
all 8530
+ 1177 1837
= 8532 8
+ 1326 1974
= 8534 217
imp 8533 8535
imp 625 8536
all 8537
all 8538
spec 1343 1804 1344
spec 8539 54 8540
spec 8531 1804 8541
spec 8527 96 8542
mp 606 8543 674
spec 6113 111 6125
mp 493 8545 601
mp 858 8546 931
mp 6075 8544 8547
mp 6036 8523 8548
mp 5994 8502 8549
mp 8453 8479 8550
= 8079 1390
imp 2034 8552
imp 1388 8553
= 8097 11
imp 2040 8555
imp 1394 8556
all 8557
spec 1406 111 1407
spec 8558 1138 8559
spec 8554 1808 8560
mp 1386 8561 1799
mp 2030 8562 2182
subst 8450 8451 8250 8551 8563
mp 8427 8449 8564
mp 1108 8565 2427
subst 8248 8251 8146 8426 8566
mp 8223 8247 8567
mp 818 8568 2546
subst 8145 8147 2800 8222 8569
refl 8134
law 8571
subst 8144 8134 2800 8570 8572
+ 2800 2552
+ 2806 2558
= 8575 2806
imp 4397 8576
imp 606 8577
+ 2813 2570
= 8579 532
imp 4403 8580
imp 606 8581
all 8582
+ 2821 2583
= 8584 217
imp 4410 8585
imp 625 8586
all 8587
all 8588
+ 55 562
+ 8590 639
= 8591 217
imp 564 8592
imp 625 8593
all 8594
all 8595
all 8596
spec 655 479 668
spec 8597 2432 8598
spec 8589 54 8599
spec 8583 479 8600
spec 8578 0 8601
mp 606 8602 674
mp 4395 8603 4471
= 8135 2800
+ 463 498
= 8068 8606
+ 8606 0
= 8142 8608
imp 2774 8609
imp 8607 8610
= 8095 8
+ 8095 1
= 8613 11
imp 2774 8614
imp 8612 8615
all 8616
= 8119 8
+ 8119 20
= 8619 11
imp 187 8620
imp 8618 8621
all 8622
all 8623
spec 194 8135 309
spec 8624 1 8625
spec 8617 2800 8626
spec 8611 2552 8627
= 8068 0
+ 54 8077
+ 54 8067
= 8631 0
+ 55 5834
+ 1803 8633
+ 487 5834
= 8635 479
+ 503 8150
= 8637 498
+ 55 8150
+ 1818 8639
= 8640 2806
imp 8638 8641
imp 493 8642
+ 526 8158
= 8644 8
+ 55 8158
+ 1830 8646
= 8647 532
imp 8645 8648
imp 493 8649
all 8650
+ 547 8167
= 8652 8
+ 55 8167
+ 1843 8654
= 8655 217
imp 8653 8656
imp 537 8657
all 8658
all 8659
spec 2470 5834 2471
spec 8660 54 8661
spec 8651 479 8662
spec 8643 0 8663
mp 493 8664 601
= 7312 497
= 7314 609
imp 8666 8667
imp 493 8668
= 7321 532
imp 7320 8670
imp 493 8671
all 8672
+ 546 890
= 8674 8
+ 629 5818
= 8676 217
imp 8675 8677
imp 537 8678
all 8679
all 8680
spec 2265 849 2266
spec 8681 54 8682
spec 8673 478 8683
spec 8669 8 8684
mp 493 8685 601
= 7340 496
= 7342 680
imp 8687 8688
imp 493 8689
= 7349 532
imp 7348 8691
imp 493 8692
all 8693
+ 545 889
= 8695 8
+ 699 997
= 8697 217
imp 8696 8698
imp 537 8699
all 8700
all 8701
spec 2890 848 2891
spec 8702 54 8703
spec 8694 477 8704
spec 8690 20 8705
mp 493 8706 601
= 7368 495
= 7370 726
imp 8708 8709
imp 493 8710
= 7377 532
imp 7376 8712
imp 493 8713
all 8714
+ 544 888
= 8716 8
+ 745 1039
= 8718 217
imp 8717 8719
imp 537 8720
all 8721
all 8722
spec 2926 847 2927
spec 8723 54 8724
spec 8715 476 8725
spec 8711 96 8726
mp 493 8727 601
spec 7391 111 7403
mp 493 8729 601
mp 1063 8730 1102
mp 7363 8728 8731
mp 7335 8707 8732
mp 7307 8686 8733
mp 8636 8665 8734
= 8077 8633
= 8067 0
= 8631 2035
imp 8737 8738
imp 2033 8739
= 8094 0
+ 54 8094
= 8742 11
imp 8741 8743
imp 2039 8744
all 8745
spec 2051 8077 2052
spec 8746 1803 8747
spec 8740 8633 8748
mp 2031 8749 2110
+ 199 848
+ 463 8751
+ 55 8752
+ 8753 1418
+ 8752 1417
= 8755 5834
+ 482 860
+ 464 8757
+ 8758 1426
= 8759 8150
+ 55 8758
+ 8761 1430
= 8762 8639
imp 8760 8763
imp 606 8764
+ 483 873
+ 465 8766
+ 8767 1439
= 8768 8
+ 55 8767
+ 8770 1443
= 8771 532
imp 8769 8772
imp 606 8773
all 8774
+ 499 889
+ 466 8776
+ 8777 1453
= 8778 8
+ 55 8777
+ 8780 1457
= 8781 217
imp 8779 8782
imp 625 8783
all 8784
all 8785
+ 522 904
+ 494 8787
+ 8788 96
= 8789 8
+ 55 8788
+ 8791 639
= 8792 217
imp 8790 8793
imp 625 8794
all 8795
all 8796
all 8797
spec 655 8752 668
spec 8798 1417 8799
spec 8786 54 8800
spec 8775 5834 8801
spec 8765 0 8802
mp 606 8803 674
+ 8751 1416
= 8805 849
+ 8757 1425
= 8807 861
+ 55 8757
+ 8809 1487
= 8810 5805
imp 8808 8811
imp 606 8812
+ 8766 1438
= 8814 8
+ 55 8766
+ 8816 1495
= 8817 532
imp 8815 8818
imp 606 8819
all 8820
+ 8776 1452
= 8822 8
+ 55 8776
+ 8824 1504
= 8825 217
imp 8823 8826
imp 625 8827
all 8828
all 8829
+ 8787 96
= 8831 8
+ 55 8787
+ 8833 639
= 8834 217
imp 8832 8835
imp 625 8836
all 8837
all 8838
all 8839
spec 655 8751 668
spec 8840 1416 8841
spec 8830 54 8842
spec 8821 849 8843
spec 8813 8 8844
mp 606 8845 674
+ 848 1415
= 8847 848
+ 860 1424
= 8849 860
+ 51 860
+ 8851 1532
= 8852 982
imp 8850 8853
imp 493 8854
+ 873 1437
= 8856 8
+ 51 873
+ 8858 1540
= 8859 532
imp 8857 8860
imp 493 8861
all 8862
+ 889 1451
= 8864 8
+ 51 889
+ 8866 1549
= 8867 217
imp 8865 8868
imp 537 8869
all 8870
all 8871
+ 51 904
+ 8873 566
= 8874 217
imp 1005 8875
imp 537 8876
all 8877
all 8878
all 8879
spec 582 848 595
spec 8880 1415 8881
spec 8872 54 8882
spec 8863 848 8883
spec 8855 20 8884
mp 493 8885 601
= 6924 859
+ 1024 1574
= 8888 1024
imp 8887 8889
imp 606 8890
+ 1031 1581
= 8892 532
imp 6932 8893
imp 606 8894
all 8895
+ 888 1177
= 8897 8
+ 1039 1589
= 8899 217
imp 8898 8900
imp 625 8901
all 8902
all 8903
spec 1055 1134 1056
spec 8904 54 8905
spec 8896 847 8906
spec 8891 96 8907
mp 606 8908 674
spec 6955 111 6967
mp 606 8910 674
mp 606 8911 674
mp 6919 8909 8912
mp 8848 8886 8913
mp 8806 8846 8914
mp 8756 8804 8915
= 8076 8753
+ 463 8758
= 8066 8918
+ 8918 0
= 8067 8920
imp 316 8921
imp 8919 8922
= 8093 8
= 8094 11
imp 325 8925
imp 8924 8926
all 8927
= 8117 8
+ 8117 20
= 8930 11
imp 187 8931
imp 8929 8932
all 8933
all 8934
spec 194 8076 309
spec 8935 20 8936
spec 8928 8753 8937
spec 8923 1418 8938
= 8066 0
+ 51 8752
+ 8941 2433
+ 8752 2432
= 8943 8752
+ 8758 2437
= 8945 8758
+ 51 8758
+ 8947 2440
= 8948 8761
imp 8946 8949
imp 493 8950
+ 8767 2445
= 8952 8
+ 51 8767
+ 8954 2448
= 8955 532
imp 8953 8956
imp 493 8957
all 8958
+ 8777 2454
= 8960 8
+ 51 8777
+ 8962 2457
= 8963 217
imp 8961 8964
imp 537 8965
all 8966
all 8967
+ 51 8788
+ 8969 566
= 8970 217
imp 8790 8971
imp 537 8972
all 8973
all 8974
all 8975
spec 582 8752 595
spec 8976 2432 8977
spec 8968 54 8978
spec 8959 8752 8979
spec 8951 0 8980
mp 493 8981 601
+ 8751 2192
= 8983 8751
+ 8757 2198
= 8985 8757
+ 8809 2477
= 8987 8809
imp 8986 8988
imp 606 8989
+ 8766 2207
= 8991 8
+ 8816 2482
= 8993 532
imp 8992 8994
imp 606 8995
all 8996
+ 8776 2217
= 8998 8
+ 8824 2488
= 9000 217
imp 8999 9001
imp 625 9002
all 9003
all 9004
spec 8840 2192 8841
spec 9005 54 9006
spec 8997 8751 9007
spec 8990 8 9008
mp 606 9009 674
+ 8851 2276
= 9011 8851
imp 8850 9012
imp 858 9013
+ 8858 2283
= 9015 882
imp 8857 9016
imp 858 9017
all 9018
+ 8866 2291
= 9020 217
imp 8865 9021
imp 887 9022
all 9023
all 9024
+ 8873 639
= 9026 217
imp 1005 9027
imp 887 9028
all 9029
all 9030
all 9031
spec 924 848 925
spec 9032 1415 9033
spec 9025 1 9034
spec 9019 848 9035
spec 9014 20 9036
mp 858 9037 931
mp 8848 9038 8913
mp 8984 9010 9039
mp 8944 8982 9040
= 8075 8941
+ 481 8758
= 8065 9043
+ 9043 0
= 8066 9045
imp 88 9046
imp 9044 9047
= 8092 8
= 8093 11
imp 187 9050
imp 9049 9051
all 9052
= 8116 8
+ 8116 20
= 9055 11
imp 187 9056
imp 9054 9057
all 9058
all 9059
spec 194 8075 309
spec 9060 0 9061
spec 9053 8941 9062
spec 9048 2433 9063
= 8065 0
+ 481 8751
+ 51 9066
+ 9067 2194
+ 9066 2193
= 9069 8752
+ 199 8757
+ 9071 2199
= 9072 8758
+ 51 9071
+ 9074 2202
= 9075 8947
imp 9073 9076
imp 858 9077
+ 482 8766
+ 9079 2208
= 9080 8
+ 51 9079
+ 9082 2211
= 9083 882
imp 9081 9084
imp 858 9085
all 9086
+ 483 8776
+ 9088 2218
= 9089 8
+ 51 9088
+ 9091 2221
= 9092 217
imp 9090 9093
imp 887 9094
all 9095
all 9096
+ 499 8787
+ 9098 96
= 9099 8
+ 51 9098
+ 9101 639
= 9102 217
imp 9100 9103
imp 887 9104
all 9105
all 9106
all 9107
spec 924 9066 925
spec 9108 2193 9109
spec 9097 1 9110
spec 9087 8752 9111
spec 9078 0 9112
mp 858 9113 931
+ 51 8757
+ 9115 2237
= 9116 8809
imp 8986 9117
imp 493 9118
+ 51 8766
+ 9120 2244
= 9121 532
imp 8992 9122
imp 493 9123
all 9124
+ 51 8776
+ 9126 2252
= 9127 217
imp 8999 9128
imp 537 9129
all 9130
all 9131
+ 51 8787
+ 9133 566
= 9134 217
imp 8832 9135
imp 537 9136
all 9137
all 9138
all 9139
spec 582 8751 595
spec 9140 2192 9141
spec 9132 54 9142
spec 9125 8751 9143
spec 9119 8 9144
mp 493 9145 601
mp 8984 9146 9039
mp 9070 9114 9147
= 8074 9067
+ 481 9071
= 8064 9150
+ 9150 0
= 8065 9152
imp 187 9153
imp 9151 9154
= 8091 8
= 8092 11
imp 316 9157
imp 9156 9158
all 9159
= 8115 8
+ 8115 20
= 9162 11
imp 187 9163
imp 9161 9164
all 9165
all 9166
spec 194 8074 309
spec 9167 8 9168
spec 9160 9067 9169
spec 9155 2194 9170
= 8064 0
+ 1142 1414
+ 1141 1413
= 9174 9066
+ 1152 1423
= 9176 9071
+ 1156 1429
= 9178 9074
imp 9177 9179
imp 858 9180
+ 1167 1436
= 9182 8
+ 1171 1442
= 9184 882
imp 9183 9185
imp 858 9186
all 9187
+ 1183 1450
= 9189 8
+ 1187 1456
= 9191 217
imp 9190 9192
imp 887 9193
all 9194
all 9195
spec 3477 1413 3478
spec 9196 1 9197
spec 9188 9066 9198
spec 9181 0 9199
mp 858 9200 931
+ 1140 1412
= 9202 8751
+ 1151 1422
= 9204 8757
+ 1220 1486
= 9206 9115
imp 9205 9207
imp 858 9208
+ 1166 1435
= 9210 8
+ 1228 1494
= 9212 882
imp 9211 9213
imp 858 9214
all 9215
+ 1182 1449
= 9217 8
+ 1237 1503
= 9219 217
imp 9218 9220
imp 887 9221
all 9222
all 9223
spec 3519 1412 3520
spec 9224 1 9225
spec 9216 8751 9226
spec 9209 8 9227
mp 858 9228 931
+ 1139 1135
= 9230 848
+ 1150 1147
= 9232 860
+ 1265 1531
= 9234 8851
imp 9233 9235
imp 858 9236
+ 1165 1162
= 9238 8
+ 1273 1539
= 9240 882
imp 9239 9241
imp 858 9242
all 9243
+ 1181 1178
= 9245 8
+ 1282 1548
= 9247 217
imp 9246 9248
imp 887 9249
all 9250
all 9251
spec 3561 1135 3562
spec 9252 1 9253
spec 9244 848 9254
spec 9237 20 9255
mp 858 9256 931
+ 1310 1309
= 9258 1024
imp 8887 9259
imp 493 9260
+ 1318 1317
= 9262 532
imp 6932 9263
imp 493 9264
all 9265
+ 1327 1326
= 9267 217
imp 8898 9268
imp 537 9269
all 9270
all 9271
spec 3593 1134 3594
spec 9272 54 9273
spec 9266 847 9274
spec 9261 96 9275
mp 493 9276 601
mp 6919 9277 8912
mp 9231 9257 9278
mp 9203 9229 9279
mp 9175 9201 9280
= 8064 3608
imp 325 9282
imp 3606 9283
= 8091 11
imp 2034 9285
imp 3612 9286
all 9287
spec 3623 96 3624
spec 9288 1142 9289
spec 9284 1414 9290
mp 1385 9291 2186
mp 1634 9292 1731
subst 9172 9173 9067 9281 9293
mp 9149 9171 9294
mp 2362 9295 2423
subst 9065 9068 8941 9148 9296
mp 9042 9064 9297
mp 2502 9298 2542
subst 8940 8942 8753 9041 9299
mp 8917 8939 9300
mp 1633 9301 1797
subst 8737 8754 8633 8916 9302
mp 8736 8750 9303
subst 8632 8634 2800 8735 9304
spec 197 8077 309
subst 8629 8630 2800 9305 9306
mp 8605 8628 9307
mp 2770 9308 3801
subst 8143 8574 2800 8604 9309
subst 8143 2800 8134 8573 9310
mp 8140 8141 9311
intro 9312
mp 8090 8138 9313
+ 8080 0
= 9315 8066
imp 9316 83
all 9317
imp 9318 83
+ 8098 0
= 9320 8093
imp 9321 83
all 9322
imp 9323 83
+ 8093 8
= 8104 9325
imp 9326 83
all 9327
imp 9328 83
imp 166 9329
imp 9324 9330
+ 8236 0
= 9332 8117
imp 9333 83
all 9334
imp 9335 83
+ 8238 0
+ 8117 8
= 9337 9338
imp 9339 83
all 9340
imp 9341 83
imp 92 9342
imp 9336 9343
all 9344
+ 3839 228
+ 9346 322
+ 9347 0
= 9348 96
imp 9349 83
all 9350
imp 9351 83
+ 9347 20
+ 9353 0
= 9354 119
imp 9355 83
all 9356
imp 9357 83
imp 92 9358
imp 9352 9359
all 9360
all 9361
spec 128 8133 309
spec 9362 8076 9363
spec 9345 147 9364
spec 9331 20 9365
+ 8079 0
= 9367 8065
imp 9368 83
all 9369
imp 9370 83
+ 8097 0
= 9372 8092
imp 9373 83
all 9374
imp 9375 83
+ 8092 8
= 9320 9377
imp 9378 83
all 9379
imp 9380 83
imp 3875 9381
imp 9376 9382
+ 8235 0
= 9384 8116
imp 9385 83
all 9386
imp 9387 83
+ 8440 0
+ 8116 8
= 9389 9390
imp 9391 83
all 9392
imp 9393 83
imp 92 9394
imp 9388 9395
all 9396
+ 9346 0
= 9398 96
imp 9399 83
all 9400
imp 9401 83
+ 9346 20
+ 9403 0
= 9404 119
imp 9405 83
all 9406
imp 9407 83
imp 92 9408
imp 9402 9409
all 9410
all 9411
spec 128 8132 309
spec 9412 8075 9413
spec 9397 9 9414
spec 9383 0 9415
= 259 20
imp 9417 83
all 9418
imp 9419 83
= 3921 8064
imp 9421 83
all 9422
imp 9423 83
= 3926 8091
imp 9425 83
all 9426
imp 9427 83
= 275 8
imp 9429 83
all 9430
imp 9431 83
+ 8091 8
= 9372 9433
imp 9434 83
all 9435
imp 9436 83
imp 9432 9437
imp 9428 9438
= 3943 8115
imp 9440 83
all 9441
imp 9442 83
+ 8115 8
= 3948 9444
imp 9445 83
all 9446
imp 9447 83
imp 92 9448
imp 9443 9449
all 9450
spec 3971 8074 3972
spec 9451 111 9452
spec 9439 8 9453
= 97 111
imp 9455 83
all 9456
imp 9457 83
spec 3994 96 4025
mp 3983 9459 4034
spec 4036 96 4037
mp 273 9461 309
mp 9458 9460 9462
mp 9424 9454 9463
imp 2034 9432
spec 94 111 309
spec 9465 8 9466
subst 4046 8 111 309 4048
mp 6385 9467 9468
mp 9420 9464 9469
mp 9371 9416 9470
mp 166 9471 4059
mp 9319 9366 9472
mp 378 9473 309
mp 8086 9314 9474
mp 8073 8078 9475
intro 9476
mp 379 381 9477
mp 105 374 9478
+ 8080 8
s 9480
+ 9481 0
= 9482 9480
imp 9483 83
all 9484
imp 9485 83
+ 8133 0
spec 143 9487 309
+ 8066 280
+ 9489 0
= 9490 9480
imp 9491 83
all 9492
imp 9493 83
= 9482 9489
imp 9495 83
all 9496
imp 9497 83
+ 8098 20
s 9499
+ 9500 0
+ 8093 267
= 9501 9502
imp 9503 83
all 9504
imp 9505 83
+ 9502 0
= 9507 8
imp 9508 83
all 9509
imp 9510 83
= 9501 8
imp 9512 83
all 9513
imp 9514 83
imp 9511 9515
imp 9506 9516
+ 8236 96
s 9518
+ 9519 0
= 9520 20
imp 9521 83
all 9522
imp 9523 83
= 9520 8
imp 9525 83
all 9526
imp 9527 83
imp 92 9528
imp 9524 9529
all 9530
+ 8076 130
s 9487
spec 109 9533 309
spec 9531 9532 9534
spec 9517 9487 9535
+ 9533 1
= 9537 9532
spec 9496 1 309
+ 9481 1
= 9540 0
= 0 9489
= 9489 0
+ 8753 4143
+ 8752 4142
= 9545 479
+ 8758 4148
= 9547 498
+ 8761 4151
= 9549 2806
imp 9548 9550
imp 606 9551
+ 8767 4157
= 9553 8
+ 8770 4160
= 9555 532
imp 9554 9556
imp 606 9557
all 9558
+ 8777 4167
= 9560 8
+ 8780 4170
= 9562 217
imp 9561 9563
imp 625 9564
all 9565
all 9566
spec 8798 4142 8799
spec 9567 54 9568
spec 9559 479 9569
spec 9552 0 9570
mp 606 9571 674
+ 8751 4141
= 9573 478
+ 8757 4147
= 9575 497
+ 8809 4186
= 9577 609
imp 9576 9578
imp 606 9579
+ 8766 4156
= 9581 8
+ 8816 4193
= 9583 532
imp 9582 9584
imp 606 9585
all 9586
+ 8776 4166
= 9588 8
+ 8824 4201
= 9590 217
imp 9589 9591
imp 625 9592
all 9593
all 9594
spec 8840 4141 8841
spec 9595 54 9596
spec 9587 478 9597
spec 9580 8 9598
mp 606 9599 674
+ 8851 4213
= 9601 680
imp 981 9602
imp 493 9603
+ 8858 4218
= 9605 532
imp 988 9606
imp 493 9607
all 9608
+ 8866 4224
= 9610 217
imp 996 9611
imp 537 9612
all 9613
all 9614
spec 8880 485 8881
spec 9615 54 9616
spec 9609 477 9617
spec 9604 20 9618
mp 493 9619 601
mp 979 9620 1104
mp 9574 9600 9621
mp 9546 9572 9622
= 9489 8920
imp 1117 9624
imp 8919 9625
= 9502 11
imp 3607 9627
imp 8924 9628
all 9629
spec 8935 130 8936
spec 9630 8753 9631
spec 9626 4143 9632
mp 8917 9633 9300
mp 4239 9634 4346
subst 9543 9544 2800 9623 9635
refl 9532
law 9637
subst 9542 9532 2800 9636 9638
= 9533 2800
= 9481 8606
= 9540 8608
imp 2774 9642
imp 9641 9643
= 9500 8
+ 9500 1
= 9646 11
imp 2774 9647
imp 9645 9648
all 9649
= 9519 8
+ 9519 20
= 9652 11
imp 187 9653
imp 9651 9654
all 9655
all 9656
spec 194 9533 309
spec 9657 1 9658
spec 9650 2800 9659
spec 9644 2552 9660
= 9481 0
+ 54 9487
+ 54 9480
= 9664 0
= 9487 8633
= 9480 0
= 9664 2035
imp 9667 9668
imp 2033 9669
= 9499 0
+ 54 9499
= 9672 11
imp 9671 9673
imp 2039 9674
all 9675
spec 2051 9487 2052
spec 9676 1803 9677
spec 9670 8633 9678
mp 2031 9679 2110
+ 8146 2433
+ 5834 2432
= 9682 5834
+ 8150 2437
= 9684 8150
+ 8153 2440
= 9686 8639
imp 9685 9687
imp 493 9688
+ 8158 2445
= 9690 8
+ 8161 2448
= 9692 532
imp 9691 9693
imp 493 9694
all 9695
+ 8167 2454
= 9697 8
+ 8170 2457
= 9699 217
imp 9698 9700
imp 537 9701
all 9702
all 9703
spec 8187 2432 8188
spec 9704 54 9705
spec 9696 5834 9706
spec 9689 0 9707
mp 493 9708 601
+ 849 2192
= 9710 849
+ 861 2198
= 9712 861
+ 5805 2477
= 9714 5805
imp 9713 9715
imp 606 9716
+ 874 2207
= 9718 8
+ 5811 2482
= 9720 532
imp 9719 9721
imp 606 9722
all 9723
+ 890 2217
= 9725 8
+ 5818 2488
= 9727 217
imp 9726 9728
imp 625 9729
all 9730
all 9731
spec 8214 2192 8215
spec 9732 54 9733
spec 9724 849 9734
spec 9717 8 9735
mp 606 9736 674
+ 982 2276
= 9738 982
imp 8850 9739
imp 606 9740
+ 989 2283
= 9742 532
imp 8857 9743
imp 606 9744
all 9745
+ 997 2291
= 9747 217
imp 8865 9748
imp 625 9749
all 9750
all 9751
spec 1013 1415 1014
spec 9752 54 9753
spec 9746 848 9754
spec 9741 20 9755
mp 606 9756 674
mp 8848 9757 8913
mp 9711 9737 9758
mp 9683 9709 9759
= 9480 8226
imp 88 9761
imp 8225 9762
= 9499 11
imp 187 9764
imp 8230 9765
all 9766
spec 8243 0 8244
spec 9767 8146 9768
spec 9763 2433 9769
mp 8223 9770 8567
mp 2502 9771 2542
subst 9667 9681 8633 9760 9772
mp 9666 9680 9773
subst 9665 8634 2800 8735 9774
spec 197 9487 309
subst 9662 9663 2800 9775 9776
mp 9640 9661 9777
mp 2770 9778 3801
subst 9541 8574 2800 8604 9779
subst 9541 2800 9532 9639 9780
mp 9538 9539 9781
intro 9782
mp 9498 9536 9783
+ 8066 0
= 9785 8080
imp 9786 83
all 9787
imp 9788 83
+ 8093 0
= 9790 8098
imp 9791 83
all 9792
imp 9793 83
+ 8098 8
= 9507 9795
imp 9796 83
all 9797
imp 9798 83
imp 4072 9799
imp 9794 9800
+ 8117 0
= 9802 8236
imp 9803 83
all 9804
imp 9805 83
+ 8930 0
+ 8236 8
= 9807 9808
imp 9809 83
all 9810
imp 9811 83
imp 92 9812
imp 9806 9813
all 9814
+ 229 236
+ 9816 207
+ 9817 111
+ 9818 0
= 9819 96
imp 9820 83
all 9821
imp 9822 83
+ 9818 20
+ 9824 0
= 9825 119
imp 9826 83
all 9827
imp 9828 83
imp 92 9829
imp 9823 9830
all 9831
all 9832
spec 128 8076 309
spec 9833 8133 9834
spec 9815 130 9835
spec 9801 0 9836
+ 8065 0
= 9838 8079
imp 9839 83
all 9840
imp 9841 83
+ 8092 0
= 9843 8097
imp 9844 83
all 9845
imp 9846 83
+ 8097 8
= 9790 9848
imp 9849 83
all 9850
imp 9851 83
imp 92 9852
imp 9847 9853
+ 8116 0
= 9855 8235
imp 9856 83
all 9857
imp 9858 83
+ 9055 0
+ 8235 8
= 9860 9861
imp 9862 83
all 9863
imp 9864 83
imp 92 9865
imp 9859 9866
all 9867
+ 9817 0
= 9869 96
imp 9870 83
all 9871
imp 9872 83
+ 9817 20
+ 9874 0
= 9875 119
imp 9876 83
all 9877
imp 9878 83
imp 92 9879
imp 9873 9880
all 9881
all 9882
spec 128 8075 309
spec 9883 8132 9884
spec 9868 0 9885
spec 9854 9 9886
= 28 207
imp 9888 83
all 9889
imp 9890 83
+ 8064 0
= 9892 210
imp 9893 83
all 9894
imp 9895 83
+ 8091 0
= 9897 415
imp 9898 83
all 9899
imp 9900 83
= 9843 4618
imp 9902 83
all 9903
imp 9904 83
imp 105 9905
imp 9901 9906
+ 8115 0
= 9908 208
imp 9909 83
all 9910
imp 9911 83
+ 9162 0
= 9913 4631
imp 9914 83
all 9915
imp 9916 83
imp 92 9917
imp 9912 9918
all 9919
+ 9816 0
= 9921 96
imp 9922 83
all 9923
imp 9924 83
+ 9816 20
+ 9926 0
= 9927 119
imp 9928 83
all 9929
imp 9930 83
imp 92 9931
imp 9925 9932
all 9933
all 9934
spec 128 8074 309
spec 9935 188 9936
spec 9920 8 9937
spec 9907 111 9938
= 9897 4674
imp 9940 83
all 9941
imp 9942 83
imp 4030 9943
imp 4669 9944
spec 4693 96 4709
spec 9945 20 9946
mp 4665 9947 4718
= 96 20
spec 4031 20 4032
subst 4724 20 96 309 4726
mp 9949 9950 9951
mp 116 9948 9952
mp 9896 9939 9953
spec 4731 111 4732
mp 8056 9955 309
mp 9891 9954 9956
mp 9842 9887 9957
mp 4553 9958 4739
mp 9789 9837 9959
mp 3875 9960 309
mp 9494 9784 9961
mp 9486 9488 9962
intro 9963
mp 4068 4076 9964
mp 362 9479 9965
intro 9966
intro 9967
intro 9968
intro 9969
gen 9970
gen 9971
gen 9972
gen 9973
gen 9974
spec 8063 206 9975
spec 8055 96 9976
spec 8049 20 9977
spec 8042 8 9978
spec 8036 0 9979
mp 265 9980 309
mp 273 9981 309
mp 287 9982 309
mp 306 9983 309
intro 9984
= 0 236
imp 9986 4777
imp 4771 9987
imp 4767 9988
= 0 228
imp 9990 4792
imp 4785 9991
imp 4781 9992
all 9993
imp 4046 4807
imp 4801 9995
imp 4797 9996
all 9997
all 9998
imp 4046 366
imp 4801 10000
imp 4813 10001
all 10002
all 10003
all 10004
+ 117 96
+ 10006 9
+ 10007 0
= 10008 4828
imp 10009 83
all 10010
imp 10011 83
= 4830 10007
imp 10013 83
all 10014
imp 10015 83
+ 4855 111
+ 10017 130
= 4854 10018
imp 10019 83
all 10020
imp 10021 83
+ 10018 0
= 10023 8
imp 10024 83
all 10025
imp 10026 83
imp 10027 4870
imp 10022 10028
+ 119 20
+ 10030 147
spec 4888 10031 4892
spec 10029 4837 10032
+ 4891 1
= 10034 10031
spec 10014 1 309
+ 4829 1
= 10037 0
= 0 10007
= 10007 0
+ 51 5862
+ 10041 4913
+ 5862 4912
= 10043 4908
+ 51 5868
+ 10045 4918
= 10046 5800
imp 8304 10047
imp 493 10048
= 8305 8
= 8308 532
imp 10050 10051
imp 493 10052
all 10053
= 8315 217
imp 8313 10055
imp 537 10056
all 10057
all 10058
+ 8272 96
= 10060 8
+ 8322 566
= 10062 217
imp 10061 10063
imp 537 10064
all 10065
all 10066
all 10067
spec 582 5862 595
spec 10068 4912 10069
spec 10059 54 10070
spec 10054 4908 10071
spec 10049 0 10072
mp 493 10073 601
+ 5861 4911
= 10075 4907
+ 5906 4952
= 10077 4951
imp 8346 10078
imp 606 10079
= 8347 8
= 8349 532
imp 10081 10082
imp 606 10083
all 10084
= 8355 217
imp 8354 10086
imp 625 10087
all 10088
all 10089
+ 8271 96
= 10091 8
+ 8362 639
= 10093 217
imp 10092 10094
imp 625 10095
all 10096
all 10097
all 10098
spec 655 5861 668
spec 10099 4911 10100
spec 10090 54 10101
spec 10085 4907 10102
spec 10080 8 10103
mp 606 10104 674
+ 5943 4986
= 10106 4985
imp 5150 10107
imp 606 10108
= 8386 532
imp 5158 10110
imp 606 10111
all 10112
= 8390 217
imp 5165 10114
imp 625 10115
all 10116
all 10117
+ 8397 639
= 10119 217
imp 5173 10120
imp 625 10121
all 10122
all 10123
all 10124
spec 655 5049 668
spec 10125 4910 10126
spec 10118 54 10127
spec 10113 4906 10128
spec 10109 20 10129
mp 606 10130 674
mp 5148 10131 5213
mp 10076 10105 10132
mp 10044 10074 10133
= 10030 10041
= 10006 8249
+ 8249 0
= 10007 10137
imp 822 10138
imp 10136 10139
= 10017 8
= 10018 11
imp 828 10142
imp 10141 10143
all 10144
+ 5035 207
= 10146 8
+ 10146 20
= 10148 11
imp 187 10149
imp 10147 10150
all 10151
all 10152
spec 194 10030 309
spec 10153 147 10154
spec 10145 10041 10155
spec 10140 4913 10156
= 10006 0
+ 5052 5501
+ 5051 5500
= 10160 5862
+ 5059 1412
= 10162 5868
+ 5062 5506
= 10164 10045
imp 10163 10165
imp 858 10166
+ 5068 1422
= 10168 8
+ 5071 1486
= 10170 882
imp 10169 10171
imp 858 10172
all 10173
+ 5077 1435
= 10175 8
+ 5080 1494
= 10177 217
imp 10176 10178
imp 887 10179
all 10180
all 10181
spec 5097 5500 5098
spec 10182 1 10183
spec 10174 5862 10184
spec 10167 0 10185
mp 858 10186 931
+ 5050 5499
= 10188 5861
+ 1805 1135
= 10190 5867
+ 5108 5538
= 10192 5906
imp 10191 10193
imp 606 10194
+ 1813 1147
= 10196 8
+ 5116 1531
= 10198 532
imp 10197 10199
imp 606 10200
all 10201
+ 1825 1162
= 10203 8
+ 5124 1539
= 10205 217
imp 10204 10206
imp 625 10207
all 10208
all 10209
spec 5140 5499 5141
spec 10210 54 10211
spec 10202 5861 10212
spec 10195 8 10213
mp 606 10214 674
+ 5151 5570
= 10216 5943
imp 5330 10217
imp 493 10218
+ 1959 1309
= 10220 532
imp 5337 10221
imp 493 10222
all 10223
+ 1966 1317
= 10225 217
imp 5344 10226
imp 537 10227
all 10228
all 10229
spec 5180 5244 5181
spec 10230 54 10231
spec 10224 5049 10232
spec 10219 20 10233
mp 493 10234 601
mp 5328 10235 5382
mp 10189 10215 10236
mp 10161 10187 10237
= 10006 5221
imp 316 10239
imp 5220 10240
= 10017 11
imp 325 10242
imp 5225 10243
all 10244
spec 5236 20 5237
spec 10245 5052 10246
spec 10241 5501 10247
mp 5218 10248 5496
mp 5606 10249 5665
subst 10158 10159 10041 10238 10250
mp 10135 10157 10251
mp 5023 10252 5792
subst 10040 10042 5798 10134 10253
refl 10031
law 10255
subst 10039 10031 5798 10254 10256
+ 5798 7173
+ 4908 5672
= 10259 4908
+ 5800 7177
= 10261 5800
imp 9711 10262
imp 606 10263
= 9712 8
= 9714 532
imp 10265 10266
imp 606 10267
all 10268
= 9720 217
imp 9719 10270
imp 625 10271
all 10272
all 10273
spec 5825 5672 5826
spec 10274 54 10275
spec 10269 4908 10276
spec 10264 0 10277
mp 606 10278 674
+ 4907 5245
= 10280 4907
+ 4951 5707
= 10282 4951
imp 8848 10283
imp 606 10284
= 8849 8
= 9738 532
imp 10286 10287
imp 606 10288
all 10289
= 9742 217
imp 8857 10291
imp 625 10292
all 10293
all 10294
spec 4976 5245 4977
spec 10295 54 10296
spec 10290 4907 10297
spec 10285 8 10298
mp 606 10299 674
+ 4985 5331
= 10301 4985
imp 6919 10302
imp 606 10303
= 8888 532
imp 6925 10305
imp 606 10306
all 10307
= 8892 217
imp 6932 10309
imp 625 10310
all 10311
all 10312
spec 5010 5244 5011
spec 10313 54 10314
spec 10308 4906 10315
spec 10304 20 10316
mp 606 10317 674
mp 6917 10318 6970
mp 10281 10300 10319
mp 10260 10279 10320
= 10037 5836
imp 2774 10322
imp 5835 10323
+ 4853 1
= 10325 11
imp 2774 10326
imp 5840 10327
all 10328
spec 5852 1 5853
spec 10329 5798 10330
spec 10324 7173 10331
mp 5833 10332 6407
mp 7275 10333 7829
subst 10038 10258 5798 10321 10334
subst 10038 5798 10031 10257 10335
mp 10035 10036 10336
intro 10337
mp 10016 10033 10338
+ 10006 0
= 10340 4827
imp 10341 83
all 10342
imp 10343 83
+ 10017 0
= 10345 4851
imp 10346 83
all 10347
imp 10348 83
= 10023 6425
imp 10350 83
all 10351
imp 10352 83
imp 166 10353
imp 10349 10354
+ 10146 0
= 10356 4874
imp 10357 83
all 10358
imp 10359 83
+ 10148 0
= 10361 6438
imp 10362 83
all 10363
imp 10364 83
imp 92 10365
imp 10360 10366
all 10367
+ 6446 206
+ 10369 0
= 10370 96
imp 10371 83
all 10372
imp 10373 83
+ 10369 20
+ 10375 0
= 10376 119
imp 10377 83
all 10378
imp 10379 83
imp 92 10380
imp 10374 10381
all 10382
all 10383
spec 128 10030 309
spec 10384 4836 10385
spec 10368 147 10386
spec 10355 96 10387
= 10345 6476
imp 10389 83
all 10390
imp 10391 83
imp 366 10392
imp 6475 10393
spec 6496 20 6513
spec 10394 0 10395
mp 6470 10396 6545
spec 4036 0 4037
subst 300 0 20 309 4057
mp 187 10398 10399
mp 105 10397 10400
mp 10344 10388 10401
mp 4823 10402 309
mp 10012 10339 10403
mp 4834 4838 10404
intro 10405
mp 4824 4825 10406
intro 10407
intro 10408
intro 10409
gen 10410
gen 10411
gen 10412
gen 10413
spec 10005 228 10414
spec 9999 206 10415
spec 9994 111 10416
spec 9989 8 10417
mp 250 10418 309
mp 263 10419 309
mp 287 10420 309
mp 305 309 10421
mp 306 9985 10422
intro 10423
= 10 236
imp 10425 83
all 10426
imp 10427 83
imp 10428 235
imp 4772 10429
imp 6576 10430
+ 331 0
= 10432 341
imp 10433 83
all 10434
imp 10435 83
imp 178 10436
imp 4786 10437
imp 334 10438
all 10439
= 3871 4787
imp 10441 83
all 10442
imp 10443 83
imp 178 10444
imp 315 10445
imp 344 10446
all 10447
all 10448
imp 178 6611
imp 315 10450
imp 6601 10451
all 10452
all 10453
all 10454
imp 116 83
imp 4030 83
= 10 207
imp 10458 83
all 10459
imp 10460 83
imp 10457 10461
spec 180 96 309
spec 10462 20 10463
+ 6628 96
s 10465
+ 10466 0
= 10467 10465
imp 10468 83
all 10469
imp 10470 83
+ 6678 20
spec 143 10472 309
+ 6614 9
+ 10474 111
+ 10475 0
= 10476 10465
imp 10477 83
all 10478
imp 10479 83
= 10467 10475
imp 10481 83
all 10482
imp 10483 83
+ 6645 111
s 10485
+ 10486 0
+ 6639 130
+ 10488 207
= 10487 10489
imp 10490 83
all 10491
imp 10492 83
+ 10489 0
= 10494 8
imp 10495 83
all 10496
imp 10497 83
= 10487 8
imp 10499 83
all 10500
imp 10501 83
imp 10498 10502
imp 10493 10503
+ 6821 207
s 10505
+ 10506 0
= 10507 20
imp 10508 83
all 10509
imp 10510 83
= 10507 8
imp 10512 83
all 10513
imp 10514 83
imp 92 10515
imp 10511 10516
all 10517
+ 6623 147
+ 10519 96
s 10472
spec 109 10521 309
spec 10518 10520 10522
spec 10504 10472 10523
+ 10521 1
= 10525 10520
spec 10482 1 309
+ 10466 1
= 10528 0
= 0 10475
= 10475 0
+ 482 467
+ 464 10532
+ 463 10533
+ 55 10534
+ 10535 5243
+ 10534 5242
= 10537 4902
+ 483 467
+ 465 10539
+ 464 10540
+ 10541 1806
= 10542 478
+ 55 10541
+ 10544 5253
= 10545 4920
imp 10543 10546
imp 606 10547
+ 499 467
+ 466 10549
+ 465 10550
+ 10551 1814
= 10552 8
+ 55 10551
+ 10554 1875
= 10555 532
imp 10553 10556
imp 606 10557
all 10558
+ 522 467
+ 494 10560
+ 466 10561
+ 10562 1826
= 10563 8
+ 55 10562
+ 10565 1882
= 10566 217
imp 10564 10567
imp 625 10568
all 10569
all 10570
+ 543 467
+ 517 10572
+ 494 10573
+ 10574 96
= 10575 8
+ 55 10574
+ 10577 639
= 10578 217
imp 10576 10579
imp 625 10580
all 10581
all 10582
all 10583
spec 655 10534 668
spec 10584 5242 10585
spec 10571 54 10586
spec 10559 4902 10587
spec 10548 0 10588
mp 606 10589 674
+ 10533 5050
= 10591 4901
+ 10540 1805
= 10593 477
+ 55 10540
+ 10595 5293
= 10596 4954
imp 10594 10597
imp 606 10598
+ 10550 1813
= 10600 8
+ 55 10550
+ 10602 1917
= 10603 532
imp 10601 10604
imp 606 10605
all 10606
+ 10561 1825
= 10608 8
+ 55 10561
+ 10610 1924
= 10611 217
imp 10609 10612
imp 625 10613
all 10614
all 10615
+ 10573 96
= 10617 8
+ 55 10573
+ 10619 639
= 10620 217
imp 10618 10621
imp 625 10622
all 10623
all 10624
all 10625
spec 655 10533 668
spec 10626 5050 10627
spec 10616 54 10628
spec 10607 4901 10629
spec 10599 8 10630
mp 606 10631 674
+ 10532 5049
= 10633 4900
+ 10539 1804
= 10635 476
+ 55 10539
+ 10637 5151
= 10638 4988
imp 10636 10639
imp 606 10640
+ 10549 1812
= 10642 8
+ 55 10549
+ 10644 1959
= 10645 532
imp 10643 10646
imp 606 10647
all 10648
+ 10560 1824
= 10650 8
+ 55 10560
+ 10652 1966
= 10653 217
imp 10651 10654
imp 625 10655
all 10656
all 10657
+ 10572 96
= 10659 8
+ 55 10572
+ 10661 639
= 10662 217
imp 10660 10663
imp 625 10664
all 10665
all 10666
all 10667
spec 655 10532 668
spec 10668 5049 10669
spec 10658 54 10670
spec 10649 4900 10671
spec 10641 20 10672
mp 606 10673 674
+ 51 467
+ 10675 1997
= 10676 770
imp 3144 10677
imp 493 10678
= 10676 532
imp 3149 10680
imp 493 10681
all 10682
= 10676 217
imp 3149 10684
imp 537 10685
all 10686
all 10687
+ 10675 566
= 10689 217
imp 788 10690
imp 537 10691
all 10692
all 10693
all 10694
spec 582 467 595
spec 10695 1 10696
spec 10688 54 10697
spec 10683 467 10698
spec 10679 96 10699
mp 493 10700 601
mp 3144 10701 806
mp 10634 10674 10702
mp 10592 10632 10703
mp 10538 10590 10704
= 10519 10535
+ 463 10541
= 10474 10707
+ 10707 0
= 10475 10709
imp 325 10710
imp 10708 10711
= 10488 8
= 10489 11
imp 2034 10714
imp 10713 10715
all 10716
+ 6662 280
= 10718 8
+ 10718 20
= 10720 11
imp 187 10721
imp 10719 10722
all 10723
all 10724
spec 194 10519 309
spec 10725 96 10726
spec 10717 10535 10727
spec 10712 5243 10728
= 10474 0
+ 7571 4913
+ 7425 4912
= 10732 10534
+ 7430 486
= 10734 10541
+ 7577 4918
= 10736 10544
imp 10735 10737
imp 493 10738
+ 7438 502
= 10740 8
+ 7584 938
= 10742 532
imp 10741 10743
imp 493 10744
all 10745
+ 7447 525
= 10747 8
+ 7592 946
= 10749 217
imp 10748 10750
imp 537 10751
all 10752
all 10753
spec 7606 4912 7607
spec 10754 54 10755
spec 10746 10534 10756
spec 10739 0 10757
mp 493 10758 601
+ 5053 4911
= 10760 10533
+ 3425 485
= 10762 10540
+ 7478 4952
= 10764 10595
imp 10763 10765
imp 606 10766
+ 3432 501
= 10768 8
+ 7485 681
= 10770 532
imp 10769 10771
imp 606 10772
all 10773
+ 3442 524
= 10775 8
+ 7493 690
= 10777 217
imp 10776 10778
imp 625 10779
all 10780
all 10781
spec 7509 4911 7510
spec 10782 54 10783
spec 10774 10533 10784
spec 10767 8 10785
mp 606 10786 674
+ 4910 4910
= 10788 10532
+ 484 484
= 10790 10539
+ 5152 4986
= 10792 10637
imp 10791 10793
imp 606 10794
+ 500 500
= 10796 8
+ 3568 727
= 10798 532
imp 10797 10799
imp 606 10800
all 10801
+ 523 523
= 10803 8
+ 3573 736
= 10805 217
imp 10804 10806
imp 625 10807
all 10808
all 10809
spec 7537 4910 7538
spec 10810 54 10811
spec 10802 10532 10812
spec 10795 20 10813
mp 606 10814 674
+ 771 771
= 10816 10675
imp 1063 10817
imp 858 10818
= 10816 882
imp 1069 10820
imp 858 10821
all 10822
= 10816 217
imp 1069 10824
imp 887 10825
all 10826
all 10827
spec 2350 54 2351
spec 10828 1 10829
spec 10823 467 10830
spec 10819 96 10831
mp 858 10832 931
mp 1063 10833 1102
mp 10789 10815 10834
mp 10761 10787 10835
mp 10733 10759 10836
= 10474 7667
imp 822 10838
imp 7666 10839
= 10488 11
imp 828 10841
imp 7671 10842
all 10843
spec 7682 147 7683
spec 10844 7571 10845
spec 10840 4913 10846
mp 7664 10847 7807
mp 5023 10848 5792
subst 10730 10731 10535 10837 10849
mp 10706 10729 10850
mp 5387 10851 5446
subst 10531 10536 4903 10705 10852
refl 10520
law 10854
subst 10530 10520 4903 10853 10855
= 10521 4903
= 10466 479
= 10528 7278
imp 2774 10859
imp 10858 10860
= 10486 8
+ 10486 1
= 10863 11
imp 2774 10864
imp 10862 10865
all 10866
= 10506 8
+ 10506 20
= 10869 11
imp 187 10870
imp 10868 10871
all 10872
all 10873
spec 194 10521 309
spec 10874 1 10875
spec 10867 4903 10876
spec 10861 7173 10877
= 10466 0
+ 54 10472
+ 54 10465
= 10881 0
= 10472 5798
= 10465 0
= 10881 5608
imp 10884 10885
imp 2056 10886
= 10485 0
+ 54 10485
= 10889 11
imp 10888 10890
imp 2039 10891
all 10892
spec 2051 10472 2052
spec 10893 5498 10894
spec 10887 5798 10895
mp 5607 10896 5624
+ 6693 5501
+ 6692 5500
= 10899 4908
+ 6697 1412
= 10901 849
+ 6700 5506
= 10903 5800
imp 10902 10904
imp 606 10905
+ 6705 1422
= 10907 8
+ 6708 1486
= 10909 532
imp 10908 10910
imp 606 10911
all 10912
+ 6714 1435
= 10914 8
+ 6717 1494
= 10916 217
imp 10915 10917
imp 625 10918
all 10919
all 10920
spec 6734 5500 6735
spec 10921 54 10922
spec 10913 4908 10923
spec 10906 0 10924
mp 606 10925 674
+ 6691 5499
= 10927 4907
+ 6743 5538
= 10929 4951
imp 9231 10930
imp 606 10931
= 9232 8
+ 6749 1531
= 10934 532
imp 10933 10935
imp 606 10936
all 10937
+ 6755 1539
= 10939 217
imp 9239 10940
imp 625 10941
all 10942
all 10943
spec 6771 5499 6772
spec 10944 54 10945
spec 10938 4907 10946
spec 10932 8 10947
mp 606 10948 674
+ 6778 5570
= 10950 4985
imp 6919 10951
imp 493 10952
= 9258 532
imp 6925 10954
imp 493 10955
all 10956
= 9262 217
imp 6932 10958
imp 537 10959
all 10960
all 10961
spec 6798 5244 6799
spec 10962 54 10963
spec 10957 4906 10964
spec 10953 20 10965
mp 493 10966 601
mp 6917 10967 6970
mp 10928 10949 10968
mp 10900 10926 10969
= 10465 6811
imp 316 10971
imp 6810 10972
= 10485 11
imp 325 10974
imp 6815 10975
all 10976
spec 6828 20 6829
spec 10977 6693 10978
spec 10973 5501 10979
mp 6808 10980 7166
mp 5606 10981 5665
subst 10884 10898 5798 10970 10982
mp 10883 10897 10983
subst 10882 7303 4903 7409 10984
spec 197 10472 309
subst 10879 10880 4903 10985 10986
mp 10857 10878 10987
mp 7275 10988 7829
subst 10529 7174 4903 7274 10989
subst 10529 4903 10520 10856 10990
mp 10526 10527 10991
intro 10992
mp 10484 10524 10993
+ 10474 0
= 10995 6628
imp 10996 83
all 10997
imp 10998 83
+ 10488 0
= 11000 6645
imp 11001 83
all 11002
imp 11003 83
+ 6645 8
= 10494 11005
imp 11006 83
all 11007
imp 11008 83
imp 4030 11009
imp 11004 11010
+ 10718 0
= 11012 6821
imp 11013 83
all 11014
imp 11015 83
+ 10720 0
+ 6821 8
= 11017 11018
imp 11019 83
all 11020
imp 11021 83
imp 92 11022
imp 11016 11023
all 11024
+ 207 264
+ 11026 267
+ 11027 0
= 11028 96
imp 11029 83
all 11030
imp 11031 83
+ 11027 20
+ 11033 0
= 11034 119
imp 11035 83
all 11036
imp 11037 83
imp 92 11038
imp 11032 11039
all 11040
all 11041
spec 128 10519 309
spec 11042 6678 11043
spec 11025 96 11044
spec 11011 20 11045
+ 6614 0
= 11047 6627
imp 11048 83
all 11049
imp 11050 83
+ 6639 0
= 11052 6644
imp 11053 83
all 11054
imp 11055 83
+ 6644 8
= 11000 11057
imp 11058 83
all 11059
imp 11060 83
imp 166 11061
imp 11056 11062
+ 6662 0
= 11064 6820
imp 11065 83
all 11066
imp 11067 83
+ 7677 0
+ 6820 8
= 11069 11070
imp 11071 83
all 11072
imp 11073 83
imp 92 11074
imp 11068 11075
all 11076
+ 11026 0
= 11078 96
imp 11079 83
all 11080
imp 11081 83
+ 11026 20
+ 11083 0
= 11084 119
imp 11085 83
all 11086
imp 11087 83
imp 92 11088
imp 11082 11089
all 11090
all 11091
spec 128 6623 309
spec 11092 3871 11093
spec 11077 147 11094
spec 11063 8 11095
= 28 267
imp 11097 83
all 11098
imp 11099 83
= 97 322
imp 11101 83
all 11102
imp 11103 83
+ 322 8
= 11052 11105
imp 11106 83
all 11107
imp 11108 83
imp 4072 11109
imp 11104 11110
= 112 264
imp 11112 83
all 11113
imp 11114 83
= 118 3988
imp 11116 83
all 11117
imp 11118 83
imp 92 11119
imp 11115 11120
all 11121
+ 207 20
+ 11123 0
= 11124 119
imp 11125 83
all 11126
imp 11127 83
imp 92 11128
imp 6523 11129
all 11130
all 11131
spec 128 8 309
spec 11132 280 11133
spec 11122 130 11134
spec 11111 0 11135
spec 4731 280 4732
mp 6601 11137 309
mp 11100 11136 11138
mp 3875 11139 6551
mp 11051 11096 11140
mp 178 11141 309
mp 10999 11046 11142
mp 116 11143 309
mp 10480 10994 11144
mp 10471 10473 11145
intro 11146
mp 10456 10464 11147
intro 11148
intro 11149
intro 11150
gen 11151
gen 11152
gen 11153
gen 11154
spec 10455 236 11155
spec 10449 206 11156
spec 10440 207 11157
spec 10431 96 11158
mp 245 11159 309
mp 265 11160 309
mp 272 11161 309
mp 286 309 11162
mp 287 10424 11163
intro 11164
mp 272 309 309
mp 273 11165 11166
mp 187 309 11167
intro 11168
mp 311 8031 11169
intro 11170
dne 11171
intro 11172
mp 263 309 309
mp 265 11173 11174
intro 11175
= 230 8
imp 11177 83
all 11178
imp 11179 83
imp 11180 83
= 11 228
imp 11182 83
all 11183
imp 11184 83
imp 11181 11185
spec 184 206 309
spec 11186 111 11187
mp 310 11188 309
mp 263 11176 11189
mp 187 309 11190
intro 11191
= 111 236
imp 4046 316
imp 8033 11194
imp 8032 11195
imp 11193 11196
= 207 228
imp 300 325
imp 8038 11199
imp 8037 11200
imp 11198 11201
all 11202
= 206 231
imp 300 187
imp 8044 11205
imp 8043 11206
imp 11204 11207
all 11208
all 11209
= 96 341
imp 4781 11205
imp 273 11212
imp 11211 11213
all 11214
all 11215
all 11216
imp 8056 11205
imp 273 11218
imp 8032 11219
all 11220
all 11221
all 11222
all 11223
+ 415 20
+ 11225 8
+ 11226 96
s 11227
+ 11228 0
= 11229 11227
imp 11230 83
all 11231
imp 11232 83
+ 210 8
+ 11234 0
+ 11235 20
spec 143 11236 309
+ 8079 20
+ 11238 9
+ 11239 0
= 11240 11227
imp 11241 83
all 11242
imp 11243 83
= 11229 11239
imp 11245 83
all 11246
imp 11247 83
+ 208 96
+ 11249 20
+ 11250 111
s 11251
+ 11252 0
+ 8097 96
+ 11254 130
= 11253 11255
imp 11256 83
all 11257
imp 11258 83
+ 11255 0
= 11260 8
imp 11261 83
all 11262
imp 11263 83
= 11253 8
imp 11265 83
all 11266
imp 11267 83
imp 11264 11268
imp 11259 11269
+ 3839 111
+ 11271 96
+ 11272 207
s 11273
+ 11274 0
= 11275 20
imp 11276 83
all 11277
imp 11278 83
= 11275 8
imp 11280 83
all 11281
imp 11282 83
imp 92 11283
imp 11279 11284
all 11285
+ 8132 8
+ 11287 147
s 11236
spec 109 11289 309
spec 11286 11288 11290
spec 11270 11236 11291
+ 11289 1
= 11293 11288
spec 11246 1 309
+ 11228 1
= 11296 0
= 0 11239
= 11239 0
+ 463 5868
+ 51 11300
+ 11301 488
+ 11300 487
= 11303 5834
+ 464 5877
+ 11305 503
= 11306 8150
+ 51 11305
+ 11308 511
= 11309 8639
imp 11307 11310
imp 493 11311
+ 465 5887
+ 11313 526
= 11314 8
+ 51 11313
+ 11316 530
= 11317 532
imp 11315 11318
imp 493 11319
all 11320
+ 466 8272
+ 11322 547
= 11323 8
+ 51 11322
+ 11325 551
= 11326 217
imp 11324 11327
imp 537 11328
all 11329
all 11330
+ 494 8285
+ 11332 96
= 11333 8
+ 51 11332
+ 11335 566
= 11336 217
imp 11334 11337
imp 537 11338
all 11339
all 11340
all 11341
spec 582 11300 595
spec 11342 487 11343
spec 11331 54 11344
spec 11321 5834 11345
spec 11312 0 11346
mp 493 11347 601
+ 5880 610
= 11349 5805
imp 8306 11350
imp 606 11351
+ 5890 619
= 11353 532
imp 8313 11354
imp 606 11355
all 11356
+ 55 8272
+ 11358 629
= 11359 217
imp 8321 11360
imp 625 11361
all 11362
all 11363
+ 55 8285
+ 11365 639
= 11366 217
imp 8330 11367
imp 625 11368
all 11369
all 11370
all 11371
spec 655 5868 668
spec 11372 486 11373
spec 11364 54 11374
spec 11357 849 11375
spec 11352 8 11376
mp 606 11377 674
mp 8304 11378 8424
mp 11304 11348 11379
= 11287 11301
+ 481 11305
= 11238 11382
+ 11382 0
= 11239 11384
imp 822 11385
imp 11383 11386
= 11254 8
= 11255 11
imp 828 11389
imp 11388 11390
all 11391
+ 8235 111
= 11393 8
+ 11393 20
= 11395 11
imp 187 11396
imp 11394 11397
all 11398
all 11399
spec 194 11287 309
spec 11400 147 11401
spec 11392 11301 11402
spec 11387 488 11403
= 11238 0
+ 8250 2194
+ 8249 2193
= 11407 11300
+ 8254 2199
= 11409 11305
+ 8257 2202
= 11411 11308
imp 11410 11412
imp 858 11413
+ 8262 2208
= 11415 8
+ 8265 2211
= 11417 882
imp 11416 11418
imp 858 11419
all 11420
+ 8273 2218
= 11422 8
+ 8276 2221
= 11424 217
imp 11423 11425
imp 887 11426
all 11427
all 11428
spec 8296 2193 8297
spec 11429 1 11430
spec 11421 11300 11431
spec 11414 0 11432
mp 858 11433 931
+ 5868 2192
= 11435 5868
+ 5877 2198
= 11437 5877
+ 8307 2237
= 11439 5880
imp 11438 11440
imp 493 11441
+ 5887 2207
= 11443 8
+ 8314 2244
= 11445 532
imp 11444 11446
imp 493 11447
all 11448
+ 8272 2217
= 11450 8
+ 8322 2252
= 11452 217
imp 11451 11453
imp 537 11454
all 11455
all 11456
spec 8338 2192 8339
spec 11457 54 11458
spec 11449 5868 11459
spec 11442 8 11460
mp 493 11461 601
+ 5867 1415
= 11463 5867
+ 5876 1424
= 11465 5876
+ 5913 2276
= 11467 5913
imp 11466 11468
imp 606 11469
+ 5886 1437
= 11471 8
+ 5921 2283
= 11473 532
imp 11472 11474
imp 606 11475
all 11476
+ 8271 1451
= 11478 8
+ 8362 2291
= 11480 217
imp 11479 11481
imp 625 11482
all 11483
all 11484
spec 8378 1415 8379
spec 11485 54 11486
spec 11477 5867 11487
spec 11470 20 11488
mp 606 11489 674
= 5336 1812
+ 5949 1574
= 11492 5949
imp 11491 11493
imp 606 11494
+ 5955 1581
= 11496 532
imp 5344 11497
imp 606 11498
all 11499
+ 1837 1177
= 11501 8
+ 8397 1589
= 11503 217
imp 11502 11504
imp 625 11505
all 11506
all 11507
spec 8413 1134 8414
spec 11508 54 11509
spec 11500 1804 11510
spec 11495 96 11511
mp 606 11512 674
spec 5367 111 5379
mp 606 11514 674
mp 858 11515 931
mp 5330 11513 11516
mp 11464 11490 11517
mp 11436 11462 11518
mp 11408 11434 11519
= 11238 8430
imp 187 11521
imp 8429 11522
= 11254 11
imp 316 11524
imp 8434 11525
all 11526
spec 8445 8 8446
spec 11527 8250 11528
spec 11523 2194 11529
mp 8427 11530 8564
mp 2362 11531 2423
subst 11405 11406 11301 11520 11532
mp 11381 11404 11533
mp 818 11534 2546
subst 11299 11302 8633 11380 11535
refl 11288
law 11537
subst 11298 11288 8633 11536 11538
+ 8633 2552
+ 8639 2558
= 11541 8639
imp 9685 11542
imp 606 11543
+ 8646 2570
= 11545 532
imp 9691 11546
imp 606 11547
all 11548
+ 8654 2583
= 11550 217
imp 9698 11551
imp 625 11552
all 11553
all 11554
+ 55 8177
+ 11556 639
= 11557 217
imp 8179 11558
imp 625 11559
all 11560
all 11561
all 11562
spec 655 5834 668
spec 11563 2432 11564
spec 11555 54 11565
spec 11549 5834 11566
spec 11544 0 11567
mp 606 11568 674
mp 9683 11569 9759
= 11289 8633
+ 463 8150
= 11228 11572
+ 11572 0
= 11296 11574
imp 2774 11575
imp 11573 11576
= 11252 8
+ 11252 1
= 11579 11
imp 2774 11580
imp 11578 11581
all 11582
= 11274 8
+ 11274 20
= 11585 11
imp 187 11586
imp 11584 11587
all 11588
all 11589
spec 194 11289 309
spec 11590 1 11591
spec 11583 8633 11592
spec 11577 2552 11593
= 11228 0
+ 54 11236
+ 54 11227
= 11597 0
+ 55 11300
+ 1803 11599
+ 487 11300
= 11601 5834
+ 503 11305
= 11603 8150
+ 55 11305
+ 1818 11605
= 11606 8639
imp 11604 11607
imp 493 11608
+ 526 11313
= 11610 8
+ 55 11313
+ 1830 11612
= 11613 532
imp 11611 11614
imp 493 11615
all 11616
+ 547 11322
= 11618 8
+ 55 11322
+ 1843 11620
= 11621 217
imp 11619 11622
imp 537 11623
all 11624
all 11625
spec 2470 11300 2471
spec 11626 54 11627
spec 11617 5834 11628
spec 11609 0 11629
mp 493 11630 601
= 5878 861
= 5881 5805
imp 11632 11633
imp 493 11634
= 5891 532
imp 5889 11636
imp 493 11637
all 11638
+ 546 8272
= 11640 8
+ 629 11358
= 11642 217
imp 11641 11643
imp 537 11644
all 11645
all 11646
spec 2265 5868 2266
spec 11647 54 11648
spec 11639 849 11649
spec 11635 8 11650
mp 493 11651 601
= 5911 860
= 5914 982
imp 11653 11654
imp 493 11655
= 5922 532
imp 5920 11657
imp 493 11658
all 11659
+ 545 8271
= 11661 8
+ 699 8362
= 11663 217
imp 11662 11664
imp 537 11665
all 11666
all 11667
spec 2890 5867 2891
spec 11668 54 11669
spec 11660 848 11670
spec 11656 20 11671
mp 493 11672 601
= 5950 1024
imp 1958 11674
imp 493 11675
= 5956 532
imp 1965 11677
imp 493 11678
all 11679
+ 745 8397
= 11681 217
imp 1973 11682
imp 537 11683
all 11684
all 11685
spec 2926 1804 2927
spec 11686 54 11687
spec 11680 847 11688
spec 11676 96 11689
mp 493 11690 601
mp 1956 11691 2025
mp 5905 11673 11692
mp 5870 11652 11693
mp 11602 11631 11694
= 11236 11599
= 11227 0
= 11597 2035
imp 11697 11698
imp 2033 11699
= 11251 0
+ 54 11251
= 11702 11
imp 11701 11703
imp 2039 11704
all 11705
spec 2051 11236 2052
spec 11706 1803 11707
spec 11700 11599 11708
mp 2031 11709 2110
+ 199 5867
+ 463 11711
+ 55 11712
+ 11713 1418
+ 11712 1417
= 11715 11300
+ 482 5876
+ 464 11717
+ 11718 1426
= 11719 11305
+ 55 11718
+ 11721 1430
= 11722 11605
imp 11720 11723
imp 606 11724
+ 483 5886
+ 465 11726
+ 11727 1439
= 11728 8
+ 55 11727
+ 11730 1443
= 11731 532
imp 11729 11732
imp 606 11733
all 11734
+ 499 8271
+ 466 11736
+ 11737 1453
= 11738 8
+ 55 11737
+ 11740 1457
= 11741 217
imp 11739 11742
imp 625 11743
all 11744
all 11745
+ 522 8284
+ 494 11747
+ 11748 96
= 11749 8
+ 55 11748
+ 11751 639
= 11752 217
imp 11750 11753
imp 625 11754
all 11755
all 11756
all 11757
spec 655 11712 668
spec 11758 1417 11759
spec 11746 54 11760
spec 11735 11300 11761
spec 11725 0 11762
mp 606 11763 674
+ 11711 1416
= 11765 5868
+ 11717 1425
= 11767 5877
+ 55 11717
+ 11769 1487
= 11770 5880
imp 11768 11771
imp 606 11772
+ 11726 1438
= 11774 8
+ 55 11726
+ 11776 1495
= 11777 532
imp 11775 11778
imp 606 11779
all 11780
+ 11736 1452
= 11782 8
+ 55 11736
+ 11784 1504
= 11785 217
imp 11783 11786
imp 625 11787
all 11788
all 11789
+ 11747 96
= 11791 8
+ 55 11747
+ 11793 639
= 11794 217
imp 11792 11795
imp 625 11796
all 11797
all 11798
all 11799
spec 655 11711 668
spec 11800 1416 11801
spec 11790 54 11802
spec 11781 5868 11803
spec 11773 8 11804
mp 606 11805 674
+ 51 5876
+ 11807 1532
= 11808 5913
imp 11466 11809
imp 493 11810
+ 51 5886
+ 11812 1540
= 11813 532
imp 11472 11814
imp 493 11815
all 11816
+ 51 8271
+ 11818 1549
= 11819 217
imp 11479 11820
imp 537 11821
all 11822
all 11823
+ 51 8284
+ 11825 566
= 11826 217
imp 8370 11827
imp 537 11828
all 11829
all 11830
all 11831
spec 582 5867 595
spec 11832 1415 11833
spec 11824 54 11834
spec 11817 5867 11835
spec 11811 20 11836
mp 493 11837 601
mp 11464 11838 11517
mp 11766 11806 11839
mp 11716 11764 11840
= 11235 11713
+ 463 11718
= 11226 11843
+ 11843 0
= 11227 11845
imp 316 11846
imp 11844 11847
= 11250 8
= 11251 11
imp 325 11850
imp 11849 11851
all 11852
= 11272 8
+ 11272 20
= 11855 11
imp 187 11856
imp 11854 11857
all 11858
all 11859
spec 194 11235 309
spec 11860 20 11861
spec 11853 11713 11862
spec 11848 1418 11863
= 11226 0
+ 51 11712
+ 11866 2433
+ 11712 2432
= 11868 11712
+ 11718 2437
= 11870 11718
+ 51 11718
+ 11872 2440
= 11873 11721
imp 11871 11874
imp 493 11875
+ 11727 2445
= 11877 8
+ 51 11727
+ 11879 2448
= 11880 532
imp 11878 11881
imp 493 11882
all 11883
+ 11737 2454
= 11885 8
+ 51 11737
+ 11887 2457
= 11888 217
imp 11886 11889
imp 537 11890
all 11891
all 11892
+ 51 11748
+ 11894 566
= 11895 217
imp 11750 11896
imp 537 11897
all 11898
all 11899
all 11900
spec 582 11712 595
spec 11901 2432 11902
spec 11893 54 11903
spec 11884 11712 11904
spec 11876 0 11905
mp 493 11906 601
+ 11711 2192
= 11908 11711
+ 11717 2198
= 11910 11717
+ 11769 2477
= 11912 11769
imp 11911 11913
imp 606 11914
+ 11726 2207
= 11916 8
+ 11776 2482
= 11918 532
imp 11917 11919
imp 606 11920
all 11921
+ 11736 2217
= 11923 8
+ 11784 2488
= 11925 217
imp 11924 11926
imp 625 11927
all 11928
all 11929
spec 11800 2192 11801
spec 11930 54 11931
spec 11922 11711 11932
spec 11915 8 11933
mp 606 11934 674
+ 11807 2276
= 11936 11807
imp 11466 11937
imp 858 11938
+ 11812 2283
= 11940 882
imp 11472 11941
imp 858 11942
all 11943
+ 11818 2291
= 11945 217
imp 11479 11946
imp 887 11947
all 11948
all 11949
+ 11825 639
= 11951 217
imp 8370 11952
imp 887 11953
all 11954
all 11955
all 11956
spec 924 5867 925
spec 11957 1415 11958
spec 11950 1 11959
spec 11944 5867 11960
spec 11939 20 11961
mp 858 11962 931
mp 11464 11963 11517
mp 11909 11935 11964
mp 11869 11907 11965
= 11234 11866
+ 481 11718
= 11225 11968
+ 11968 0
= 11226 11970
imp 88 11971
imp 11969 11972
= 11249 8
= 11250 11
imp 187 11975
imp 11974 11976
all 11977
= 11271 8
+ 11271 20
= 11980 11
imp 187 11981
imp 11979 11982
all 11983
all 11984
spec 194 11234 309
spec 11985 0 11986
spec 11978 11866 11987
spec 11973 2433 11988
= 11225 0
+ 481 11711
+ 51 11991
+ 11992 2194
+ 11991 2193
= 11994 11712
+ 199 11717
+ 11996 2199
= 11997 11718
+ 51 11996
+ 11999 2202
= 12000 11872
imp 11998 12001
imp 858 12002
+ 482 11726
+ 12004 2208
= 12005 8
+ 51 12004
+ 12007 2211
= 12008 882
imp 12006 12009
imp 858 12010
all 12011
+ 483 11736
+ 12013 2218
= 12014 8
+ 51 12013
+ 12016 2221
= 12017 217
imp 12015 12018
imp 887 12019
all 12020
all 12021
+ 499 11747
+ 12023 96
= 12024 8
+ 51 12023
+ 12026 639
= 12027 217
imp 12025 12028
imp 887 12029
all 12030
all 12031
all 12032
spec 924 11991 925
spec 12033 2193 12034
spec 12022 1 12035
spec 12012 11712 12036
spec 12003 0 12037
mp 858 12038 931
+ 51 11717
+ 12040 2237
= 12041 11769
imp 11911 12042
imp 493 12043
+ 51 11726
+ 12045 2244
= 12046 532
imp 11917 12047
imp 493 12048
all 12049
+ 51 11736
+ 12051 2252
= 12052 217
imp 11924 12053
imp 537 12054
all 12055
all 12056
+ 51 11747
+ 12058 566
= 12059 217
imp 11792 12060
imp 537 12061
all 12062
all 12063
all 12064
spec 582 11711 595
spec 12065 2192 12066
spec 12057 54 12067
spec 12050 11711 12068
spec 12044 8 12069
mp 493 12070 601
mp 11909 12071 11964
mp 11995 12039 12072
= 210 11992
+ 481 11996
= 415 12075
+ 12075 0
= 11225 12077
imp 187 12078
imp 12076 12079
= 11249 11
imp 316 12081
imp 1400 12082
all 12083
= 3839 8
= 3962 11
imp 187 12086
imp 12085 12087
all 12088
all 12089
spec 194 210 309
spec 12090 8 12091
spec 12084 11992 12092
spec 12080 2194 12093
= 415 0
+ 1808 1414
+ 1807 1413
= 12097 11991
+ 1815 1423
= 12099 11996
+ 1819 1429
= 12101 11999
imp 12100 12102
imp 858 12103
+ 1827 1436
= 12105 8
+ 1831 1442
= 12107 882
imp 12106 12108
imp 858 12109
all 12110
+ 1840 1450
= 12112 8
+ 1844 1456
= 12114 217
imp 12113 12115
imp 887 12116
all 12117
all 12118
+ 543 8283
+ 522 12120
+ 499 12121
+ 12122 96
= 12123 8
+ 51 12122
+ 12125 639
= 12126 217
imp 12124 12127
imp 887 12128
all 12129
all 12130
all 12131
spec 924 1807 925
spec 12132 1413 12133
spec 12119 1 12134
spec 12111 11991 12135
spec 12104 0 12136
mp 858 12137 931
+ 1806 1412
= 12139 11711
+ 1814 1422
= 12141 11717
+ 1875 1486
= 12143 12040
imp 12142 12144
imp 858 12145
+ 1826 1435
= 12147 8
+ 1882 1494
= 12149 882
imp 12148 12150
imp 858 12151
all 12152
+ 1839 1449
= 12154 8
+ 1890 1503
= 12156 217
imp 12155 12157
imp 887 12158
all 12159
all 12160
+ 12121 96
= 12162 8
+ 51 12121
+ 12164 639
= 12165 217
imp 12163 12166
imp 887 12167
all 12168
all 12169
all 12170
spec 924 1806 925
spec 12171 1412 12172
spec 12161 1 12173
spec 12153 11711 12174
spec 12146 8 12175
mp 858 12176 931
= 10196 5876
+ 1917 1531
= 12179 11807
imp 12178 12180
imp 858 12181
+ 1924 1539
= 12183 882
imp 10204 12184
imp 858 12185
all 12186
+ 1838 1178
= 12188 8
+ 1932 1548
= 12190 217
imp 12189 12191
imp 887 12192
all 12193
all 12194
+ 12120 96
= 12196 8
+ 51 12120
+ 12198 639
= 12199 217
imp 12197 12200
imp 887 12201
all 12202
all 12203
all 12204
spec 924 1805 925
spec 12205 1135 12206
spec 12195 1 12207
spec 12187 5867 12208
spec 12182 20 12209
mp 858 12210 931
= 10220 5949
imp 11491 12212
imp 493 12213
= 10225 532
imp 5344 12215
imp 493 12216
all 12217
+ 1974 1326
= 12219 217
imp 11502 12220
imp 537 12221
all 12222
all 12223
+ 51 8283
+ 12225 566
= 12226 217
imp 8405 12227
imp 537 12228
all 12229
all 12230
all 12231
spec 582 1804 595
spec 12232 1134 12233
spec 12224 54 12234
spec 12218 1804 12235
spec 12214 96 12236
mp 493 12237 601
mp 5330 12238 11516
mp 10191 12211 12239
mp 12140 12177 12240
mp 12098 12138 12241
= 207 2112
+ 2112 0
= 415 12244
imp 325 12245
imp 12243 12246
= 208 11
imp 2034 12248
imp 1646 12249
all 12250
= 236 8
= 4013 11
imp 187 12253
imp 12252 12254
all 12255
all 12256
spec 194 111 309
spec 12257 96 12258
spec 12251 1808 12259
spec 12247 1414 12260
mp 2030 12261 2182
mp 1634 12262 1731
subst 12095 12096 11992 12242 12263
mp 12074 12094 12264
mp 2362 12265 2423
subst 11990 11993 11866 12073 12266
mp 11967 11989 12267
mp 2502 12268 2542
subst 11865 11867 11713 11966 12269
mp 11842 11864 12270
mp 1633 12271 1797
subst 11697 11714 11599 11841 12272
mp 11696 11710 12273
subst 11598 11600 8633 11695 12274
spec 197 11236 309
subst 11595 11596 8633 12275 12276
mp 11571 11594 12277
mp 2770 12278 3801
subst 11297 11540 8633 11570 12279
subst 11297 8633 11288 11539 12280
mp 11294 11295 12281
intro 12282
mp 11248 11292 12283
+ 11238 0
= 12285 11226
imp 12286 83
all 12287
imp 12288 83
+ 11254 0
= 12290 11250
imp 12291 83
all 12292
imp 12293 83
+ 11250 8
= 11260 12295
imp 12296 83
all 12297
imp 12298 83
imp 166 12299
imp 12294 12300
+ 11393 0
= 12302 11272
imp 12303 83
all 12304
imp 12305 83
+ 11395 0
+ 11272 8
= 12307 12308
imp 12309 83
all 12310
imp 12311 83
imp 92 12312
imp 12306 12313
all 12314
+ 9346 207
+ 12316 0
= 12317 96
imp 12318 83
all 12319
imp 12320 83
+ 12316 20
+ 12322 0
= 12323 119
imp 12324 83
all 12325
imp 12326 83
imp 92 12327
imp 12321 12328
all 12329
all 12330
spec 128 11287 309
spec 12331 11235 12332
spec 12315 147 12333
spec 12301 20 12334
= 9367 11225
imp 12336 83
all 12337
imp 12338 83
= 9372 11249
imp 12340 83
all 12341
imp 12342 83
+ 11249 8
= 12290 12344
imp 12345 83
all 12346
imp 12347 83
imp 105 12348
imp 12343 12349
= 9384 11271
imp 12351 83
all 12352
imp 12353 83
+ 11271 8
= 9389 12355
imp 12356 83
all 12357
imp 12358 83
imp 92 12359
imp 12354 12360
all 12361
spec 9412 11234 9413
spec 12362 8 12363
spec 12350 0 12364
= 3921 415
imp 12366 83
all 12367
imp 12368 83
= 3926 208
imp 12370 83
all 12371
imp 12372 83
= 9372 4631
imp 12374 83
all 12375
imp 12376 83
imp 9432 12377
imp 12373 12378
= 3943 3839
imp 12380 83
all 12381
imp 12382 83
+ 3839 8
= 3948 12384
imp 12385 83
all 12386
imp 12387 83
imp 92 12388
imp 12383 12389
all 12390
spec 3971 210 3972
spec 12391 111 12392
spec 12379 8 12393
= 112 207
imp 12395 83
all 12396
imp 12397 83
= 259 206
imp 12399 83
all 12400
imp 12401 83
= 3926 4686
imp 12403 83
all 12404
imp 12405 83
imp 366 12406
imp 12402 12407
= 275 236
imp 12409 83
all 12410
imp 12411 83
+ 236 8
= 3999 12413
imp 12414 83
all 12415
imp 12416 83
imp 92 12417
imp 12412 12418
all 12419
spec 4022 111 4023
spec 12420 20 12421
spec 12408 96 12422
spec 4031 111 4032
mp 8032 12424 309
mp 12398 12423 12425
mp 9458 12426 9462
mp 12369 12394 12427
mp 9420 12428 9469
mp 12339 12365 12429
spec 4731 0 4732
subst 300 0 8 309 4057
mp 88 12431 12432
mp 92 12430 12433
mp 12289 12335 12434
mp 378 12435 309
mp 11244 12284 12436
mp 11233 11237 12437
intro 12438
mp 379 381 12439
mp 105 374 12440
+ 11238 8
s 12442
+ 12443 0
= 12444 12442
imp 12445 83
all 12446
imp 12447 83
+ 11287 0
spec 143 12449 309
+ 11226 280
+ 12451 0
= 12452 12442
imp 12453 83
all 12454
imp 12455 83
= 12444 12451
imp 12457 83
all 12458
imp 12459 83
+ 11254 20
s 12461
+ 12462 0
+ 11250 267
= 12463 12464
imp 12465 83
all 12466
imp 12467 83
+ 12464 0
= 12469 8
imp 12470 83
all 12471
imp 12472 83
= 12463 8
imp 12474 83
all 12475
imp 12476 83
imp 12473 12477
imp 12468 12478
+ 11393 96
s 12480
+ 12481 0
= 12482 20
imp 12483 83
all 12484
imp 12485 83
= 12482 8
imp 12487 83
all 12488
imp 12489 83
imp 92 12490
imp 12486 12491
all 12492
+ 11235 130
s 12449
spec 109 12495 309
spec 12493 12494 12496
spec 12479 12449 12497
+ 12495 1
= 12499 12494
spec 12458 1 309
+ 12443 1
= 12502 0
= 0 12451
= 12451 0
+ 11713 4143
+ 11712 4142
= 12507 5834
+ 11718 4148
= 12509 8150
+ 11721 4151
= 12511 8639
imp 12510 12512
imp 606 12513
+ 11727 4157
= 12515 8
+ 11730 4160
= 12517 532
imp 12516 12518
imp 606 12519
all 12520
+ 11737 4167
= 12522 8
+ 11740 4170
= 12524 217
imp 12523 12525
imp 625 12526
all 12527
all 12528
spec 11758 4142 11759
spec 12529 54 12530
spec 12521 5834 12531
spec 12514 0 12532
mp 606 12533 674
+ 11711 4141
= 12535 849
+ 11717 4147
= 12537 861
+ 11769 4186
= 12539 5805
imp 12538 12540
imp 606 12541
+ 11726 4156
= 12543 8
+ 11776 4193
= 12545 532
imp 12544 12546
imp 606 12547
all 12548
+ 11736 4166
= 12550 8
+ 11784 4201
= 12552 217
imp 12551 12553
imp 625 12554
all 12555
all 12556
spec 11800 4141 11801
spec 12557 54 12558
spec 12549 849 12559
spec 12542 8 12560
mp 606 12561 674
+ 11807 4213
= 12563 982
imp 8348 12564
imp 493 12565
+ 11812 4218
= 12567 532
imp 8354 12568
imp 493 12569
all 12570
+ 11818 4224
= 12572 217
imp 8361 12573
imp 537 12574
all 12575
all 12576
spec 11832 485 11833
spec 12577 54 12578
spec 12571 848 12579
spec 12566 20 12580
mp 493 12581 601
mp 8346 12582 8423
mp 12536 12562 12583
mp 12508 12534 12584
= 12451 11845
imp 1117 12586
imp 11844 12587
= 12464 11
imp 3607 12589
imp 11849 12590
all 12591
spec 11860 130 11861
spec 12592 11713 12593
spec 12588 4143 12594
mp 11842 12595 12270
mp 4239 12596 4346
subst 12505 12506 8633 12585 12597
refl 12494
law 12599
subst 12504 12494 8633 12598 12600
= 12495 8633
= 12443 11572
= 12502 11574
imp 2774 12604
imp 12603 12605
= 12462 8
+ 12462 1
= 12608 11
imp 2774 12609
imp 12607 12610
all 12611
= 12481 8
+ 12481 20
= 12614 11
imp 187 12615
imp 12613 12616
all 12617
all 12618
spec 194 12495 309
spec 12619 1 12620
spec 12612 8633 12621
spec 12606 2552 12622
= 12443 0
+ 54 12449
+ 54 12442
= 12626 0
= 12449 11599
= 12442 0
= 12626 2035
imp 12629 12630
imp 2033 12631
= 12461 0
+ 54 12461
= 12634 11
imp 12633 12635
imp 2039 12636
all 12637
spec 2051 12449 2052
spec 12638 1803 12639
spec 12632 11599 12640
mp 2031 12641 2110
+ 11301 2433
+ 11300 2432
= 12644 11300
+ 11305 2437
= 12646 11305
+ 11308 2440
= 12648 11605
imp 12647 12649
imp 493 12650
+ 11313 2445
= 12652 8
+ 11316 2448
= 12654 532
imp 12653 12655
imp 493 12656
all 12657
+ 11322 2454
= 12659 8
+ 11325 2457
= 12661 217
imp 12660 12662
imp 537 12663
all 12664
all 12665
spec 11342 2432 11343
spec 12666 54 12667
spec 12658 11300 12668
spec 12651 0 12669
mp 493 12670 601
+ 5880 2477
= 12672 5880
imp 11438 12673
imp 606 12674
+ 5890 2482
= 12676 532
imp 11444 12677
imp 606 12678
all 12679
+ 11358 2488
= 12681 217
imp 11451 12682
imp 625 12683
all 12684
all 12685
spec 11372 2192 11373
spec 12686 54 12687
spec 12680 5868 12688
spec 12675 8 12689
mp 606 12690 674
mp 11436 12691 11518
mp 12645 12671 12692
= 12442 11384
imp 88 12694
imp 11383 12695
= 12461 11
imp 187 12697
imp 11388 12698
all 12699
spec 11400 0 11401
spec 12700 11301 12701
spec 12696 2433 12702
mp 11381 12703 11533
mp 2502 12704 2542
subst 12629 12643 11599 12693 12705
mp 12628 12642 12706
subst 12627 11600 8633 11695 12707
spec 197 12449 309
subst 12624 12625 8633 12708 12709
mp 12602 12623 12710
mp 2770 12711 3801
subst 12503 11540 8633 11570 12712
subst 12503 8633 12494 12601 12713
mp 12500 12501 12714
intro 12715
mp 12460 12498 12716
+ 11226 0
= 12718 11238
imp 12719 83
all 12720
imp 12721 83
+ 11250 0
= 12723 11254
imp 12724 83
all 12725
imp 12726 83
+ 11254 8
= 12469 12728
imp 12729 83
all 12730
imp 12731 83
imp 4072 12732
imp 12727 12733
+ 11272 0
= 12735 11393
imp 12736 83
all 12737
imp 12738 83
+ 11855 0
+ 11393 8
= 12740 12741
imp 12742 83
all 12743
imp 12744 83
imp 92 12745
imp 12739 12746
all 12747
+ 228 236
+ 12749 207
+ 12750 111
+ 12751 0
= 12752 96
imp 12753 83
all 12754
imp 12755 83
+ 12751 20
+ 12757 0
= 12758 119
imp 12759 83
all 12760
imp 12761 83
imp 92 12762
imp 12756 12763
all 12764
all 12765
spec 128 11235 309
spec 12766 11287 12767
spec 12748 130 12768
spec 12734 0 12769
+ 11225 0
= 12771 8079
imp 12772 83
all 12773
imp 12774 83
+ 11249 0
= 12776 8097
imp 12777 83
all 12778
imp 12779 83
= 12723 9848
imp 12781 83
all 12782
imp 12783 83
imp 92 12784
imp 12780 12785
+ 11271 0
= 12787 8235
imp 12788 83
all 12789
imp 12790 83
+ 11980 0
= 12792 9861
imp 12793 83
all 12794
imp 12795 83
imp 92 12796
imp 12791 12797
all 12798
+ 12750 0
= 12800 96
imp 12801 83
all 12802
imp 12803 83
+ 12750 20
+ 12805 0
= 12806 119
imp 12807 83
all 12808
imp 12809 83
imp 92 12810
imp 12804 12811
all 12812
all 12813
spec 128 11234 309
spec 12814 8132 12815
spec 12799 0 12816
spec 12786 8 12817
= 3926 210
imp 12819 83
all 12820
imp 12821 83
= 3943 415
imp 12823 83
all 12824
imp 12825 83
= 12776 4618
imp 12827 83
all 12828
imp 12829 83
imp 105 12830
imp 12826 12831
= 3957 208
imp 12833 83
all 12834
imp 12835 83
= 3963 4631
imp 12837 83
all 12838
imp 12839 83
imp 92 12840
imp 12836 12841
all 12842
+ 12749 0
= 12844 96
imp 12845 83
all 12846
imp 12847 83
+ 12749 20
+ 12849 0
= 12850 119
imp 12851 83
all 12852
imp 12853 83
imp 92 12854
imp 12848 12855
all 12856
all 12857
spec 128 210 309
spec 12858 188 12859
spec 12843 8 12860
spec 12832 111 12861
= 259 111
imp 12863 83
all 12864
imp 12865 83
= 275 207
imp 12867 83
all 12868
imp 12869 83
= 3943 4674
imp 12871 83
all 12872
imp 12873 83
imp 4030 12874
imp 12870 12875
= 4008 206
imp 12877 83
all 12878
imp 12879 83
= 4014 4686
imp 12881 83
all 12882
imp 12883 83
imp 92 12884
imp 12880 12885
all 12886
= 289 96
imp 12888 83
all 12889
imp 12890 83
+ 228 20
+ 12892 0
= 12893 119
imp 12894 83
all 12895
imp 12896 83
imp 92 12897
imp 12891 12898
all 12899
all 12900
spec 128 111 309
spec 12901 96 12902
spec 12887 96 12903
spec 12876 20 12904
= 111 96
spec 9465 96 9466
subst 4714 96 111 309 4716
mp 12906 12907 12908
mp 12866 12905 12909
mp 116 12910 9952
mp 12822 12862 12911
mp 9891 12912 9956
mp 12775 12818 12913
spec 93 8 4737
mp 300 12915 309
mp 158 12914 12916
mp 12722 12770 12917
mp 3875 12918 309
mp 12456 12717 12919
mp 12448 12450 12920
intro 12921
mp 4068 4076 12922
mp 362 12441 12923
intro 12924
intro 12925
intro 12926
intro 12927
gen 12928
gen 12929
gen 12930
gen 12931
gen 12932
spec 11224 206 12933
spec 11217 96 12934
spec 11210 20 12935
spec 11203 8 12936
spec 11197 0 12937
mp 257 12938 309
mp 273 12939 309
mp 287 12940 309
mp 300 12941 309
intro 12942
= 230 206
imp 12944 83
all 12945
imp 12946 83
= 10 341
imp 12948 83
all 12949
imp 12950 83
imp 9986 12951
imp 12947 12952
imp 4767 12953
= 10432 20
imp 12955 83
all 12956
imp 12957 83
= 10 4787
imp 12959 83
all 12960
imp 12961 83
imp 9990 12962
imp 12958 12963
imp 4781 12964
all 12965
= 3871 20
imp 12967 83
all 12968
imp 12969 83
= 10 4802
imp 12971 83
all 12972
imp 12973 83
imp 4046 12974
imp 12970 12975
imp 4797 12976
all 12977
all 12978
imp 4046 4823
imp 12970 12980
imp 4813 12981
all 12982
all 12983
all 12984
imp 366 83
spec 10462 0 10463
+ 10006 8
s 12988
+ 12989 0
= 12990 12988
imp 12991 83
all 12992
imp 12993 83
+ 10030 0
spec 143 12995 309
+ 6616 0
= 12997 12988
imp 12998 83
all 12999
imp 13000 83
= 12990 6616
imp 13002 83
all 13003
imp 13004 83
+ 10017 20
s 13006
+ 13007 0
= 13008 6641
imp 13009 83
all 13010
imp 13011 83
+ 6641 0
= 13013 8
imp 13014 83
all 13015
imp 13016 83
= 13008 8
imp 13018 83
all 13019
imp 13020 83
imp 13017 13021
imp 13012 13022
+ 10146 96
s 13024
+ 13025 0
= 13026 20
imp 13027 83
all 13028
imp 13029 83
= 13026 8
imp 13031 83
all 13032
imp 13033 83
imp 92 13034
imp 13030 13035
all 13036
s 12995
spec 109 13038 309
spec 13037 6625 13039
spec 13023 12995 13040
+ 13038 1
= 13042 6625
spec 13003 1 309
+ 12989 1
= 13045 0
= 0 6616
refl 6625
law 13048
subst 13047 6625 5798 7813 13049
= 13038 5798
= 12989 5834
= 13045 5836
imp 2774 13053
imp 13052 13054
= 13007 8
+ 13007 1
= 13057 11
imp 2774 13058
imp 13056 13059
all 13060
= 13025 8
+ 13025 20
= 13063 11
imp 187 13064
imp 13062 13065
all 13066
all 13067
spec 194 13038 309
spec 13068 1 13069
spec 13061 5798 13070
spec 13055 7173 13071
= 12989 0
+ 54 12995
+ 54 12988
= 13075 0
= 12995 5863
= 12988 0
= 13075 5608
imp 13078 13079
imp 2056 13080
= 13006 0
+ 54 13006
= 13083 11
imp 13082 13084
imp 2039 13085
all 13086
spec 2051 12995 2052
spec 13087 5498 13088
spec 13081 5863 13089
mp 5607 13090 5624
+ 10041 5673
+ 5862 5672
= 13093 5862
+ 10045 5677
= 13095 5871
imp 11436 13096
imp 493 13097
= 11437 8
= 11439 532
imp 13099 13100
imp 493 13101
all 13102
= 11445 217
imp 11444 13104
imp 537 13105
all 13106
all 13107
spec 10068 5672 10069
spec 13108 54 13109
spec 13103 5862 13110
spec 13098 0 13111
mp 493 13112 601
+ 5861 5245
= 13114 5861
+ 5906 5707
= 13116 5906
imp 11464 13117
imp 606 13118
= 11465 8
= 11467 532
imp 13120 13121
imp 606 13122
all 13123
= 11473 217
imp 11472 13125
imp 625 13126
all 13127
all 13128
spec 10099 5245 10100
spec 13129 54 13130
spec 13124 5861 13131
spec 13119 8 13132
mp 606 13133 674
+ 5943 5331
= 13135 5943
imp 5330 13136
imp 606 13137
= 11492 532
imp 5337 13139
imp 606 13140
all 13141
= 11496 217
imp 5344 13143
imp 625 13144
all 13145
all 13146
spec 10125 5244 10126
spec 13147 54 13148
spec 13142 5049 13149
spec 13138 20 13150
mp 606 13151 674
mp 5328 13152 5382
mp 13115 13134 13153
mp 13094 13113 13154
= 12988 10137
imp 88 13156
imp 10136 13157
= 13006 11
imp 187 13159
imp 10141 13160
all 13161
spec 10153 0 10154
spec 13162 10041 13163
spec 13158 5673 13164
mp 10135 13165 10251
mp 5756 13166 5789
subst 13078 13092 5863 13155 13167
mp 13077 13091 13168
subst 13076 5864 5798 5972 13169
spec 197 12995 309
subst 13073 13074 5798 13170 13171
mp 13051 13072 13172
mp 7275 13173 7829
subst 13046 10258 5798 10321 13174
subst 13046 5798 6625 13050 13175
mp 13043 13044 13176
intro 13177
mp 13005 13041 13178
+ 6615 0
= 13180 10006
imp 13181 83
all 13182
imp 13183 83
+ 6640 0
= 13185 10017
imp 13186 83
all 13187
imp 13188 83
+ 10017 8
= 13013 13190
imp 13191 83
all 13192
imp 13193 83
imp 4030 13194
imp 13189 13195
+ 6663 0
= 13197 10146
imp 13198 83
all 13199
imp 13200 83
+ 7560 0
+ 10146 8
= 13202 13203
imp 13204 83
all 13205
imp 13206 83
imp 92 13207
imp 13201 13208
all 13209
+ 11026 111
+ 13211 0
= 13212 96
imp 13213 83
all 13214
imp 13215 83
+ 13211 20
+ 13217 0
= 13218 119
imp 13219 83
all 13220
imp 13221 83
imp 92 13222
imp 13216 13223
all 13224
all 13225
spec 128 6624 309
spec 13226 10030 13227
spec 13210 96 13228
spec 13196 0 13229
= 11047 117
imp 13231 83
all 13232
imp 13233 83
= 11052 4855
imp 13235 83
all 13236
imp 13237 83
+ 4855 8
= 13185 13239
imp 13240 83
all 13241
imp 13242 83
imp 92 13243
imp 13238 13244
= 11064 5035
imp 13246 83
all 13247
imp 13248 83
+ 5035 8
= 11069 13250
imp 13251 83
all 13252
imp 13253 83
imp 92 13254
imp 13249 13255
all 13256
spec 11092 119 11093
spec 13257 0 13258
spec 13245 20 13259
= 28 111
imp 13261 83
all 13262
imp 13263 83
= 97 207
imp 13265 83
all 13266
imp 13267 83
= 11052 4674
imp 13269 83
all 13270
imp 13271 83
imp 4072 13272
imp 13268 13273
= 112 206
imp 13275 83
all 13276
imp 13277 83
= 118 4686
imp 13279 83
all 13280
imp 13281 83
imp 92 13282
imp 13278 13283
all 13284
spec 11132 96 11133
spec 13285 130 13286
spec 13274 8 13287
spec 4731 96 4732
mp 4813 13289 309
mp 13264 13288 13290
mp 12970 13291 309
mp 13234 13260 13292
spec 93 20 4737
mp 4046 13294 309
mp 362 13293 13295
mp 13184 13230 13296
mp 366 13297 309
mp 13001 13179 13298
mp 12994 12996 13299
intro 13300
mp 12986 12987 13301
intro 13302
intro 13303
intro 13304
gen 13305
gen 13306
gen 13307
gen 13308
spec 12985 228 13309
spec 12979 206 13310
spec 12966 111 13311
spec 12954 8 13312
mp 250 13313 309
mp 256 13314 309
mp 287 13315 309
mp 299 309 13316
mp 300 12943 13317
intro 13318
= 0 231
imp 11180 235
imp 13320 13321
imp 6587 13322
= 4788 341
imp 13324 83
all 13325
imp 13326 83
= 0 341
= 131 341
imp 13329 83
all 13330
imp 13331 83
imp 166 13332
imp 13328 13333
imp 13327 13334
all 13335
= 4803 96
imp 13337 83
all 13338
imp 13339 83
= 0 4787
= 131 96
imp 13342 83
all 13343
imp 13344 83
imp 166 13345
imp 13341 13346
imp 13340 13347
all 13348
all 13349
imp 4724 13346
imp 116 13351
all 13352
all 13353
all 13354
imp 101 83
imp 12986 4823
spec 180 20 309
spec 13357 8 13358
+ 6476 20
s 13360
+ 13361 0
= 13362 13360
imp 13363 83
all 13364
imp 13365 83
+ 4826 0
+ 13367 8
spec 143 13368 309
+ 6530 130
+ 13370 96
+ 13371 0
= 13372 13360
imp 13373 83
all 13374
imp 13375 83
= 13362 13371
imp 13377 83
all 13378
imp 13379 83
+ 6257 96
s 13381
+ 13382 0
+ 11123 280
+ 13384 111
= 13383 13385
imp 13386 83
all 13387
imp 13388 83
+ 13385 0
= 13390 8
imp 13391 83
all 13392
imp 13393 83
= 13383 8
imp 13395 83
all 13396
imp 13397 83
imp 13394 13398
imp 13389 13399
+ 207 206
+ 13401 96
+ 13402 111
s 13403
+ 13404 0
= 13405 20
imp 13406 83
all 13407
imp 13408 83
= 13405 8
imp 13410 83
all 13411
imp 13412 83
imp 92 13413
imp 13409 13414
all 13415
+ 97 9
+ 13417 20
s 13368
spec 109 13419 309
spec 13416 13418 13420
spec 13400 13368 13421
+ 13419 1
= 13423 13418
spec 13378 1 309
+ 13361 1
= 13426 0
= 0 13371
= 13371 0
= 13417 6693
= 13370 6809
= 13371 6811
imp 316 13432
imp 13431 13433
= 13384 8
= 13385 11
imp 325 13436
imp 13435 13437
all 13438
+ 206 96
+ 13440 267
= 13441 8
+ 13441 20
= 13443 11
imp 187 13444
imp 13442 13445
all 13446
all 13447
spec 194 13417 309
spec 13448 20 13449
spec 13439 6693 13450
spec 13434 5501 13451
= 13370 0
+ 55 5242
+ 463 4911
+ 51 13455
+ 13454 13456
+ 5242 13455
= 13458 6692
+ 1806 4141
= 13460 6697
+ 55 1806
+ 51 4141
+ 13462 13463
= 13464 6700
imp 13461 13465
imp 606 13466
+ 1814 4147
= 13468 8
+ 55 1814
+ 13470 4186
= 13471 532
imp 13469 13472
imp 606 13473
all 13474
+ 1826 4156
= 13476 8
+ 55 1826
+ 13478 4193
= 13479 217
imp 13477 13480
imp 625 13481
all 13482
all 13483
+ 55 1839
+ 13485 639
= 13486 217
imp 5275 13487
imp 625 13488
all 13489
all 13490
all 13491
spec 655 5242 668
spec 13492 13455 13493
spec 13484 54 13494
spec 13475 6692 13495
spec 13467 0 13496
mp 606 13497 674
+ 5050 4911
= 13499 6691
+ 1805 485
= 13501 1139
+ 55 485
+ 5293 13503
= 13504 6743
imp 13502 13505
imp 493 13506
+ 1813 501
= 13508 8
+ 1917 4213
= 13510 532
imp 13509 13511
imp 493 13512
all 13513
+ 1825 524
= 13515 8
+ 1924 4218
= 13517 217
imp 13516 13518
imp 537 13519
all 13520
all 13521
spec 5320 4911 5321
spec 13522 54 13523
spec 13514 6691 13524
spec 13507 8 13525
mp 493 13526 601
+ 5151 4986
= 13528 6778
imp 5150 13529
imp 858 13530
+ 1959 727
= 13532 882
imp 5158 13533
imp 858 13534
all 13535
+ 1966 736
= 13537 217
imp 5165 13538
imp 887 13539
all 13540
all 13541
spec 5357 4910 5358
spec 13542 1 13543
spec 13536 4906 13544
spec 13531 20 13545
mp 858 13546 931
mp 5148 13547 5213
mp 13500 13527 13548
mp 13459 13498 13549
= 9 13456
= 97 13454
+ 463 1806
= 6530 13553
+ 13553 0
= 13370 13555
imp 828 13556
imp 13554 13557
= 11123 8
= 13384 11
imp 1117 13560
imp 13559 13561
all 13562
= 13440 8
+ 13440 20
= 13565 11
imp 187 13566
imp 13564 13567
all 13568
all 13569
spec 194 97 309
spec 13570 9 13571
spec 13563 13454 13572
spec 13558 13456 13573
= 6530 0
+ 5243 5673
+ 5242 5672
= 13577 5242
+ 1806 2192
= 13579 1806
+ 5253 5677
= 13581 13462
imp 13580 13582
imp 493 13583
+ 1814 2198
= 13585 8
+ 1875 2237
= 13587 532
imp 13586 13588
imp 493 13589
all 13590
+ 1826 2207
= 13592 8
+ 1882 2244
= 13594 217
imp 13593 13595
imp 537 13596
all 13597
all 13598
+ 1890 566
= 13600 217
imp 5275 13601
imp 537 13602
all 13603
all 13604
all 13605
spec 582 5242 595
spec 13606 5672 13607
spec 13599 54 13608
spec 13591 5242 13609
spec 13584 0 13610
mp 493 13611 601
+ 5293 5707
= 13613 5293
imp 5292 13614
imp 858 13615
+ 1917 2276
= 13617 882
imp 5300 13618
imp 858 13619
all 13620
+ 1924 2283
= 13622 217
imp 5307 13623
imp 887 13624
all 13625
all 13626
+ 1932 639
= 13628 217
imp 5132 13629
imp 887 13630
all 13631
all 13632
all 13633
spec 924 5050 925
spec 13634 5245 13635
spec 13627 1 13636
spec 13621 5050 13637
spec 13616 8 13638
mp 858 13639 931
mp 5290 13640 5383
mp 13578 13612 13641
= 6530 5389
imp 88 13643
imp 5388 13644
= 11123 11
imp 187 13646
imp 1641 13647
all 13648
spec 1652 0 1653
spec 13649 5243 13650
spec 13645 5673 13651
mp 5387 13652 5446
mp 5756 13653 5789
subst 13575 13576 13454 13642 13654
mp 13552 13574 13655
+ 5498 5247
+ 4912 5246
= 13658 13455
+ 5505 5254
= 13660 13463
imp 4282 13661
imp 858 13662
= 4283 8
= 4285 882
imp 13664 13665
imp 858 13666
all 13667
= 4291 217
imp 4290 13669
imp 887 13670
all 13671
all 13672
spec 5529 5246 5530
spec 13673 1 13674
spec 13668 13455 13675
spec 13663 0 13676
mp 858 13677 931
+ 4952 5294
= 13679 13503
imp 2273 13680
imp 493 13681
= 4309 532
imp 5712 13683
imp 493 13684
all 13685
= 4313 217
imp 2282 13687
imp 537 13688
all 13689
all 13690
spec 5934 5245 5935
spec 13691 54 13692
spec 13686 4911 13693
spec 13682 8 13694
mp 493 13695 601
mp 5706 13696 5753
mp 13659 13678 13697
= 2046 5608
imp 187 13699
imp 2056 13700
spec 2369 5498 2370
spec 13701 5247 13702
mp 5607 13703 5624
mp 5386 13704 5494
subst 2191 13657 13456 13698 13705
subst 828 2190 13456 13706 2426
mp 13551 13656 13707
subst 13453 13457 6693 13550 13708
mp 13430 13452 13709
mp 5606 13710 5665
subst 13429 10898 5798 10970 13711
refl 13418
law 13713
subst 13428 13418 5798 13712 13714
= 13419 5798
= 13361 5834
= 13426 5836
imp 2774 13718
imp 13717 13719
= 13382 8
+ 13382 1
= 13722 11
imp 2774 13723
imp 13721 13724
all 13725
= 13404 8
+ 13404 20
= 13728 11
imp 187 13729
imp 13727 13730
all 13731
all 13732
spec 194 13419 309
spec 13733 1 13734
spec 13726 5798 13735
spec 13720 7173 13736
= 13361 0
+ 54 13368
+ 54 13360
= 13740 0
= 13368 5863
= 13360 0
= 13740 5608
imp 13743 13744
imp 2056 13745
= 13381 0
+ 54 13381
= 13748 11
imp 13747 13749
imp 2039 13750
all 13751
spec 2051 13368 2052
spec 13752 5498 13753
spec 13746 5863 13754
mp 5607 13755 5624
+ 481 5861
+ 55 13757
+ 13758 5247
+ 13757 5246
= 13760 5862
+ 55 11711
+ 13762 5254
= 13763 5871
imp 11766 13764
imp 606 13765
= 11767 8
= 11770 532
imp 13767 13768
imp 606 13769
all 13770
= 11777 217
imp 11775 13772
imp 625 13773
all 13774
all 13775
+ 11736 96
= 13777 8
+ 11784 639
= 13779 217
imp 13778 13780
imp 625 13781
all 13782
all 13783
all 13784
spec 655 13757 668
spec 13785 5246 13786
spec 13776 54 13787
spec 13771 5862 13788
spec 13766 0 13789
mp 606 13790 674
+ 51 5867
+ 13792 5294
= 13793 5906
imp 11464 13794
imp 493 13795
= 11808 532
imp 13120 13797
imp 493 13798
all 13799
= 11813 217
imp 11472 13801
imp 537 13802
all 13803
all 13804
+ 11818 566
= 13806 217
imp 10092 13807
imp 537 13808
all 13809
all 13810
all 13811
spec 582 5861 595
spec 13812 5245 13813
spec 13805 54 13814
spec 13800 5861 13815
spec 13796 8 13816
mp 493 13817 601
mp 13115 13818 13153
mp 13761 13791 13819
= 13367 13758
= 6476 11712
+ 11712 0
= 13360 13823
imp 187 13824
imp 13822 13825
= 6257 8
= 13381 11
imp 316 13828
imp 13827 13829
all 13830
= 13402 8
+ 13402 20
= 13833 11
imp 187 13834
imp 13832 13835
all 13836
all 13837
spec 194 13367 309
spec 13838 8 13839
spec 13831 13758 13840
spec 13826 5247 13841
= 6476 0
+ 51 13757
+ 13844 5673
+ 13757 5672
= 13846 13757
+ 51 11711
+ 13848 5677
= 13849 13762
imp 11909 13850
imp 493 13851
= 11910 8
= 12041 532
imp 13853 13854
imp 493 13855
all 13856
= 12046 217
imp 11917 13858
imp 537 13859
all 13860
all 13861
+ 12051 566
= 13863 217
imp 13778 13864
imp 537 13865
all 13866
all 13867
all 13868
spec 582 13757 595
spec 13869 5672 13870
spec 13862 54 13871
spec 13857 13757 13872
spec 13852 0 13873
mp 493 13874 601
+ 13792 5707
= 13876 13792
imp 11464 13877
imp 858 13878
= 11936 882
imp 13120 13880
imp 858 13881
all 13882
= 11940 217
imp 11472 13884
imp 887 13885
all 13886
all 13887
+ 11818 639
= 13889 217
imp 10092 13890
imp 887 13891
all 13892
all 13893
all 13894
spec 924 5861 925
spec 13895 5245 13896
spec 13888 1 13897
spec 13883 5861 13898
spec 13879 8 13899
mp 858 13900 931
mp 13115 13901 13153
mp 13847 13875 13902
= 4826 13844
= 4850 11991
+ 11991 0
= 6476 13906
imp 88 13907
imp 13905 13908
= 13401 8
+ 13401 20
= 13911 11
imp 187 13912
imp 13910 13913
all 13914
all 13915
spec 194 4826 309
spec 13916 0 13917
spec 6261 13844 13918
spec 13909 5673 13919
= 4850 0
+ 5501 5243
+ 5500 5242
= 13923 13757
+ 1412 1806
= 13925 11711
+ 5506 5253
= 13927 13848
imp 13926 13928
imp 858 13929
+ 1422 1814
= 13931 8
+ 1486 1875
= 13933 882
imp 13932 13934
imp 858 13935
all 13936
+ 1435 1826
= 13938 8
+ 1494 1882
= 13940 217
imp 13939 13941
imp 887 13942
all 13943
all 13944
+ 1449 96
= 13946 8
+ 1503 639
= 13948 217
imp 13947 13949
imp 887 13950
all 13951
all 13952
all 13953
spec 924 5500 925
spec 13954 5242 13955
spec 13945 1 13956
spec 13937 13757 13957
spec 13930 0 13958
mp 858 13959 931
+ 5538 5293
= 13961 13792
imp 6036 13962
imp 858 13963
+ 1531 1917
= 13965 882
imp 6043 13966
imp 858 13967
all 13968
+ 1539 1924
= 13970 217
imp 6050 13971
imp 887 13972
all 13973
all 13974
+ 1548 639
= 13976 217
imp 6058 13977
imp 887 13978
all 13979
all 13980
all 13981
spec 924 5499 925
spec 13982 5050 13983
spec 13975 1 13984
spec 13969 5861 13985
spec 13964 8 13986
mp 858 13987 931
mp 6034 13988 6129
mp 13924 13960 13989
= 96 1413
+ 1413 0
= 4850 13992
imp 325 13993
imp 13991 13994
= 4873 11
imp 2034 13996
imp 6385 13997
all 13998
all 13649
spec 194 20 309
spec 14000 96 14001
spec 13999 5501 14002
spec 13995 5243 14003
mp 5606 14004 5665
mp 5387 14005 5446
subst 13921 13922 13844 13990 14006
mp 13904 13920 14007
mp 5756 14008 5789
subst 13843 13845 13758 13903 14009
mp 13821 13842 14010
mp 5386 14011 5494
subst 13743 13759 5863 13820 14012
mp 13742 13756 14013
subst 13741 5864 5798 5972 14014
spec 197 13368 309
subst 13738 13739 5798 14015 14016
mp 13716 13737 14017
mp 7275 14018 7829
subst 13427 10258 5798 10321 14019
subst 13427 5798 13418 13715 14020
mp 13424 13425 14021
intro 14022
mp 13380 13422 14023
+ 13370 0
= 14025 6476
imp 14026 83
all 14027
imp 14028 83
+ 13384 0
= 14030 6257
imp 14031 83
all 14032
imp 14033 83
+ 6257 8
= 13390 14035
imp 14036 83
all 14037
imp 14038 83
imp 366 14039
imp 14034 14040
+ 13441 0
= 14042 13402
imp 14043 83
all 14044
imp 14045 83
+ 13443 0
+ 13402 8
= 14047 14048
imp 14049 83
all 14050
imp 14051 83
imp 92 14052
imp 14046 14053
all 14054
+ 236 111
+ 14056 322
+ 14057 0
= 14058 96
imp 14059 83
all 14060
imp 14061 83
+ 14057 20
+ 14063 0
= 14064 119
imp 14065 83
all 14066
imp 14067 83
imp 92 14068
imp 14062 14069
all 14070
all 14071
spec 128 13417 309
spec 14072 13367 14073
spec 14055 20 14074
spec 14041 8 14075
+ 6530 0
= 14077 4850
imp 14078 83
all 14079
imp 14080 83
= 11124 4873
imp 14082 83
all 14083
imp 14084 83
= 14030 6489
imp 14086 83
all 14087
imp 14088 83
imp 3875 14089
imp 14085 14090
+ 13440 0
= 14092 13401
imp 14093 83
all 14094
imp 14095 83
+ 13565 0
+ 13401 8
= 14097 14098
imp 14099 83
all 14100
imp 14101 83
imp 92 14102
imp 14096 14103
all 14104
+ 14056 0
= 14106 96
imp 14107 83
all 14108
imp 14109 83
+ 14056 20
+ 14111 0
= 14112 119
imp 14113 83
all 14114
imp 14115 83
imp 92 14116
imp 14110 14117
all 14118
all 14119
spec 128 97 309
spec 14120 4826 14121
spec 14105 9 14122
spec 14091 0 14123
= 11124 6530
imp 14125 83
all 14126
imp 14127 83
imp 92 14128
imp 12866 14129
= 3999 4674
imp 14131 83
all 14132
imp 14133 83
imp 92 14134
imp 12870 14135
all 14136
spec 4022 20 4023
spec 14137 0 14138
spec 14130 96 14139
mp 116 14140 309
spec 93 96 4737
mp 4724 14142 309
mp 370 14141 14143
mp 14081 14124 14144
mp 166 14145 309
mp 14029 14076 14146
mp 101 14147 309
mp 13376 14024 14148
mp 13366 13369 14149
intro 14150
mp 13356 13359 14151
intro 14152
intro 14153
intro 14154
gen 14155
gen 14156
gen 14157
gen 14158
spec 13355 228 14159
spec 13350 236 14160
spec 13336 206 14161
spec 13323 111 14162
mp 243 14163 309
mp 250 14164 309
mp 256 14165 309
mp 286 309 14166
mp 287 13319 14167
intro 14168
imp 9986 10428
imp 12947 14170
imp 4767 14171
imp 6576 14172
imp 6587 14173
= 236 331
= 10 228
imp 14176 83
all 14177
imp 14178 83
imp 9990 14179
imp 12958 14180
imp 4781 14181
imp 14175 14182
imp 13327 14183
all 14184
= 4803 4787
imp 14186 83
all 14187
imp 14188 83
= 20 342
+ 342 0
= 14191 20
imp 14192 83
all 14193
imp 14194 83
imp 13320 378
imp 14195 14196
imp 4797 14197
imp 14190 14198
imp 14189 14199
all 14200
all 14201
v n13
+ 14203 0
= 14204 4802
imp 14205 83
all 14206
imp 14207 83
s 4787
= 20 14209
= 8 4802
imp 4724 378
imp 7945 14212
imp 14211 14213
imp 14210 14214
imp 14208 14215
all 14216
all 14217
all 14218
v n14
+ 14220 0
= 14221 207
imp 14222 83
all 14223
imp 14224 83
= 20 267
= 8 14203
imp 14227 14213
imp 14226 14228
imp 14225 14229
all 14230
all 14231
all 14232
all 14233
= 8 207
imp 14235 14213
imp 14226 14236
imp 12870 14237
all 14238
all 14239
all 14240
all 14241
all 14242
imp 105 83
spec 13357 0 13358
+ 4855 206
+ 14246 20
+ 14247 111
+ 14248 8
s 14249
+ 14250 0
= 14251 14249
imp 14252 83
all 14253
imp 14254 83
+ 117 207
+ 14256 8
+ 14257 96
+ 14258 0
spec 143 14259 309
+ 206 322
+ 14261 20
+ 14262 267
+ 14263 8
+ 14264 96
+ 14265 0
= 14266 14249
imp 14267 83
all 14268
imp 14269 83
= 14251 14265
imp 14271 83
all 14272
imp 14273 83
+ 5035 236
+ 14275 96
+ 14276 207
+ 14277 20
s 14278
+ 14279 0
+ 236 264
+ 14281 96
+ 14282 322
+ 14283 20
+ 14284 111
= 14280 14285
imp 14286 83
all 14287
imp 14288 83
+ 14285 0
= 14290 8
imp 14291 83
all 14292
imp 14293 83
= 14280 8
imp 14295 83
all 14296
imp 14297 83
imp 14294 14298
imp 14289 14299
+ 6446 228
+ 14301 111
+ 14302 206
+ 14303 96
s 14304
+ 14305 0
= 14306 20
imp 14307 83
all 14308
imp 14309 83
= 14306 8
imp 14311 83
all 14312
imp 14313 83
imp 92 14314
imp 14310 14315
all 14316
+ 207 267
+ 14318 8
+ 14319 280
+ 14320 0
+ 14321 20
s 14259
spec 109 14323 309
spec 14317 14322 14324
spec 14300 14259 14325
+ 14323 54
= 14327 14322
spec 14272 54 309
+ 14250 54
= 14330 0
+ 55 8606
= 0 14265
= 14265 0
+ 199 497
+ 463 14335
+ 55 14336
+ 51 2374
+ 14337 14338
+ 14336 2374
= 14340 8606
+ 482 520
+ 464 14342
+ 199 2208
+ 14343 14344
+ 464 521
= 14345 14346
+ 55 14343
+ 51 14344
+ 14348 14349
+ 55 14346
= 14350 14351
imp 14347 14352
imp 606 14353
+ 483 541
+ 465 14355
+ 482 2218
+ 14356 14357
= 14358 8
+ 55 14356
+ 51 14357
+ 14360 14361
= 14362 532
imp 14359 14363
imp 606 14364
all 14365
+ 499 561
+ 466 14367
+ 543 1195
+ 522 14369
+ 494 14370
+ 483 14371
+ 14368 14372
= 14373 8
+ 55 14368
+ 51 14372
+ 14375 14376
= 14377 217
imp 14374 14378
imp 625 14379
all 14380
all 14381
* 54 231
+ 14383 467
+ 558 14384
+ 538 14385
+ 522 14386
+ 494 14387
+ 14388 96
= 14389 8
+ 55 14388
+ 14391 639
= 14392 217
imp 14390 14393
imp 625 14394
all 14395
all 14396
all 14397
spec 655 14336 668
spec 14398 2374 14399
spec 14382 54 14400
spec 14366 8606 14401
spec 14354 0 14402
mp 606 14403 674
+ 14335 2199
= 14405 498
+ 14342 2208
= 14407 521
+ 55 14342
+ 14409 2211
= 14410 2813
imp 14408 14411
imp 606 14412
+ 14355 2218
= 14414 8
+ 55 14355
+ 14416 2221
= 14417 532
imp 14415 14418
imp 606 14419
all 14420
+ 14367 14371
= 14422 8
+ 55 14367
+ 51 14371
+ 14424 14425
= 14426 217
imp 14423 14427
imp 625 14428
all 14429
all 14430
+ 14387 96
= 14432 8
+ 55 14387
+ 14434 639
= 14435 217
imp 14433 14436
imp 625 14437
all 14438
all 14439
all 14440
spec 655 14335 668
spec 14441 2199 14442
spec 14431 54 14443
spec 14421 498 14444
spec 14413 8 14445
mp 606 14446 674
= 4430 520
+ 51 520
+ 14449 2244
= 14450 618
imp 14448 14451
imp 493 14452
+ 51 541
+ 14454 2252
= 14455 532
imp 4438 14456
imp 493 14457
all 14458
+ 561 14370
= 14460 8
+ 51 561
+ 55 14370
+ 14462 14463
= 14464 217
imp 14461 14465
imp 537 14466
all 14467
all 14468
+ 14386 96
= 14470 8
+ 51 14386
+ 14472 566
= 14473 217
imp 14471 14474
imp 537 14475
all 14476
all 14477
all 14478
spec 582 497 595
spec 14479 2198 14480
spec 14469 54 14481
spec 14459 497 14482
spec 14453 20 14483
mp 493 14484 601
= 3085 519
= 4454 689
imp 14486 14487
imp 606 14488
= 4459 532
imp 3094 14490
imp 606 14491
all 14492
+ 560 14369
= 14494 8
+ 51 14369
+ 708 14496
= 14497 217
imp 14495 14498
imp 625 14499
all 14500
all 14501
+ 14385 96
= 14503 8
+ 55 14385
+ 14505 639
= 14506 217
imp 14504 14507
imp 625 14508
all 14509
all 14510
all 14511
spec 655 496 668
spec 14512 1424 14513
spec 14502 54 14514
spec 14493 496 14515
spec 14489 96 14516
mp 606 14517 674
= 3124 518
= 3126 735
imp 14519 14520
imp 606 14521
= 3133 532
imp 3132 14523
imp 606 14524
all 14525
+ 559 1195
= 14527 8
+ 51 1195
+ 754 14529
= 14530 217
imp 14528 14531
imp 625 14532
all 14533
all 14534
+ 14384 96
= 14536 8
+ 55 14384
+ 14538 639
= 14539 217
imp 14537 14540
imp 625 14541
all 14542
all 14543
all 14544
spec 655 495 668
spec 14545 1146 14546
spec 14535 54 14547
spec 14526 495 14548
spec 14522 111 14549
mp 606 14550 674
spec 3148 207 3161
mp 606 14552 674
mp 3144 14553 806
mp 3119 14551 14554
mp 3079 14518 14555
mp 4425 14485 14556
mp 14406 14447 14557
mp 14341 14404 14558
= 20 14338
= 14321 14337
+ 463 14343
= 14264 14562
+ 14562 0
= 14265 14564
imp 316 14565
imp 14563 14566
= 14284 8
= 14285 11
imp 325 14569
imp 14568 14570
all 14571
+ 228 244
+ 14573 111
+ 14574 264
+ 14575 96
= 14576 8
+ 14576 20
= 14578 11
imp 187 14579
imp 14577 14580
all 14581
all 14582
spec 194 14321 309
spec 14583 20 14584
spec 14572 14337 14585
spec 14567 14338 14586
= 14264 0
+ 51 14336
+ 481 2437
+ 55 14590
+ 14589 14591
+ 14336 14590
= 14593 14336
+ 199 2445
+ 14343 14595
= 14596 14343
+ 51 14343
+ 55 14595
+ 14598 14599
= 14600 14348
imp 14597 14601
imp 493 14602
+ 482 2454
+ 14356 14604
= 14605 8
+ 51 14356
+ 55 14604
+ 14607 14608
= 14609 532
imp 14606 14610
imp 493 14611
all 14612
+ 499 14370
+ 483 14614
+ 14368 14615
= 14616 8
+ 51 14368
+ 55 14615
+ 14618 14619
= 14620 217
imp 14617 14621
imp 537 14622
all 14623
all 14624
+ 51 14388
+ 14626 566
= 14627 217
imp 14390 14628
imp 537 14629
all 14630
all 14631
all 14632
spec 582 14336 595
spec 14633 14590 14634
spec 14625 54 14635
spec 14613 14336 14636
spec 14603 0 14637
mp 493 14638 601
+ 14335 2437
= 14640 14335
+ 14342 2445
= 14642 14342
+ 14409 2570
= 14644 14409
imp 14643 14645
imp 606 14646
+ 14355 2454
= 14648 8
+ 14416 2583
= 14650 532
imp 14649 14651
imp 606 14652
all 14653
+ 14367 14614
= 14655 8
+ 51 14614
+ 14424 14657
= 14658 217
imp 14656 14659
imp 625 14660
all 14661
all 14662
spec 14441 2437 14442
spec 14663 54 14664
spec 14654 14335 14665
spec 14647 8 14666
mp 606 14667 674
+ 14449 2482
= 14669 14449
imp 14448 14670
imp 858 14671
+ 14454 2488
= 14673 882
imp 4438 14674
imp 858 14675
all 14676
+ 51 14370
+ 14462 14678
= 14679 217
imp 14461 14680
imp 887 14681
all 14682
all 14683
+ 14472 639
= 14685 217
imp 14471 14686
imp 887 14687
all 14688
all 14689
all 14690
spec 924 497 925
spec 14691 2198 14692
spec 14684 1 14693
spec 14677 497 14694
spec 14672 20 14695
mp 858 14696 931
mp 4425 14697 14556
mp 14641 14668 14698
mp 14594 14639 14699
= 0 14591
= 14320 14589
+ 481 14343
= 14263 14703
+ 14703 0
= 14264 14705
imp 88 14706
imp 14704 14707
= 14283 8
= 14284 11
imp 187 14710
imp 14709 14711
all 14712
= 14575 8
+ 14575 20
= 14715 11
imp 187 14716
imp 14714 14717
all 14718
all 14719
spec 194 14320 309
spec 14720 0 14721
spec 14713 14589 14722
spec 14708 14591 14723
= 14263 0
+ 463 9071
+ 51 14726
+ 481 4148
+ 51 14728
+ 14727 14729
+ 14726 14728
= 14731 14336
+ 464 9079
+ 199 4157
+ 14733 14734
= 14735 14343
+ 51 14733
+ 51 14734
+ 14737 14738
= 14739 14598
imp 14736 14740
imp 858 14741
+ 465 9088
+ 482 4167
+ 14743 14744
= 14745 8
+ 51 14743
+ 51 14744
+ 14747 14748
= 14749 882
imp 14746 14750
imp 858 14751
all 14752
+ 466 9098
+ 517 1852
+ 499 14755
+ 483 14756
+ 14754 14757
= 14758 8
+ 51 14754
+ 51 14757
+ 14760 14761
= 14762 217
imp 14759 14763
imp 887 14764
all 14765
all 14766
+ 14383 54
+ 558 14768
+ 543 14769
+ 522 14770
+ 494 14771
+ 14772 96
= 14773 8
+ 51 14772
+ 14775 639
= 14776 217
imp 14774 14777
imp 887 14778
all 14779
all 14780
all 14781
spec 924 14726 925
spec 14782 14728 14783
spec 14767 1 14784
spec 14753 14336 14785
spec 14742 0 14786
mp 858 14787 931
+ 9071 4148
= 14789 14335
+ 9079 4157
= 14791 14342
+ 55 9079
+ 14793 4160
= 14794 14409
imp 14792 14795
imp 606 14796
+ 9088 4167
= 14798 8
+ 55 9088
+ 14800 4170
= 14801 532
imp 14799 14802
imp 606 14803
all 14804
+ 9098 14756
= 14806 8
+ 55 9098
+ 51 14756
+ 14808 14809
= 14810 217
imp 14807 14811
imp 625 14812
all 14813
all 14814
+ 14771 96
= 14816 8
+ 55 14771
+ 14818 639
= 14819 217
imp 14817 14820
imp 625 14821
all 14822
all 14823
all 14824
spec 655 9071 668
spec 14825 4148 14826
spec 14815 54 14827
spec 14805 14335 14828
spec 14797 8 14829
mp 606 14830 674
= 9581 520
+ 9120 4193
= 14833 14449
imp 14832 14834
imp 858 14835
+ 9126 4201
= 14837 882
imp 9589 14838
imp 858 14839
all 14840
+ 8787 14755
= 14842 8
+ 51 14755
+ 9133 14844
= 14845 217
imp 14843 14846
imp 887 14847
all 14848
all 14849
+ 14770 96
= 14851 8
+ 51 14770
+ 14853 639
= 14854 217
imp 14852 14855
imp 887 14856
all 14857
all 14858
all 14859
spec 924 8757 925
spec 14860 4147 14861
spec 14850 1 14862
spec 14841 497 14863
spec 14836 20 14864
mp 858 14865 931
= 987 519
= 9605 689
imp 14867 14868
imp 493 14869
= 9610 532
imp 996 14871
imp 493 14872
all 14873
+ 904 1852
= 14875 8
+ 55 1852
+ 8873 14877
= 14878 217
imp 14876 14879
imp 537 14880
all 14881
all 14882
+ 14769 96
= 14884 8
+ 51 14769
+ 14886 566
= 14887 217
imp 14885 14888
imp 537 14889
all 14890
all 14891
all 14892
spec 582 860 595
spec 14893 501 14894
spec 14883 54 14895
spec 14874 496 14896
spec 14870 96 14897
mp 493 14898 601
= 1029 518
= 1032 735
imp 14900 14901
imp 606 14902
= 1040 532
imp 1038 14904
imp 606 14905
all 14906
+ 903 1851
= 14908 8
+ 1048 1983
= 14910 217
imp 14909 14911
imp 625 14912
all 14913
all 14914
+ 14768 96
= 14916 8
+ 55 14768
+ 14918 639
= 14919 217
imp 14917 14920
imp 625 14921
all 14922
all 14923
all 14924
spec 655 859 668
spec 14925 500 14926
spec 14915 54 14927
spec 14907 495 14928
spec 14903 111 14929
mp 606 14930 674
spec 1068 207 1091
mp 606 14932 674
mp 1063 14933 1102
mp 1023 14931 14934
mp 981 14899 14935
mp 9576 14866 14936
mp 14790 14831 14937
mp 14732 14788 14938
= 280 14729
= 14319 14727
+ 481 14733
= 14262 14942
+ 14942 0
= 14263 14944
imp 3607 14945
imp 14943 14946
= 14282 8
= 14283 11
imp 1389 14949
imp 14948 14950
all 14951
= 14574 8
+ 14574 20
= 14954 11
imp 187 14955
imp 14953 14956
all 14957
all 14958
spec 194 14319 309
spec 14959 280 14960
spec 14952 14727 14961
spec 14947 14729 14962
= 14262 0
+ 51 9150
+ 51 2510
+ 14965 14966
+ 9150 2510
= 14968 14726
+ 199 9079
+ 464 2445
+ 14970 14971
= 14972 14733
+ 51 14970
+ 51 14971
+ 14974 14975
= 14976 14737
imp 14973 14977
imp 858 14978
+ 482 9088
+ 465 2454
+ 14980 14981
= 14982 8
+ 51 14980
+ 51 14981
+ 14984 14985
= 14986 882
imp 14983 14987
imp 858 14988
all 14989
+ 483 9098
+ 466 14614
+ 14991 14992
= 14993 8
+ 51 14991
+ 51 14992
+ 14995 14996
= 14997 217
imp 14994 14998
imp 887 14999
all 15000
all 15001
+ 499 14771
+ 15003 96
= 15004 8
+ 51 15003
+ 15006 639
= 15007 217
imp 15005 15008
imp 887 15009
all 15010
all 15011
all 15012
spec 924 9150 925
spec 15013 2510 15014
spec 15002 1 15015
spec 14990 14726 15016
spec 14979 0 15017
mp 858 15018 931
+ 9071 2437
= 15020 9071
+ 9079 2445
= 15022 9079
+ 9082 2448
= 15024 14793
imp 15023 15025
imp 493 15026
+ 9088 2454
= 15028 8
+ 9091 2457
= 15030 532
imp 15029 15031
imp 493 15032
all 15033
+ 9098 14614
= 15035 8
+ 55 14614
+ 9101 15037
= 15038 217
imp 15036 15039
imp 537 15040
all 15041
all 15042
+ 51 14771
+ 15044 566
= 15045 217
imp 14817 15046
imp 537 15047
all 15048
all 15049
all 15050
spec 582 9071 595
spec 15051 2437 15052
spec 15043 54 15053
spec 15034 9071 15054
spec 15027 8 15055
mp 493 15056 601
= 8991 8766
+ 9120 2482
= 15059 9120
imp 15058 15060
imp 858 15061
+ 9126 2488
= 15063 882
imp 8999 15064
imp 858 15065
all 15066
+ 8787 14370
= 15068 8
+ 9133 14678
= 15070 217
imp 15069 15071
imp 887 15072
all 15073
all 15074
spec 14860 2198 14861
spec 15075 1 15076
spec 15067 8757 15077
spec 15062 20 15078
mp 858 15079 931
= 8856 873
= 9015 8858
imp 15081 15082
imp 858 15083
= 9020 882
imp 8865 15085
imp 858 15086
all 15087
+ 904 14369
= 15089 8
+ 8873 14496
= 15091 217
imp 15090 15092
imp 887 15093
all 15094
all 15095
+ 14886 639
= 15097 217
imp 14885 15098
imp 887 15099
all 15100
all 15101
all 15102
spec 924 860 925
spec 15103 1424 15104
spec 15096 1 15105
spec 15088 860 15106
spec 15084 96 15107
mp 858 15108 931
= 6931 872
= 8892 1031
imp 15110 15111
imp 606 15112
= 8899 532
imp 8898 15114
imp 606 15115
all 15116
+ 903 1195
= 15118 8
+ 1048 14529
= 15120 217
imp 15119 15121
imp 625 15122
all 15123
all 15124
spec 14925 1146 14926
spec 15125 54 15126
spec 15117 859 15127
spec 15113 111 15128
mp 606 15129 674
spec 6955 207 6967
mp 606 15131 674
mp 606 15132 674
mp 8887 15130 15133
mp 8850 15109 15134
mp 8986 15080 15135
mp 15021 15057 15136
mp 14969 15019 15137
= 8 14966
= 14318 14965
+ 481 14970
= 14261 15141
+ 15141 0
= 14262 15143
imp 187 15144
imp 15142 15145
= 14281 8
= 14282 11
imp 316 15148
imp 15147 15149
all 15150
= 14573 8
+ 14573 20
= 15153 11
imp 187 15154
imp 15152 15155
all 15156
all 15157
spec 194 14318 309
spec 15158 8 15159
spec 15151 14965 15160
spec 15146 14966 15161
= 14261 0
+ 51 2112
+ 481 3434
+ 51 15165
+ 15164 15166
+ 2112 15165
= 15168 9150
+ 199 1827
+ 199 3444
+ 15170 15171
= 15172 14970
+ 51 15170
+ 51 15171
+ 15174 15175
= 15176 14974
imp 15173 15177
imp 858 15178
+ 482 1840
+ 482 3455
+ 15180 15181
= 15182 8
+ 51 15180
+ 51 15181
+ 15184 15185
= 15186 882
imp 15183 15187
imp 858 15188
all 15189
+ 483 12122
+ 538 1851
+ 522 15192
+ 499 15193
+ 483 15194
+ 15191 15195
= 15196 8
+ 51 15191
+ 51 15195
+ 15198 15199
= 15200 217
imp 15197 15201
imp 887 15202
all 15203
all 15204
+ 14383 1
+ 1194 15206
+ 543 15207
+ 522 15208
+ 499 15209
+ 15210 96
= 15211 8
+ 51 15210
+ 15213 639
= 15214 217
imp 15212 15215
imp 887 15216
all 15217
all 15218
all 15219
spec 924 2112 925
spec 15220 15165 15221
spec 15205 1 15222
spec 15190 9150 15223
spec 15179 0 15224
mp 858 15225 931
+ 1815 3434
= 15227 9071
+ 1827 3444
= 15229 9079
+ 1831 3447
= 15231 9082
imp 15230 15232
imp 858 15233
+ 1840 3455
= 15235 8
+ 1844 3458
= 15237 882
imp 15236 15238
imp 858 15239
all 15240
+ 12122 15194
= 15242 8
+ 51 15194
+ 12125 15244
= 15245 217
imp 15243 15246
imp 887 15247
all 15248
all 15249
+ 15209 96
= 15251 8
+ 51 15209
+ 15253 639
= 15254 217
imp 15252 15255
imp 887 15256
all 15257
all 15258
all 15259
spec 924 1815 925
spec 15260 3434 15261
spec 15250 1 15262
spec 15241 9071 15263
spec 15234 8 15264
mp 858 15265 931
+ 1814 3433
= 15267 8757
+ 1826 3443
= 15269 8766
+ 1882 3495
= 15271 9120
imp 15270 15272
imp 858 15273
+ 1839 3454
= 15275 8
+ 1890 3503
= 15277 882
imp 15276 15278
imp 858 15279
all 15280
+ 12121 15193
= 15282 8
+ 51 15193
+ 12164 15284
= 15285 217
imp 15283 15286
imp 887 15287
all 15288
all 15289
+ 15208 96
= 15291 8
+ 51 15208
+ 15293 639
= 15294 217
imp 15292 15295
imp 887 15296
all 15297
all 15298
all 15299
spec 924 1814 925
spec 15300 3433 15301
spec 15290 1 15302
spec 15281 8757 15303
spec 15274 20 15304
mp 858 15305 931
= 5114 860
= 5122 873
+ 1924 3537
= 15309 8858
imp 15308 15310
imp 858 15311
+ 1838 3453
= 15313 8
+ 1932 3545
= 15315 882
imp 15314 15316
imp 858 15317
all 15318
+ 12120 15192
= 15320 8
+ 51 15192
+ 12198 15322
= 15323 217
imp 15321 15324
imp 887 15325
all 15326
all 15327
+ 15207 96
= 15329 8
+ 51 15207
+ 15331 639
= 15332 217
imp 15330 15333
imp 887 15334
all 15335
all 15336
all 15337
spec 924 1813 925
spec 15338 3432 15339
spec 15328 1 15340
spec 15319 860 15341
spec 15312 96 15342
mp 858 15343 931
= 5164 872
= 5166 1031
imp 15345 15346
imp 493 15347
+ 1974 3579
= 15349 532
imp 8396 15350
imp 493 15351
all 15352
+ 8283 1851
= 15354 8
+ 55 1851
+ 12225 15356
= 15357 217
imp 15355 15358
imp 537 15359
all 15360
all 15361
+ 15206 96
= 15363 8
+ 51 15206
+ 15365 566
= 15366 217
imp 15364 15367
imp 537 15368
all 15369
all 15370
all 15371
spec 582 1812 595
spec 15372 500 15373
spec 15362 54 15374
spec 15353 859 15375
spec 15348 111 15376
mp 493 15377 601
spec 5190 207 5210
mp 606 15379 674
mp 493 15380 601
mp 8385 15378 15381
mp 15307 15344 15382
mp 15268 15306 15383
mp 15228 15266 15384
mp 15169 15226 15385
= 267 15166
= 207 15164
+ 481 15170
= 206 15389
+ 15389 0
= 14261 15391
imp 1389 15392
imp 15390 15393
= 14281 11
imp 1395 15395
imp 12252 15396
all 15397
= 228 8
= 12892 11
imp 187 15400
imp 15399 15401
all 15402
all 15403
spec 194 207 309
spec 15404 267 15405
spec 15398 15164 15406
spec 15394 15166 15407
= 0 15389
= 15389 0
spec 6 207 309
+ 1 2112
+ 1 15170
= 15413 5
= 15170 0
+ 1 1827
= 15416 5
= 1827 0
+ 1 1826
= 15419 5
= 1826 0
+ 1 1825
= 15422 5
= 1825 0
+ 1 1824
= 15425 5
= 1824 0
+ 207 1
add0 207
law 15429
= 1824 2
spec 56 207 309
refl 1812
law 15433
subst 15431 494 207 15432 15434
subst 15427 15428 207 15430 15435
refl 2130
law 15437
subst 15426 1812 207 15436 15438
+ 0 1824
= 1825 15440
refl 1813
law 15442
subst 15441 483 1 1682 15443
subst 15424 2130 583 15439 15444
subst 15424 583 207 15411 15445
refl 2126
law 15447
subst 15423 1813 207 15446 15448
+ 0 1825
= 1826 15450
refl 1814
law 15452
subst 15451 482 1 1760 15453
subst 15421 2126 583 15449 15454
subst 15421 583 207 15411 15455
refl 2122
law 15457
subst 15420 1814 207 15456 15458
+ 0 1826
= 1827 15460
refl 1815
law 15462
subst 15461 199 1 1703 15463
subst 15418 2122 583 15459 15464
subst 15418 583 207 15411 15465
refl 2118
law 15467
subst 15417 1815 207 15466 15468
+ 0 1827
= 15170 15470
refl 2112
law 15472
subst 15471 481 1 1714 15473
subst 15415 2118 583 15469 15474
subst 15415 583 207 15411 15475
refl 15412
law 15477
subst 15414 2112 207 15476 15478
+ 0 15170
= 15389 15480
refl 15164
law 15482
subst 15481 51 1 1725 15483
subst 15410 15412 583 15479 15484
subst 15410 583 207 15411 15485
subst 15409 15164 207 15486 15483
mp 15388 15408 15487
+ 51 2032
+ 51 1635
+ 15489 15490
+ 2032 1635
= 15492 15165
+ 199 526
+ 199 1436
+ 15494 15495
= 15496 15171
+ 51 15494
+ 51 15495
+ 15498 15499
= 15500 15175
imp 15497 15501
imp 858 15502
+ 482 547
+ 482 1450
+ 15504 15505
= 15506 8
+ 51 15504
+ 51 15505
+ 15508 15509
= 15510 882
imp 15507 15511
imp 858 15512
all 15513
+ 483 1854
+ 483 1465
+ 15515 15516
= 15517 8
+ 51 15515
+ 51 15516
+ 15519 15520
= 15521 217
imp 15518 15522
imp 887 15523
all 15524
all 15525
* 1 231
+ 15527 54
+ 1194 15528
+ 543 15529
+ 522 15530
+ 499 15531
+ 15532 96
= 15533 8
+ 51 15532
+ 15535 639
= 15536 217
imp 15534 15537
imp 887 15538
all 15539
all 15540
all 15541
spec 924 2032 925
spec 15542 1635 15543
spec 15526 1 15544
spec 15514 15165 15545
spec 15503 0 15546
mp 858 15547 931
= 3639 3444
= 3641 3447
imp 15549 15550
imp 858 15551
= 3648 882
imp 3647 15553
imp 858 15554
all 15555
+ 1854 1465
= 15557 8
+ 1857 1468
= 15559 217
imp 15558 15560
imp 887 15561
all 15562
all 15563
+ 15531 96
= 15565 8
+ 51 15531
+ 15567 639
= 15568 217
imp 15566 15569
imp 887 15570
all 15571
all 15572
all 15573
spec 924 503 925
spec 15574 1423 15575
spec 15564 1 15576
spec 15556 3434 15577
spec 15552 8 15578
mp 858 15579 931
= 3667 3443
= 3669 3495
imp 15581 15582
imp 858 15583
= 3676 882
imp 3675 15585
imp 858 15586
all 15587
+ 1853 1464
= 15589 8
+ 1899 1513
= 15591 217
imp 15590 15592
imp 887 15593
all 15594
all 15595
+ 15530 96
= 15597 8
+ 51 15530
+ 15599 639
= 15600 217
imp 15598 15601
imp 887 15602
all 15603
all 15604
all 15605
spec 924 502 925
spec 15606 1422 15607
spec 15596 1 15608
spec 15588 3433 15609
spec 15584 20 15610
mp 858 15611 931
= 3695 3442
= 3697 3537
imp 15613 15614
imp 858 15615
= 3704 882
imp 3703 15617
imp 858 15618
all 15619
+ 1852 1196
= 15621 8
+ 1941 1556
= 15623 217
imp 15622 15624
imp 887 15625
all 15626
all 15627
+ 15529 96
= 15629 8
+ 51 15529
+ 15631 639
= 15632 217
imp 15630 15633
imp 887 15634
all 15635
all 15636
all 15637
spec 924 501 925
spec 15638 1147 15639
spec 15628 1 15640
spec 15620 3432 15641
spec 15616 96 15642
mp 858 15643 931
= 2311 523
= 3719 3573
imp 15645 15646
imp 493 15647
= 3724 532
imp 2319 15649
imp 493 15650
all 15651
+ 1851 1195
= 15653 8
+ 1983 1336
= 15655 217
imp 15654 15656
imp 537 15657
all 15658
all 15659
+ 15528 96
= 15661 8
+ 51 15528
+ 15663 566
= 15664 217
imp 15662 15665
imp 537 15666
all 15667
all 15668
all 15669
spec 582 500 595
spec 15670 1146 15671
spec 15660 54 15672
spec 15652 500 15673
spec 15648 111 15674
mp 493 15675 601
spec 2334 207 2354
mp 858 15677 931
mp 606 15678 674
mp 2306 15676 15679
mp 3690 15644 15680
mp 3662 15612 15681
mp 3634 15580 15682
mp 15493 15548 15683
= 111 15490
= 54 15489
+ 481 15494
= 54 15687
+ 15687 0
= 656 15689
imp 2034 15690
imp 15688 15691
spec 2045 15489 2053
spec 15692 15490 15693
spec 2060 2032 2062
= 54 503
spec 2066 503 2072
= 54 502
spec 2076 502 2082
= 54 501
spec 2086 501 2092
= 54 500
spec 2096 500 2102
= 54 2097
imp 2057 15704
+ 543 0
= 8 15706
imp 88 15707
all 15708
spec 204 207 309
spec 15709 54 15710
spec 15705 54 15711
mp 2094 15712 2105
mp 15702 15703 15713
mp 15700 15701 15714
mp 15698 15699 15715
mp 15696 15697 15716
mp 2033 15695 15717
mp 15686 15694 15718
+ 481 15495
= 0 15720
= 15720 0
+ 1 1635
+ 1 15495
= 15724 5
= 15495 0
+ 1 1436
= 15727 5
= 1436 0
+ 1 1435
= 15730 5
= 1435 0
+ 1 1162
= 15733 5
= 1162 0
+ 207 1161
= 15736 259
= 1161 0
= 1161 2
spec 52 207 309
refl 1146
law 15741
subst 15739 499 1 15740 15742
subst 15738 857 1 1680 15743
refl 1676
law 15745
subst 15737 1146 1 15744 15746
+ 0 1161
= 1162 15748
refl 1147
law 15750
subst 15749 466 111 2137 15751
subst 15735 1676 2133 15747 15752
subst 15735 2133 111 2135 15753
refl 1669
law 15755
subst 15734 1147 111 15754 15756
+ 0 1162
= 1435 15758
refl 1422
law 15760
subst 15759 482 1 1760 15761
subst 15732 1669 2115 15757 15762
subst 15732 2115 111 2116 15763
refl 1665
law 15765
subst 15731 1422 111 15764 15766
+ 0 1435
= 1436 15768
refl 1423
law 15770
subst 15769 199 1 1703 15771
subst 15729 1665 2115 15767 15772
subst 15729 2115 111 2116 15773
refl 1661
law 15775
subst 15728 1423 111 15774 15776
+ 0 1436
= 15495 15778
refl 1635
law 15780
subst 15779 481 1 1714 15781
subst 15726 1661 2115 15777 15782
subst 15726 2115 111 2116 15783
refl 15723
law 15785
subst 15725 1635 111 15784 15786
+ 0 15495
= 15720 15788
refl 15490
law 15790
subst 15789 51 1 1725 15791
subst 15722 15723 2115 15787 15792
subst 15722 2115 111 2116 15793
subst 15721 15490 111 15794 15791
mp 15685 15719 15795
subst 1802 15491 15166 15684 15796
subst 1389 1801 15166 15797 2185
mp 15387 15488 15798
subst 15163 15167 14965 15386 15799
mp 15140 15162 15800
+ 481 14971
= 0 15802
= 15802 0
+ 1 2510
+ 1 14971
= 15806 5
= 14971 0
+ 20 2445
= 15809 28
= 2445 0
+ 1 2207
= 15812 5
= 2207 0
+ 1 1437
= 15815 5
= 1437 0
+ 1 1161
= 15818 5
refl 1754
law 15820
subst 15819 1146 1 15744 15821
= 1437 15748
refl 1424
law 15824
subst 15823 483 1 1682 15825
subst 15817 1754 857 15822 15826
subst 15817 857 1 1680 15827
refl 2391
law 15829
subst 15816 1424 1 15828 15830
+ 0 1437
= 2207 15832
refl 2198
law 15834
subst 15833 482 1 1760 15835
subst 15814 2391 857 15831 15836
subst 15814 857 1 1680 15837
refl 2520
law 15839
subst 15813 2198 1 15838 15840
+ 0 2207
= 2445 15842
refl 2437
law 15844
subst 15843 199 1 1703 15845
subst 15811 2520 857 15841 15846
subst 15811 857 1 1680 15847
refl 2516
law 15849
subst 15810 2437 1 15848 15850
+ 0 2445
= 14971 15852
refl 2510
law 15854
subst 15853 463 8 2407 15855
subst 15808 2516 2383 15851 15856
subst 15808 2383 8 2385 15857
refl 15805
law 15859
subst 15807 2510 8 15858 15860
+ 0 14971
= 15802 15862
refl 14966
law 15864
subst 15863 51 1 1725 15865
subst 15804 15805 2377 15861 15866
subst 15804 2377 8 2378 15867
subst 15803 14966 8 15868 15865
mp 15139 15801 15869
subst 14964 14967 14727 15138 15870
mp 14941 14963 15871
+ 51 1733
+ 15489 15873
+ 2032 1733
= 15875 14728
+ 199 1439
+ 15494 15877
= 15878 14734
+ 51 15877
+ 15498 15880
= 15881 14738
imp 15879 15882
imp 858 15883
+ 482 1453
+ 15504 15885
= 15886 8
+ 51 15885
+ 15508 15888
= 15889 882
imp 15887 15890
imp 858 15891
all 15892
+ 517 14369
+ 499 15894
+ 483 15895
+ 15515 15896
= 15897 8
+ 51 15896
+ 15519 15899
= 15900 217
imp 15898 15901
imp 887 15902
all 15903
all 15904
spec 15542 1733 15543
spec 15905 1 15906
spec 15893 14728 15907
spec 15884 0 15908
mp 858 15909 931
= 4261 4157
= 4263 4160
imp 15911 15912
imp 858 15913
= 4270 882
imp 4269 15915
imp 858 15916
all 15917
+ 1854 15895
= 15919 8
+ 51 15895
+ 1857 15921
= 15922 217
imp 15920 15923
imp 887 15924
all 15925
all 15926
spec 15574 1426 15575
spec 15927 1 15928
spec 15918 4148 15929
spec 15914 8 15930
mp 858 15931 931
= 4289 4156
= 4291 4193
imp 15933 15934
imp 858 15935
= 4298 882
imp 4297 15937
imp 858 15938
all 15939
+ 1853 15894
= 15941 8
+ 51 15894
+ 1899 15943
= 15944 217
imp 15942 15945
imp 887 15946
all 15947
all 15948
spec 15606 1425 15607
spec 15949 1 15950
spec 15940 4147 15951
spec 15936 20 15952
mp 858 15953 931
= 2281 524
= 4313 4218
imp 15955 15956
imp 493 15957
= 4318 532
imp 2290 15959
imp 493 15960
all 15961
+ 1852 14369
= 15963 8
+ 55 14369
+ 1941 15965
= 15966 217
imp 15964 15967
imp 537 15968
all 15969
all 15970
+ 15631 566
= 15972 217
imp 15630 15973
imp 537 15974
all 15975
all 15976
all 15977
spec 582 501 595
spec 15978 1424 15979
spec 15971 54 15980
spec 15962 501 15981
spec 15958 96 15982
mp 493 15983 601
= 2313 736
imp 15645 15985
imp 858 15986
= 2320 882
imp 2319 15988
imp 858 15989
all 15990
+ 1983 14529
= 15992 217
imp 15654 15993
imp 887 15994
all 15995
all 15996
+ 15663 639
= 15998 217
imp 15662 15999
imp 887 16000
all 16001
all 16002
all 16003
spec 924 500 925
spec 16004 1146 16005
spec 15997 1 16006
spec 15991 500 16007
spec 15987 111 16008
mp 858 16009 931
mp 2306 16010 15679
mp 2275 15984 16011
mp 4284 15954 16012
mp 4256 15932 16013
mp 15876 15910 16014
= 96 15873
= 1801 15689
imp 325 16017
imp 15688 16018
spec 3745 15489 3746
spec 16019 15873 16020
mp 15686 16021 15718
+ 481 15877
= 0 16023
= 16023 0
+ 1 1733
+ 1 15877
= 16027 5
= 15877 0
+ 1 1439
= 16030 5
= 1439 0
+ 1 1438
= 16033 5
= 1438 0
+ 111 1437
= 16036 112
refl 1750
law 16038
subst 16037 1424 1 15828 16039
= 1438 15832
refl 1425
law 16042
subst 16041 465 96 1692 16043
subst 16035 1750 1672 16040 16044
subst 16035 1672 96 1674 16045
refl 1743
law 16047
subst 16034 1425 96 16046 16048
+ 0 1438
= 1439 16050
refl 1426
law 16052
subst 16051 199 1 1703 16053
subst 16032 1743 1365 16049 16054
subst 16032 1365 96 1659 16055
refl 1739
law 16057
subst 16031 1426 96 16056 16058
+ 0 1439
= 15877 16060
refl 1733
law 16062
subst 16061 481 1 1714 16063
subst 16029 1739 1365 16059 16064
subst 16029 1365 96 1659 16065
refl 16026
law 16067
subst 16028 1733 96 16066 16068
+ 0 15877
= 16023 16070
refl 15873
law 16072
subst 16071 51 1 1725 16073
subst 16025 16026 1365 16069 16074
subst 16025 1365 96 1659 16075
subst 16024 15873 96 16076 16073
mp 16016 16022 16077
subst 3629 15874 14729 16015 16078
subst 3607 1079 14729 16079 3752
mp 14940 15872 16080
subst 14725 14730 14589 14939 16081
mp 14702 14724 16082
+ 463 14595
= 0 16084
= 16084 0
+ 0 14590
+ 8 14595
= 16088 11
= 14595 0
+ 1 2437
+ 1 2445
= 16092 5
refl 16091
law 16094
subst 16093 2437 1 15848 16095
= 14595 15852
refl 14590
law 16098
subst 16097 481 1 1714 16099
subst 16090 16091 857 16096 16100
subst 16090 857 1 1680 16101
refl 16087
law 16103
subst 16089 14590 1 16102 16104
+ 0 14595
= 16084 16106
refl 14591
law 16108
subst 16107 55 0 2536 16109
subst 16086 16087 2 16105 16110
subst 16086 2 0 2514 16111
subst 16085 14591 0 16112 16109
mp 14701 16083 16113
subst 14588 14592 14337 14700 16114
mp 14561 14587 16115
+ 481 14344
= 0 16117
= 16117 0
+ 1 2374
+ 1 14344
= 16121 5
= 14344 0
+ 1 2208
= 16124 5
= 2208 0
+ 96 2207
= 16127 97
refl 2387
law 16129
subst 16128 2198 1 15838 16130
= 2208 15842
refl 2199
law 16133
subst 16132 464 20 1771 16134
subst 16126 2387 1746 16131 16135
subst 16126 1746 20 1748 16136
refl 2380
law 16138
subst 16125 2199 20 16137 16139
+ 0 2208
= 14344 16141
refl 2374
law 16143
subst 16142 481 1 1714 16144
subst 16123 2380 1736 16140 16145
subst 16123 1736 20 1737 16146
refl 16120
law 16148
subst 16122 2374 20 16147 16149
+ 0 14344
= 16117 16151
refl 14338
law 16153
subst 16152 51 1 1725 16154
subst 16119 16120 1736 16150 16155
subst 16119 1736 20 1737 16156
subst 16118 14338 20 16157 16154
mp 14560 16116 16158
subst 14334 14339 14332 14559 16159
refl 14322
law 16161
subst 14333 14322 14332 16160 16162
+ 55 11572
+ 16164 15489
+ 11572 2032
= 16166 8606
+ 464 8158
+ 16168 15494
= 16169 14346
+ 55 16168
+ 16171 15498
= 16172 14351
imp 16170 16173
imp 606 16174
+ 465 8167
+ 16176 15504
= 16177 8
+ 55 16176
+ 16179 15508
= 16180 532
imp 16178 16181
imp 606 16182
all 16183
+ 466 8177
+ 16185 15515
= 16186 8
+ 55 16185
+ 16188 15519
= 16189 217
imp 16187 16190
imp 625 16191
all 16192
all 16193
+ 538 14769
+ 517 16195
+ 494 16196
+ 16197 96
= 16198 8
+ 55 16197
+ 16200 639
= 16201 217
imp 16199 16202
imp 625 16203
all 16204
all 16205
all 16206
spec 655 11572 668
spec 16207 2032 16208
spec 16194 54 16209
spec 16184 8606 16210
spec 16175 0 16211
mp 606 16212 674
= 8159 521
+ 8646 1830
= 16215 2813
imp 16214 16216
imp 606 16217
+ 8654 1843
= 16219 532
imp 8169 16220
imp 606 16221
all 16222
+ 8177 1854
= 16224 8
+ 11556 1857
= 16226 217
imp 16225 16227
imp 625 16228
all 16229
all 16230
+ 16196 96
= 16232 8
+ 55 16196
+ 16234 639
= 16235 217
imp 16233 16236
imp 625 16237
all 16238
all 16239
all 16240
spec 655 8150 668
spec 16241 503 16242
spec 16231 54 16243
spec 16223 498 16244
spec 16218 8 16245
mp 606 16246 674
= 943 520
= 5812 618
imp 16248 16249
imp 606 16250
= 8201 532
imp 953 16252
imp 606 16253
all 16254
+ 905 1853
= 16256 8
+ 8207 1899
= 16258 217
imp 16257 16259
imp 625 16260
all 16261
all 16262
+ 16195 96
= 16264 8
+ 55 16195
+ 16266 639
= 16267 217
imp 16265 16268
imp 625 16269
all 16270
all 16271
all 16272
spec 655 861 668
spec 16273 502 16274
spec 16263 54 16275
spec 16255 497 16276
spec 16251 20 16277
mp 606 16278 674
= 990 689
imp 14867 16280
imp 606 16281
= 998 532
imp 996 16283
imp 606 16284
all 16285
+ 1006 1941
= 16287 217
imp 14876 16288
imp 625 16289
all 16290
all 16291
+ 55 14769
+ 16293 639
= 16294 217
imp 14885 16295
imp 625 16296
all 16297
all 16298
all 16299
spec 655 860 668
spec 16300 501 16301
spec 16292 54 16302
spec 16286 496 16303
spec 16282 96 16304
mp 606 16305 674
mp 981 16306 14935
mp 936 16279 16307
mp 8152 16247 16308
mp 16167 16213 16309
= 14323 16164
+ 463 16168
= 14250 16312
+ 16312 0
= 14330 16314
imp 2057 16315
imp 16313 16316
= 14279 8
+ 14279 54
= 16319 11
imp 2057 16320
imp 16318 16321
all 16322
= 14305 8
+ 14305 20
= 16325 11
imp 187 16326
imp 16324 16327
all 16328
all 16329
spec 194 14323 309
spec 16330 54 16331
spec 16323 16164 16332
spec 16317 15489 16333
= 14250 0
+ 54 14259
+ 54 14249
= 16337 0
+ 463 11305
+ 55 16339
+ 15489 16340
+ 2032 16339
= 16342 11572
+ 464 11313
+ 15494 16344
= 16345 16168
+ 55 16344
+ 15498 16347
= 16348 16171
imp 16346 16349
imp 493 16350
+ 465 11322
+ 15504 16352
= 16353 8
+ 55 16352
+ 15508 16355
= 16356 532
imp 16354 16357
imp 493 16358
all 16359
+ 466 11332
+ 15515 16361
= 16362 8
+ 55 16361
+ 15519 16364
= 16365 217
imp 16363 16366
imp 537 16367
all 16368
all 16369
+ 15535 566
= 16371 217
imp 15534 16372
imp 537 16373
all 16374
all 16375
all 16376
spec 582 2032 595
spec 16377 16339 16378
spec 16370 54 16379
spec 16360 11572 16380
spec 16351 0 16381
mp 493 16382 601
= 11610 8158
= 11613 8646
imp 16384 16385
imp 493 16386
= 11621 532
imp 11619 16388
imp 493 16389
all 16390
+ 1854 11332
= 16392 8
+ 55 11332
+ 1857 16394
= 16395 217
imp 16393 16396
imp 537 16397
all 16398
all 16399
+ 15567 566
= 16401 217
imp 15566 16402
imp 537 16403
all 16404
all 16405
all 16406
spec 582 503 595
spec 16407 11305 16408
spec 16400 54 16409
spec 16391 8150 16410
spec 16387 8 16411
mp 493 16412 601
= 5888 874
= 5891 5811
imp 16414 16415
imp 493 16416
= 11642 532
imp 11641 16418
imp 493 16419
all 16420
+ 1853 8285
= 16422 8
+ 1899 11365
= 16424 217
imp 16423 16425
imp 537 16426
all 16427
all 16428
+ 15599 566
= 16430 217
imp 15598 16431
imp 537 16432
all 16433
all 16434
all 16435
spec 582 502 595
spec 16436 5877 16437
spec 16429 54 16438
spec 16421 861 16439
spec 16417 20 16440
mp 493 16441 601
= 5919 873
= 5922 989
imp 16443 16444
imp 493 16445
= 11663 532
imp 11662 16447
imp 493 16448
all 16449
+ 1852 8284
= 16451 8
+ 1941 8371
= 16453 217
imp 16452 16454
imp 537 16455
all 16456
all 16457
spec 15978 5876 15979
spec 16458 54 16459
spec 16450 860 16460
spec 16446 96 16461
mp 493 16462 601
= 1964 872
= 5956 1031
imp 16464 16465
imp 493 16466
= 11681 532
imp 1973 16468
imp 493 16469
all 16470
+ 1851 8283
= 16472 8
+ 1983 8406
= 16474 217
imp 16473 16475
imp 537 16476
all 16477
all 16478
spec 15670 1812 15671
spec 16479 54 16480
spec 16471 859 16481
spec 16467 111 16482
mp 493 16483 601
spec 2001 207 2022
mp 493 16485 601
mp 606 16486 674
mp 1958 16484 16487
mp 11653 16463 16488
mp 11632 16442 16489
mp 11604 16413 16490
mp 16343 16383 16491
= 14259 16340
= 14249 0
= 16337 15689
imp 16494 16495
imp 15688 16496
= 14278 0
+ 54 14278
= 16499 11
imp 16498 16500
imp 2039 16501
all 16502
spec 2051 14259 2052
spec 16503 15489 16504
spec 16497 16340 16505
mp 15686 16506 15718
+ 51 16339
+ 16508 14591
+ 16339 14590
= 16510 16339
+ 16344 14595
= 16512 16344
+ 51 16344
+ 16514 14599
= 16515 16347
imp 16513 16516
imp 493 16517
+ 16352 14604
= 16519 8
+ 51 16352
+ 16521 14608
= 16522 532
imp 16520 16523
imp 493 16524
all 16525
+ 16361 14615
= 16527 8
+ 51 16361
+ 16529 14619
= 16530 217
imp 16528 16531
imp 537 16532
all 16533
all 16534
+ 558 15206
+ 538 16536
+ 517 16537
+ 494 16538
+ 16539 96
= 16540 8
+ 51 16539
+ 16542 566
= 16543 217
imp 16541 16544
imp 537 16545
all 16546
all 16547
all 16548
spec 582 16339 595
spec 16549 14590 16550
spec 16535 54 16551
spec 16526 16339 16552
spec 16518 0 16553
mp 493 16554 601
= 12652 11313
+ 11612 2570
= 16557 11612
imp 16556 16558
imp 606 16559
+ 11620 2583
= 16561 532
imp 12660 16562
imp 606 16563
all 16564
+ 11332 14614
= 16566 8
+ 16394 14657
= 16568 217
imp 16567 16569
imp 625 16570
all 16571
all 16572
+ 16538 96
= 16574 8
+ 55 16538
+ 16576 639
= 16577 217
imp 16575 16578
imp 625 16579
all 16580
all 16581
all 16582
spec 655 11305 668
spec 16583 2437 16584
spec 16573 54 16585
spec 16565 11305 16586
spec 16560 8 16587
mp 606 16588 674
= 11443 5887
= 12676 5890
imp 16590 16591
imp 606 16592
= 12681 532
imp 11451 16594
imp 606 16595
all 16596
+ 8285 14370
= 16598 8
+ 11365 14678
= 16600 217
imp 16599 16601
imp 625 16602
all 16603
all 16604
+ 16537 96
= 16606 8
+ 55 16537
+ 16608 639
= 16609 217
imp 16607 16610
imp 625 16611
all 16612
all 16613
all 16614
spec 655 5877 668
spec 16615 2198 16616
spec 16605 54 16617
spec 16597 5877 16618
spec 16593 20 16619
mp 606 16620 674
= 11471 5886
= 11473 5921
imp 16622 16623
imp 606 16624
= 11480 532
imp 11479 16626
imp 606 16627
all 16628
+ 8284 14369
= 16630 8
+ 8371 14496
= 16632 217
imp 16631 16633
imp 625 16634
all 16635
all 16636
+ 16536 96
= 16638 8
+ 55 16536
+ 16640 639
= 16641 217
imp 16639 16642
imp 625 16643
all 16644
all 16645
all 16646
spec 655 5876 668
spec 16647 1424 16648
spec 16637 54 16649
spec 16629 5876 16650
spec 16625 96 16651
mp 606 16652 674
= 5343 1824
= 11496 5955
imp 16654 16655
imp 606 16656
= 11503 532
imp 11502 16658
imp 606 16659
all 16660
+ 8283 1195
= 16662 8
+ 8406 14529
= 16664 217
imp 16663 16665
imp 625 16666
all 16667
all 16668
+ 55 15206
+ 16670 639
= 16671 217
imp 15364 16672
imp 625 16673
all 16674
all 16675
all 16676
spec 655 1812 668
spec 16677 1146 16678
spec 16669 54 16679
spec 16661 1812 16680
spec 16657 111 16681
mp 606 16682 674
spec 5367 207 5379
mp 606 16684 674
mp 858 16685 931
mp 11491 16683 16686
mp 11466 16653 16687
mp 11438 16621 16688
mp 12647 16589 16689
mp 16511 16555 16690
= 14258 16508
+ 481 16344
= 14248 16693
+ 16693 0
= 14249 16695
imp 88 16696
imp 16694 16697
= 14277 8
= 14278 11
imp 187 16700
imp 16699 16701
all 16702
= 14303 8
+ 14303 20
= 16705 11
imp 187 16706
imp 16704 16707
all 16708
all 16709
spec 194 14258 309
spec 16710 0 16711
spec 16703 16508 16712
spec 16698 14591 16713
= 14248 0
+ 51 11843
+ 16716 15873
+ 11843 1733
= 16718 16339
+ 464 11727
+ 16720 15877
= 16721 16344
+ 51 16720
+ 16723 15880
= 16724 16514
imp 16722 16725
imp 858 16726
+ 465 11737
+ 16728 15885
= 16729 8
+ 51 16728
+ 16731 15888
= 16732 882
imp 16730 16733
imp 858 16734
all 16735
+ 466 11748
+ 16737 15896
= 16738 8
+ 51 16737
+ 16740 15899
= 16741 217
imp 16739 16742
imp 887 16743
all 16744
all 16745
+ 543 16536
+ 517 16747
+ 494 16748
+ 16749 96
= 16750 8
+ 51 16749
+ 16752 639
= 16753 217
imp 16751 16754
imp 887 16755
all 16756
all 16757
all 16758
spec 924 11843 925
spec 16759 1733 16760
spec 16746 1 16761
spec 16736 16339 16762
spec 16727 0 16763
mp 858 16764 931
= 11728 11313
= 11731 11612
imp 16766 16767
imp 606 16768
= 11741 532
imp 11739 16770
imp 606 16771
all 16772
+ 11748 15895
= 16774 8
+ 11751 15921
= 16776 217
imp 16775 16777
imp 625 16778
all 16779
all 16780
+ 16748 96
= 16782 8
+ 55 16748
+ 16784 639
= 16785 217
imp 16783 16786
imp 625 16787
all 16788
all 16789
all 16790
spec 655 11718 668
spec 16791 1426 16792
spec 16781 54 16793
spec 16773 11305 16794
spec 16769 8 16795
mp 606 16796 674
= 11774 5887
= 11777 5890
imp 16798 16799
imp 606 16800
= 11785 532
imp 11783 16802
imp 606 16803
all 16804
+ 11747 15894
= 16806 8
+ 11793 15943
= 16808 217
imp 16807 16809
imp 625 16810
all 16811
all 16812
+ 16747 96
= 16814 8
+ 55 16747
+ 16816 639
= 16817 217
imp 16815 16818
imp 625 16819
all 16820
all 16821
all 16822
spec 655 11717 668
spec 16823 1425 16824
spec 16813 54 16825
spec 16805 5877 16826
spec 16801 20 16827
mp 606 16828 674
= 11813 5921
imp 16622 16830
imp 493 16831
= 11819 532
imp 11479 16833
imp 493 16834
all 16835
+ 11825 15965
= 16837 217
imp 16631 16838
imp 537 16839
all 16840
all 16841
+ 51 16536
+ 16843 566
= 16844 217
imp 16639 16845
imp 537 16846
all 16847
all 16848
all 16849
spec 582 5876 595
spec 16850 1424 16851
spec 16842 54 16852
spec 16836 5876 16853
spec 16832 96 16854
mp 493 16855 601
mp 11466 16856 16687
mp 11768 16829 16857
mp 11720 16797 16858
mp 16719 16765 16859
= 14257 16716
+ 481 16720
= 14247 16862
+ 16862 0
= 14248 16864
imp 325 16865
imp 16863 16866
= 14276 8
= 14277 11
imp 2034 16869
imp 16868 16870
all 16871
= 14302 8
+ 14302 20
= 16874 11
imp 187 16875
imp 16873 16876
all 16877
all 16878
spec 194 14257 309
spec 16879 96 16880
spec 16872 16716 16881
spec 16867 15873 16882
= 14247 0
+ 51 11968
+ 16885 14966
+ 11968 2510
= 16887 11843
+ 199 11727
+ 16889 14971
= 16890 16720
+ 51 16889
+ 16892 14975
= 16893 16723
imp 16891 16894
imp 858 16895
+ 482 11737
+ 16897 14981
= 16898 8
+ 51 16897
+ 16900 14985
= 16901 882
imp 16899 16902
imp 858 16903
all 16904
+ 483 11748
+ 16906 14992
= 16907 8
+ 51 16906
+ 16909 14996
= 16910 217
imp 16908 16911
imp 887 16912
all 16913
all 16914
+ 499 16748
+ 16916 96
= 16917 8
+ 51 16916
+ 16919 639
= 16920 217
imp 16918 16921
imp 887 16922
all 16923
all 16924
all 16925
spec 924 11968 925
spec 16926 2510 16927
spec 16915 1 16928
spec 16905 11843 16929
spec 16896 0 16930
mp 858 16931 931
= 11877 11727
= 11880 11730
imp 16933 16934
imp 493 16935
= 11888 532
imp 11886 16937
imp 493 16938
all 16939
+ 11748 14614
= 16941 8
+ 11894 15037
= 16943 217
imp 16942 16944
imp 537 16945
all 16946
all 16947
+ 51 16748
+ 16949 566
= 16950 217
imp 16783 16951
imp 537 16952
all 16953
all 16954
all 16955
spec 582 11718 595
spec 16956 2437 16957
spec 16948 54 16958
spec 16940 11718 16959
spec 16936 8 16960
mp 493 16961 601
= 11916 11726
= 11918 11776
imp 16963 16964
imp 606 16965
= 11925 532
imp 11924 16967
imp 606 16968
all 16969
+ 11747 14370
= 16971 8
+ 11793 14678
= 16973 217
imp 16972 16974
imp 625 16975
all 16976
all 16977
spec 16823 2198 16824
spec 16978 54 16979
spec 16970 11717 16980
spec 16966 20 16981
mp 606 16982 674
= 11940 11812
imp 16622 16984
imp 858 16985
= 11945 882
imp 11479 16987
imp 858 16988
all 16989
+ 11825 14496
= 16991 217
imp 16631 16992
imp 887 16993
all 16994
all 16995
+ 16843 639
= 16997 217
imp 16639 16998
imp 887 16999
all 17000
all 17001
all 17002
spec 924 5876 925
spec 17003 1424 17004
spec 16996 1 17005
spec 16990 5876 17006
spec 16986 96 17007
mp 858 17008 931
mp 11466 17009 16687
mp 11911 16983 17010
mp 11871 16962 17011
mp 16888 16932 17012
= 14256 16885
+ 481 16889
= 14246 17015
+ 17015 0
= 14247 17017
imp 187 17018
imp 17016 17019
= 14275 8
= 14276 11
imp 316 17022
imp 17021 17023
all 17024
= 14301 8
+ 14301 20
= 17027 11
imp 187 17028
imp 17026 17029
all 17030
all 17031
spec 194 14256 309
spec 17032 8 17033
spec 17025 16885 17034
spec 17020 14966 17035
= 14246 0
+ 464 1422
+ 481 17038
+ 51 17039
+ 17040 15164
+ 17039 2112
= 17042 11968
+ 465 1435
+ 199 17044
+ 17045 15170
= 17046 16889
+ 51 17045
+ 17048 15174
= 17049 16892
imp 17047 17050
imp 858 17051
+ 466 1449
+ 482 17053
+ 17054 15180
= 17055 8
+ 51 17054
+ 17057 15184
= 17058 882
imp 17056 17059
imp 858 17060
all 17061
+ 494 1464
+ 483 17063
+ 17064 15191
= 17065 8
+ 51 17064
+ 17067 15198
= 17068 217
imp 17066 17069
imp 887 17070
all 17071
all 17072
+ 15527 1
+ 558 17074
+ 543 17075
+ 517 17076
+ 499 17077
+ 17078 96
= 17079 8
+ 51 17078
+ 17081 639
= 17082 217
imp 17080 17083
imp 887 17084
all 17085
all 17086
all 17087
spec 924 17039 925
spec 17088 2112 17089
spec 17073 1 17090
spec 17062 11968 17091
spec 17052 0 17092
mp 858 17093 931
+ 17038 1815
= 17095 11718
+ 17044 1827
= 17097 11727
+ 51 17044
+ 17099 1831
= 17100 11879
imp 17098 17101
imp 858 17102
+ 17053 1840
= 17104 8
+ 51 17053
+ 17106 1844
= 17107 882
imp 17105 17108
imp 858 17109
all 17110
+ 17063 12122
= 17112 8
+ 51 17063
+ 17114 12125
= 17115 217
imp 17113 17116
imp 887 17117
all 17118
all 17119
+ 17077 96
= 17121 8
+ 51 17077
+ 17123 639
= 17124 217
imp 17122 17125
imp 887 17126
all 17127
all 17128
all 17129
spec 924 17038 925
spec 17130 1815 17131
spec 17120 1 17132
spec 17111 11718 17133
spec 17103 8 17134
mp 858 17135 931
= 13931 11717
= 13938 11726
+ 55 1435
+ 17139 1882
= 17140 11776
imp 17138 17141
imp 606 17142
+ 1449 1839
= 17144 8
+ 55 1449
+ 17146 1890
= 17147 532
imp 17145 17148
imp 606 17149
all 17150
+ 1464 12121
= 17152 8
+ 55 1464
+ 17154 12164
= 17155 217
imp 17153 17156
imp 625 17157
all 17158
all 17159
+ 17076 96
= 17161 8
+ 55 17076
+ 17163 639
= 17164 217
imp 17162 17165
imp 625 17166
all 17167
all 17168
all 17169
spec 655 1422 668
spec 17170 1814 17171
spec 17160 54 17172
spec 17151 11717 17173
spec 17143 20 17174
mp 606 17175 674
= 6049 5886
= 13970 11812
imp 17177 17178
imp 858 17179
+ 1548 1932
= 17181 882
imp 8512 17182
imp 858 17183
all 17184
+ 1196 12120
= 17186 8
+ 1556 12198
= 17188 217
imp 17187 17189
imp 887 17190
all 17191
all 17192
+ 17075 96
= 17194 8
+ 51 17075
+ 17196 639
= 17197 217
imp 17195 17198
imp 887 17199
all 17200
all 17201
all 17202
spec 924 1147 925
spec 17203 1813 17204
spec 17193 1 17205
spec 17185 5876 17206
spec 17180 96 17207
mp 858 17208 931
= 6087 1824
= 6089 5955
imp 17210 17211
imp 606 17212
= 8534 532
imp 8533 17214
imp 606 17215
all 17216
+ 1195 8283
= 17218 8
+ 1336 12225
= 17220 217
imp 17219 17221
imp 625 17222
all 17223
all 17224
+ 17074 96
= 17226 8
+ 55 17074
+ 17228 639
= 17229 217
imp 17227 17230
imp 625 17231
all 17232
all 17233
all 17234
spec 655 1146 668
spec 17235 1812 17236
spec 17225 54 17237
spec 17217 1812 17238
spec 17213 111 17239
mp 606 17240 674
spec 6113 207 6125
mp 493 17242 601
mp 858 17243 931
mp 8524 17241 17244
mp 8503 17209 17245
mp 17137 17176 17246
mp 17096 17136 17247
mp 17043 17094 17248
= 117 17040
+ 481 17045
= 4855 17251
+ 17251 0
= 14246 17253
imp 2040 17254
imp 17252 17255
= 236 0
= 14275 11
imp 17257 17258
imp 5230 17259
all 17260
= 6446 8
= 6502 11
imp 187 17263
imp 17262 17264
all 17265
all 17266
spec 194 117 309
spec 17267 207 17268
spec 17261 17040 17269
spec 17256 15164 17270
= 4855 0
+ 15490 14338
+ 1635 2374
= 17274 17039
+ 15495 14344
= 17276 17045
+ 15499 14349
= 17278 17048
imp 17277 17279
imp 858 17280
+ 15505 14357
= 17282 8
+ 15509 14361
= 17284 882
imp 17283 17285
imp 858 17286
all 17287
+ 15516 14372
= 17289 8
+ 15520 14376
= 17291 217
imp 17290 17292
imp 887 17293
all 17294
all 17295
+ 522 17076
+ 499 17297
+ 17298 96
= 17299 8
+ 51 17298
+ 17301 639
= 17302 217
imp 17300 17303
imp 887 17304
all 17305
all 17306
all 17307
spec 924 1635 925
spec 17308 2374 17309
spec 17296 1 17310
spec 17288 17039 17311
spec 17281 0 17312
mp 858 17313 931
+ 1423 2199
= 17315 17038
+ 1436 2208
= 17317 17044
+ 1442 2211
= 17319 17099
imp 17318 17320
imp 858 17321
+ 1450 2218
= 17323 8
+ 1456 2221
= 17325 882
imp 17324 17326
imp 858 17327
all 17328
+ 1465 14371
= 17330 8
+ 1468 14425
= 17332 217
imp 17331 17333
imp 887 17334
all 17335
all 17336
+ 17297 96
= 17338 8
+ 51 17297
+ 17340 639
= 17341 217
imp 17339 17342
imp 887 17343
all 17344
all 17345
all 17346
spec 924 1423 925
spec 17347 2199 17348
spec 17337 1 17349
spec 17329 17038 17350
spec 17322 8 17351
mp 858 17352 931
+ 1422 2198
= 17354 1422
+ 1435 2207
= 17356 1435
+ 1494 2244
= 17358 17139
imp 17357 17359
imp 493 17360
+ 1449 2217
= 17362 8
+ 1503 2252
= 17364 532
imp 17363 17365
imp 493 17366
all 17367
+ 1464 14370
= 17369 8
+ 1513 14463
= 17371 217
imp 17370 17372
imp 537 17373
all 17374
all 17375
+ 51 17076
+ 17377 566
= 17378 217
imp 17162 17379
imp 537 17380
all 17381
all 17382
all 17383
spec 582 1422 595
spec 17384 2198 17385
spec 17376 54 17386
spec 17368 1422 17387
spec 17361 20 17388
mp 493 17389 601
= 1537 1162
+ 1539 2283
= 17392 1539
imp 17391 17393
imp 858 17394
+ 1548 2291
= 17396 882
imp 1547 17397
imp 858 17398
all 17399
+ 1196 14369
= 17401 8
+ 1556 14496
= 17403 217
imp 17402 17404
imp 887 17405
all 17406
all 17407
spec 17203 1424 17204
spec 17408 1 17409
spec 17400 1147 17410
spec 17395 96 17411
mp 858 17412 931
= 1579 1161
= 1582 1317
imp 17414 17415
imp 606 17416
= 1590 532
imp 1588 17418
imp 606 17419
all 17420
+ 1195 1195
= 17422 8
+ 1336 14529
= 17424 217
imp 17423 17425
imp 625 17426
all 17427
all 17428
spec 17235 1146 17236
spec 17429 54 17430
spec 17421 1146 17431
spec 17417 111 17432
mp 606 17433 674
spec 1604 207 1625
mp 858 17435 931
mp 858 17436 931
mp 1573 17434 17437
mp 1530 17413 17438
mp 17355 17390 17439
mp 17316 17353 17440
mp 17275 17314 17441
= 207 15720
+ 15720 0
= 4855 17444
imp 316 17445
imp 17443 17446
= 5035 11
imp 325 17448
imp 1646 17449
all 17450
spec 12257 20 12258
spec 17451 15490 17452
spec 17447 14338 17453
mp 15685 17454 15795
mp 14560 17455 16158
subst 17272 17273 17040 17442 17456
mp 17250 17271 17457
mp 15388 17458 15487
subst 17037 17041 16885 17249 17459
mp 17014 17036 17460
mp 15139 17461 15869
subst 16884 16886 16716 17013 17462
mp 16861 16883 17463
mp 16016 17464 16077
subst 16715 16717 16508 16860 17465
mp 16692 16714 17466
mp 14701 17467 16113
subst 16494 16509 16340 16691 17468
mp 16493 16507 17469
subst 16338 16341 16164 16492 17470
spec 197 14259 309
subst 16335 16336 16164 17471 17472
mp 16311 16334 17473
mp 15686 17474 15718
subst 14331 16165 14332 16310 17475
subst 14331 14332 14322 16163 17476
mp 14328 14329 17477
intro 17478
mp 14274 14326 17479
+ 14264 0
= 17481 14248
imp 17482 83
all 17483
imp 17484 83
+ 14284 0
= 17486 14277
imp 17487 83
all 17488
imp 17489 83
+ 14277 8
= 14290 17491
imp 17492 83
all 17493
imp 17494 83
imp 366 17495
imp 17490 17496
+ 14576 0
= 17498 14303
imp 17499 83
all 17500
imp 17501 83
+ 14578 0
+ 14303 8
= 17503 17504
imp 17505 83
all 17506
imp 17507 83
imp 92 17508
imp 17502 17509
all 17510
+ 231 229
+ 17512 207
+ 17513 244
+ 17514 111
+ 17515 0
= 17516 96
imp 17517 83
all 17518
imp 17519 83
+ 17515 20
+ 17521 0
= 17522 119
imp 17523 83
all 17524
imp 17525 83
imp 92 17526
imp 17520 17527
all 17528
all 17529
spec 128 14321 309
spec 17530 14258 17531
spec 17511 20 17532
spec 17497 0 17533
+ 14263 0
= 17535 14247
imp 17536 83
all 17537
imp 17538 83
+ 14283 0
= 17540 14276
imp 17541 83
all 17542
imp 17543 83
+ 14276 8
= 17486 17545
imp 17546 83
all 17547
imp 17548 83
imp 92 17549
imp 17544 17550
+ 14575 0
= 17552 14302
imp 17553 83
all 17554
imp 17555 83
+ 14715 0
+ 14302 8
= 17557 17558
imp 17559 83
all 17560
imp 17561 83
imp 92 17562
imp 17556 17563
all 17564
+ 17514 0
= 17566 96
imp 17567 83
all 17568
imp 17569 83
+ 17514 20
+ 17571 0
= 17572 119
imp 17573 83
all 17574
imp 17575 83
imp 92 17576
imp 17570 17577
all 17578
all 17579
spec 128 14320 309
spec 17580 14257 17581
spec 17565 0 17582
spec 17551 96 17583
+ 14262 0
= 17585 14246
imp 17586 83
all 17587
imp 17588 83
+ 14282 0
= 17590 14275
imp 17591 83
all 17592
imp 17593 83
+ 14275 8
= 17540 17595
imp 17596 83
all 17597
imp 17598 83
imp 4673 17599
imp 17594 17600
+ 14574 0
= 17602 14301
imp 17603 83
all 17604
imp 17605 83
+ 14954 0
+ 14301 8
= 17607 17608
imp 17609 83
all 17610
imp 17611 83
imp 92 17612
imp 17606 17613
all 17614
+ 17513 0
= 17616 96
imp 17617 83
all 17618
imp 17619 83
+ 17513 20
+ 17621 0
= 17622 119
imp 17623 83
all 17624
imp 17625 83
imp 92 17626
imp 17620 17627
all 17628
all 17629
spec 128 14319 309
spec 17630 14256 17631
spec 17615 280 17632
spec 17601 8 17633
= 28 206
imp 17635 83
all 17636
imp 17637 83
+ 14261 0
= 17639 4855
imp 17640 83
all 17641
imp 17642 83
+ 14281 0
= 17644 5035
imp 17645 83
all 17646
imp 17647 83
= 17590 13250
imp 17649 83
all 17650
imp 17651 83
imp 105 17652
imp 17648 17653
+ 14573 0
= 17655 6446
imp 17656 83
all 17657
imp 17658 83
+ 15153 0
+ 6446 8
= 17660 17661
imp 17662 83
all 17663
imp 17664 83
imp 92 17665
imp 17659 17666
all 17667
+ 17512 0
= 17669 96
imp 17670 83
all 17671
imp 17672 83
+ 17512 20
+ 17674 0
= 17675 119
imp 17676 83
all 17677
imp 17678 83
imp 92 17679
imp 17673 17680
all 17681
all 17682
spec 128 14318 309
spec 17683 117 17684
spec 17668 8 17685
spec 17654 207 17686
= 17644 4686
imp 17688 83
all 17689
imp 17690 83
imp 3935 17691
imp 12880 17692
= 12893 12413
imp 17694 83
all 17695
imp 17696 83
imp 92 17697
imp 293 17698
all 17699
= 239 96
imp 17701 83
all 17702
imp 17703 83
+ 231 20
+ 17705 0
= 17706 119
imp 17707 83
all 17708
imp 17709 83
imp 92 17710
imp 17704 17711
all 17712
all 17713
spec 128 207 309
spec 17714 111 17715
spec 17700 267 17716
spec 17693 20 17717
mp 12870 17718 309
= 267 20
spec 4043 20 4044
subst 4724 20 267 309 4726
mp 17720 17721 17722
mp 7949 17719 17723
mp 17643 17687 17724
spec 4731 207 4732
mp 14235 17726 309
mp 17638 17725 17727
mp 17589 17634 17728
mp 7945 17729 309
mp 17539 17584 17730
mp 370 17731 14143
mp 17485 17534 17732
mp 105 17733 309
mp 14270 17480 17734
mp 14255 14260 17735
intro 17736
mp 14244 14245 17737
intro 17738
intro 17739
intro 17740
intro 17741
intro 17742
gen 17743
gen 17744
gen 17745
gen 17746
gen 17747
gen 17748
spec 14243 228 17749
spec 14234 236 17750
spec 14219 206 17751
spec 14202 207 17752
spec 14185 111 17753
spec 14174 96 17754
mp 243 17755 309
mp 245 17756 309
mp 250 17757 309
mp 256 17758 309
mp 257 17759 309
mp 272 309 17760
mp 273 14169 17761
intro 17762
mp 256 309 309
mp 257 17763 17764
mp 187 309 17765
intro 17766
mp 310 11192 17767
intro 17768
dne 17769
intro 17770
mp 243 309 309
mp 250 17771 17772
intro 17773
mp 245 17774 17772
intro 17775
= 10432 8
imp 17777 83
all 17778
imp 17779 83
imp 17780 83
= 11 231
imp 17782 83
all 17783
imp 17784 83
imp 17781 17785
spec 184 236 309
spec 17786 228 17787
mp 308 17788 309
mp 243 17776 17789
mp 187 309 17790
intro 17791
+ 207 54
= 17793 231
imp 17794 4779
+ 8 54
= 17796 341
imp 17797 4794
all 17798
= 17796 4787
imp 17800 4809
all 17801
all 17802
= 17796 96
imp 17804 4815
all 17805
all 17806
all 17807
+ 20 54
+ 17809 96
+ 17810 8
+ 17811 111
s 17812
+ 17813 0
= 17814 17812
imp 17815 83
all 17816
imp 17817 83
+ 17796 20
+ 17819 0
+ 17820 96
spec 143 17821 309
= 4841 17812
imp 17823 83
all 17824
imp 17825 83
= 17814 4840
imp 17827 83
all 17828
imp 17829 83
+ 96 54
+ 17831 111
+ 17832 20
+ 17833 207
s 17834
+ 17835 0
= 17836 4857
imp 17837 83
all 17838
imp 17839 83
= 17836 8
imp 17841 83
all 17842
imp 17843 83
imp 4866 17844
imp 17840 17845
+ 247 207
+ 17847 96
+ 17848 206
s 17849
+ 17850 0
= 17851 20
imp 17852 83
all 17853
imp 17854 83
= 17851 8
imp 17856 83
all 17857
imp 17858 83
imp 92 17859
imp 17855 17860
all 17861
s 17821
spec 109 17863 309
spec 17862 4890 17864
spec 17846 17821 17865
+ 17863 1
= 17867 4890
spec 17828 1 309
+ 17813 1
= 17870 0
= 17863 4903
= 17813 479
= 17870 7278
imp 2774 17874
imp 17873 17875
= 17835 8
+ 17835 1
= 17878 11
imp 2774 17879
imp 17877 17880
all 17881
= 17850 8
+ 17850 20
= 17884 11
imp 187 17885
imp 17883 17886
all 17887
all 17888
spec 194 17863 309
spec 17889 1 17890
spec 17882 4903 17891
spec 17876 7173 17892
= 17813 0
+ 54 17821
+ 54 17812
= 17896 0
= 17821 5798
= 17812 0
= 17896 5608
imp 17899 17900
imp 2056 17901
= 17834 0
+ 54 17834
= 17904 11
imp 17903 17905
imp 2039 17906
all 17907
spec 2051 17821 2052
spec 17908 5498 17909
spec 17902 5798 17910
mp 5607 17911 5624
= 17820 7426
= 17811 7548
= 17812 7550
imp 325 17915
imp 17914 17916
= 17833 8
= 17834 11
imp 2034 17919
imp 17918 17920
all 17921
= 17848 8
+ 17848 20
= 17924 11
imp 187 17925
imp 17923 17926
all 17927
all 17928
spec 194 17820 309
spec 17929 96 17930
spec 17922 7426 17931
spec 17917 5243 17932
= 17811 0
= 17819 7571
= 17810 7665
= 17811 7667
imp 88 17937
imp 17936 17938
= 17832 8
= 17833 11
imp 187 17941
imp 17940 17942
all 17943
= 17847 8
+ 17847 20
= 17946 11
imp 187 17947
imp 17945 17948
all 17949
all 17950
spec 194 17819 309
spec 17951 0 17952
spec 17944 7571 17953
spec 17939 5673 17954
= 17810 0
+ 13456 5501
+ 13455 5500
= 17958 7425
+ 4141 1412
= 17960 7430
+ 13463 5506
= 17962 7577
imp 17961 17963
imp 858 17964
+ 4147 1422
= 17966 8
+ 4186 1486
= 17968 882
imp 17967 17969
imp 858 17970
all 17971
+ 4156 1435
= 17973 8
+ 4193 1494
= 17975 217
imp 17974 17976
imp 887 17977
all 17978
all 17979
+ 4166 96
= 17981 8
+ 4201 639
= 17983 217
imp 17982 17984
imp 887 17985
all 17986
all 17987
all 17988
spec 924 13455 925
spec 17989 5500 17990
spec 17980 1 17991
spec 17972 7425 17992
spec 17965 0 17993
mp 858 17994 931
+ 13503 5538
= 17996 7478
imp 3688 17997
imp 606 17998
+ 4213 1531
= 18000 532
imp 5543 18001
imp 606 18002
all 18003
+ 4218 1539
= 18005 217
imp 3696 18006
imp 625 18007
all 18008
all 18009
+ 4224 639
= 18011 217
imp 5554 18012
imp 625 18013
all 18014
all 18015
all 18016
spec 655 4911 668
spec 18017 5499 18018
spec 18010 54 18019
spec 18004 5053 18020
spec 17999 8 18021
mp 606 18022 674
mp 5537 18023 5603
mp 17959 17995 18024
= 17796 13456
= 17809 4142
+ 4142 0
= 17810 18028
imp 316 18029
imp 18027 18030
= 17831 8
= 17832 11
imp 325 18033
imp 18032 18034
all 18035
= 247 8
+ 247 20
= 18038 11
imp 187 18039
imp 18037 18040
all 18041
all 18042
spec 194 17796 309
spec 18043 20 18044
spec 18036 13456 18045
spec 18031 5501 18046
= 17809 0
+ 5247 5498
+ 5246 4912
= 18050 13455
+ 1416 486
= 18052 4141
+ 5254 5505
= 18054 13463
imp 18053 18055
imp 858 18056
+ 1425 502
= 18058 8
+ 1487 610
= 18060 882
imp 18059 18061
imp 858 18062
all 18063
+ 1438 525
= 18065 8
+ 1495 619
= 18067 217
imp 18066 18068
imp 887 18069
all 18070
all 18071
spec 6300 4912 6301
spec 18072 1 18073
spec 18064 13455 18074
spec 18057 0 18075
mp 858 18076 931
+ 5245 4911
= 18078 4911
+ 1415 485
= 18080 485
+ 5294 4952
= 18082 13503
imp 18081 18083
imp 606 18084
+ 1424 501
= 18086 8
+ 1532 681
= 18088 532
imp 18087 18089
imp 606 18090
all 18091
+ 1437 524
= 18093 8
+ 1540 690
= 18095 217
imp 18094 18096
imp 625 18097
all 18098
all 18099
spec 6338 4911 6339
spec 18100 54 18101
spec 18092 4911 18102
spec 18085 8 18103
mp 606 18104 674
+ 5331 4986
= 18106 4986
imp 7748 18107
imp 858 18108
+ 1574 727
= 18110 882
imp 7754 18111
imp 858 18112
all 18113
+ 1581 736
= 18115 217
imp 7761 18116
imp 887 18117
all 18118
all 18119
+ 1589 639
= 18121 217
imp 6096 18122
imp 887 18123
all 18124
all 18125
all 18126
spec 924 5244 925
spec 18127 4910 18128
spec 18120 1 18129
spec 18114 4910 18130
spec 18109 20 18131
mp 858 18132 931
mp 7746 18133 7791
mp 18079 18105 18134
mp 18051 18077 18135
= 17809 6377
imp 2057 18137
imp 6376 18138
= 17831 11
imp 2057 18140
imp 186 18141
all 18142
spec 6390 54 6391
spec 18143 5247 18144
spec 18139 5498 18145
mp 5386 18146 5494
mp 5607 18147 5624
subst 18048 18049 13456 18136 18148
mp 18026 18047 18149
mp 5606 18150 5665
subst 17956 17957 7571 18025 18151
mp 17935 17955 18152
mp 5756 18153 5789
subst 17934 7572 7426 7663 18154
mp 17913 17933 18155
mp 5387 18156 5446
subst 17899 7427 5798 7546 18157
mp 17898 17912 18158
subst 17897 7303 4903 7409 18159
spec 197 17821 309
subst 17894 17895 4903 18160 18161
mp 17872 17893 18162
mp 7275 18163 7829
subst 17871 7174 4903 7274 18164
subst 17871 4903 4890 5797 18165
mp 17868 17869 18166
intro 18167
mp 17830 17866 18168
= 6415 17811
imp 18170 83
all 18171
imp 18172 83
= 6420 17833
imp 18174 83
all 18175
imp 18176 83
+ 17833 8
= 4862 18178
imp 18179 83
all 18180
imp 18181 83
imp 166 18182
imp 18177 18183
= 6432 17848
imp 18185 83
all 18186
imp 18187 83
+ 17848 8
= 6437 18189
imp 18190 83
all 18191
imp 18192 83
imp 92 18193
imp 18188 18194
all 18195
spec 6462 17820 6463
spec 18196 147 18197
spec 18184 96 18198
= 118 17810
imp 18200 83
all 18201
imp 18202 83
= 6471 17832
imp 18204 83
all 18205
imp 18206 83
+ 17832 8
= 6420 18208
imp 18209 83
all 18210
imp 18211 83
imp 4072 18212
imp 18207 18213
= 6483 17847
imp 18215 83
all 18216
imp 18217 83
+ 17847 8
= 6488 18219
imp 18220 83
all 18221
imp 18222 83
imp 92 18223
imp 18218 18224
all 18225
spec 6511 17819 6512
spec 18226 130 18227
spec 18214 0 18228
= 112 17809
imp 18230 83
all 18231
imp 18232 83
= 259 17831
imp 18234 83
all 18235
imp 18236 83
+ 17831 8
= 6471 18238
imp 18239 83
all 18240
imp 18241 83
imp 105 18242
imp 18237 18243
= 275 247
imp 18245 83
all 18246
imp 18247 83
+ 247 8
= 3999 18249
imp 18250 83
all 18251
imp 18252 83
imp 92 18253
imp 18248 18254
all 18255
spec 4022 17796 4023
spec 18256 8 18257
spec 18244 20 18258
= 96 17796
spec 4031 17796 4032
= 0 17809
refl 17796
law 18263
subst 18262 17796 96 309 18264
mp 18260 18261 18265
mp 18233 18259 18266
mp 4801 18267 309
mp 18203 18229 18268
mp 3875 18269 6551
mp 18173 18199 18270
mp 4823 18271 309
mp 17826 18169 18272
mp 17818 17822 18273
intro 18274
mp 4824 4825 18275
intro 18276
intro 18277
intro 18278
gen 18279
gen 18280
gen 18281
gen 18282
spec 17808 228 18283
spec 17803 206 18284
spec 17799 111 18285
spec 17795 8 18286
mp 248 18287 309
mp 263 18288 309
mp 294 18289 309
mp 305 309 18290
mp 306 4766 18291
intro 18292
= 2955 231
imp 11185 243
imp 18294 18295
imp 10436 18296
= 14191 4787
imp 18298 83
all 18299
imp 18300 83
= 2955 341
= 4773 20
imp 18303 83
all 18304
imp 18305 83
imp 158 18306
imp 18302 18307
imp 18301 18308
all 18309
= 3871 4802
imp 18311 83
all 18312
imp 18313 83
= 2955 4787
imp 158 101
imp 18315 18316
imp 18314 18317
all 18318
all 18319
= 2955 96
imp 18321 18316
imp 6611 18322
all 18323
all 18324
all 18325
imp 13345 83
imp 4068 362
spec 184 8 309
spec 18328 20 18329
+ 111 17796
+ 18331 20
+ 18332 96
s 18333
+ 18334 0
= 18335 18333
imp 18336 83
all 18337
imp 18338 83
+ 96 2955
+ 18340 8
+ 18341 20
spec 143 18342 309
+ 280 111
+ 18344 8
+ 18345 130
+ 18346 0
= 18347 18333
imp 18348 83
all 18349
imp 18350 83
= 18335 18346
imp 18352 83
all 18353
imp 18354 83
+ 207 17809
+ 18356 96
+ 18357 111
s 18358
+ 18359 0
+ 267 207
+ 18361 20
+ 18362 280
= 18360 18363
imp 18364 83
all 18365
imp 18366 83
+ 18363 0
= 18368 8
imp 18369 83
all 18370
imp 18371 83
= 18360 8
imp 18373 83
all 18374
imp 18375 83
imp 18372 18376
imp 18367 18377
+ 206 17831
+ 18379 111
+ 18380 207
s 18381
+ 18382 0
= 18383 20
imp 18384 83
all 18385
imp 18386 83
= 18383 8
imp 18388 83
all 18389
imp 18390 83
imp 92 18391
imp 18387 18392
all 18393
+ 130 96
+ 18395 0
+ 18396 9
s 18342
spec 109 18398 309
spec 18394 18397 18399
spec 18378 18342 18400
+ 18398 1
= 18402 18397
spec 18353 1 309
+ 18334 1
= 18405 0
= 0 18346
= 18346 0
+ 481 4907
+ 55 18409
+ 18410 13456
+ 18409 13455
= 18412 4902
+ 55 8751
+ 18414 13463
= 18415 4920
imp 9574 18416
imp 606 18417
= 9575 8
= 9577 532
imp 18419 18420
imp 606 18421
all 18422
= 9583 217
imp 9582 18424
imp 625 18425
all 18426
all 18427
+ 8776 96
= 18429 8
+ 8824 639
= 18431 217
imp 18430 18432
imp 625 18433
all 18434
all 18435
all 18436
spec 655 18409 668
spec 18437 13455 18438
spec 18428 54 18439
spec 18423 4902 18440
spec 18418 0 18441
mp 606 18442 674
+ 51 848
+ 18444 13503
= 18445 4954
imp 979 18446
imp 493 18447
= 9601 532
imp 4958 18449
imp 493 18450
all 18451
= 9605 217
imp 988 18453
imp 537 18454
all 18455
all 18456
+ 8866 566
= 18458 217
imp 4969 18459
imp 537 18460
all 18461
all 18462
all 18463
spec 582 4907 595
spec 18464 4911 18465
spec 18457 54 18466
spec 18452 4901 18467
spec 18448 8 18468
mp 493 18469 601
mp 4950 18470 5020
mp 18413 18443 18471
= 18396 18410
= 18345 8752
+ 8752 0
= 18346 18475
imp 828 18476
imp 18474 18477
= 18362 8
= 18363 11
imp 1117 18480
imp 18479 18481
all 18482
+ 322 206
+ 18484 96
= 18485 8
+ 18485 20
= 18487 11
imp 187 18488
imp 18486 18489
all 18490
all 18491
spec 194 18396 309
spec 18492 9 18493
spec 18483 18410 18494
spec 18478 13456 18495
= 18345 0
+ 51 18409
+ 18498 5673
+ 18409 5672
= 18500 18409
+ 51 8751
+ 18502 5677
= 18503 18414
imp 8984 18504
imp 493 18505
= 8985 8
= 9116 532
imp 18507 18508
imp 493 18509
all 18510
= 9121 217
imp 8992 18512
imp 537 18513
all 18514
all 18515
+ 9126 566
= 18517 217
imp 18430 18518
imp 537 18519
all 18520
all 18521
all 18522
spec 582 18409 595
spec 18523 5672 18524
spec 18516 54 18525
spec 18511 18409 18526
spec 18506 0 18527
mp 493 18528 601
+ 18444 5707
= 18530 18444
imp 8848 18531
imp 858 18532
= 9011 882
imp 10286 18534
imp 858 18535
all 18536
= 9015 217
imp 8857 18538
imp 887 18539
all 18540
all 18541
+ 8866 639
= 18543 217
imp 4969 18544
imp 887 18545
all 18546
all 18547
all 18548
spec 924 4907 925
spec 18549 5245 18550
spec 18542 1 18551
spec 18537 4907 18552
spec 18533 8 18553
mp 858 18554 931
mp 10281 18555 10319
mp 18501 18529 18556
= 18395 18498
= 18344 9066
+ 9066 0
= 18345 18560
imp 88 18561
imp 18559 18562
= 18361 8
= 18362 11
imp 187 18565
imp 18564 18566
all 18567
= 18484 8
+ 18484 20
= 18570 11
imp 187 18571
imp 18569 18572
all 18573
all 18574
spec 194 18395 309
spec 18575 0 18576
spec 18568 18498 18577
spec 18563 5673 18578
= 18344 0
+ 5055 5243
+ 5054 5242
= 18582 18409
+ 3426 1806
= 18584 8751
+ 5063 5253
= 18586 18502
imp 18585 18587
imp 858 18588
+ 3433 1814
= 18590 8
+ 3488 1875
= 18592 882
imp 18591 18593
imp 858 18594
all 18595
+ 3443 1826
= 18597 8
+ 3495 1882
= 18599 217
imp 18598 18600
imp 887 18601
all 18602
all 18603
+ 3454 96
= 18605 8
+ 3503 639
= 18607 217
imp 18606 18608
imp 887 18609
all 18610
all 18611
all 18612
spec 924 5054 925
spec 18613 5242 18614
spec 18604 1 18615
spec 18596 18409 18616
spec 18589 0 18617
mp 858 18618 931
+ 5109 5293
= 18620 18444
imp 7477 18621
imp 858 18622
+ 3530 1917
= 18624 882
imp 7484 18625
imp 858 18626
all 18627
+ 3537 1924
= 18629 217
imp 7492 18630
imp 887 18631
all 18632
all 18633
+ 3545 639
= 18635 217
imp 7501 18636
imp 887 18637
all 18638
all 18639
all 18640
spec 924 5053 925
spec 18641 5050 18642
spec 18634 1 18643
spec 18628 4907 18644
spec 18623 8 18645
mp 858 18646 931
mp 7475 18647 7544
mp 18583 18619 18648
= 280 3427
+ 3427 0
= 18344 18651
imp 325 18652
imp 18650 18653
= 18361 11
imp 2034 18655
imp 4042 18656
all 18657
all 7077
spec 194 130 309
spec 18659 96 18660
spec 18658 5055 18661
spec 18654 5243 18662
mp 5217 18663 5668
mp 5387 18664 5446
subst 18580 18581 18498 18649 18665
mp 18558 18579 18666
mp 5756 18667 5789
subst 18497 18499 18410 18557 18668
mp 18473 18496 18669
mp 13551 18670 13707
subst 18408 18411 4903 18472 18671
refl 18397
law 18673
subst 18407 18397 4903 18672 18674
= 18398 4903
= 18334 479
= 18405 7278
imp 2774 18678
imp 18677 18679
= 18359 8
+ 18359 1
= 18682 11
imp 2774 18683
imp 18681 18684
all 18685
= 18382 8
+ 18382 20
= 18688 11
imp 187 18689
imp 18687 18690
all 18691
all 18692
spec 194 18398 309
spec 18693 1 18694
spec 18686 4903 18695
spec 18680 7173 18696
= 18334 0
+ 54 18342
+ 54 18333
= 18700 0
= 18342 5798
= 18333 0
= 18700 5608
imp 18703 18704
imp 2056 18705
= 18358 0
+ 54 18358
= 18708 11
imp 18707 18709
imp 2039 18710
all 18711
spec 2051 18342 2052
spec 18712 5498 18713
spec 18706 5798 18714
mp 5607 18715 5624
= 18341 6693
= 18332 6809
= 18333 6811
imp 316 18719
imp 18718 18720
= 18357 8
= 18358 11
imp 325 18723
imp 18722 18724
all 18725
= 18380 8
+ 18380 20
= 18728 11
imp 187 18729
imp 18727 18730
all 18731
all 18732
spec 194 18341 309
spec 18733 20 18734
spec 18726 6693 18735
spec 18721 5501 18736
= 18332 0
= 18340 6835
= 18331 6975
= 18332 6977
imp 187 18741
imp 18740 18742
= 18356 8
= 18357 11
imp 316 18745
imp 18744 18746
all 18747
= 18379 8
+ 18379 20
= 18750 11
imp 187 18751
imp 18749 18752
all 18753
all 18754
spec 194 18340 309
spec 18755 8 18756
spec 18748 6835 18757
spec 18743 5247 18758
= 18331 0
+ 5243 4913
+ 5242 4912
= 18762 6834
+ 1806 486
= 18764 1140
+ 5253 4918
= 18766 6841
imp 18765 18767
imp 493 18768
+ 1814 502
= 18770 8
+ 1875 938
= 18772 532
imp 18771 18773
imp 493 18774
all 18775
+ 1826 525
= 18777 8
+ 1882 946
= 18779 217
imp 18778 18780
imp 537 18781
all 18782
all 18783
spec 13606 4912 13607
spec 18784 54 18785
spec 18776 6834 18786
spec 18769 0 18787
mp 493 18788 601
+ 5293 4952
= 18790 6883
imp 13502 18791
imp 858 18792
+ 1917 681
= 18794 882
imp 13509 18795
imp 858 18796
all 18797
+ 1924 690
= 18799 217
imp 13516 18800
imp 887 18801
all 18802
all 18803
spec 13634 4911 13635
spec 18804 1 18805
spec 18798 6691 18806
spec 18793 8 18807
mp 858 18808 931
mp 13500 18809 13548
mp 18763 18789 18810
= 2955 4913
= 17796 0
= 18331 5389
imp 18813 18814
imp 5388 18815
= 18356 11
imp 18048 18817
imp 1641 18818
all 18819
spec 1652 2955 1653
spec 18820 5243 18821
spec 18816 4913 18822
mp 5387 18823 5446
+ 5673 5498
+ 5672 4912
= 18826 4912
+ 2192 486
= 18828 486
+ 5677 5505
= 18830 4918
imp 18829 18831
imp 606 18832
+ 2198 502
= 18834 8
+ 2237 610
= 18836 532
imp 18835 18837
imp 606 18838
all 18839
+ 2207 525
= 18841 8
+ 2244 619
= 18843 217
imp 18842 18844
imp 625 18845
all 18846
all 18847
+ 2217 96
= 18849 8
+ 2252 639
= 18851 217
imp 18850 18852
imp 625 18853
all 18854
all 18855
all 18856
spec 655 5672 668
spec 18857 4912 18858
spec 18848 54 18859
spec 18840 4912 18860
spec 18833 0 18861
mp 606 18862 674
+ 5707 4952
= 18864 4952
imp 18081 18865
imp 858 18866
+ 2276 681
= 18868 882
imp 18087 18869
imp 858 18870
all 18871
+ 2283 690
= 18873 217
imp 18094 18874
imp 887 18875
all 18876
all 18877
+ 2291 639
= 18879 217
imp 6331 18880
imp 887 18881
all 18882
all 18883
all 18884
spec 924 5245 925
spec 18885 4911 18886
spec 18878 1 18887
spec 18872 4911 18888
spec 18867 8 18889
mp 858 18890 931
mp 18079 18891 18134
mp 18827 18863 18892
= 8 2193
+ 2193 0
= 17796 18895
imp 2057 18896
imp 18894 18897
= 17809 11
imp 2057 18899
imp 40 18900
all 18901
spec 194 0 309
spec 193 54 18903
spec 18902 5673 18904
spec 18898 5498 18905
mp 5756 18906 5789
mp 5607 18907 5624
subst 18813 18825 4913 18893 18908
mp 18812 18824 18909
subst 18760 18761 6835 18811 18910
mp 18739 18759 18911
mp 5386 18912 5494
subst 18738 6836 6693 6973 18913
mp 18717 18737 18914
mp 5606 18915 5665
subst 18703 10898 5798 10970 18916
mp 18702 18716 18917
subst 18701 7303 4903 7409 18918
spec 197 18342 309
subst 18698 18699 4903 18919 18920
mp 18676 18697 18921
mp 7275 18922 7829
subst 18406 7174 4903 7274 18923
subst 18406 4903 18397 18675 18924
mp 18403 18404 18925
intro 18926
mp 18355 18401 18927
+ 18345 0
= 18929 18332
imp 18930 83
all 18931
imp 18932 83
+ 18362 0
= 18934 18357
imp 18935 83
all 18936
imp 18937 83
+ 18357 8
= 18368 18939
imp 18940 83
all 18941
imp 18942 83
imp 3875 18943
imp 18938 18944
+ 18485 0
= 18946 18380
imp 18947 83
all 18948
imp 18949 83
+ 18487 0
+ 18380 8
= 18951 18952
imp 18953 83
all 18954
imp 18955 83
imp 92 18956
imp 18950 18957
all 18958
+ 264 236
+ 18960 111
+ 18961 0
= 18962 96
imp 18963 83
all 18964
imp 18965 83
+ 18961 20
+ 18967 0
= 18968 119
imp 18969 83
all 18970
imp 18971 83
imp 92 18972
imp 18966 18973
all 18974
all 18975
spec 128 18396 309
spec 18976 18341 18977
spec 18959 9 18978
spec 18945 20 18979
+ 18344 0
= 18981 18331
imp 18982 83
all 18983
imp 18984 83
+ 18361 0
= 18986 18356
imp 18987 83
all 18988
imp 18989 83
+ 18356 8
= 18934 18991
imp 18992 83
all 18993
imp 18994 83
imp 92 18995
imp 18990 18996
+ 18484 0
= 18998 18379
imp 18999 83
all 19000
imp 19001 83
+ 18570 0
+ 18379 8
= 19003 19004
imp 19005 83
all 19006
imp 19007 83
imp 92 19008
imp 19002 19009
all 19010
+ 18960 0
= 19012 96
imp 19013 83
all 19014
imp 19015 83
+ 18960 20
+ 19017 0
= 19018 119
imp 19019 83
all 19020
imp 19021 83
imp 92 19022
imp 19016 19023
all 19024
all 19025
spec 128 18395 309
spec 19026 18340 19027
spec 19011 0 19028
spec 18997 8 19029
= 112 17796
imp 19031 83
all 19032
imp 19033 83
= 268 207
imp 19035 83
all 19036
imp 19037 83
= 18986 4674
imp 19039 83
all 19040
imp 19041 83
imp 4030 19042
imp 19038 19043
= 3916 206
imp 19045 83
all 19046
imp 19047 83
= 7893 4686
imp 19049 83
all 19050
imp 19051 83
imp 92 19052
imp 19048 19053
all 19054
= 3931 96
imp 19056 83
all 19057
imp 19058 83
= 7960 119
imp 19060 83
all 19061
imp 19062 83
imp 92 19063
imp 19059 19064
all 19065
all 19066
spec 128 130 309
spec 19067 96 19068
spec 19055 96 19069
spec 19044 2955 19070
mp 6611 19071 309
= 96 2955
spec 4031 2955 4032
= 0 17796
refl 2955
law 19076
subst 19075 2955 96 309 19077
mp 19073 19074 19078
mp 19034 19072 19079
mp 18985 19030 19080
mp 158 19081 309
mp 18933 18980 19082
mp 13345 19083 309
mp 18351 18928 19084
mp 18339 18343 19085
intro 19086
mp 18327 18330 19087
intro 19088
intro 19089
intro 19090
gen 19091
gen 19092
gen 19093
gen 19094
spec 18326 228 19095
spec 18320 236 19096
spec 18310 206 19097
spec 18297 111 19098
mp 235 19099 309
mp 248 19100 309
mp 263 19101 309
mp 293 309 19102
mp 294 18293 19103
intro 19104
= 206 228
imp 4772 6580
imp 4771 19107
imp 17794 19108
imp 19106 19109
imp 10436 19110
= 236 231
= 289 8
imp 19113 83
all 19114
imp 19115 83
imp 4786 19116
imp 4785 19117
imp 17797 19118
imp 19112 19119
imp 18301 19120
all 19121
+ 14209 0
= 19123 4802
imp 19124 83
all 19125
imp 19126 83
= 20 341
= 28 341
imp 19129 83
all 19130
imp 19131 83
= 0 331
imp 19133 105
imp 19132 19134
imp 17800 19135
imp 19128 19136
imp 19127 19137
all 19138
all 19139
s 4802
+ 19141 0
= 19142 14203
imp 19143 83
all 19144
imp 19145 83
= 20 4787
= 17796 4802
= 0 280
imp 19149 105
imp 13264 19150
imp 19148 19151
imp 19147 19152
imp 19146 19153
all 19154
all 19155
all 19156
= 3916 14220
imp 19158 83
all 19159
imp 19160 83
= 20 111
= 17796 14203
imp 19163 19151
imp 19162 19164
imp 19161 19165
all 19166
all 19167
all 19168
all 19169
= 17796 207
imp 19171 19151
imp 19162 19172
imp 19048 19173
all 19174
all 19175
all 19176
all 19177
all 19178
+ 208 17809
+ 19180 111
+ 19181 8
+ 19182 96
s 19183
+ 19184 0
= 19185 19183
imp 19186 83
all 19187
imp 19188 83
+ 415 17796
+ 19190 96
+ 19191 0
+ 19192 20
spec 143 19193 309
+ 322 96
+ 19195 206
+ 19196 20
+ 19197 267
+ 19198 9
+ 19199 0
= 19200 19183
imp 19201 83
all 19202
imp 19203 83
= 19185 19199
imp 19205 83
all 19206
imp 19207 83
+ 3839 17831
+ 19209 207
+ 19210 20
+ 19211 111
s 19212
+ 19213 0
+ 264 111
+ 19215 236
+ 19216 96
+ 19217 322
+ 19218 130
= 19214 19219
imp 19220 83
all 19221
imp 19222 83
+ 19219 0
= 19224 8
imp 19225 83
all 19226
imp 19227 83
= 19214 8
imp 19229 83
all 19230
imp 19231 83
imp 19228 19232
imp 19223 19233
+ 12749 247
+ 19235 206
+ 19236 96
+ 19237 207
s 19238
+ 19239 0
= 19240 20
imp 19241 83
all 19242
imp 19243 83
= 19240 8
imp 19245 83
all 19246
imp 19247 83
imp 92 19248
imp 19244 19249
all 19250
+ 267 20
+ 19252 207
+ 19253 8
+ 19254 280
+ 19255 147
s 19193
spec 109 19257 309
spec 19251 19256 19258
spec 19234 19193 19259
+ 19257 54
= 19261 19256
spec 19206 54 309
+ 19184 54
= 19264 0
+ 55 2772
= 0 19199
= 19199 0
+ 51 8606
+ 55 2032
+ 19269 19270
+ 8606 2032
= 19272 2772
+ 14346 15494
+ 464 2566
= 19274 19275
+ 51 14346
+ 55 15494
+ 19277 19278
+ 55 19275
= 19279 19280
imp 19276 19281
imp 493 19282
+ 465 542
+ 19284 15504
= 19285 8
+ 51 19284
+ 55 15504
+ 19287 19288
= 19289 532
imp 19286 19290
imp 493 19291
all 19292
+ 466 562
+ 19294 15515
= 19295 8
+ 51 19294
+ 55 15515
+ 19297 19298
= 19299 217
imp 19296 19300
imp 537 19301
all 19302
all 19303
+ 517 14386
+ 494 19305
+ 19306 96
= 19307 8
+ 51 19306
+ 19309 566
= 19310 217
imp 19308 19311
imp 537 19312
all 19313
all 19314
all 19315
spec 582 8606 595
spec 19316 2032 19317
spec 19304 54 19318
spec 19293 2772 19319
spec 19283 0 19320
mp 493 19321 601
= 527 2566
+ 2813 1830
= 19324 2569
imp 19323 19325
imp 606 19326
+ 2821 1843
= 19328 532
imp 549 19329
imp 606 19330
all 19331
+ 562 1854
= 19333 8
+ 8590 1857
= 19335 217
imp 19334 19336
imp 625 19337
all 19338
all 19339
+ 19305 96
= 19341 8
+ 55 19305
+ 19343 639
= 19344 217
imp 19342 19345
imp 625 19346
all 19347
all 19348
all 19349
spec 655 498 668
spec 19350 503 19351
spec 19340 54 19352
spec 19332 508 19353
spec 19327 8 19354
mp 606 19355 674
= 616 2565
= 620 2620
imp 19357 19358
imp 606 19359
= 630 532
imp 627 19361
imp 606 19362
all 19363
+ 561 1853
= 19365 8
+ 638 1899
= 19367 217
imp 19366 19368
imp 625 19369
all 19370
all 19371
+ 55 14386
+ 19373 639
= 19374 217
imp 14471 19375
imp 625 19376
all 19377
all 19378
all 19379
spec 655 497 668
spec 19380 502 19381
spec 19372 54 19382
spec 19364 507 19383
spec 19360 20 19384
mp 606 19385 674
= 687 2564
= 691 2661
imp 19387 19388
imp 606 19389
= 700 532
imp 697 19391
imp 606 19392
all 19393
+ 560 1852
= 19395 8
+ 708 1941
= 19397 217
imp 19396 19398
imp 625 19399
all 19400
all 19401
spec 14512 501 14513
spec 19402 54 19403
spec 19394 506 19404
spec 19390 96 19405
mp 606 19406 674
= 733 2563
= 737 2702
imp 19408 19409
imp 606 19410
= 746 532
imp 743 19412
imp 606 19413
all 19414
+ 559 1851
= 19416 8
+ 754 1983
= 19418 217
imp 19417 19419
imp 625 19420
all 19421
all 19422
spec 14545 500 14546
spec 19423 54 19424
spec 19415 505 19425
spec 19411 111 19426
mp 606 19427 674
spec 776 207 799
mp 606 19429 674
mp 769 19430 812
mp 725 19428 19431
mp 679 19407 19432
mp 608 19386 19433
mp 509 19356 19434
mp 19273 19322 19435
= 147 19270
= 19255 19269
+ 481 14346
= 19198 19439
+ 19439 0
= 19199 19441
imp 822 19442
imp 19440 19443
= 19218 8
= 19219 11
imp 828 19446
imp 19445 19447
all 19448
+ 244 207
+ 19450 228
+ 19451 111
+ 19452 264
= 19453 8
+ 19453 20
= 19455 11
imp 187 19456
imp 19454 19457
all 19458
all 19459
spec 194 19255 309
spec 19460 147 19461
spec 19449 19269 19462
spec 19444 19270 19463
= 19198 0
+ 51 8918
+ 19466 14729
+ 8918 14728
= 19468 8606
+ 464 8767
+ 19470 14734
= 19471 14346
+ 51 19470
+ 19473 14738
= 19474 19277
imp 19472 19475
imp 858 19476
+ 465 8777
+ 19478 14744
= 19479 8
+ 51 19478
+ 19481 14748
= 19482 882
imp 19480 19483
imp 858 19484
all 19485
+ 466 8788
+ 19487 14757
= 19488 8
+ 51 19487
+ 19490 14761
= 19491 217
imp 19489 19492
imp 887 19493
all 19494
all 19495
+ 517 14770
+ 494 19497
+ 19498 96
= 19499 8
+ 51 19498
+ 19501 639
= 19502 217
imp 19500 19503
imp 887 19504
all 19505
all 19506
all 19507
spec 924 8918 925
spec 19508 14728 19509
spec 19496 1 19510
spec 19486 8606 19511
spec 19477 0 19512
mp 858 19513 931
= 9553 521
= 9555 2813
imp 19515 19516
imp 606 19517
= 9562 532
imp 9561 19519
imp 606 19520
all 19521
+ 8788 14756
= 19523 8
+ 8791 14809
= 19525 217
imp 19524 19526
imp 625 19527
all 19528
all 19529
+ 19497 96
= 19531 8
+ 55 19497
+ 19533 639
= 19534 217
imp 19532 19535
imp 625 19536
all 19537
all 19538
all 19539
spec 655 8758 668
spec 19540 4148 19541
spec 19530 54 19542
spec 19522 498 19543
spec 19518 8 19544
mp 606 19545 674
= 9583 618
imp 14832 19547
imp 606 19548
= 9590 532
imp 9589 19550
imp 606 19551
all 19552
+ 8833 14844
= 19554 217
imp 14843 19555
imp 625 19556
all 19557
all 19558
+ 55 14770
+ 19560 639
= 19561 217
imp 14852 19562
imp 625 19563
all 19564
all 19565
all 19566
spec 655 8757 668
spec 19567 4147 19568
spec 19559 54 19569
spec 19553 497 19570
spec 19549 20 19571
mp 606 19572 674
mp 9576 19573 14936
mp 9548 19546 19574
mp 19469 19514 19575
= 19254 19466
+ 481 19470
= 19197 19578
+ 19578 0
= 19198 19580
imp 3607 19581
imp 19579 19582
= 19217 8
= 19218 11
imp 1389 19585
imp 19584 19586
all 19587
= 19452 8
+ 19452 20
= 19590 11
imp 187 19591
imp 19589 19592
all 19593
all 19594
spec 194 19254 309
spec 19595 280 19596
spec 19588 19466 19597
spec 19583 14729 19598
= 19197 0
+ 51 9043
+ 19601 14966
+ 9043 2510
= 19603 8918
+ 199 8767
+ 19605 14971
= 19606 19470
+ 51 19605
+ 19608 14975
= 19609 19473
imp 19607 19610
imp 858 19611
+ 482 8777
+ 19613 14981
= 19614 8
+ 51 19613
+ 19616 14985
= 19617 882
imp 19615 19618
imp 858 19619
all 19620
+ 483 8788
+ 19622 14992
= 19623 8
+ 51 19622
+ 19625 14996
= 19626 217
imp 19624 19627
imp 887 19628
all 19629
all 19630
+ 499 19497
+ 19632 96
= 19633 8
+ 51 19632
+ 19635 639
= 19636 217
imp 19634 19637
imp 887 19638
all 19639
all 19640
all 19641
spec 924 9043 925
spec 19642 2510 19643
spec 19631 1 19644
spec 19621 8918 19645
spec 19612 0 19646
mp 858 19647 931
= 8952 8767
= 8955 8770
imp 19649 19650
imp 493 19651
= 8963 532
imp 8961 19653
imp 493 19654
all 19655
+ 8788 14614
= 19657 8
+ 8969 15037
= 19659 217
imp 19658 19660
imp 537 19661
all 19662
all 19663
+ 51 19497
+ 19665 566
= 19666 217
imp 19532 19667
imp 537 19668
all 19669
all 19670
all 19671
spec 582 8758 595
spec 19672 2437 19673
spec 19664 54 19674
spec 19656 8758 19675
spec 19652 8 19676
mp 493 19677 601
= 8993 8816
imp 15058 19679
imp 606 19680
= 9000 532
imp 8999 19682
imp 606 19683
all 19684
+ 8833 14678
= 19686 217
imp 15069 19687
imp 625 19688
all 19689
all 19690
spec 19567 2198 19568
spec 19691 54 19692
spec 19685 8757 19693
spec 19681 20 19694
mp 606 19695 674
mp 8986 19696 15135
mp 8946 19678 19697
mp 19604 19648 19698
= 19253 19601
+ 481 19605
= 19196 19701
+ 19701 0
= 19197 19703
imp 187 19704
imp 19702 19705
= 19216 8
= 19217 11
imp 316 19708
imp 19707 19709
all 19710
= 19451 8
+ 19451 20
= 19713 11
imp 187 19714
imp 19712 19715
all 19716
all 19717
spec 194 19253 309
spec 19718 8 19719
spec 19711 19601 19720
spec 19706 14966 19721
= 19196 0
+ 464 3433
+ 481 19724
+ 51 19725
+ 19726 15164
+ 19725 2112
= 19728 9043
+ 465 3443
+ 199 19730
+ 19731 15170
= 19732 19605
+ 51 19731
+ 19734 15174
= 19735 19608
imp 19733 19736
imp 858 19737
+ 466 3454
+ 482 19739
+ 19740 15180
= 19741 8
+ 51 19740
+ 19743 15184
= 19744 882
imp 19742 19745
imp 858 19746
all 19747
+ 494 15193
+ 483 19749
+ 19750 15191
= 19751 8
+ 51 19750
+ 19753 15198
= 19754 217
imp 19752 19755
imp 887 19756
all 19757
all 19758
+ 558 15528
+ 543 19760
+ 517 19761
+ 499 19762
+ 19763 96
= 19764 8
+ 51 19763
+ 19766 639
= 19767 217
imp 19765 19768
imp 887 19769
all 19770
all 19771
all 19772
spec 924 19725 925
spec 19773 2112 19774
spec 19759 1 19775
spec 19748 9043 19776
spec 19738 0 19777
mp 858 19778 931
+ 19724 1815
= 19780 8758
+ 19730 1827
= 19782 8767
+ 51 19730
+ 19784 1831
= 19785 8954
imp 19783 19786
imp 858 19787
+ 19739 1840
= 19789 8
+ 51 19739
+ 19791 1844
= 19792 882
imp 19790 19793
imp 858 19794
all 19795
+ 19749 12122
= 19797 8
+ 51 19749
+ 19799 12125
= 19800 217
imp 19798 19801
imp 887 19802
all 19803
all 19804
+ 19762 96
= 19806 8
+ 51 19762
+ 19808 639
= 19809 217
imp 19807 19810
imp 887 19811
all 19812
all 19813
all 19814
spec 924 19724 925
spec 19815 1815 19816
spec 19805 1 19817
spec 19796 8758 19818
spec 19788 8 19819
mp 858 19820 931
= 18590 8757
= 18597 8766
+ 55 3443
+ 19824 1882
= 19825 8816
imp 19823 19826
imp 606 19827
+ 3454 1839
= 19829 8
+ 55 3454
+ 19831 1890
= 19832 532
imp 19830 19833
imp 606 19834
all 19835
+ 15193 12121
= 19837 8
+ 55 15193
+ 19839 12164
= 19840 217
imp 19838 19841
imp 625 19842
all 19843
all 19844
+ 19761 96
= 19846 8
+ 55 19761
+ 19848 639
= 19849 217
imp 19847 19850
imp 625 19851
all 19852
all 19853
all 19854
spec 655 3433 668
spec 19855 1814 19856
spec 19845 54 19857
spec 19836 8757 19858
spec 19828 20 19859
mp 606 19860 674
= 7483 860
= 7491 873
= 18629 8858
imp 19863 19864
imp 858 19865
+ 3453 1838
= 19867 8
+ 3545 1932
= 19869 882
imp 19868 19870
imp 858 19871
all 19872
+ 15192 12120
= 19874 8
+ 15322 12198
= 19876 217
imp 19875 19877
imp 887 19878
all 19879
all 19880
+ 19760 96
= 19882 8
+ 51 19760
+ 19884 639
= 19885 217
imp 19883 19886
imp 887 19887
all 19888
all 19889
all 19890
spec 924 3432 925
spec 19891 1813 19892
spec 19881 1 19893
spec 19873 860 19894
spec 19866 96 19895
mp 858 19896 931
= 7525 1031
imp 16464 19898
imp 606 19899
+ 3579 1974
= 19901 532
imp 1973 19902
imp 606 19903
all 19904
+ 15356 12225
= 19906 217
imp 16473 19907
imp 625 19908
all 19909
all 19910
+ 55 15528
+ 19912 639
= 19913 217
imp 15662 19914
imp 625 19915
all 19916
all 19917
all 19918
spec 655 500 668
spec 19919 1812 19920
spec 19911 54 19921
spec 19905 859 19922
spec 19900 111 19923
mp 606 19924 674
mp 1958 19925 16487
mp 19862 19897 19926
mp 19822 19861 19927
mp 19781 19821 19928
mp 19729 19779 19929
= 19252 19726
+ 481 19731
= 19195 19932
+ 19932 0
= 19196 19934
imp 2040 19935
imp 19933 19936
= 19215 8
= 19216 11
imp 17257 19939
imp 19938 19940
all 19941
= 19450 8
+ 19450 20
= 19944 11
imp 187 19945
imp 19943 19946
all 19947
all 19948
spec 194 19252 309
spec 19949 207 19950
spec 19942 19726 19951
spec 19937 15164 19952
= 19195 0
+ 15166 14338
+ 15165 2374
= 19956 19725
+ 15171 14344
= 19958 19731
+ 15175 14349
= 19960 19734
imp 19959 19961
imp 858 19962
+ 15181 14357
= 19964 8
+ 15185 14361
= 19966 882
imp 19965 19967
imp 858 19968
all 19969
+ 15195 14372
= 19971 8
+ 15199 14376
= 19973 217
imp 19972 19974
imp 887 19975
all 19976
all 19977
+ 522 19761
+ 499 19979
+ 19980 96
= 19981 8
+ 51 19980
+ 19983 639
= 19984 217
imp 19982 19985
imp 887 19986
all 19987
all 19988
all 19989
spec 924 15165 925
spec 19990 2374 19991
spec 19978 1 19992
spec 19970 19725 19993
spec 19963 0 19994
mp 858 19995 931
+ 3434 2199
= 19997 19724
+ 3444 2208
= 19999 19730
+ 3447 2211
= 20001 19784
imp 20000 20002
imp 858 20003
+ 3455 2218
= 20005 8
+ 3458 2221
= 20007 882
imp 20006 20008
imp 858 20009
all 20010
+ 15194 14371
= 20012 8
+ 15244 14425
= 20014 217
imp 20013 20015
imp 887 20016
all 20017
all 20018
+ 19979 96
= 20020 8
+ 51 19979
+ 20022 639
= 20023 217
imp 20021 20024
imp 887 20025
all 20026
all 20027
all 20028
spec 924 3434 925
spec 20029 2199 20030
spec 20019 1 20031
spec 20011 19724 20032
spec 20004 8 20033
mp 858 20034 931
+ 3433 2198
= 20036 3433
+ 3443 2207
= 20038 3443
+ 3495 2244
= 20040 19824
imp 20039 20041
imp 493 20042
+ 3454 2217
= 20044 8
+ 3503 2252
= 20046 532
imp 20045 20047
imp 493 20048
all 20049
+ 15193 14370
= 20051 8
+ 15284 14463
= 20053 217
imp 20052 20054
imp 537 20055
all 20056
all 20057
+ 51 19761
+ 20059 566
= 20060 217
imp 19847 20061
imp 537 20062
all 20063
all 20064
all 20065
spec 582 3433 595
spec 20066 2198 20067
spec 20058 54 20068
spec 20050 3433 20069
spec 20043 20 20070
mp 493 20071 601
= 7621 3432
= 7628 3442
+ 3537 2283
= 20075 3537
imp 20074 20076
imp 858 20077
+ 3453 1451
= 20079 8
+ 3545 2291
= 20081 882
imp 20080 20082
imp 858 20083
all 20084
+ 15192 14369
= 20086 8
+ 15322 14496
= 20088 217
imp 20087 20089
imp 887 20090
all 20091
all 20092
spec 19891 1424 19892
spec 20093 1 20094
spec 20085 3432 20095
spec 20078 96 20096
mp 858 20097 931
= 7650 3573
imp 15645 20099
imp 606 20100
+ 3579 1589
= 20102 532
imp 2319 20103
imp 606 20104
all 20105
+ 15356 14529
= 20107 217
imp 15654 20108
imp 625 20109
all 20110
all 20111
spec 19919 1146 19920
spec 20112 54 20113
spec 20106 500 20114
spec 20101 111 20115
mp 606 20116 674
mp 2306 20117 15679
mp 20073 20098 20118
mp 20037 20072 20119
mp 19998 20035 20120
mp 19957 19996 20121
+ 481 15171
= 322 20123
+ 20123 0
= 19195 20125
imp 316 20126
imp 20124 20127
= 19215 11
imp 325 20129
imp 3612 20130
all 20131
spec 3623 20 3624
spec 20132 15166 20133
spec 20128 14338 20134
mp 15387 20135 15798
mp 14560 20136 16158
subst 19954 19955 19726 20122 20137
mp 19931 19953 20138
mp 15388 20139 15487
subst 19723 19727 19601 19930 20140
mp 19700 19722 20141
mp 15139 20142 15869
subst 19600 19602 19466 19699 20143
mp 19577 19599 20144
mp 14940 20145 16080
subst 19465 19467 19269 19576 20146
mp 19438 19464 20147
+ 15489 14591
+ 2032 14590
= 20150 2032
+ 15494 14595
= 20152 15494
+ 15498 14599
= 20154 19278
imp 20153 20155
imp 493 20156
+ 15504 14604
= 20158 8
+ 15508 14608
= 20160 532
imp 20159 20161
imp 493 20162
all 20163
+ 15515 14615
= 20165 8
+ 15519 14619
= 20167 217
imp 20166 20168
imp 537 20169
all 20170
all 20171
spec 16377 14590 16378
spec 20172 54 20173
spec 20164 2032 20174
spec 20157 0 20175
mp 493 20176 601
= 2446 526
+ 1830 2570
= 20179 1830
imp 20178 20180
imp 858 20181
+ 1843 2583
= 20183 882
imp 2456 20184
imp 858 20185
all 20186
+ 1854 14614
= 20188 8
+ 1857 14657
= 20190 217
imp 20189 20191
imp 887 20192
all 20193
all 20194
spec 15574 2437 15575
spec 20195 1 20196
spec 20187 503 20197
spec 20182 8 20198
mp 858 20199 931
= 2242 525
= 2483 619
imp 20201 20202
imp 858 20203
= 2489 882
imp 2251 20205
imp 858 20206
all 20207
+ 1853 14370
= 20209 8
+ 1899 14678
= 20211 217
imp 20210 20212
imp 887 20213
all 20214
all 20215
spec 15606 2198 15607
spec 20216 1 20217
spec 20208 502 20218
spec 20204 20 20219
mp 858 20220 931
= 2284 690
imp 15955 20222
imp 858 20223
= 2292 882
imp 2290 20225
imp 858 20226
all 20227
+ 1941 14496
= 20229 217
imp 15964 20230
imp 887 20231
all 20232
all 20233
spec 15638 1424 15639
spec 20234 1 20235
spec 20228 501 20236
spec 20224 96 20237
mp 858 20238 931
mp 2275 20239 16011
mp 2236 20221 20240
mp 2439 20200 20241
mp 20151 20177 20242
= 2190 15689
imp 88 20244
imp 15688 20245
spec 2050 15489 2506
spec 20246 14591 20247
mp 15686 20248 15718
mp 14701 20249 16113
subst 2431 20149 19270 20243 20250
subst 822 196 19270 20251 2545
mp 19437 20148 20252
subst 19268 19271 19266 19436 20253
refl 19256
law 20255
subst 19267 19256 19266 20254 20256
+ 14332 15489
+ 14351 15498
= 20259 19280
imp 19276 20260
imp 606 20261
+ 55 19284
+ 20263 15508
= 20264 532
imp 19286 20265
imp 606 20266
all 20267
+ 55 19294
+ 20269 15519
= 20270 217
imp 19296 20271
imp 625 20272
all 20273
all 20274
+ 55 19306
+ 20276 639
= 20277 217
imp 19308 20278
imp 625 20279
all 20280
all 20281
all 20282
spec 655 8606 668
spec 20283 2032 20284
spec 20275 54 20285
spec 20268 2772 20286
spec 20262 0 20287
mp 606 20288 674
mp 19273 20289 19435
= 19257 14332
+ 463 14346
= 19184 20292
+ 20292 0
= 19264 20294
imp 2057 20295
imp 20293 20296
= 19213 8
+ 19213 54
= 20299 11
imp 2057 20300
imp 20298 20301
all 20302
= 19239 8
+ 19239 20
= 20305 11
imp 187 20306
imp 20304 20307
all 20308
all 20309
spec 194 19257 309
spec 20310 54 20311
spec 20303 14332 20312
spec 20297 15489 20313
= 19184 0
+ 54 19193
+ 54 19183
= 20317 0
+ 15489 16164
+ 2032 11572
= 20320 8606
+ 15494 16168
= 20322 14346
+ 15498 16171
= 20324 14351
imp 20323 20325
imp 493 20326
+ 15504 16176
= 20328 8
+ 15508 16179
= 20330 532
imp 20329 20331
imp 493 20332
all 20333
+ 15515 16185
= 20335 8
+ 15519 16188
= 20337 217
imp 20336 20338
imp 537 20339
all 20340
all 20341
spec 16377 11572 16378
spec 20342 54 20343
spec 20334 8606 20344
spec 20327 0 20345
mp 493 20346 601
= 8644 521
= 8647 2813
imp 20348 20349
imp 493 20350
= 8655 532
imp 8653 20352
imp 493 20353
all 20354
+ 1854 8177
= 20356 8
+ 1857 11556
= 20358 217
imp 20357 20359
imp 537 20360
all 20361
all 20362
spec 16407 8150 16408
spec 20363 54 20364
spec 20355 498 20365
spec 20351 8 20366
mp 493 20367 601
= 7319 520
= 7321 618
imp 20369 20370
imp 493 20371
= 8676 532
imp 8675 20373
imp 493 20374
all 20375
+ 1853 905
= 20377 8
+ 1899 8207
= 20379 217
imp 20378 20380
imp 537 20381
all 20382
all 20383
spec 16436 861 16437
spec 20384 54 20385
spec 20376 497 20386
spec 20372 20 20387
mp 493 20388 601
= 7347 519
= 7349 689
imp 20390 20391
imp 493 20392
= 8697 532
imp 8696 20394
imp 493 20395
all 20396
+ 1852 904
= 20398 8
+ 1941 1006
= 20400 217
imp 20399 20401
imp 537 20402
all 20403
all 20404
spec 15978 860 15979
spec 20405 54 20406
spec 20397 496 20407
spec 20393 96 20408
mp 493 20409 601
= 7375 518
= 7377 735
imp 20411 20412
imp 493 20413
= 8718 532
imp 8717 20415
imp 493 20416
all 20417
+ 1851 903
= 20419 8
+ 1983 1048
= 20421 217
imp 20420 20422
imp 537 20423
all 20424
all 20425
spec 15670 859 15671
spec 20426 54 20427
spec 20418 495 20428
spec 20414 111 20429
mp 493 20430 601
spec 7391 207 7403
mp 493 20432 601
mp 1063 20433 1102
mp 8708 20431 20434
mp 8687 20410 20435
mp 8666 20389 20436
mp 8638 20368 20437
mp 20321 20347 20438
= 19193 16164
= 19183 0
= 20317 15689
imp 20441 20442
imp 15688 20443
= 19212 0
+ 54 19212
= 20446 11
imp 20445 20447
imp 2039 20448
all 20449
spec 2051 19193 2052
spec 20450 15489 20451
spec 20444 16164 20452
mp 15686 20453 15718
+ 463 862
+ 55 20455
+ 20456 14338
+ 20455 2374
= 20458 11572
+ 464 875
+ 20460 14344
= 20461 16168
+ 55 20460
+ 20463 14349
= 20464 16171
imp 20462 20465
imp 606 20466
+ 465 891
+ 20468 14357
= 20469 8
+ 55 20468
+ 20471 14361
= 20472 532
imp 20470 20473
imp 606 20474
all 20475
+ 466 906
+ 20477 14372
= 20478 8
+ 55 20477
+ 20480 14376
= 20481 217
imp 20479 20482
imp 625 20483
all 20484
all 20485
+ 522 16195
+ 494 20487
+ 20488 96
= 20489 8
+ 55 20488
+ 20491 639
= 20492 217
imp 20490 20493
imp 625 20494
all 20495
all 20496
all 20497
spec 655 20455 668
spec 20498 2374 20499
spec 20486 54 20500
spec 20476 11572 20501
spec 20467 0 20502
mp 606 20503 674
+ 862 2199
= 20505 8150
+ 875 2208
= 20507 8158
+ 55 875
+ 20509 2211
= 20510 8646
imp 20508 20511
imp 606 20512
+ 891 2218
= 20514 8
+ 55 891
+ 20516 2221
= 20517 532
imp 20515 20518
imp 606 20519
all 20520
+ 906 14371
= 20522 8
+ 55 906
+ 20524 14425
= 20525 217
imp 20523 20526
imp 625 20527
all 20528
all 20529
+ 20487 96
= 20531 8
+ 55 20487
+ 20533 639
= 20534 217
imp 20532 20535
imp 625 20536
all 20537
all 20538
all 20539
spec 655 862 668
spec 20540 2199 20541
spec 20530 54 20542
spec 20521 8150 20543
spec 20513 8 20544
mp 606 20545 674
= 9718 874
+ 945 2244
= 20548 5811
imp 20547 20549
imp 493 20550
+ 954 2252
= 20552 532
imp 9726 20553
imp 493 20554
all 20555
+ 905 14370
= 20557 8
+ 964 14463
= 20559 217
imp 20558 20560
imp 537 20561
all 20562
all 20563
+ 51 16195
+ 20565 566
= 20566 217
imp 16265 20567
imp 537 20568
all 20569
all 20570
all 20571
spec 582 861 595
spec 20572 2198 20573
spec 20564 54 20574
spec 20556 861 20575
spec 20551 20 20576
mp 493 20577 601
= 9742 989
imp 15081 20579
imp 606 20580
= 9747 532
imp 8865 20582
imp 606 20583
all 20584
+ 1006 14496
= 20586 217
imp 15090 20587
imp 625 20588
all 20589
all 20590
spec 16300 1424 16301
spec 20591 54 20592
spec 20585 860 20593
spec 20581 96 20594
mp 606 20595 674
mp 8850 20596 15134
mp 9713 20578 20597
mp 20506 20546 20598
mp 20459 20504 20599
= 19192 20456
+ 463 20460
= 19182 20602
+ 20602 0
= 19183 20604
imp 316 20605
imp 20603 20606
= 19211 8
= 19212 11
imp 325 20609
imp 20608 20610
all 20611
= 19237 8
+ 19237 20
= 20614 11
imp 187 20615
imp 20613 20616
all 20617
all 20618
spec 194 19192 309
spec 20619 20 20620
spec 20612 20456 20621
spec 20607 14338 20622
= 19182 0
+ 51 20455
+ 20625 14591
+ 20455 14590
= 20627 20455
+ 20460 14595
= 20629 20460
+ 51 20460
+ 20631 14599
= 20632 20463
imp 20630 20633
imp 493 20634
+ 20468 14604
= 20636 8
+ 51 20468
+ 20638 14608
= 20639 532
imp 20637 20640
imp 493 20641
all 20642
+ 20477 14615
= 20644 8
+ 51 20477
+ 20646 14619
= 20647 217
imp 20645 20648
imp 537 20649
all 20650
all 20651
+ 51 20488
+ 20653 566
= 20654 217
imp 20490 20655
imp 537 20656
all 20657
all 20658
all 20659
spec 582 20455 595
spec 20660 14590 20661
spec 20652 54 20662
spec 20643 20455 20663
spec 20635 0 20664
mp 493 20665 601
+ 862 2437
= 20667 862
+ 875 2445
= 20669 875
+ 20509 2570
= 20671 20509
imp 20670 20672
imp 606 20673
+ 891 2454
= 20675 8
+ 20516 2583
= 20677 532
imp 20676 20678
imp 606 20679
all 20680
+ 906 14614
= 20682 8
+ 20524 14657
= 20684 217
imp 20683 20685
imp 625 20686
all 20687
all 20688
spec 20540 2437 20541
spec 20689 54 20690
spec 20681 862 20691
spec 20674 8 20692
mp 606 20693 674
+ 945 2482
= 20695 945
imp 20547 20696
imp 858 20697
+ 954 2488
= 20699 882
imp 9726 20700
imp 858 20701
all 20702
+ 964 14678
= 20704 217
imp 20558 20705
imp 887 20706
all 20707
all 20708
+ 20565 639
= 20710 217
imp 16265 20711
imp 887 20712
all 20713
all 20714
all 20715
spec 924 861 925
spec 20716 2198 20717
spec 20709 1 20718
spec 20703 861 20719
spec 20698 20 20720
mp 858 20721 931
mp 9713 20722 20597
mp 20668 20694 20723
mp 20628 20666 20724
= 19191 20625
+ 481 20460
= 19181 20727
+ 20727 0
= 19182 20729
imp 88 20730
imp 20728 20731
= 19210 8
= 19211 11
imp 187 20734
imp 20733 20735
all 20736
= 19236 8
+ 19236 20
= 20739 11
imp 187 20740
imp 20738 20741
all 20742
all 20743
spec 194 19191 309
spec 20744 0 20745
spec 20737 20625 20746
spec 20732 14591 20747
= 19181 0
+ 14727 15873
+ 14726 1733
= 20751 20455
+ 14733 15877
= 20753 20460
+ 14737 15880
= 20755 20631
imp 20754 20756
imp 858 20757
+ 14743 15885
= 20759 8
+ 14747 15888
= 20761 882
imp 20760 20762
imp 858 20763
all 20764
+ 14754 15896
= 20766 8
+ 14760 15899
= 20768 217
imp 20767 20769
imp 887 20770
all 20771
all 20772
spec 14782 1733 14783
spec 20773 1 20774
spec 20765 20455 20775
spec 20758 0 20776
mp 858 20777 931
+ 9071 1426
= 20779 862
+ 9079 1439
= 20781 875
+ 14793 1443
= 20783 20509
imp 20782 20784
imp 606 20785
+ 9088 1453
= 20787 8
+ 14800 1457
= 20789 532
imp 20788 20790
imp 606 20791
all 20792
+ 9098 15895
= 20794 8
+ 14808 15921
= 20796 217
imp 20795 20797
imp 625 20798
all 20799
all 20800
spec 14825 1426 14826
spec 20801 54 20802
spec 20793 862 20803
spec 20786 8 20804
mp 606 20805 674
= 8814 874
+ 9120 1495
= 20808 945
imp 20807 20809
imp 858 20810
+ 9126 1504
= 20812 882
imp 8823 20813
imp 858 20814
all 20815
+ 8787 15894
= 20817 8
+ 9133 15943
= 20819 217
imp 20818 20820
imp 887 20821
all 20822
all 20823
spec 14860 1425 14861
spec 20824 1 20825
spec 20816 861 20826
spec 20811 20 20827
mp 858 20828 931
= 8859 989
imp 15081 20830
imp 493 20831
= 8867 532
imp 8865 20833
imp 493 20834
all 20835
+ 8873 15965
= 20837 217
imp 15090 20838
imp 537 20839
all 20840
all 20841
spec 14893 1424 14894
spec 20842 54 20843
spec 20836 860 20844
spec 20832 96 20845
mp 493 20846 601
mp 8850 20847 15134
mp 8808 20829 20848
mp 20780 20806 20849
mp 20752 20778 20850
= 19190 14727
= 19180 14942
= 19181 14944
imp 325 20854
imp 20853 20855
= 19209 8
= 19210 11
imp 2034 20858
imp 20857 20859
all 20860
= 19235 8
+ 19235 20
= 20863 11
imp 187 20864
imp 20862 20865
all 20866
all 20867
spec 194 19190 309
spec 20868 96 20869
spec 20861 14727 20870
spec 20856 15873 20871
= 19180 0
+ 51 12075
+ 463 503
+ 51 20875
+ 20874 20876
+ 12075 20875
= 20878 14726
+ 199 12004
+ 464 526
+ 20880 20881
= 20882 14733
+ 51 20880
+ 51 20881
+ 20884 20885
= 20886 14737
imp 20883 20887
imp 858 20888
+ 482 12013
+ 465 547
+ 20890 20891
= 20892 8
+ 51 20890
+ 51 20891
+ 20894 20895
= 20896 882
imp 20893 20897
imp 858 20898
all 20899
+ 483 12023
+ 466 1854
+ 20901 20902
= 20903 8
+ 51 20901
+ 51 20902
+ 20905 20906
= 20907 217
imp 20904 20908
imp 887 20909
all 20910
all 20911
+ 522 16747
+ 499 20913
+ 20914 96
= 20915 8
+ 51 20914
+ 20917 639
= 20918 217
imp 20916 20919
imp 887 20920
all 20921
all 20922
all 20923
spec 924 12075 925
spec 20924 20875 20925
spec 20912 1 20926
spec 20900 14726 20927
spec 20889 0 20928
mp 858 20929 931
+ 11996 503
= 20931 9071
+ 12004 526
= 20933 9079
+ 12007 530
= 20935 14793
imp 20934 20936
imp 493 20937
+ 12013 547
= 20939 8
+ 12016 551
= 20941 532
imp 20940 20942
imp 493 20943
all 20944
+ 12023 1854
= 20946 8
+ 55 1854
+ 12026 20948
= 20949 217
imp 20947 20950
imp 537 20951
all 20952
all 20953
+ 20913 96
= 20955 8
+ 51 20913
+ 20957 566
= 20958 217
imp 20956 20959
imp 537 20960
all 20961
all 20962
all 20963
spec 582 11996 595
spec 20964 503 20965
spec 20954 54 20966
spec 20945 9071 20967
spec 20938 8 20968
mp 493 20969 601
+ 11717 502
= 20971 8757
+ 11726 525
= 20973 8766
+ 12045 619
= 20975 9120
imp 20974 20976
imp 858 20977
+ 11736 546
= 20979 8
+ 12051 629
= 20981 882
imp 20980 20982
imp 858 20983
all 20984
+ 11747 1853
= 20986 8
+ 12058 1899
= 20988 217
imp 20987 20989
imp 887 20990
all 20991
all 20992
+ 51 16747
+ 20994 639
= 20995 217
imp 16815 20996
imp 887 20997
all 20998
all 20999
all 21000
spec 924 11717 925
spec 21001 502 21002
spec 20993 1 21003
spec 20985 8757 21004
spec 20978 20 21005
mp 858 21006 931
= 8353 873
+ 11812 690
= 21009 8858
imp 21008 21010
imp 858 21011
+ 11818 699
= 21013 882
imp 8361 21014
imp 858 21015
all 21016
+ 8284 1852
= 21018 8
+ 11825 1941
= 21020 217
imp 21019 21021
imp 887 21022
all 21023
all 21024
spec 17003 501 17004
spec 21025 1 21026
spec 21017 860 21027
spec 21012 96 21028
mp 858 21029 931
= 8390 1031
imp 15345 21031
imp 606 21032
= 8398 532
imp 8396 21034
imp 606 21035
all 21036
+ 8406 1983
= 21038 217
imp 15355 21039
imp 625 21040
all 21041
all 21042
spec 16677 500 16678
spec 21043 54 21044
spec 21037 859 21045
spec 21033 111 21046
mp 606 21047 674
mp 8385 21048 15381
mp 8348 21030 21049
mp 20972 21007 21050
mp 20932 20970 21051
mp 20879 20930 21052
= 17796 20876
= 415 20874
+ 481 20880
= 208 21056
+ 21056 0
= 19180 21058
imp 18048 21059
imp 21057 21060
= 17831 0
= 19209 11
imp 21062 21063
imp 12085 21064
all 21065
= 12749 8
= 12849 11
imp 187 21068
imp 21067 21069
all 21070
all 21071
spec 194 415 309
spec 21072 17796 21073
spec 21066 20874 21074
spec 21061 20876 21075
= 208 0
+ 15164 15490
+ 2112 1635
= 21079 12075
+ 15170 15495
= 21081 20880
+ 15174 15499
= 21083 20884
imp 21082 21084
imp 858 21085
+ 15180 15505
= 21087 8
+ 15184 15509
= 21089 882
imp 21088 21090
imp 858 21091
all 21092
+ 15191 15516
= 21094 8
+ 15198 15520
= 21096 217
imp 21095 21097
imp 887 21098
all 21099
all 21100
spec 15220 1635 15221
spec 21101 1 21102
spec 21093 12075 21103
spec 21086 0 21104
mp 858 21105 931
= 12105 12004
= 12107 12007
imp 21107 21108
imp 858 21109
= 12114 882
imp 12113 21111
imp 858 21112
all 21113
+ 12122 1465
= 21115 8
+ 12125 1468
= 21117 217
imp 21116 21118
imp 887 21119
all 21120
all 21121
spec 15260 1423 15261
spec 21122 1 21123
spec 21114 11996 21124
spec 21110 8 21125
mp 858 21126 931
= 12147 11726
= 12149 12045
imp 21128 21129
imp 858 21130
= 12156 882
imp 12155 21132
imp 858 21133
all 21134
+ 12121 1464
= 21136 8
+ 12164 1513
= 21138 217
imp 21137 21139
imp 887 21140
all 21141
all 21142
spec 15300 1422 15301
spec 21143 1 21144
spec 21135 11717 21145
spec 21131 20 21146
mp 858 21147 931
= 10203 5886
= 12183 11812
imp 21149 21150
imp 858 21151
= 12190 882
imp 12189 21153
imp 858 21154
all 21155
+ 12120 1196
= 21157 8
+ 12198 1556
= 21159 217
imp 21158 21160
imp 887 21161
all 21162
all 21163
spec 15338 1147 15339
spec 21164 1 21165
spec 21156 5876 21166
spec 21152 96 21167
mp 858 21168 931
= 10225 5955
imp 16654 21170
imp 493 21171
= 12219 532
imp 11502 21173
imp 493 21174
all 21175
+ 12225 1336
= 21177 217
imp 16663 21178
imp 537 21179
all 21180
all 21181
spec 15372 1146 15373
spec 21182 54 21183
spec 21176 1812 21184
spec 21172 111 21185
mp 493 21186 601
mp 11491 21187 16686
mp 12178 21169 21188
mp 12142 21148 21189
mp 12100 21127 21190
mp 21080 21106 21191
= 208 15391
imp 2034 21193
imp 15390 21194
= 3839 11
imp 2040 21196
imp 12252 21197
all 21198
spec 15404 111 15405
spec 21199 15164 21200
spec 21195 15490 21201
mp 15388 21202 15487
mp 15685 21203 15795
subst 21077 21078 20874 21192 21204
mp 21055 21076 21205
+ 14966 15489
+ 2510 2032
= 21208 20875
+ 14971 15494
= 21210 20881
+ 14975 15498
= 21212 20885
imp 21211 21213
imp 858 21214
+ 14981 15504
= 21216 8
+ 14985 15508
= 21218 882
imp 21217 21219
imp 858 21220
all 21221
+ 14992 15515
= 21223 8
+ 14996 15519
= 21225 217
imp 21224 21226
imp 887 21227
all 21228
all 21229
+ 1194 17074
+ 543 21231
+ 522 21232
+ 494 21233
+ 21234 96
= 21235 8
+ 51 21234
+ 21237 639
= 21238 217
imp 21236 21239
imp 887 21240
all 21241
all 21242
all 21243
spec 924 2510 925
spec 21244 2032 21245
spec 21230 1 21246
spec 21222 20875 21247
spec 21215 0 21248
mp 858 21249 931
+ 2437 503
= 21251 503
+ 2445 526
= 21253 526
+ 2448 1830
= 21255 530
imp 21254 21256
imp 606 21257
+ 2454 547
= 21259 8
+ 2457 1843
= 21261 532
imp 21260 21262
imp 606 21263
all 21264
+ 14614 1854
= 21266 8
+ 15037 1857
= 21268 217
imp 21267 21269
imp 625 21270
all 21271
all 21272
+ 21233 96
= 21274 8
+ 55 21233
+ 21276 639
= 21277 217
imp 21275 21278
imp 625 21279
all 21280
all 21281
all 21282
spec 655 2437 668
spec 21283 503 21284
spec 21273 54 21285
spec 21265 503 21286
spec 21258 8 21287
mp 606 21288 674
= 18834 502
= 18841 525
+ 2482 619
= 21292 619
imp 21291 21293
imp 858 21294
+ 2217 546
= 21296 8
+ 2488 629
= 21298 882
imp 21297 21299
imp 858 21300
all 21301
+ 14370 1853
= 21303 8
+ 14678 1899
= 21305 217
imp 21304 21306
imp 887 21307
all 21308
all 21309
+ 21232 96
= 21311 8
+ 51 21232
+ 21313 639
= 21314 217
imp 21312 21315
imp 887 21316
all 21317
all 21318
all 21319
spec 924 2198 925
spec 21320 502 21321
spec 21310 1 21322
spec 21302 502 21323
spec 21295 20 21324
mp 858 21325 931
= 18086 501
= 18093 524
= 18873 690
imp 21328 21329
imp 858 21330
+ 1451 545
= 21332 8
+ 2291 699
= 21334 882
imp 21333 21335
imp 858 21336
all 21337
+ 14369 1852
= 21339 8
+ 14496 1941
= 21341 217
imp 21340 21342
imp 887 21343
all 21344
all 21345
+ 21231 96
= 21347 8
+ 51 21231
+ 21349 639
= 21350 217
imp 21348 21351
imp 887 21352
all 21353
all 21354
all 21355
spec 924 1424 925
spec 21356 501 21357
spec 21346 1 21358
spec 21338 501 21359
spec 21331 96 21360
mp 858 21361 931
= 7753 500
= 7760 523
= 18115 736
imp 21364 21365
imp 858 21366
+ 1177 544
= 21368 8
+ 1589 745
= 21370 882
imp 21369 21371
imp 858 21372
all 21373
+ 1195 1851
= 21375 8
+ 14529 1983
= 21377 217
imp 21376 21378
imp 887 21379
all 21380
all 21381
+ 51 17074
+ 21383 639
= 21384 217
imp 17227 21385
imp 887 21386
all 21387
all 21388
all 21389
spec 924 1146 925
spec 21390 500 21391
spec 21382 1 21392
spec 21374 500 21393
spec 21367 111 21394
mp 858 21395 931
spec 7776 207 7788
mp 858 21397 931
mp 493 21398 601
mp 21363 21396 21399
mp 21327 21362 21400
mp 21290 21326 21401
mp 21252 21289 21402
mp 21209 21250 21403
= 20 15802
+ 15802 0
= 17809 21406
imp 2057 21407
imp 21405 21408
spec 18143 14966 18144
spec 21409 15489 21410
mp 15139 21411 15869
mp 15686 21412 15718
subst 18048 21207 20876 21404 21413
mp 21054 21206 21414
subst 20873 20877 14727 21053 21415
mp 20852 20872 21416
mp 16016 21417 16077
subst 20749 20750 20625 20851 21418
mp 20726 20748 21419
mp 14701 21420 16113
subst 20624 20626 20456 20725 21421
mp 20601 20623 21422
mp 14560 21423 16158
subst 20441 20457 16164 20600 21424
mp 20440 20454 21425
subst 20318 20319 14332 20439 21426
spec 197 19193 309
subst 20315 20316 14332 21427 21428
mp 20291 20314 21429
mp 15686 21430 15718
subst 19265 20258 19266 20290 21431
subst 19265 19266 19256 20257 21432
mp 19262 19263 21433
intro 21434
mp 19208 19260 21435
+ 19198 0
= 21437 19182
imp 21438 83
all 21439
imp 21440 83
+ 19218 0
= 21442 19211
imp 21443 83
all 21444
imp 21445 83
+ 19211 8
= 19224 21447
imp 21448 83
all 21449
imp 21450 83
imp 166 21451
imp 21446 21452
+ 19453 0
= 21454 19237
imp 21455 83
all 21456
imp 21457 83
+ 19455 0
+ 19237 8
= 21459 21460
imp 21461 83
all 21462
imp 21463 83
imp 92 21464
imp 21458 21465
all 21466
+ 229 206
+ 21468 231
+ 21469 207
+ 21470 244
+ 21471 0
= 21472 96
imp 21473 83
all 21474
imp 21475 83
+ 21471 20
+ 21477 0
= 21478 119
imp 21479 83
all 21480
imp 21481 83
imp 92 21482
imp 21476 21483
all 21484
all 21485
spec 128 19255 309
spec 21486 19192 21487
spec 21467 147 21488
spec 21453 20 21489
+ 19197 0
= 21491 19181
imp 21492 83
all 21493
imp 21494 83
+ 19217 0
= 21496 19210
imp 21497 83
all 21498
imp 21499 83
+ 19210 8
= 21442 21501
imp 21502 83
all 21503
imp 21504 83
imp 4673 21505
imp 21500 21506
+ 19452 0
= 21508 19236
imp 21509 83
all 21510
imp 21511 83
+ 19590 0
+ 19236 8
= 21513 21514
imp 21515 83
all 21516
imp 21517 83
imp 92 21518
imp 21512 21519
all 21520
+ 21470 0
= 21522 96
imp 21523 83
all 21524
imp 21525 83
+ 21470 20
+ 21527 0
= 21528 119
imp 21529 83
all 21530
imp 21531 83
imp 92 21532
imp 21526 21533
all 21534
all 21535
spec 128 19254 309
spec 21536 19191 21537
spec 21521 280 21538
spec 21507 0 21539
+ 19196 0
= 21541 19180
imp 21542 83
all 21543
imp 21544 83
+ 19216 0
= 21546 19209
imp 21547 83
all 21548
imp 21549 83
+ 19209 8
= 21496 21551
imp 21552 83
all 21553
imp 21554 83
imp 105 21555
imp 21550 21556
+ 19451 0
= 21558 19235
imp 21559 83
all 21560
imp 21561 83
+ 19713 0
+ 19235 8
= 21563 21564
imp 21565 83
all 21566
imp 21567 83
imp 92 21568
imp 21562 21569
all 21570
+ 21469 0
= 21572 96
imp 21573 83
all 21574
imp 21575 83
+ 21469 20
+ 21577 0
= 21578 119
imp 21579 83
all 21580
imp 21581 83
imp 92 21582
imp 21576 21583
all 21584
all 21585
spec 128 19253 309
spec 21586 19190 21587
spec 21571 8 21588
spec 21557 96 21589
= 275 17809
imp 21591 83
all 21592
imp 21593 83
+ 19195 0
= 21595 208
imp 21596 83
all 21597
imp 21598 83
+ 19215 0
= 21600 3839
imp 21601 83
all 21602
imp 21603 83
= 21546 12384
imp 21605 83
all 21606
imp 21607 83
imp 6580 21608
imp 21604 21609
+ 19450 0
= 21611 12749
imp 21612 83
all 21613
imp 21614 83
+ 19944 0
+ 12749 8
= 21616 21617
imp 21618 83
all 21619
imp 21620 83
imp 92 21621
imp 21615 21622
all 21623
+ 21468 0
= 21625 96
imp 21626 83
all 21627
imp 21628 83
+ 21468 20
+ 21630 0
= 21631 119
imp 21632 83
all 21633
imp 21634 83
imp 92 21635
imp 21629 21636
all 21637
all 21638
spec 128 19252 309
spec 21639 415 21640
spec 21624 207 21641
spec 21610 17796 21642
= 3931 236
imp 21644 83
all 21645
imp 21646 83
= 21600 12413
imp 21648 83
all 21649
imp 21650 83
imp 366 21651
imp 21647 21652
+ 228 8
= 4685 21654
imp 21655 83
all 21656
imp 21657 83
imp 92 21658
imp 286 21659
all 21660
spec 4707 207 4708
spec 21661 20 21662
spec 21653 111 21663
mp 19048 21664 309
spec 4036 111 4037
mp 19162 21666 309
mp 13268 21665 21667
mp 21599 21643 21668
= 207 17796
imp 2040 6580
spec 94 207 309
spec 21671 17796 21672
subst 18262 17796 207 309 18264
mp 21670 21673 21674
mp 21594 21669 21675
mp 21545 21590 21676
mp 13264 21677 309
mp 21495 21540 21678
spec 4721 0 4722
subst 300 0 280 309 4057
mp 1117 21680 21681
mp 4072 21679 21682
mp 21441 21490 21683
mp 378 21684 309
mp 19204 21436 21685
mp 19189 19194 21686
intro 21687
mp 379 381 21688
intro 21689
intro 21690
intro 21691
intro 21692
intro 21693
gen 21694
gen 21695
gen 21696
gen 21697
gen 21698
gen 21699
spec 19179 228 21700
spec 19170 236 21701
spec 19157 206 21702
spec 19140 207 21703
spec 19122 111 21704
spec 19111 96 21705
mp 235 21706 309
mp 237 21707 309
mp 248 21708 309
mp 263 21709 309
mp 265 21710 309
mp 279 309 21711
mp 281 19105 21712
intro 21713
mp 265 21714 11174
intro 21715
mp 263 21716 11189
mp 187 309 21717
intro 21718
imp 314 11194
imp 313 21720
imp 11193 21721
imp 324 11199
imp 323 21723
imp 11198 21724
all 21725
imp 334 11205
imp 333 21727
imp 11204 21728
all 21729
all 21730
imp 344 11205
imp 281 21732
imp 11211 21733
all 21734
all 21735
all 21736
imp 351 11205
imp 281 21738
imp 8032 21739
all 21740
all 21741
all 21742
all 21743
+ 14318 20
+ 21745 8
+ 21746 96
s 21747
+ 21748 0
= 21749 21747
imp 21750 83
all 21751
imp 21752 83
+ 111 280
+ 21754 8
+ 21755 0
+ 21756 20
spec 143 21757 309
+ 397 20
+ 21759 9
+ 21760 0
= 21761 21747
imp 21762 83
all 21763
imp 21764 83
= 21749 21760
imp 21766 83
all 21767
imp 21768 83
+ 14261 96
+ 21770 20
+ 21771 111
s 21772
+ 21773 0
+ 416 96
+ 21775 130
= 21774 21776
imp 21777 83
all 21778
imp 21779 83
+ 21776 0
= 21781 8
imp 21782 83
all 21783
imp 21784 83
= 21774 8
imp 21786 83
all 21787
imp 21788 83
imp 21785 21789
imp 21780 21790
+ 14281 111
+ 21792 96
+ 21793 207
s 21794
+ 21795 0
= 21796 20
imp 21797 83
all 21798
imp 21799 83
= 21796 8
imp 21801 83
all 21802
imp 21803 83
imp 92 21804
imp 21800 21805
all 21806
+ 451 8
+ 21808 147
s 21757
spec 109 21810 309
spec 21807 21809 21811
spec 21791 21757 21812
+ 21810 1
= 21814 21809
spec 21767 1 309
+ 21748 1
= 21817 0
= 0 21760
= 21760 0
= 21808 8146
= 21759 8224
= 21760 8226
imp 822 21823
imp 21822 21824
= 21775 8
= 21776 11
imp 828 21827
imp 21826 21828
all 21829
+ 833 111
= 21831 8
+ 21831 20
= 21833 11
imp 187 21834
imp 21832 21835
all 21836
all 21837
spec 194 21808 309
spec 21838 147 21839
spec 21830 8146 21840
spec 21825 488 21841
= 21759 0
+ 851 2194
+ 850 2193
= 21845 5834
+ 866 2202
= 21847 8153
imp 20506 21848
imp 858 21849
= 20507 8
+ 879 2211
= 21852 882
imp 21851 21853
imp 858 21854
all 21855
+ 895 2221
= 21857 217
imp 20515 21858
imp 887 21859
all 21860
all 21861
spec 916 2193 926
spec 21862 1 21863
spec 21856 5834 21864
spec 21850 0 21865
mp 858 21866 931
+ 937 2237
= 21868 5805
imp 9713 21869
imp 493 21870
= 20548 532
imp 9719 21872
imp 493 21873
all 21874
= 20552 217
imp 9726 21876
imp 537 21877
all 21878
all 21879
spec 971 2192 972
spec 21880 54 21881
spec 21875 849 21882
spec 21871 8 21883
mp 493 21884 601
mp 9711 21885 9758
mp 21846 21867 21886
= 21759 1112
imp 187 21888
imp 1111 21889
= 21775 11
imp 316 21891
imp 1116 21892
all 21893
spec 1128 8 1129
spec 21894 851 21895
spec 21890 2194 21896
mp 1109 21897 2188
mp 2362 21898 2423
subst 21843 21844 8146 21887 21899
mp 21821 21842 21900
mp 818 21901 2546
subst 21820 8147 2800 8222 21902
refl 21809
law 21904
subst 21819 21809 2800 21903 21905
= 21810 2800
= 21748 8606
= 21817 8608
imp 2774 21909
imp 21908 21910
= 21773 8
+ 21773 1
= 21913 11
imp 2774 21914
imp 21912 21915
all 21916
= 21795 8
+ 21795 20
= 21919 11
imp 187 21920
imp 21918 21921
all 21922
all 21923
spec 194 21810 309
spec 21924 1 21925
spec 21917 2800 21926
spec 21911 2552 21927
= 21748 0
+ 54 21757
+ 54 21747
= 21931 0
= 21757 8633
= 21747 0
= 21931 2035
imp 21934 21935
imp 2033 21936
= 21772 0
+ 54 21772
= 21939 11
imp 21938 21940
imp 2039 21941
all 21942
spec 2051 21757 2052
spec 21943 1803 21944
spec 21937 8633 21945
mp 2031 21946 2110
= 21756 8753
= 21746 8918
= 21747 8920
imp 316 21950
imp 21949 21951
= 21771 8
= 21772 11
imp 325 21954
imp 21953 21955
all 21956
= 21793 8
+ 21793 20
= 21959 11
imp 187 21960
imp 21958 21961
all 21962
all 21963
spec 194 21756 309
spec 21964 20 21965
spec 21957 8753 21966
spec 21952 1418 21967
= 21746 0
= 21755 8941
= 21745 9043
= 21746 9045
imp 88 21972
imp 21971 21973
= 21770 8
= 21771 11
imp 187 21976
imp 21975 21977
all 21978
= 21792 8
+ 21792 20
= 21981 11
imp 187 21982
imp 21980 21983
all 21984
all 21985
spec 194 21755 309
spec 21986 0 21987
spec 21979 8941 21988
spec 21974 2433 21989
= 21745 0
= 21754 9067
= 14318 9150
= 21745 9152
imp 187 21994
imp 21993 21995
= 14261 8
= 21770 11
imp 316 21998
imp 21997 21999
all 22000
+ 14281 20
= 22002 11
imp 187 22003
imp 15147 22004
all 22005
all 22006
spec 194 21754 309
spec 22007 8 22008
spec 22001 9067 22009
spec 21996 2194 22010
= 14318 0
+ 1808 3428
+ 1807 3427
= 22014 9066
+ 1819 3437
= 22016 9074
imp 15228 22017
imp 858 22018
= 15229 8
= 15231 882
imp 22020 22021
imp 858 22022
all 22023
= 15237 217
imp 15236 22025
imp 887 22026
all 22027
all 22028
spec 12132 3427 12133
spec 22029 1 22030
spec 22024 9066 22031
spec 22019 0 22032
mp 858 22033 931
+ 1806 3426
= 22035 8751
+ 1875 3488
= 22037 9115
imp 15268 22038
imp 858 22039
= 15269 8
= 15271 882
imp 22041 22042
imp 858 22043
all 22044
= 15277 217
imp 15276 22046
imp 887 22047
all 22048
all 22049
spec 12171 3426 12172
spec 22050 1 22051
spec 22045 8751 22052
spec 22040 8 22053
mp 858 22054 931
+ 1917 3530
= 22056 8851
imp 15307 22057
imp 858 22058
= 15309 882
imp 5123 22060
imp 858 22061
all 22062
= 15315 217
imp 15314 22064
imp 887 22065
all 22066
all 22067
spec 12205 3425 12206
spec 22068 1 22069
spec 22063 848 22070
spec 22059 20 22071
mp 858 22072 931
= 5159 1024
imp 8385 22074
imp 493 22075
= 5166 532
imp 5165 22077
imp 493 22078
all 22079
= 15349 217
imp 8396 22081
imp 537 22082
all 22083
all 22084
spec 12232 484 12233
spec 22085 54 22086
spec 22080 847 22087
spec 22076 96 22088
mp 493 22089 601
mp 5150 22090 8422
mp 5107 22073 22091
mp 22036 22055 22092
mp 22015 22034 22093
= 14318 12244
imp 3607 22095
imp 12243 22096
= 14261 11
imp 1389 22098
imp 1646 22099
all 22100
spec 12257 280 12258
spec 22101 1808 22102
spec 22097 3428 22103
mp 2030 22104 2182
mp 3604 22105 3753
subst 22012 22013 9067 22094 22106
mp 21992 22011 22107
mp 2362 22108 2423
subst 21991 9068 8941 9148 22109
mp 21970 21990 22110
mp 2502 22111 2542
subst 21969 8942 8753 9041 22112
mp 21948 21968 22113
mp 1633 22114 1797
subst 21934 8754 8633 8916 22115
mp 21933 21947 22116
subst 21932 8634 2800 8735 22117
spec 197 21757 309
subst 21929 21930 2800 22118 22119
mp 21907 21928 22120
mp 2770 22121 3801
subst 21818 8574 2800 8604 22122
subst 21818 2800 21809 21906 22123
mp 21815 21816 22124
intro 22125
mp 21769 21813 22126
+ 21759 0
= 22128 21746
imp 22129 83
all 22130
imp 22131 83
+ 21775 0
= 22133 21771
imp 22134 83
all 22135
imp 22136 83
+ 21771 8
= 21781 22138
imp 22139 83
all 22140
imp 22141 83
imp 166 22142
imp 22137 22143
+ 21831 0
= 22145 21793
imp 22146 83
all 22147
imp 22148 83
+ 21833 0
+ 21793 8
= 22150 22151
imp 22152 83
all 22153
imp 22154 83
imp 92 22155
imp 22149 22156
all 22157
+ 3840 207
+ 22159 0
= 22160 96
imp 22161 83
all 22162
imp 22163 83
+ 22159 20
+ 22165 0
= 22166 119
imp 22167 83
all 22168
imp 22169 83
imp 92 22170
imp 22164 22171
all 22172
all 22173
spec 128 21808 309
spec 22174 21756 22175
spec 22158 147 22176
spec 22144 20 22177
= 3861 21745
imp 22179 83
all 22180
imp 22181 83
= 3866 21770
imp 22183 83
all 22184
imp 22185 83
+ 21770 8
= 22133 22187
imp 22188 83
all 22189
imp 22190 83
imp 105 22191
imp 22186 22192
= 3883 21792
imp 22194 83
all 22195
imp 22196 83
+ 21792 8
= 3888 22198
imp 22199 83
all 22200
imp 22201 83
imp 92 22202
imp 22197 22203
all 22204
spec 3911 21755 3912
spec 22205 8 22206
spec 22193 0 22207
= 3921 14318
imp 22209 83
all 22210
imp 22211 83
= 3926 14261
imp 22213 83
all 22214
imp 22215 83
+ 14261 8
= 3866 22217
imp 22218 83
all 22219
imp 22220 83
imp 3935 22221
imp 22216 22222
= 3943 14281
imp 22224 83
all 22225
imp 22226 83
+ 14281 8
= 3948 22228
imp 22229 83
all 22230
imp 22231 83
imp 92 22232
imp 22227 22233
all 22234
spec 3971 21754 3972
spec 22235 267 22236
spec 22223 8 22237
spec 12408 280 12422
mp 12398 22239 12425
mp 3979 22240 4039
mp 22212 22238 22241
mp 3920 22242 4050
mp 22182 22208 22243
mp 92 22244 12433
mp 22132 22178 22245
mp 378 22246 309
mp 21765 22127 22247
mp 21753 21758 22248
intro 22249
mp 379 381 22250
mp 105 374 22251
+ 21759 8
s 22253
+ 22254 0
= 22255 22253
imp 22256 83
all 22257
imp 22258 83
+ 21808 0
spec 143 22260 309
+ 21746 280
+ 22262 0
= 22263 22253
imp 22264 83
all 22265
imp 22266 83
= 22255 22262
imp 22268 83
all 22269
imp 22270 83
+ 21775 20
s 22272
+ 22273 0
+ 21771 267
= 22274 22275
imp 22276 83
all 22277
imp 22278 83
+ 22275 0
= 22280 8
imp 22281 83
all 22282
imp 22283 83
= 22274 8
imp 22285 83
all 22286
imp 22287 83
imp 22284 22288
imp 22279 22289
+ 21831 96
s 22291
+ 22292 0
= 22293 20
imp 22294 83
all 22295
imp 22296 83
= 22293 8
imp 22298 83
all 22299
imp 22300 83
imp 92 22301
imp 22297 22302
all 22303
+ 21756 130
s 22260
spec 109 22306 309
spec 22304 22305 22307
spec 22290 22260 22308
+ 22306 1
= 22310 22305
spec 22269 1 309
+ 22254 1
= 22313 0
= 0 22262
= 22262 0
= 22262 8920
imp 1117 22317
imp 21949 22318
= 22275 11
imp 3607 22320
imp 21953 22321
all 22322
spec 21964 130 21965
spec 22323 8753 22324
spec 22319 4143 22325
mp 21948 22326 22113
mp 4239 22327 4346
subst 22316 9544 2800 9623 22328
refl 22305
law 22330
subst 22315 22305 2800 22329 22331
= 22306 2800
= 22254 8606
= 22313 8608
imp 2774 22335
imp 22334 22336
= 22273 8
+ 22273 1
= 22339 11
imp 2774 22340
imp 22338 22341
all 22342
= 22292 8
+ 22292 20
= 22345 11
imp 187 22346
imp 22344 22347
all 22348
all 22349
spec 194 22306 309
spec 22350 1 22351
spec 22343 2800 22352
spec 22337 2552 22353
= 22254 0
+ 54 22260
+ 54 22253
= 22357 0
= 22260 8633
= 22253 0
= 22357 2035
imp 22360 22361
imp 2033 22362
= 22272 0
+ 54 22272
= 22365 11
imp 22364 22366
imp 2039 22367
all 22368
spec 2051 22260 2052
spec 22369 1803 22370
spec 22363 8633 22371
mp 2031 22372 2110
= 22253 8226
imp 88 22374
imp 21822 22375
= 22272 11
imp 187 22377
imp 21826 22378
all 22379
spec 21838 0 21839
spec 22380 8146 22381
spec 22376 2433 22382
mp 21821 22383 21900
mp 2502 22384 2542
subst 22360 9681 8633 9760 22385
mp 22359 22373 22386
subst 22358 8634 2800 8735 22387
spec 197 22260 309
subst 22355 22356 2800 22388 22389
mp 22333 22354 22390
mp 2770 22391 3801
subst 22314 8574 2800 8604 22392
subst 22314 2800 22305 22332 22393
mp 22311 22312 22394
intro 22395
mp 22271 22309 22396
+ 21746 0
= 22398 21759
imp 22399 83
all 22400
imp 22401 83
+ 21771 0
= 22403 21775
imp 22404 83
all 22405
imp 22406 83
+ 21775 8
= 22280 22408
imp 22409 83
all 22410
imp 22411 83
imp 4072 22412
imp 22407 22413
+ 21793 0
= 22415 21831
imp 22416 83
all 22417
imp 22418 83
+ 21959 0
+ 21831 8
= 22420 22421
imp 22422 83
all 22423
imp 22424 83
imp 92 22425
imp 22419 22426
all 22427
+ 14573 207
+ 22429 111
+ 22430 0
= 22431 96
imp 22432 83
all 22433
imp 22434 83
+ 22430 20
+ 22436 0
= 22437 119
imp 22438 83
all 22439
imp 22440 83
imp 92 22441
imp 22435 22442
all 22443
all 22444
spec 128 21756 309
spec 22445 21808 22446
spec 22428 130 22447
spec 22414 0 22448
+ 21745 0
= 22450 397
imp 22451 83
all 22452
imp 22453 83
+ 21770 0
= 22455 416
imp 22456 83
all 22457
imp 22458 83
= 22403 4564
imp 22460 83
all 22461
imp 22462 83
imp 92 22463
imp 22459 22464
+ 21792 0
= 22466 833
imp 22467 83
all 22468
imp 22469 83
+ 21981 0
= 22471 4577
imp 22472 83
all 22473
imp 22474 83
imp 92 22475
imp 22470 22476
all 22477
+ 22429 0
= 22479 96
imp 22480 83
all 22481
imp 22482 83
+ 22429 20
+ 22484 0
= 22485 119
imp 22486 83
all 22487
imp 22488 83
imp 92 22489
imp 22483 22490
all 22491
all 22492
spec 128 21755 309
spec 22493 451 22494
spec 22478 0 22495
spec 22465 8 22496
+ 14318 0
= 22498 210
imp 22499 83
all 22500
imp 22501 83
= 17639 415
imp 22503 83
all 22504
imp 22505 83
= 22455 4618
imp 22507 83
all 22508
imp 22509 83
imp 105 22510
imp 22506 22511
= 17644 208
imp 22513 83
all 22514
imp 22515 83
+ 22002 0
= 22517 4631
imp 22518 83
all 22519
imp 22520 83
imp 92 22521
imp 22516 22522
all 22523
= 17655 96
imp 22525 83
all 22526
imp 22527 83
= 17660 119
imp 22529 83
all 22530
imp 22531 83
imp 92 22532
imp 22528 22533
all 22534
all 22535
spec 128 21754 309
spec 22536 188 22537
spec 22524 8 22538
spec 22512 267 22539
= 17639 4674
imp 22541 83
all 22542
imp 22543 83
imp 4673 22544
imp 12870 22545
spec 12887 280 12903
spec 22546 20 22547
mp 12866 22548 12909
mp 4661 22549 4728
mp 22502 22540 22550
mp 4607 22551 4734
mp 22454 22497 22552
mp 158 22553 12916
mp 22402 22449 22554
mp 3875 22555 309
mp 22267 22397 22556
mp 22259 22261 22557
intro 22558
mp 4068 4076 22559
mp 362 22252 22560
intro 22561
intro 22562
intro 22563
intro 22564
gen 22565
gen 22566
gen 22567
gen 22568
gen 22569
spec 21744 206 22570
spec 21737 96 22571
spec 21731 20 22572
spec 21726 8 22573
spec 21722 0 22574
mp 257 22575 309
mp 281 22576 309
mp 294 22577 309
mp 300 22578 309
intro 22579
imp 4772 12951
imp 12947 22581
imp 17794 22582
imp 4786 12962
imp 12958 22584
imp 17797 22585
all 22586
imp 315 12974
imp 12970 22588
imp 17800 22589
all 22590
all 22591
imp 315 4823
imp 12970 22593
imp 17804 22594
all 22595
all 22596
all 22597
+ 4839 8
s 22599
+ 22600 0
= 22601 22599
imp 22602 83
all 22603
imp 22604 83
+ 4889 0
spec 143 22606 309
+ 17809 280
+ 22608 8
+ 22609 111
+ 22610 0
= 22611 22599
imp 22612 83
all 22613
imp 22614 83
= 22601 22610
imp 22616 83
all 22617
imp 22618 83
+ 4856 20
s 22620
+ 22621 0
+ 17831 267
+ 22623 20
+ 22624 207
= 22622 22625
imp 22626 83
all 22627
imp 22628 83
+ 22625 0
= 22630 8
imp 22631 83
all 22632
imp 22633 83
= 22622 8
imp 22635 83
all 22636
imp 22637 83
imp 22634 22638
imp 22629 22639
+ 5036 96
s 22641
+ 22642 0
= 22643 20
imp 22644 83
all 22645
imp 22646 83
= 22643 8
imp 22648 83
all 22649
imp 22650 83
imp 92 22651
imp 22647 22652
all 22653
+ 17796 130
+ 22655 0
+ 22656 96
s 22606
spec 109 22658 309
spec 22654 22657 22659
spec 22640 22606 22660
+ 22658 1
= 22662 22657
spec 22617 1 309
+ 22600 1
= 22665 0
= 0 22610
= 22610 0
= 22656 10535
= 22609 10707
= 22610 10709
imp 325 22671
imp 22670 22672
= 22624 8
= 22625 11
imp 2034 22675
imp 22674 22676
all 22677
+ 247 322
+ 22679 96
= 22680 8
+ 22680 20
= 22682 11
imp 187 22683
imp 22681 22684
all 22685
all 22686
spec 194 22656 309
spec 22687 96 22688
spec 22678 10535 22689
spec 22673 5243 22690
= 22609 0
+ 51 10534
+ 22693 5673
+ 10534 5672
= 22695 10534
+ 10541 2192
= 22697 10541
+ 51 10541
+ 22699 5677
= 22700 10544
imp 22698 22701
imp 493 22702
+ 10551 2198
= 22704 8
+ 51 10551
+ 22706 2237
= 22707 532
imp 22705 22708
imp 493 22709
all 22710
+ 10562 2207
= 22712 8
+ 51 10562
+ 22714 2244
= 22715 217
imp 22713 22716
imp 537 22717
all 22718
all 22719
+ 51 10574
+ 22721 566
= 22722 217
imp 10576 22723
imp 537 22724
all 22725
all 22726
all 22727
spec 582 10534 595
spec 22728 5672 22729
spec 22720 54 22730
spec 22711 10534 22731
spec 22703 0 22732
mp 493 22733 601
+ 10533 5245
= 22735 10533
+ 10540 1415
= 22737 10540
+ 10595 5707
= 22739 10595
imp 22738 22740
imp 606 22741
+ 10550 1424
= 22743 8
+ 10602 2276
= 22745 532
imp 22744 22746
imp 606 22747
all 22748
+ 10561 1437
= 22750 8
+ 10610 2283
= 22752 217
imp 22751 22753
imp 625 22754
all 22755
all 22756
spec 10626 5245 10627
spec 22757 54 22758
spec 22749 10533 22759
spec 22742 8 22760
mp 606 22761 674
+ 10532 5244
= 22763 10532
+ 10539 1134
= 22765 10539
+ 10637 5331
= 22767 10637
imp 22766 22768
imp 606 22769
+ 10549 1146
= 22771 8
+ 10644 1574
= 22773 532
imp 22772 22774
imp 606 22775
all 22776
+ 10560 1161
= 22778 8
+ 10652 1581
= 22780 217
imp 22779 22781
imp 625 22782
all 22783
all 22784
spec 10668 5244 10669
spec 22785 54 22786
spec 22777 10532 22787
spec 22770 20 22788
mp 606 22789 674
+ 10675 1350
= 22791 10675
imp 3144 22792
imp 858 22793
= 22791 882
imp 3149 22795
imp 858 22796
all 22797
= 22791 217
imp 3149 22799
imp 887 22800
all 22801
all 22802
+ 10675 639
= 22804 217
imp 788 22805
imp 887 22806
all 22807
all 22808
all 22809
spec 924 467 925
spec 22810 1 22811
spec 22803 1 22812
spec 22798 467 22813
spec 22794 96 22814
mp 858 22815 931
mp 3144 22816 806
mp 22764 22790 22817
mp 22736 22762 22818
mp 22696 22734 22819
= 22655 22693
+ 481 10541
= 22608 22822
+ 22822 0
= 22609 22824
imp 88 22825
imp 22823 22826
= 22623 8
= 22624 11
imp 187 22829
imp 22828 22830
all 22831
= 22679 8
+ 22679 20
= 22834 11
imp 187 22835
imp 22833 22836
all 22837
all 22838
spec 194 22655 309
spec 22839 0 22840
spec 22832 22693 22841
spec 22827 5673 22842
= 22608 0
+ 13456 5055
+ 13455 5054
= 22846 10534
+ 4141 3426
= 22848 10541
+ 13463 5063
= 22850 22699
imp 22849 22851
imp 858 22852
+ 4147 3433
= 22854 8
+ 4186 3488
= 22856 882
imp 22855 22857
imp 858 22858
all 22859
+ 4156 3443
= 22861 8
+ 4193 3495
= 22863 217
imp 22862 22864
imp 887 22865
all 22866
all 22867
spec 17989 5054 17990
spec 22868 1 22869
spec 22860 10534 22870
spec 22853 0 22871
mp 858 22872 931
+ 4911 5053
= 22874 10533
+ 485 3425
= 22876 10540
+ 13503 5109
= 22878 10595
imp 22877 22879
imp 606 22880
+ 501 3432
= 22882 8
+ 4213 3530
= 22884 532
imp 22883 22885
imp 606 22886
all 22887
+ 524 3442
= 22889 8
+ 4218 3537
= 22891 217
imp 22890 22892
imp 625 22893
all 22894
all 22895
spec 18017 5053 18018
spec 22896 54 22897
spec 22888 10533 22898
spec 22881 8 22899
mp 606 22900 674
+ 4986 5152
= 22902 10637
imp 10791 22903
imp 493 22904
+ 727 3568
= 22906 532
imp 10797 22907
imp 493 22908
all 22909
+ 736 3573
= 22911 217
imp 10804 22912
imp 537 22913
all 22914
all 22915
spec 5593 4910 5594
spec 22916 54 22917
spec 22910 10532 22918
spec 22905 20 22919
mp 493 22920 601
mp 10789 22921 10834
mp 22875 22901 22922
mp 22847 22873 22923
= 22608 18028
imp 1117 22925
imp 18027 22926
= 22623 11
imp 3607 22928
imp 18032 22929
all 22930
spec 18043 130 18044
spec 22931 13456 22932
spec 22927 5055 22933
mp 18026 22934 18149
mp 5217 22935 5668
subst 22844 22845 22693 22924 22936
mp 22821 22843 22937
mp 5756 22938 5789
subst 22692 22694 10535 22820 22939
mp 22669 22691 22940
mp 5387 22941 5446
subst 22668 10536 4903 10705 22942
refl 22657
law 22944
subst 22667 22657 4903 22943 22945
= 22658 4903
= 22600 479
= 22665 7278
imp 2774 22949
imp 22948 22950
= 22621 8
+ 22621 1
= 22953 11
imp 2774 22954
imp 22952 22955
all 22956
= 22642 8
+ 22642 20
= 22959 11
imp 187 22960
imp 22958 22961
all 22962
all 22963
spec 194 22658 309
spec 22964 1 22965
spec 22957 4903 22966
spec 22951 7173 22967
= 22600 0
+ 54 22606
+ 54 22599
= 22971 0
= 22606 5798
= 22599 0
= 22971 5608
imp 22974 22975
imp 2056 22976
= 22620 0
+ 54 22620
= 22979 11
imp 22978 22980
imp 2039 22981
all 22982
spec 2051 22606 2052
spec 22983 5498 22984
spec 22977 5798 22985
mp 5607 22986 5624
+ 4909 5673
+ 4917 5677
= 22989 5800
imp 9711 22990
imp 493 22991
= 21868 532
imp 10265 22993
imp 493 22994
all 22995
= 20548 217
imp 9719 22997
imp 537 22998
all 22999
all 23000
spec 4942 5672 4943
spec 23001 54 23002
spec 22996 4908 23003
spec 22992 0 23004
mp 493 23005 601
mp 10260 23006 10320
= 22599 5026
imp 88 23008
imp 5025 23009
= 22620 11
imp 187 23011
imp 5030 23012
all 23013
spec 5043 0 5044
spec 23014 4909 23015
spec 23010 5673 23016
mp 5024 23017 5670
mp 5756 23018 5789
subst 22974 22988 5798 23007 23019
mp 22973 22987 23020
subst 22972 7303 4903 7409 23021
spec 197 22606 309
subst 22969 22970 4903 23022 23023
mp 22947 22968 23024
mp 7275 23025 7829
subst 22666 7174 4903 7274 23026
subst 22666 4903 22657 22946 23027
mp 22663 22664 23028
intro 23029
mp 22619 22661 23030
+ 22609 0
= 23032 4839
imp 23033 83
all 23034
imp 23035 83
+ 22624 0
= 23037 4856
imp 23038 83
all 23039
imp 23040 83
+ 4856 8
= 22630 23042
imp 23043 83
all 23044
imp 23045 83
imp 4030 23046
imp 23041 23047
+ 22680 0
= 23049 5036
imp 23050 83
all 23051
imp 23052 83
+ 22682 0
+ 5036 8
= 23054 23055
imp 23056 83
all 23057
imp 23058 83
imp 92 23059
imp 23053 23060
all 23061
+ 17793 264
+ 23063 111
+ 23064 0
= 23065 96
imp 23066 83
all 23067
imp 23068 83
+ 23064 20
+ 23070 0
= 23071 119
imp 23072 83
all 23073
imp 23074 83
imp 92 23075
imp 23069 23076
all 23077
all 23078
spec 128 22656 309
spec 23079 4889 23080
spec 23062 96 23081
spec 23048 0 23082
+ 22608 0
= 23084 117
imp 23085 83
all 23086
imp 23087 83
+ 22623 0
= 23089 4855
imp 23090 83
all 23091
imp 23092 83
= 23037 13239
imp 23094 83
all 23095
imp 23096 83
imp 92 23097
imp 23093 23098
+ 22679 0
= 23100 5035
imp 23101 83
all 23102
imp 23103 83
+ 22834 0
= 23105 13250
imp 23106 83
all 23107
imp 23108 83
imp 92 23109
imp 23104 23110
all 23111
+ 23063 0
= 23113 96
imp 23114 83
all 23115
imp 23116 83
+ 23063 20
+ 23118 0
= 23119 119
imp 23120 83
all 23121
imp 23122 83
imp 92 23123
imp 23117 23124
all 23125
all 23126
spec 128 22655 309
spec 23127 119 23128
spec 23112 0 23129
spec 23099 130 23130
+ 17809 0
= 23132 111
imp 23133 83
all 23134
imp 23135 83
+ 17831 0
= 23137 207
imp 23138 83
all 23139
imp 23140 83
= 23089 4674
imp 23142 83
all 23143
imp 23144 83
imp 4072 23145
imp 23141 23146
+ 247 0
= 23148 206
imp 23149 83
all 23150
imp 23151 83
+ 18038 0
= 23153 4686
imp 23154 83
all 23155
imp 23156 83
imp 92 23157
imp 23152 23158
all 23159
+ 17793 0
= 23161 96
imp 23162 83
all 23163
imp 23164 83
+ 17793 20
+ 23166 0
= 23167 119
imp 23168 83
all 23169
imp 23170 83
imp 92 23171
imp 23165 23172
all 23173
all 23174
spec 128 17796 309
spec 23175 96 23176
spec 23160 130 23177
spec 23147 8 23178
= 23137 8
imp 23180 83
all 23181
imp 23182 83
imp 18048 23183
spec 94 17796 309
spec 23184 96 23185
mp 17804 23186 309
mp 23136 23179 23187
mp 12970 23188 309
mp 23088 23131 23189
mp 7941 23190 7990
mp 23036 23083 23191
mp 366 23192 309
mp 22615 23031 23193
mp 22605 22607 23194
intro 23195
mp 12986 12987 23196
intro 23197
intro 23198
intro 23199
gen 23200
gen 23201
gen 23202
gen 23203
spec 22598 228 23204
spec 22592 206 23205
spec 22587 111 23206
spec 22583 8 23207
mp 248 23208 309
mp 256 23209 309
mp 294 23210 309
mp 299 309 23211
mp 300 22580 23212
intro 23213
imp 9986 6581
imp 19106 23215
imp 9990 6588
imp 8044 23217
all 23218
imp 4046 6596
imp 4781 23220
all 23221
all 23222
imp 4046 6602
imp 4813 23224
all 23225
all 23226
all 23227
+ 6530 20
+ 23229 280
+ 23230 0
= 23231 4828
imp 23232 83
all 23233
imp 23234 83
= 4830 23230
imp 23236 83
all 23237
imp 23238 83
+ 11123 96
+ 23240 267
= 4854 23241
imp 23242 83
all 23243
imp 23244 83
+ 23241 0
= 23246 8
imp 23247 83
all 23248
imp 23249 83
imp 23250 4870
imp 23245 23251
+ 97 8
+ 23253 130
spec 4888 23254 4892
spec 23252 4837 23255
= 10034 23254
spec 23237 1 309
= 0 23230
= 23230 0
+ 55 5051
+ 23261 5055
+ 55 5059
+ 23263 5063
= 23264 5800
imp 5061 23265
imp 606 23266
+ 55 5068
+ 23268 3488
= 23269 532
imp 5070 23270
imp 606 23271
all 23272
+ 55 5077
+ 23274 3495
= 23275 217
imp 5079 23276
imp 625 23277
all 23278
all 23279
+ 55 5087
+ 23281 639
= 23282 217
imp 5089 23283
imp 625 23284
all 23285
all 23286
all 23287
spec 655 5051 668
spec 23288 5054 23289
spec 23280 54 23290
spec 23273 4908 23291
spec 23267 0 23292
mp 606 23293 674
mp 5058 23294 5215
= 23253 23261
+ 463 5059
= 23229 23297
+ 23297 0
= 23230 23299
imp 1117 23300
imp 23298 23301
= 23240 8
= 23241 11
imp 3607 23304
imp 23303 23305
all 23306
+ 13440 111
= 23308 8
+ 23308 20
= 23310 11
imp 187 23311
imp 23309 23312
all 23313
all 23314
spec 194 23253 309
spec 23315 130 23316
spec 23307 23261 23317
spec 23302 5055 23318
= 23229 0
+ 13454 5247
+ 13462 5254
= 23322 23263
imp 5252 23323
imp 606 23324
+ 13470 1487
= 23326 532
imp 5260 23327
imp 606 23328
all 23329
+ 13478 1495
= 23331 217
imp 5267 23332
imp 625 23333
all 23334
all 23335
spec 13492 5246 13493
spec 23336 54 23337
spec 23330 5051 23338
spec 23325 0 23339
mp 606 23340 674
mp 5250 23341 5384
= 23229 13555
imp 187 23343
imp 13554 23344
= 23240 11
imp 316 23346
imp 13559 23347
all 23348
spec 13570 8 13571
spec 23349 13454 23350
spec 23345 5247 23351
mp 13552 23352 13655
mp 5386 23353 5494
subst 23320 23321 23261 23342 23354
mp 23296 23319 23355
mp 5217 23356 5668
subst 23260 23262 5798 23295 23357
refl 23254
law 23359
subst 23259 23254 5798 23358 23360
subst 10038 5798 23254 23361 10335
mp 23257 23258 23362
intro 23363
mp 23239 23256 23364
+ 23229 0
= 23366 4827
imp 23367 83
all 23368
imp 23369 83
+ 23240 0
= 23371 4851
imp 23372 83
all 23373
imp 23374 83
= 23246 6425
imp 23376 83
all 23377
imp 23378 83
imp 4072 23379
imp 23375 23380
+ 23308 0
= 23382 4874
imp 23383 83
all 23384
imp 23385 83
+ 23310 0
= 23387 6438
imp 23388 83
all 23389
imp 23390 83
imp 92 23391
imp 23386 23392
all 23393
+ 14056 207
+ 23395 0
= 23396 96
imp 23397 83
all 23398
imp 23399 83
+ 23395 20
+ 23401 0
= 23402 119
imp 23403 83
all 23404
imp 23405 83
imp 92 23406
imp 23400 23407
all 23408
all 23409
spec 128 23253 309
spec 23410 4836 23411
spec 23394 130 23412
spec 23381 96 23413
= 14077 4826
imp 23415 83
all 23416
imp 23417 83
= 11124 4850
imp 23419 83
all 23420
imp 23421 83
= 23371 6476
imp 23423 83
all 23424
imp 23425 83
imp 105 23426
imp 23422 23427
= 14092 4873
imp 23429 83
all 23430
imp 23431 83
= 14097 6489
imp 23433 83
all 23434
imp 23435 83
imp 92 23436
imp 23432 23437
all 23438
spec 14120 4835 14121
spec 23439 8 23440
spec 23428 0 23441
spec 6537 0 6538
spec 11130 20 23443
mp 6519 23444 6543
mp 362 23445 13295
mp 23418 23442 23446
mp 92 23447 309
mp 23370 23414 23448
mp 6611 23449 309
mp 23235 23365 23450
mp 4834 4838 23451
intro 23452
mp 6612 6613 23453
intro 23454
intro 23455
intro 23456
gen 23457
gen 23458
gen 23459
gen 23460
spec 23228 236 23461
spec 23223 206 23462
spec 23219 207 23463
spec 23216 96 23464
mp 237 23465 309
mp 257 23466 309
mp 279 23467 309
mp 293 309 23468
mp 294 23214 23469
intro 23470
mp 281 23471 8017
intro 23472
mp 279 23473 8028
mp 187 309 23474
intro 23475
imp 17794 12953
imp 17797 12964
all 23478
imp 17800 12976
all 23480
all 23481
imp 17804 12981
all 23483
all 23484
all 23485
= 22611 12988
imp 23487 83
all 23488
imp 23489 83
= 12990 22610
imp 23491 83
all 23492
imp 23493 83
= 13008 22625
imp 23495 83
all 23496
imp 23497 83
imp 22634 13021
imp 23498 23499
spec 13037 22657 13039
spec 23500 12995 23501
+ 13038 54
= 23503 22657
spec 23492 54 309
+ 12989 54
= 23506 0
= 23506 5836
imp 2057 23508
imp 13052 23509
+ 13007 54
= 23511 11
imp 2057 23512
imp 13056 23513
all 23514
spec 13068 54 13069
spec 23515 5798 23516
spec 23510 5498 23517
mp 13051 23518 13172
mp 5607 23519 5624
subst 23507 5799 4903 5832 23520
subst 23507 4903 22657 22946 23521
mp 23504 23505 23522
intro 23523
mp 23494 23502 23524
= 23032 10006
imp 23526 83
all 23527
imp 23528 83
= 23037 10017
imp 23530 83
all 23531
imp 23532 83
= 22630 13190
imp 23534 83
all 23535
imp 23536 83
imp 4030 23537
imp 23533 23538
= 23049 10146
imp 23540 83
all 23541
imp 23542 83
= 23054 13203
imp 23544 83
all 23545
imp 23546 83
imp 92 23547
imp 23543 23548
all 23549
spec 23079 10030 23080
spec 23550 96 23551
spec 23539 0 23552
spec 23099 20 23130
mp 23088 23554 23189
mp 362 23555 13295
mp 23529 23553 23556
mp 366 23557 309
mp 23490 23525 23558
mp 12994 12996 23559
intro 23560
mp 12986 12987 23561
intro 23562
intro 23563
intro 23564
gen 23565
gen 23566
gen 23567
gen 23568
spec 23486 228 23569
spec 23482 206 23570
spec 23479 111 23571
spec 23477 8 23572
mp 248 23573 309
mp 256 23574 309
mp 287 23575 309
mp 299 309 23576
mp 300 12943 23577
intro 23578
imp 9986 10429
imp 19106 23580
imp 9990 10437
imp 8044 23582
all 23583
imp 4046 10445
imp 4781 23585
all 23586
all 23587
imp 4046 10450
imp 4813 23589
all 23590
all 23591
all 23592
+ 23229 96
s 23594
+ 23595 0
= 23596 23594
imp 23597 83
all 23598
imp 23599 83
+ 23253 20
spec 143 23601 309
+ 4826 9
+ 23603 111
+ 23604 0
= 23605 23594
imp 23606 83
all 23607
imp 23608 83
= 23596 23604
imp 23610 83
all 23611
imp 23612 83
+ 23240 111
s 23614
+ 23615 0
+ 4850 130
+ 23617 207
= 23616 23618
imp 23619 83
all 23620
imp 23621 83
+ 23618 0
= 23623 8
imp 23624 83
all 23625
imp 23626 83
= 23616 8
imp 23628 83
all 23629
imp 23630 83
imp 23627 23631
imp 23622 23632
+ 23308 207
s 23634
+ 23635 0
= 23636 20
imp 23637 83
all 23638
imp 23639 83
= 23636 8
imp 23641 83
all 23642
imp 23643 83
imp 92 23644
imp 23640 23645
all 23646
+ 4835 147
+ 23648 96
s 23601
spec 109 23650 309
spec 23647 23649 23651
spec 23633 23601 23652
+ 23650 1
= 23654 23649
spec 23611 1 309
+ 23595 1
= 23657 0
= 0 23604
= 23604 0
= 23648 7426
= 23603 7548
= 23604 7550
imp 325 23663
imp 23662 23664
= 23617 8
= 23618 11
imp 2034 23667
imp 23666 23668
all 23669
+ 4873 280
= 23671 8
+ 23671 20
= 23673 11
imp 187 23674
imp 23672 23675
all 23676
all 23677
spec 194 23648 309
spec 23678 96 23679
spec 23670 7426 23680
spec 23665 5243 23681
= 23603 0
+ 6156 4913
+ 5988 4912
= 23685 7425
+ 1136 486
= 23687 7430
+ 6162 4918
= 23689 7433
imp 23688 23690
imp 493 23691
+ 1148 502
= 23693 8
+ 1219 938
= 23695 532
imp 23694 23696
imp 493 23697
all 23698
+ 1163 525
= 23700 8
+ 1227 946
= 23702 217
imp 23701 23703
imp 537 23704
all 23705
all 23706
spec 6188 4912 6189
spec 23707 54 23708
spec 23699 7425 23709
spec 23692 0 23710
mp 493 23711 601
+ 5499 4911
= 23713 5053
+ 1135 485
= 23715 3425
+ 6037 4952
= 23717 7478
imp 23716 23718
imp 606 23719
+ 1147 501
= 23721 8
+ 1264 681
= 23723 532
imp 23722 23724
imp 606 23725
all 23726
+ 1162 524
= 23728 8
+ 1272 690
= 23730 217
imp 23729 23731
imp 625 23732
all 23733
all 23734
spec 6065 4911 6066
spec 23735 54 23736
spec 23727 5053 23737
spec 23720 8 23738
mp 606 23739 674
+ 5570 4986
= 23741 5152
imp 7748 23742
imp 606 23743
+ 1309 727
= 23745 532
imp 7754 23746
imp 606 23747
all 23748
+ 1317 736
= 23750 217
imp 7761 23751
imp 625 23752
all 23753
all 23754
spec 6103 4910 6104
spec 23755 54 23756
spec 23749 4910 23757
spec 23744 20 23758
mp 606 23759 674
mp 7746 23760 7791
mp 23714 23740 23761
mp 23686 23712 23762
= 23603 6247
imp 822 23764
imp 6246 23765
= 23617 11
imp 828 23767
imp 6251 23768
all 23769
spec 6262 147 6263
spec 23770 6156 23771
spec 23766 4913 23772
mp 6245 23773 6397
mp 5023 23774 5792
subst 23683 23684 7426 23763 23775
mp 23661 23682 23776
mp 5387 23777 5446
subst 23660 7427 5798 7546 23778
refl 23649
law 23780
subst 23659 23649 5798 23779 23781
= 23650 5798
= 23595 5834
= 23657 5836
imp 2774 23785
imp 23784 23786
= 23615 8
+ 23615 1
= 23789 11
imp 2774 23790
imp 23788 23791
all 23792
= 23635 8
+ 23635 20
= 23795 11
imp 187 23796
imp 23794 23797
all 23798
all 23799
spec 194 23650 309
spec 23800 1 23801
spec 23793 5798 23802
spec 23787 7173 23803
= 23595 0
+ 54 23601
+ 54 23594
= 23807 0
= 23601 5863
= 23594 0
= 23807 5608
imp 23810 23811
imp 2056 23812
= 23614 0
+ 54 23614
= 23815 11
imp 23814 23816
imp 2039 23817
all 23818
spec 2051 23601 2052
spec 23819 5498 23820
spec 23813 5863 23821
mp 5607 23822 5624
+ 23261 5501
+ 23263 5506
= 23825 5871
imp 10163 23826
imp 606 23827
+ 23268 1486
= 23829 532
imp 10169 23830
imp 606 23831
all 23832
+ 23274 1494
= 23834 217
imp 10176 23835
imp 625 23836
all 23837
all 23838
spec 23288 5500 23289
spec 23839 54 23840
spec 23833 5862 23841
spec 23828 0 23842
mp 606 23843 674
mp 10161 23844 10237
= 23594 23299
imp 316 23846
imp 23298 23847
= 23614 11
imp 325 23849
imp 23303 23850
all 23851
spec 23315 20 23316
spec 23852 23261 23853
spec 23848 5501 23854
mp 23296 23855 23355
mp 5606 23856 5665
subst 23810 23824 5863 23845 23857
mp 23809 23823 23858
subst 23808 5864 5798 5972 23859
spec 197 23601 309
subst 23805 23806 5798 23860 23861
mp 23783 23804 23862
mp 7275 23863 7829
subst 23658 10258 5798 10321 23864
subst 23658 5798 23649 23782 23865
mp 23655 23656 23866
intro 23867
mp 23613 23653 23868
+ 23603 0
= 23870 23229
imp 23871 83
all 23872
imp 23873 83
+ 23617 0
= 23875 23240
imp 23876 83
all 23877
imp 23878 83
+ 23240 8
= 23623 23880
imp 23881 83
all 23882
imp 23883 83
imp 4030 23884
imp 23879 23885
+ 23671 0
= 23887 23308
imp 23888 83
all 23889
imp 23890 83
+ 23673 0
+ 23308 8
= 23892 23893
imp 23894 83
all 23895
imp 23896 83
imp 92 23897
imp 23891 23898
all 23899
+ 13401 267
+ 23901 0
= 23902 96
imp 23903 83
all 23904
imp 23905 83
+ 23901 20
+ 23907 0
= 23908 119
imp 23909 83
all 23910
imp 23911 83
imp 92 23912
imp 23906 23913
all 23914
all 23915
spec 128 23648 309
spec 23916 23253 23917
spec 23900 96 23918
spec 23886 20 23919
= 13367 6530
imp 23921 83
all 23922
imp 23923 83
+ 4850 0
= 23925 11123
imp 23926 83
all 23927
imp 23928 83
+ 11123 8
= 23875 23930
imp 23931 83
all 23932
imp 23933 83
imp 166 23934
imp 23929 23935
+ 4873 0
= 23937 13440
imp 23938 83
all 23939
imp 23940 83
+ 6257 0
+ 13440 8
= 23942 23943
imp 23944 83
all 23945
imp 23946 83
imp 92 23947
imp 23941 23948
all 23949
+ 13401 0
= 23951 96
imp 23952 83
all 23953
imp 23954 83
+ 13911 0
= 23956 119
imp 23957 83
all 23958
imp 23959 83
imp 92 23960
imp 23955 23961
all 23962
all 23963
spec 128 4835 309
spec 23964 97 23965
spec 23950 147 23966
spec 23936 8 23967
= 23925 4674
imp 23969 83
all 23970
imp 23971 83
imp 366 23972
imp 13268 23973
spec 13285 20 13286
spec 23974 0 23975
mp 13264 23976 13290
mp 105 23977 10400
mp 23924 23968 23978
mp 178 23979 309
mp 23874 23920 23980
mp 116 23981 309
mp 23609 23869 23982
mp 23600 23602 23983
intro 23984
mp 10456 10464 23985
intro 23986
intro 23987
intro 23988
gen 23989
gen 23990
gen 23991
gen 23992
spec 23593 236 23993
spec 23588 206 23994
spec 23584 207 23995
spec 23581 96 23996
mp 237 23997 309
mp 257 23998 309
mp 272 23999 309
mp 286 309 24000
mp 287 23579 24001
intro 24002
mp 273 24003 11166
mp 187 309 24004
intro 24005
mp 311 23476 24006
intro 24007
dne 24008
intro 24009
mp 257 24010 17764
mp 187 309 24011
intro 24012
mp 310 21719 24013
intro 24014
dne 24015
intro 24016
mp 235 309 309
mp 248 24017 24018
intro 24019
mp 237 24020 24018
mp 187 309 24021
intro 24022
mp 308 17792 24023
intro 24024
dne 24025
intro 24026
imp 307 83
imp 301 24028
mp 307 309 309
intro 24030
intro 24031
mp 24029 309 24032
intro 24033
dne 24034
mp 307 24027 24035
intro 24036
mp 301 309 309
intro 24038
intro 24039
mp 24029 309 24040
intro 24041
dne 24042
mp 301 24037 24043
intro 24044
imp 295 83
imp 288 24046
mp 295 309 309
intro 24048
intro 24049
mp 24047 309 24050
intro 24051
dne 24052
mp 295 24045 24053
intro 24054
mp 288 309 309
intro 24056
intro 24057
mp 24047 309 24058
intro 24059
dne 24060
mp 288 24055 24061
intro 24062
imp 282 83
imp 274 24064
mp 282 309 309
intro 24066
intro 24067
mp 24065 309 24068
intro 24069
dne 24070
mp 282 24063 24071
intro 24072
mp 274 309 309
intro 24074
intro 24075
mp 24065 309 24076
intro 24077
dne 24078
mp 274 24073 24079
intro 24080
imp 266 83
imp 258 24082
mp 266 309 309
intro 24084
intro 24085
mp 24083 309 24086
intro 24087
dne 24088
mp 266 24081 24089
intro 24090
mp 258 309 309
intro 24092
intro 24093
mp 24083 309 24094
intro 24095
dne 24096
mp 258 24091 24097
intro 24098
imp 251 83
imp 249 24100
mp 251 309 309
intro 24102
intro 24103
mp 24101 309 24104
intro 24105
dne 24106
mp 251 24099 24107
intro 24108
mp 249 309 309
intro 24110
intro 24111
mp 24101 309 24112
intro 24113
dne 24114
mp 249 24109 24115
intro 24116
imp 246 83
imp 238 24118
mp 246 309 309
intro 24120
intro 24121
mp 24119 309 24122
intro 24123
dne 24124
mp 246 24117 24125
intro 24126
mp 238 309 309
intro 24128
intro 24129
mp 24119 309 24130
intro 24131
dne 24132
mp 238 24127 24133
intro 24134
intro 24135
intro 24136
intro 24137
intro 24138
intro 24139
gen 24140
gen 24141
gen 24142
gen 24143
gen 24144
gen 24145
gen 24146
gen 24147
gen 24148
intro 24149
* 236 8
+ 24151 207
* 206 8
+ 24153 111
+ 24152 24154
= 24155 0
* 208 0
+ 24157 210
* 3839 8
+ 24159 415
= 24160 0
+ 70 210
* 96 8
+ 24163 415
+ 24163 0
= 24164 24165
refl 24162
law 24167
subst 24166 210 8 309 24168
+ 64 415
= 24160 24170
refl 24158
law 24172
subst 24171 208 20 309 24173
subst 24161 24162 217 24169 24174
* 0 207
* 0 206
+ 24177 4850
+ 24176 24178
= 0 24160
+ 24176 24177
+ 24181 4850
* 8 206
* 8 236
+ 24183 24184
+ 24185 0
+ 24184 0
+ 24183 24187
= 24186 24188
* 20 236
+ 24190 8
+ 24191 0
+ 24190 11
= 24192 24193
all 24194
spec 26 24176 309
spec 24195 24177 24196
spec 24189 4850 24197
+ 24181 210
+ 24185 415
= 24200 24186
+ 0 207
= 259 24202
spec 18 111 309
spec 24203 96 24204
refl 24199
law 24206
subst 24201 210 4850 24205 24207
+ 0 415
= 24160 24209
= 24159 0
* 13401 0
+ 206 236
* 24213 8
= 24214 0
+ 214 212
+ 24153 24151
= 24217 0
+ 24176 212
+ 24183 24151
+ 24183 0
= 24220 24221
* 236 0
* 0 236
= 24223 24224
spec 66 206 309
spec 24225 0 24226
refl 24219
law 24228
subst 24222 212 24177 24227 24229
+ 0 24151
= 24217 24231
= 212 24177
spec 66 207 309
spec 24233 0 24234
refl 24216
law 24236
subst 24232 214 24176 24235 24237
subst 24218 24219 24181 24230 24238
* 24213 0
+ 212 24223
= 24240 24241
* 12413 0
+ 24223 59
= 24243 24244
all 24245
spec 80 207 309
spec 24246 206 24247
spec 24242 0 24248
subst 24215 24216 24181 24239 24249
= 24159 64
+ 0 236
= 4008 24252
spec 18 206 309
spec 24253 207 24254
refl 24157
law 24256
subst 24251 208 13401 24255 24257
subst 24211 24212 24181 24250 24258
subst 24210 24157 24181 24259 24173
subst 24161 24199 24182 24208 24260
subst 24161 24182 24179 24198 24261
subst 24180 24158 24179 24262 24173
+ 24177 111
+ 24176 96
+ 24264 24265
+ 24184 207
+ 24183 111
+ 24267 24268
= 24269 0
+ 24176 4850
+ 24177 24271
+ 24184 24221
= 24273 24188
* 20 228
+ 24275 11
+ 24275 0
+ 8 24277
= 24276 24278
all 24279
spec 37 24177 309
spec 24280 24176 24281
spec 24274 4850 24282
+ 111 24265
+ 24177 24284
+ 207 24268
+ 24184 24286
= 24287 24187
= 24286 0
+ 24176 210
+ 24183 415
= 24291 24221
refl 24290
law 24293
subst 24292 210 4850 24205 24294
+ 207 24221
+ 24183 259
= 24296 24297
+ 206 11
+ 8 275
= 24299 24300
all 24301
spec 37 111 309
spec 24302 24176 24303
spec 24298 96 24304
subst 24289 24290 24271 24295 24305
refl 24285
law 24307
subst 24288 24284 24271 24306 24308
+ 24267 0
+ 24184 259
= 24310 24311
+ 24275 8
+ 24313 0
= 24314 24276
all 24315
spec 26 24177 309
spec 24316 111 24317
spec 24312 24265 24318
subst 24270 24285 24272 24309 24319
subst 24270 24272 24179 24283 24320
+ 24264 215
+ 24267 24154
= 24323 24310
+ 0 111
= 24154 24325
refl 215
law 24327
subst 24326 214 24176 24235 24328
refl 24322
law 24330
subst 24324 215 24265 24329 24331
+ 0 24154
= 24155 24333
= 24152 24202
refl 213
law 24336
subst 24335 212 24177 24227 24337
refl 216
law 24339
subst 24334 213 24264 24338 24340
subst 24156 24322 24266 24332 24341
subst 24156 24266 24179 24321 24342
subst 24156 24179 24158 24263 24343
subst 24156 24158 217 24175 24344
intro 24345
intro 24346
gen 24347
gen 24348
gen 24349
gen 24350
gen 24351
gen 24352
gen 24353
mp 227 24150 24354
intro 24355
+ 482 8
= 0 24357
= 24357 0
spec 6 0 309
= 24357 16
refl 200
law 24362
subst 24361 199 1 1703 24363
subst 24359 5 0 24360 24364
subst 24358 200 0 24365 24363
subst 187 0 200 24366 309
intro 24367
gen 24368
gen 24369
gen 24370
mp 205 24356 24371
intro 24372
spec 18 0 309
spec 17 54 24374
s 2
s 2383
= 24377 147
refl 24376
law 24379
subst 24378 2 0 2514 24380
addS 0 1
law 24382
subst 18813 24376 147 24381 24383
subst 19075 2955 147 24384 19077
subst 822 2955 196 24375 24385
gen 24386
mp 198 24373 24387
intro 24388
= 4826 28
refl 4835
law 24391
subst 24390 20 0 309 24392
+ 0 96
= 210 24394
refl 188
law 24396
subst 24395 96 8 309 24397
subst 1411 4835 11 24393 24398
intro 24399
intro 24400
gen 24401
gen 24402
gen 24403
gen 24404
mp 195 24389 24405
intro 24406
imp 158 83
spec 180 0 309
spec 179 8 24409
mp 24408 24410 309
mp 166 309 24411
intro 24412
dne 24413
intro 24414
gen 24415
gen 24416
mp 185 24407 24417
intro 24418
imp 300 83
spec 169 0 309
spec 168 8 24421
imp 14244 362
spec 160 8 309
spec 24423 0 24424
mp 154 24425 309
mp 158 24422 24426
mp 92 309 12433
intro 24428
mp 24420 24427 24429
intro 24430
gen 24431
gen 24432
mp 181 24419 24433
intro 24434
= 131 20
imp 24436 83
all 24437
imp 24438 83
spec 143 8 309
imp 92 3875
imp 12970 24441
imp 92 4072
imp 7945 24443
all 24444
spec 109 9 309
spec 24445 0 24446
spec 24442 8 24447
imp 187 83
imp 24449 3875
imp 105 24450
spec 169 8 309
spec 24451 0 24452
mp 92 24453 309
mp 162 24454 309
mp 166 24448 24455
mp 158 24456 309
mp 24439 24440 24457
intro 24458
dne 24459
intro 24460
intro 24461
gen 24462
gen 24463
mp 174 24435 24464
intro 24465
spec 152 0 309
mp 146 24467 309
spec 4659 0 309
= 0 117
refl 119
law 24471
subst 24470 119 20 309 24472
subst 4724 20 119 24473 4726
= 6627 112
subst 4046 8 147 309 4048
+ 54 24394
+ 96 147
+ 111 9
= 0 24479
= 24479 0
+ 96 196
+ 111 2190
= 24483 0
+ 54 97
+ 54 6530
= 24486 196
= 112 24325
spec 18 96 309
spec 24488 0 24489
refl 24485
law 24491
subst 24487 97 24394 24490 24492
+ 111 196
+ 54 112
= 24494 24495
+ 207 11
+ 8 259
= 24497 24498
all 24499
spec 37 96 309
spec 24500 54 24501
spec 24496 0 24502
subst 24484 24485 24477 24493 24503
= 24479 112
refl 24478
law 24506
subst 24505 147 196 24386 24507
subst 24481 24482 24477 24504 24508
subst 24480 24478 24477 24509 24507
+ 1079 0
+ 1801 8
= 24512 0
+ 1801 0
= 24514 24495
+ 2190 0
+ 54 11
= 24516 24517
all 24518
spec 26 54 309
spec 24519 96 24520
spec 24515 0 24521
subst 24513 24485 24477 24493 24522
= 6627 16
spec 24488 54 24489
= 0 247
= 247 0
s 1672
s 2133
= 24529 147
refl 24528
law 24531
subst 24530 1672 96 1674 24532
addS 96 1
law 24534
subst 24527 24528 280 24533 24535
refl 17831
law 24537
subst 24526 17831 280 24536 24538
subst 3607 17831 1079 24525 24539
refl 3871
law 24541
subst 24524 280 1079 24540 24542
subst 6997 24511 24477 24523 24543
subst 6997 24477 24478 24510 24544
subst 24475 147 8 24476 24545
subst 6997 119 20 24474 24546
mp 12967 24469 24547
intro 24548
mp 4661 309 24549
intro 24550
gen 24551
mp 150 24468 24552
intro 24553
dne 24554
mp 12970 309 24555
intro 24556
= 96 97
subst 300 0 1 309 4057
= 0 1672
refl 1746
law 24561
subst 24560 1746 20 1748 24562
subst 24558 1 0 24559 24563
subst 316 28 8 309 24564
mp 40 309 24565
intro 24566
dne 24567
mp 12970 309 24568
intro 24569
mp 146 24557 24570
intro 24571
dne 24572
mp 12970 309 24573
intro 24574
gen 24575
mp 91 309 24576
intro 24577
dne 24578
intro 24579
intro 24580
gen 24581
gen 24582
mp 170 24466 24583
intro 24584
imp 182 4553
all 24586
imp 160 24587
all 24588
imp 86 83
= 11 1
imp 24591 83
all 24592
imp 24593 83
imp 24590 24594
all 24595
ind 160
spec 86 0 309
mp 86 309 24598
intro 24599
dne 24600
intro 24601
gen 24602
mp 24596 24597 24603
= 28 280
imp 24605 83
all 24606
imp 24607 83
= 11 267
imp 24609 83
all 24610
imp 24611 83
spec 137 0 309
spec 136 20 24613
imp 12986 370
spec 24615 0 309
= 268 9
imp 24617 83
all 24618
imp 24619 83
imp 366 24620
spec 137 20 309
spec 24621 0 24622
mp 105 24623 309
subst 4072 147 8 24476 24624
mp 12970 309 24625
intro 24626
mp 14244 24616 24627
mp 362 24614 24628
subst 24612 147 8 24476 24629
mp 24608 309 24630
intro 24631
gen 24632
mp 150 24468 24633
intro 24634
dne 24635
mp 4553 309 24636
intro 24637
spec 86 9 309
subst 7941 1 0 24559 24639
mp 4553 309 24640
intro 24641
mp 146 24638 24642
intro 24643
dne 24644
intro 24645
gen 24646
intro 24647
gen 24648
mp 24589 24604 24649
mp 161 24585 24650
intro 24651
= 147 1
imp 24653 83
= 9 147
imp 24655 83
all 24656
imp 24657 83
imp 24654 24658
imp 152 24659
all 24660
imp 3790 83
= 1 147
imp 24663 83
all 24664
imp 24665 83
imp 24662 24666
ind 152
mp 3790 309 3796
intro 24669
dne 24670
intro 24671
mp 24667 24668 24672
= 147 147
spec 24656 0 309
refl 147
law 24676
mp 24674 24675 24677
intro 24678
intro 24679
intro 24680
gen 24681
mp 24661 24673 24682
mp 153 24652 24683
intro 24684
nz 0
law 24686
+ 8 147
= 24688 2383
+ 0 9
= 24690 2
= 9 1
imp 24691 24692
+ 0 130
= 24694 16
= 130 8
imp 24695 24696
all 24697
spec 49 147 309
spec 24698 1 24699
spec 24693 8 24700
+ 20 9
= 24702 0
+ 130 8
= 24704 0
= 0 1746
refl 2383
law 24707
subst 24706 2383 8 2385 24708
subst 24705 8 2383 24709 309
+ 54 16
= 0 24704
+ 2046 8
= 24713 0
+ 54 21
= 24715 196
= 28 45
spec 18 8 309
spec 24717 0 24718
refl 24517
law 24720
subst 24716 11 16 24719 24721
+ 2046 0
+ 54 28
= 24723 24724
spec 24519 8 24520
spec 24725 0 24726
subst 24714 24517 24711 24722 24727
= 24704 16
spec 24717 54 24718
s 1746
= 24731 147
refl 24377
law 24733
subst 24732 2383 8 2385 24734
addS 8 1
law 24736
subst 18048 24377 9 24735 24737
subst 18262 17796 9 24738 18264
subst 828 17796 2190 24730 24739
refl 10
law 24741
subst 24729 9 2190 24740 24742
subst 24705 24516 24711 24728 24743
subst 24712 10 24711 24744 24742
+ 8 196
+ 20 2190
= 24747 0
+ 20 196
= 24749 24724
+ 96 11
+ 8 97
= 24751 24752
all 24753
spec 37 8 309
spec 24754 54 24755
spec 24750 0 24756
subst 24748 24517 24711 24722 24757
= 24702 28
refl 24688
law 24760
subst 24759 147 196 24386 24761
subst 24703 24746 24711 24758 24762
subst 24703 24711 10 24745 24763
subst 24703 10 2383 24710 24764
mp 24689 24701 24765
mp 24653 24687 24766
mp 83 309 24767
intro 24768
gen 24769
mp 141 309 24770
intro 24771
dne 24772
intro 24773
gen 24774
mp 144 24685 24775
intro 24776
= 3871 130
imp 24778 83
all 24779
imp 24780 83
spec 24779 0 309
+ 280 8
= 24783 147
= 0 119
refl 28
law 24786
subst 24785 28 8 309 24787
subst 4046 8 28 24788 4048
= 24783 0
+ 54 45
s 28
s 119
= 0 24793
= 24793 0
+ 45 54
+ 8 96
+ 24797 54
= 24798 0
+ 0 2046
= 24746 24517
spec 37 0 309
spec 36 54 24802
spec 24801 20 24803
+ 0 17809
+ 8 17831
= 24806 11
= 97 24394
spec 18 20 309
spec 24808 54 24809
refl 24805
law 24811
subst 24807 17809 2046 24810 24812
+ 24797 0
= 24814 24752
spec 26 0 309
spec 25 20 24816
spec 24815 54 24817
subst 24799 24805 24800 24813 24818
subst 24799 24800 24791 24804 24819
s 45
= 0 24798
+ 45 1
s 24823
+ 24797 1
s 24825
= 24826 147
add0 45
law 24828
refl 24824
law 24830
subst 24827 24823 45 24829 24831
addS 45 1
law 24833
subst 24799 24824 24821 24832 24834
refl 24796
law 24836
subst 24822 24796 24821 24835 24837
= 24793 147
spec 24808 0 24809
refl 24792
law 24841
subst 24839 28 45 24840 24842
subst 24795 24821 24796 24838 24843
subst 24795 24796 24791 24820 24844
subst 24794 24792 24791 24845 24842
+ 1079 8
= 24847 0
+ 54 119
= 24849 196
refl 24724
law 24851
subst 24850 28 45 24840 24852
= 24511 24485
spec 24519 20 24520
spec 24854 0 24855
subst 24848 24724 24791 24853 24856
= 24783 16
= 0 17831
= 24528 147
refl 24731
law 24861
subst 24860 1746 20 1748 24862
addS 20 1
law 24864
subst 21062 24731 130 24863 24865
refl 17809
law 24867
subst 24859 17809 130 24866 24868
subst 1117 17809 2046 24810 24869
refl 131
law 24871
subst 24858 130 2046 24870 24872
subst 24790 24723 24791 24857 24873
subst 24790 24791 24792 24846 24874
subst 24784 28 8 24789 24875
mp 132 24782 24876
intro 24877
mp 24781 309 24878
intro 24879
gen 24880
mp 91 309 24881
intro 24882
dne 24883
intro 24884
gen 24885
gen 24886
mp 138 24777 24887
intro 24888
= 6471 117
imp 24890 83
all 24891
imp 24892 83
= 6483 4855
imp 24894 83
all 24895
imp 24896 83
+ 4855 11
= 24898 117
spec 24895 11 309
+ 5035 21
= 24901 24394
= 0 207
= 0 1647
refl 4674
law 24905
subst 24904 4674 111 309 24906
refl 111
law 24908
subst 24903 111 4674 24907 24909
= 24901 3999
= 0 6530
refl 97
law 24913
subst 24912 97 20 309 24914
subst 4724 20 97 24915 4726
= 24901 0
+ 96 207
+ 8 24918
+ 0 24919
+ 4674 97
+ 1647 6530
= 0 24922
= 24922 0
+ 8 207
+ 24925 24394
+ 20 206
+ 8 111
+ 24927 24928
= 24929 0
+ 0 24918
+ 8 24931
spec 24754 0 24755
spec 35 24918 24933
+ 207 24394
+ 8 24935
+ 206 24928
+ 20 24937
= 24938 28
= 24937 0
+ 0 4855
+ 8 5035
= 24942 11
+ 0 206
= 275 24944
spec 18 207 309
spec 24945 96 24946
refl 24941
law 24948
subst 24943 4855 24918 24947 24949
+ 236 11
+ 8 4008
= 24951 24952
all 24953
spec 37 207 309
spec 24954 0 24955
spec 24301 96 24956
subst 24940 24941 24931 24950 24957
refl 24936
law 24959
subst 24939 24935 24931 24958 24960
+ 24927 0
+ 20 275
= 24962 24963
+ 119 0
= 24965 24751
all 24966
spec 26 8 309
spec 24967 207 24968
spec 24964 24394 24969
subst 24930 24936 24932 24961 24970
subst 24930 24932 24920 24934 24971
+ 24925 97
+ 24927 6530
= 24974 24962
refl 24973
law 24976
subst 24975 97 24394 24490 24977
+ 0 6530
= 24922 24979
spec 24945 8 24946
refl 24921
law 24982
subst 24980 4674 24925 24981 24983
subst 24924 24973 24926 24978 24984
subst 24924 24926 24920 24972 24985
subst 24923 24921 24920 24986 24983
+ 24918 16
+ 111 206
+ 24989 4835
= 24990 0
+ 0 24925
+ 96 24992
+ 8 24927
+ 111 24994
= 24995 0
+ 96 24925
+ 0 24997
+ 111 24927
+ 8 24999
= 25000 11
+ 111 28
+ 20 112
= 25002 25003
spec 24500 8 24501
spec 25004 207 25005
refl 24998
law 25007
subst 25001 24997 24919 25006 25008
+ 111 11
+ 8 112
= 25010 25011
spec 24500 0 24501
spec 25012 24925 25013
subst 24996 24998 24920 25009 25014
+ 207 16
+ 96 25016
+ 206 4835
+ 111 25018
= 25019 112
= 25018 0
+ 0 4674
+ 8 1647
= 25023 11
refl 25022
law 25025
subst 25024 4674 24925 24981 25026
spec 24301 8 24956
subst 25021 25022 24992 25027 25028
refl 25017
law 25030
subst 25020 25016 24992 25029 25031
+ 24989 0
+ 111 275
= 25033 25034
+ 4674 0
= 25036 24497
all 25037
spec 26 96 309
spec 25038 207 25039
spec 25035 16 25040
subst 24991 25017 24993 25032 25041
subst 24991 24993 24920 25015 25042
+ 24918 11
+ 24989 21
= 25045 25033
refl 25044
law 25047
subst 25046 11 16 24719 25048
+ 0 21
= 24901 25050
refl 24898
law 25052
subst 25051 4855 24918 24947 25053
subst 24917 25044 24988 25049 25054
subst 24917 24988 24920 25043 25055
subst 24917 24920 24921 24987 25056
subst 24911 97 20 24916 25057
subst 24902 4674 111 24910 25058
mp 24899 24900 25059
intro 25060
mp 24897 309 25061
intro 25062
gen 25063
mp 100 309 25064
intro 25065
dne 25066
mp 24893 309 25067
intro 25068
gen 25069
mp 115 309 25070
intro 25071
dne 25072
intro 25073
intro 25074
gen 25075
gen 25076
gen 25077
gen 25078
mp 129 24889 25079
intro 25080
= 25010 20
spec 6521 11 309
+ 207 21
= 25084 0
= 25084 16
= 0 11123
refl 6530
law 25088
subst 25087 6530 96 309 25089
subst 4714 96 6530 25090 4716
+ 0 24928
= 0 23930
= 23930 0
+ 24928 0
+ 20 207
+ 25096 8
= 25097 0
+ 8 24325
spec 35 111 24933
+ 20 4674
= 25101 28
spec 24203 0 24204
refl 25011
law 25104
subst 25102 112 24325 25103 25105
+ 25096 0
+ 20 259
= 25107 25108
spec 24967 111 24968
spec 25109 0 25110
subst 25098 25011 25099 25106 25111
subst 25098 25099 25092 25100 25112
= 23930 16
spec 24203 8 24204
refl 14077
law 25116
subst 25114 6530 24928 25115 25117
subst 25094 25095 25092 25113 25118
subst 25093 14077 25092 25119 25117
+ 111 16
+ 207 4835
= 25122 0
+ 8 11123
= 25124 11
refl 24979
law 25126
subst 25125 6530 24928 25115 25127
spec 24302 0 24303
spec 24499 8 25129
subst 25123 24979 25092 25128 25130
= 25084 259
refl 25010
law 25133
subst 25132 11 16 24719 25134
subst 25085 25121 25092 25131 25135
subst 25085 25092 14077 25120 25136
subst 25086 6530 96 25091 25137
subst 25085 97 20 24916 25138
mp 25082 25083 25139
intro 25140
mp 6523 309 25141
intro 25142
gen 25143
mp 100 309 25144
intro 25145
dne 25146
mp 6519 309 25147
intro 25148
gen 25149
mp 100 309 25150
intro 25151
dne 25152
intro 25153
intro 25154
gen 25155
gen 25156
gen 25157
mp 110 25081 25158
intro 25159
= 2383 0
spec 90 1 309
= 1746 0
subst 25163 8 0 309 2385
mp 25161 25162 25164
intro 25165
intro 25166
gen 25167
gen 25168
mp 95 25160 25169
intro 25170
spec 84 0 309
mp 6 25172 24360
intro 25173
gen 25174
mp 87 25171 25175
intro 25176
* 188 8
= 25178 0
* 0 21
* 8 188
= 25181 0
* 0 20
+ 25183 64
* 8 96
* 8 20
+ 25185 25186
= 25187 0
+ 70 64
+ 24163 25186
= 25190 24165
spec 66 0 309
spec 65 8 25192
refl 25189
law 25194
subst 25191 64 59 25193 25195
+ 0 25186
= 25187 25197
spec 65 20 25192
refl 25184
law 25200
subst 25198 25183 70 25199 25201
subst 25188 25189 77 25196 25202
* 8 97
+ 25185 59
= 25204 25205
spec 74 0 309
spec 73 20 25207
spec 25206 8 25208
subst 25182 25184 77 25203 25209
* 188 0
* 0 188
= 25211 25212
spec 66 21 309
spec 25213 0 25214
subst 25179 25180 77 25210 25215
gen 25216
gen 25217
gen 25218
mp 81 25177 25219
intro 25220
* 20 24688
* 20 147
+ 69 25223
= 25222 25224
imp 72 25225
all 25226
* 8 2
* 8 1
+ 59 25229
= 25228 25230
ind 72
* 20 2383
= 25233 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 25237 25238
* 20 1
= 0 25240
mul0 8
law 25242
refl 25229
law 25244
subst 25241 25229 1 25243 25245
refl 25236
law 25247
subst 25239 1 25229 25246 25248
= 0 25237
add0 59
law 25251
subst 25250 25236 59 25252 25248
subst 25235 25236 25230 25249 25253
= 25233 70
refl 25228
law 25256
subst 25255 2 0 2514 25257
subst 25234 59 25230 25254 25258
mp 25231 25232 25259
* 96 24702
= 25261 0
* 20 12
s 21
* 96 25264
= 25265 0
+ 68 20
* 96 21
+ 25268 96
= 25269 0
+ 71 20
* 96 20
+ 25272 24163
+ 25273 96
= 25274 0
+ 70 20
+ 69 25276
+ 24163 96
+ 25272 25278
+ 25272 0
= 25279 25280
* 96 9
= 0 25282
mulS 20 0
law 25284
refl 25223
law 25286
subst 25283 25223 25276 25285 25287
refl 25277
law 25289
subst 25281 25276 25223 25288 25290
+ 25273 0
+ 25272 24165
= 25292 25293
* 111 96
+ 25295 8
+ 25296 0
+ 25295 11
= 25297 25298
all 25299
spec 26 69 309
spec 25300 70 25301
spec 25294 20 25302
subst 25275 25277 25224 25291 25303
= 25269 24394
refl 25267
law 25306
subst 25305 68 71 309 25307
subst 25270 25271 25224 25304 25308
mulS 20 11
law 25310
subst 25266 25267 25224 25309 25311
* 96 0
= 25261 25313
addS 8 0
law 25315
refl 25222
law 25317
subst 25314 24688 12 25316 25318
subst 25262 25263 25224 25312 25319
intro 25320
gen 25321
mp 25227 25260 25322
gen 25323
gen 25324
mp 75 25221 25325
intro 25326
* 8 147
* 147 8
= 25328 25329
imp 65 25330
all 25331
* 0 1
= 25333 51
ind 65
= 25229 0
= 0 481
refl 51
law 25338
subst 25337 51 1 1725 25339
mul0 0
law 25341
subst 25336 1 51 25340 25342
mp 25334 25335 25343
* 20 9
= 25345 0
+ 59 8
+ 69 20
= 25348 0
+ 64 8
* 9 20
= 0 25351
spec 62 0 309
spec 61 8 25353
refl 25329
law 25355
subst 25352 25329 25350 25354 25356
= 25348 45
refl 25347
law 25359
subst 25358 59 64 309 25360
subst 25349 25350 25329 25357 25361
mulS 8 0
law 25363
subst 25346 25347 25329 25362 25364
intro 25365
gen 25366
mp 25332 25344 25367
gen 25368
mp 67 25327 25369
intro 25370
* 9 147
+ 25328 147
= 25372 25373
imp 61 25374
all 25375
* 147 1
+ 25333 1
= 25377 25378
ind 61
* 9 1
= 25381 0
+ 25229 1
= 0 25383
add0 25333
law 25385
refl 25378
law 25387
subst 25384 25378 25333 25386 25388
= 0 25229
refl 25333
law 25391
subst 25390 25333 1 25342 25392
subst 2774 25333 25378 25389 25393
mul0 147
law 25395
subst 25382 1 25378 25394 25396
mp 25379 25380 25397
* 130 9
= 25399 0
+ 58 9
* 130 8
+ 25402 130
= 25403 0
+ 60 9
+ 69 8
+ 25406 130
= 25407 0
+ 60 8
s 25409
+ 25406 20
s 25411
= 25412 0
+ 25347 0
s 25414
+ 25348 8
s 25416
= 25417 0
+ 25347 147
+ 25348 9
= 25420 24690
= 0 25345
refl 25328
law 25423
subst 25422 25328 25347 25364 25424
refl 25419
law 25426
subst 25421 25347 25328 25425 25427
= 0 25420
addS 25347 0
law 25430
subst 25429 25419 25415 25431 25427
subst 25418 25419 25373 25428 25432
= 25412 147
+ 25406 0
+ 25238 8
= 25435 25436
+ 25272 8
+ 25438 0
+ 25280 8
= 25439 25440
all 25441
spec 32 59 309
spec 25442 0 25443
spec 25437 8 25444
refl 25410
law 25446
subst 25434 25409 25414 25445 25447
subst 25413 25415 25373 25433 25448
addS 60 8
law 25450
subst 25408 25410 25373 25449 25451
= 25403 24694
refl 25401
law 25454
subst 25453 58 60 309 25455
subst 25404 25405 25373 25452 25456
mulS 9 0
law 25458
subst 25400 25401 25373 25457 25459
intro 25460
gen 25461
mp 25376 25398 25462
gen 25463
mp 63 25371 25464
intro 25465
* 54 147
= 25467 147
imp 56 25468
all 25469
* 54 1
= 25471 1
ind 56
mul0 54
law 25474
mp 25472 25473 25475
* 54 9
= 25477 0
+ 463 54
= 25479 0
s 1997
+ 463 1
s 25482
= 25483 0
s 55
s 463
= 25486 147
refl 25485
law 25488
subst 25487 55 0 309 25489
= 25483 147
add0 55
law 25492
refl 25481
law 25494
subst 25491 1997 55 25493 25495
subst 25484 25485 147 25490 25496
addS 55 1
law 25498
subst 25480 25481 147 25497 25499
mulS 54 0
law 25501
subst 25478 1064 147 25500 25502
intro 25503
gen 25504
mp 25470 25476 25505
mp 57 25466 25506
intro 25507
* 1 147
= 25509 1
imp 52 25510
all 25511
* 1 1
= 25513 1
ind 52
mul0 1
law 25516
mp 25514 25515 25517
* 1 9
= 25519 0
+ 481 1
= 25521 0
add0 51
law 25523
subst 25522 51 1 309 25524
mulS 1 0
law 25526
subst 25520 1350 1 25525 25527
intro 25528
gen 25529
mp 25512 25518 25530
mp 53 25508 25531
intro 25532
= 97 28
imp 25534 9949
= 112 11
imp 25536 6385
all 25537
spec 43 20 309
spec 25538 8 25539
spec 25535 0 25540
= 119 0
= 24797 0
spec 17 8 24374
subst 25543 16 11 25544 309
subst 25542 45 11 25545 24840
mp 39 25541 25546
intro 25547
gen 25548
gen 25549
gen 25550
mp 50 25533 25551
intro 25552
+ 20 147
= 25554 24688
imp 25555 40
imp 41 25556
all 25557
= 2383 2
imp 25559 88
ind 41
subst 25163 2 0 2514 309
subst 187 2383 0 25562 24709
intro 25563
mp 25560 25561 25564
= 24792 12
inj 28 11
law 25567
+ 96 9
= 25569 0
subst 25570 24688 12 25316 309
= 0 25569
addS 20 0
law 25573
refl 25554
law 25575
subst 25572 25554 24792 25574 25576
subst 24795 25554 12 25571 25577
mp 25566 25568 25578
mp 39 309 25579
intro 25580
intro 25581
gen 25582
mp 25558 25565 25583
gen 25584
gen 25585
mp 44 25553 25586
intro 25587
+ 96 21
= 25589 0
+ 188 8
= 25591 0
+ 20 97
= 13367 25593
spec 24967 20 24968
spec 25594 0 25595
= 25591 16
spec 24808 8 24809
refl 22
law 25599
subst 25597 21 4835 25598 25600
subst 25592 4836 34 25596 25601
= 0 25591
+ 188 0
+ 96 28
= 25604 25605
= 14077 25010
all 25607
spec 26 20 309
spec 25608 8 25609
spec 25606 0 25610
subst 25603 22 23 25611 25600
subst 25590 22 34 25602 25612
gen 25613
gen 25614
gen 25615
mp 38 25588 25616
intro 25617
+ 20 16
= 0 10030
spec 25608 0 25609
spec 24966 8 25621
refl 29
law 25623
subst 25620 29 25619 25622 25624
= 25589 97
refl 23
law 25627
subst 25626 11 16 24719 25628
subst 25590 25619 29 25625 25629
subst 25592 23 29 25630 25611
gen 25631
gen 25632
gen 25633
mp 33 25618 25634
intro 25635
+ 21 147
+ 20 24688
= 25637 25638
imp 24 25639
all 25640
+ 11 1
+ 8 2
= 25642 25643
ind 24
+ 21 1
= 25646 0
= 21 28
= 0 2383
refl 2
law 25650
subst 25649 2 0 2514 25651
refl 11
law 25653
subst 25648 0 2 25652 25654
add0 11
law 25656
subst 25647 11 25643 25655 25657
mp 25644 25645 25658
+ 188 9
= 25660 0
s 22
s 25591
= 25663 0
s 23
s 25589
= 25666 0
+ 20 12
+ 96 25264
= 25669 97
= 0 24702
subst 25671 24688 12 25316 24761
refl 25668
law 25673
subst 25670 12 24688 25672 25674
= 0 25669
addS 20 11
law 25677
subst 25676 25668 25665 25678 25674
subst 25667 25668 25638 25675 25679
= 25663 147
refl 25662
law 25682
subst 25681 22 23 309 25683
subst 25664 25665 25638 25680 25684
addS 21 0
law 25686
subst 25661 25662 25638 25685 25687
intro 25688
gen 25689
mp 25641 25659 25690
gen 25691
gen 25692
mp 27 25636 25693
intro 25694
+ 147 8
= 24688 25696
imp 17 25697
all 25698
= 2 5
ind 17
= 0 2377
refl 5
law 25703
subst 25702 5 0 24360 25704
subst 25161 0 5 25705 2514
mp 25700 25701 25706
= 25264 0
s 16
+ 9 20
= 0 25710
spec 14 0 309
spec 13 8 25712
refl 25696
law 25714
subst 25711 25696 25709 25713 25715
= 25264 147
refl 12
law 25718
subst 25717 11 16 309 25719
subst 25708 25709 25696 25716 25720
subst 24703 12 25696 25721 25316
intro 25722
gen 25723
mp 25699 25707 25724
gen 25725
mp 19 25695 25726
intro 25727
+ 9 147
s 24688
= 25729 25730
imp 13 25731
all 25732
+ 147 1
= 25734 24376
ind 13
+ 9 1
= 25737 0
subst 24655 0 2 25652 24677
add0 147
law 25740
subst 25738 147 24376 25739 25741
mp 25735 25736 25742
+ 130 9
= 25744 0
s 10
s 24704
= 25747 0
s 12
s 25264
= 25750 147
refl 25749
law 25752
subst 25751 12 24688 25672 25753
= 25747 147
refl 25746
law 25756
subst 25755 10 12 309 25757
subst 25748 25749 25730 25754 25758
addS 9 0
law 25760
subst 25745 25746 25730 25759 25761
intro 25762
gen 25763
mp 25733 25743 25764
gen 25765
mp 15 25728 25766
intro 25767
+ 1 147
= 25769 147
imp 6 25770
all 25771
ind 6
mp 858 25773 1680
+ 1 9
= 25775 0
s 5
s 2377
= 25778 147
refl 25777
law 25780
subst 25779 5 0 309 25781
addS 1 0
law 25783
subst 25776 25777 147 25782 25784
intro 25785
gen 25786
mp 25772 25774 25787
mp 7 25768 25788
intro 25789
gen 2514
mp 4 25790 25791"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((((∀ n9 : Nat, ((((Nat.succ n1) + n9) = n0) → False)) → False) → (n3 = n1)) → ((((∀ n9 : Nat, (((n0 + n9) = n1) → False)) → False) → (n3 = (Nat.succ n1))) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ n1) + n9) = n0) → False)) → False) → ((n4 + (Nat.succ 0)) = n0)) → ((((∀ n9 : Nat, (((n0 + n9) = n1) → False)) → False) → (n4 = n0)) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = n4) → False)) → False) → (n5 = n2)) → ((((∀ n9 : Nat, (((n4 + n9) = n2) → False)) → False) → (n5 = (Nat.succ n2))) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = n3) → False)) → False) → (n6 = n5)) → ((((∀ n9 : Nat, (((n3 + n9) = n5) → False)) → False) → (n6 = (Nat.succ n5))) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = n1) → False)) → False) → (n7 = n2)) → ((((∀ n9 : Nat, (((n1 + n9) = n2) → False)) → False) → (n7 = (Nat.succ n2))) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (n8 = n7)) → ((((∀ n9 : Nat, (((n0 + n9) = n7) → False)) → False) → (n8 = (Nat.succ n7))) → False)) → False) → (n6 = n8)))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((∃ n9 : Nat, (((Nat.succ n1) + n9) = n0)) → (n3 = n1)) ∧ ((∃ n9 : Nat, ((n0 + n9) = n1)) → (n3 = (Nat.succ n1)))) → ((((∃ n9 : Nat, (((Nat.succ n1) + n9) = n0)) → ((n4 + (Nat.succ 0)) = n0)) ∧ ((∃ n9 : Nat, ((n0 + n9) = n1)) → (n4 = n0))) → ((((∃ n9 : Nat, (((Nat.succ n2) + n9) = n4)) → (n5 = n2)) ∧ ((∃ n9 : Nat, ((n4 + n9) = n2)) → (n5 = (Nat.succ n2)))) → ((((∃ n9 : Nat, (((Nat.succ n5) + n9) = n3)) → (n6 = n5)) ∧ ((∃ n9 : Nat, ((n3 + n9) = n5)) → (n6 = (Nat.succ n5)))) → ((((∃ n9 : Nat, (((Nat.succ n2) + n9) = n1)) → (n7 = n2)) ∧ ((∃ n9 : Nat, ((n1 + n9) = n2)) → (n7 = (Nat.succ n2)))) → ((((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (n8 = n7)) ∧ ((∃ n9 : Nat, ((n0 + n9) = n7)) → (n8 = (Nat.succ n7)))) → (n6 = n8)))))))))))))))) :=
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
