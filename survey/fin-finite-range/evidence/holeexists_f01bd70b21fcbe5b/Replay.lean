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
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
v n1
s 11
+ 12 2
= 13 5
imp 14 7
all 15
imp 16 7
= 11 2
imp 18 7
v n4
= 13 20
imp 21 7
all 22
imp 23 7
v n5
s 25
= 13 26
imp 27 7
all 28
imp 29 7
= 3 4
imp 31 7
all 32
imp 33 7
= 2 11
imp 34 35
+ 4 2
= 37 0
imp 38 7
all 39
imp 40 7
= 2 12
imp 41 42
imp 43 7
imp 36 44
imp 45 7
= 2 4
imp 46 47
imp 30 48
all 49
imp 50 7
imp 24 51
imp 52 7
imp 53 7
all 54
imp 55 7
imp 19 56
= 2 0
imp 58 7
imp 46 59
all 60
all 61
imp 62 7
imp 57 63
imp 64 7
imp 17 65
imp 10 66
all 67
all 68
all 69"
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
= 131 8
imp 145 83
all 146
imp 147 83
imp 88 83
imp 148 149
all 150
all 151
= 0 1
imp 153 83
s 0
= 8 155
imp 156 83
all 157
imp 158 83
imp 154 159
all 160
imp 92 83
= 11 20
imp 163 83
all 164
imp 165 83
imp 162 166
all 167
all 168
imp 149 148
imp 92 170
all 171
all 172
imp 166 88
imp 92 174
all 175
all 176
= 10 20
imp 178 83
all 179
imp 180 83
imp 162 181
all 182
all 183
imp 148 83
imp 185 166
all 186
all 187
= 96 8
= 20 0
+ 96 20
= 191 11
imp 190 192
imp 189 193
all 194
all 195
all 196
all 197
+ 54 0
= 155 199
all 200
* 1 20
+ 202 0
= 8 203
imp 88 204
all 205
all 206
all 207
v n6
v n5
+ 209 210
= 211 20
+ 111 96
= 213 8
* 209 0
+ 215 111
* 210 0
+ 217 96
+ 216 218
+ 70 8
= 219 220
imp 214 221
imp 212 222
all 223
all 224
all 225
all 226
all 227
all 228
all 229
= 199 8
imp 231 83
all 232
imp 233 83
imp 234 159
all 235
= 131 96
imp 237 83
all 238
imp 239 83
= 0 8
imp 240 241
= 0 9
imp 101 243
imp 244 83
imp 242 245
imp 246 83
= 0 20
imp 248 83
imp 247 249
all 250
all 251
= 10 111
imp 253 83
all 254
imp 255 83
s 210
= 10 257
imp 258 83
all 259
imp 260 83
= 0 96
imp 247 262
imp 261 263
all 264
imp 265 83
imp 256 266
imp 267 83
imp 268 83
all 269
imp 270 83
imp 149 271
hyp
= 20 155
imp 274 83
all 275
= 199 20
imp 277 83
all 278
imp 279 83
spec 235 8 273
= 28 1
imp 282 83
all 283
imp 284 83
imp 285 83
imp 105 83
= 10 96
imp 288 83
all 289
imp 290 83
imp 287 291
spec 183 8 273
spec 292 1 293
+ 20 1
s 295
+ 296 0
= 297 295
imp 298 83
all 299
imp 300 83
+ 8 1
spec 143 302 273
+ 9 20
+ 304 0
= 305 295
imp 306 83
all 307
imp 308 83
= 297 304
imp 310 83
all 311
imp 312 83
+ 96 1
s 314
+ 315 0
+ 130 96
= 316 317
imp 318 83
all 319
imp 320 83
+ 317 0
= 322 8
imp 323 83
all 324
imp 325 83
= 316 8
imp 327 83
all 328
imp 329 83
imp 326 330
imp 321 331
+ 111 1
s 333
+ 334 0
= 335 20
imp 336 83
all 337
imp 338 83
= 335 8
imp 340 83
all 341
imp 342 83
imp 92 343
imp 339 344
all 345
+ 155 8
s 302
spec 109 348 273
spec 346 347 349
spec 332 302 350
+ 348 0
= 352 347
spec 311 0 273
+ 296 8
= 355 0
* 54 8
+ 202 54
+ 357 358
+ 55 359
= 0 304
= 304 0
* 1 8
+ 363 358
+ 55 364
+ 202 1
+ 357 366
+ 51 367
+ 365 368
+ 364 367
= 370 359
+ 54 1
= 372 54
* 1 96
+ 374 54
+ 202 375
* 54 20
+ 374 1
+ 377 378
+ 376 379
+ 377 375
= 380 381
+ 55 376
+ 51 379
+ 383 384
+ 55 381
= 385 386
imp 382 387
imp 373 388
* 1 111
+ 390 54
+ 374 391
* 54 96
+ 390 1
+ 393 394
+ 392 395
= 396 8
+ 55 392
+ 51 395
+ 398 399
+ 55 8
= 400 401
imp 397 402
imp 373 403
all 404
= 372 20
* 1 210
+ 407 54
+ 390 408
* 54 111
+ 407 1
+ 410 411
+ 409 412
= 413 8
+ 55 409
+ 51 412
+ 415 416
= 417 220
imp 414 418
imp 406 419
all 420
all 421
* 1 209
+ 423 54
+ 407 424
+ 425 96
= 426 8
+ 55 425
+ 51 96
+ 428 429
= 430 220
imp 427 431
imp 406 432
all 433
all 434
all 435
+ 55 111
+ 437 429
= 438 220
imp 214 439
imp 406 440
all 441
all 442
all 443
all 444
+ 54 210
= 446 20
+ 437 218
= 448 220
imp 214 449
imp 447 450
all 451
all 452
all 453
all 454
all 455
spec 229 54 273
spec 456 1 457
spec 445 364 458
spec 436 367 459
spec 422 54 460
spec 405 359 461
spec 389 0 462
spec 3 54 273
mp 373 463 464
+ 358 366
= 466 358
+ 1 54
= 468 54
+ 375 378
= 470 375
+ 51 375
+ 55 378
+ 472 473
+ 55 375
= 474 475
imp 471 476
imp 469 477
+ 391 394
= 479 8
+ 51 391
+ 55 394
+ 481 482
= 483 401
imp 480 484
imp 469 485
all 486
= 468 20
+ 408 411
= 489 8
+ 51 408
+ 55 411
+ 491 492
= 493 220
imp 490 494
imp 488 495
all 496
all 497
+ 424 96
= 499 8
+ 51 424
+ 55 96
+ 501 502
= 503 220
imp 500 504
imp 488 505
all 506
all 507
all 508
+ 51 111
+ 510 502
= 511 220
imp 214 512
imp 488 513
all 514
all 515
all 516
all 517
+ 1 210
= 519 20
+ 510 218
= 521 220
imp 214 522
imp 520 523
all 524
all 525
all 526
all 527
all 528
spec 229 1 273
spec 529 54 530
spec 518 358 531
spec 509 366 532
spec 498 54 533
spec 487 358 534
spec 478 8 535
spec 6 54 273
mp 469 536 537
+ 1 1
= 539 1
+ 51 54
+ 51 1
+ 541 542
= 543 541
imp 373 544
imp 540 545
= 372 8
+ 51 8
= 543 548
imp 547 549
imp 540 550
all 551
= 539 20
= 543 220
imp 547 554
imp 553 555
all 556
all 557
+ 54 96
= 559 8
+ 541 429
= 561 220
imp 560 562
imp 553 563
all 564
all 565
all 566
+ 510 429
= 568 220
imp 214 569
imp 553 570
all 571
all 572
all 573
all 574
spec 529 1 530
spec 575 54 576
spec 567 1 577
spec 558 1 578
spec 552 54 579
spec 546 20 580
spec 3 1 273
mp 540 581 582
mp 373 583 464
mp 467 538 584
mp 371 465 585
= 8 368
= 155 365
+ 357 376
= 9 589
+ 589 0
= 304 591
imp 190 592
imp 590 593
= 130 8
= 96 0
= 317 11
imp 596 597
imp 595 598
all 599
s 96
= 601 8
+ 601 20
= 603 11
imp 190 604
imp 602 605
all 606
all 607
spec 197 155 273
spec 608 8 609
spec 600 365 610
spec 594 368 611
= 9 0
+ 54 8
= 614 0
+ 51 364
+ 363 366
+ 55 617
+ 616 618
+ 364 617
= 620 364
+ 202 378
+ 376 622
= 623 376
+ 51 376
+ 55 622
+ 625 626
= 627 383
imp 624 628
imp 469 629
+ 374 394
+ 392 631
= 632 8
+ 51 392
+ 55 631
+ 634 635
= 636 401
imp 633 637
imp 469 638
all 639
+ 390 411
+ 409 641
= 642 8
+ 51 409
+ 55 641
+ 644 645
= 646 220
imp 643 647
imp 488 648
all 649
all 650
+ 51 425
+ 652 502
= 653 220
imp 427 654
imp 488 655
all 656
all 657
all 658
spec 518 364 531
spec 659 617 660
spec 651 54 661
spec 640 364 662
spec 630 0 663
mp 469 664 537
+ 51 378
+ 472 666
= 667 472
imp 471 668
imp 540 669
+ 51 394
+ 481 671
= 672 548
imp 480 673
imp 540 674
all 675
+ 51 411
+ 491 677
= 678 220
imp 490 679
imp 553 680
all 681
all 682
+ 501 429
= 684 220
imp 500 685
imp 553 686
all 687
all 688
all 689
spec 575 358 576
spec 690 366 691
spec 683 1 692
spec 676 358 693
spec 670 8 694
mp 540 695 582
mp 467 696 584
mp 621 665 697
= 0 618
= 54 616
+ 363 376
= 54 701
+ 701 0
= 614 703
imp 88 704
imp 702 705
= 54 8
+ 54 20
= 708 11
imp 190 709
imp 707 710
all 711
all 712
spec 197 54 273
spec 713 0 714
spec 712 616 715
spec 706 618 716
= 54 364
= 54 0
+ 363 0
= 54 720
imp 719 721
spec 207 0 273
spec 206 54 723
spec 722 364 724
= 54 358
= 54 203
imp 719 727
+ 374 0
= 8 729
imp 88 730
all 731
spec 207 8 273
spec 732 54 733
spec 728 358 734
= 54 54
= 54 729
imp 719 737
+ 390 0
= 8 739
imp 88 740
all 741
spec 207 20 273
spec 742 54 743
spec 738 54 744
refl 54
law 746
mp 736 745 747
mp 726 735 748
mp 718 725 749
mp 700 717 750
+ 357 622
= 0 752
= 752 0
add0 0
law 755
+ 0 617
+ 8 622
= 758 11
= 622 0
add0 1
law 761
+ 1 366
+ 1 378
= 764 5
= 378 0
= 378 2
spec 52 20 273
refl 366
law 769
subst 767 202 1 768 770
subst 766 539 1 762 771
refl 763
law 773
subst 765 366 1 772 774
+ 0 378
= 622 776
spec 52 8 273
refl 617
law 779
subst 777 363 1 778 780
subst 760 763 539 775 781
subst 760 539 1 762 782
refl 757
law 784
subst 759 617 1 783 785
+ 0 622
= 752 787
spec 56 0 273
refl 618
law 790
subst 788 55 0 789 791
subst 754 757 2 786 792
subst 754 2 0 756 793
subst 753 618 0 794 791
mp 699 751 795
subst 615 619 365 698 796
spec 200 0 273
subst 613 199 365 797 798
mp 588 612 799
+ 363 379
= 0 801
= 801 0
+ 1 8
spec 6 8 273
+ 1 367
+ 1 379
= 807 5
= 379 0
add0 8
law 810
+ 8 366
+ 20 378
= 813 28
refl 812
law 815
subst 814 366 1 772 816
= 379 776
spec 56 8 273
refl 367
law 820
subst 818 357 8 819 821
subst 809 812 302 817 822
subst 809 302 8 811 823
refl 806
law 825
subst 808 367 8 824 826
+ 0 379
= 801 828
spec 52 0 273
refl 368
law 831
subst 829 51 1 830 832
subst 803 806 804 827 833
subst 803 804 8 805 834
subst 802 368 8 835 832
mp 587 800 836
subst 362 369 360 586 837
refl 347
law 839
subst 361 347 360 838 840
+ 51 359
+ 842 618
+ 359 617
= 844 359
+ 381 622
= 846 381
+ 51 381
+ 848 626
= 849 386
imp 847 850
imp 469 851
+ 393 391
+ 853 631
= 854 8
+ 51 853
+ 856 635
= 857 401
imp 855 858
imp 469 859
all 860
+ 410 408
+ 862 641
= 863 8
+ 51 862
+ 865 645
= 866 220
imp 864 867
imp 488 868
all 869
all 870
* 54 210
+ 872 424
+ 873 96
= 874 8
+ 51 873
+ 876 502
= 877 220
imp 875 878
imp 488 879
all 880
all 881
all 882
spec 518 359 531
spec 883 617 884
spec 871 54 885
spec 861 359 886
spec 852 0 887
mp 469 888 537
+ 475 666
= 890 475
imp 471 891
imp 373 892
+ 55 391
+ 894 671
= 895 401
imp 480 896
imp 373 897
all 898
+ 55 408
+ 900 677
= 901 220
imp 490 902
imp 406 903
all 904
all 905
+ 55 424
+ 907 429
= 908 220
imp 500 909
imp 406 910
all 911
all 912
all 913
spec 445 358 458
spec 914 366 915
spec 906 54 916
spec 899 358 917
spec 893 8 918
mp 373 919 464
mp 467 920 584
mp 845 889 921
= 348 842
+ 363 381
= 296 924
+ 924 0
= 355 926
imp 88 927
imp 925 928
= 315 8
+ 315 20
= 931 11
imp 190 932
imp 930 933
all 934
= 334 8
+ 334 20
= 937 11
imp 190 938
imp 936 939
all 940
all 941
spec 197 348 273
spec 942 0 943
spec 935 842 944
spec 929 618 945
= 296 0
+ 54 302
+ 54 295
= 949 0
+ 616 368
+ 625 384
= 952 848
imp 382 953
imp 540 954
+ 634 399
= 956 548
imp 397 957
imp 540 958
all 959
+ 644 416
= 961 220
imp 414 962
imp 553 963
all 964
all 965
+ 652 429
= 967 220
imp 427 968
imp 553 969
all 970
all 971
all 972
spec 575 364 576
spec 973 367 974
spec 966 1 975
spec 960 359 976
spec 955 0 977
mp 540 978 582
mp 371 979 585
= 302 368
= 295 0
= 949 703
imp 982 983
imp 702 984
= 314 0
+ 54 314
= 987 11
imp 986 988
imp 707 989
all 990
spec 713 302 714
spec 991 616 992
spec 985 368 993
mp 700 994 750
+ 51 617
+ 368 996
+ 367 617
= 998 367
+ 379 622
= 1000 379
+ 51 622
+ 384 1002
= 1003 384
imp 1001 1004
imp 540 1005
+ 395 631
= 1007 8
+ 51 631
+ 399 1009
= 1010 548
imp 1008 1011
imp 540 1012
all 1013
+ 412 641
= 1015 8
+ 51 641
+ 416 1017
= 1018 220
imp 1016 1019
imp 553 1020
all 1021
all 1022
+ 423 1
+ 872 1024
+ 1025 96
= 1026 8
+ 51 1025
+ 1028 429
= 1029 220
imp 1027 1030
imp 553 1031
all 1032
all 1033
all 1034
spec 575 367 576
spec 1035 617 1036
spec 1023 1 1037
spec 1014 367 1038
spec 1006 0 1039
mp 540 1040 582
+ 366 366
= 1042 366
+ 378 378
= 1044 378
+ 473 666
= 1046 473
imp 1045 1047
imp 373 1048
+ 394 394
= 1050 8
+ 482 671
= 1052 401
imp 1051 1053
imp 373 1054
all 1055
+ 411 411
= 1057 8
+ 492 677
= 1059 220
imp 1058 1060
imp 406 1061
all 1062
all 1063
+ 1024 96
= 1065 8
+ 55 1024
+ 1067 429
= 1068 220
imp 1066 1069
imp 406 1070
all 1071
all 1072
all 1073
spec 445 366 458
spec 1074 366 1075
spec 1064 54 1076
spec 1056 366 1077
spec 1049 8 1078
mp 373 1079 464
+ 542 542
= 1081 542
imp 540 1082
imp 540 1083
= 539 8
= 1081 548
imp 1085 1086
imp 540 1087
all 1088
= 1081 220
imp 1085 1090
imp 553 1091
all 1092
all 1093
+ 1 96
= 1095 8
+ 542 429
= 1097 220
imp 1096 1098
imp 553 1099
all 1100
all 1101
all 1102
spec 575 1 576
spec 1103 1 1104
spec 1094 1 1105
spec 1089 1 1106
spec 1084 20 1107
mp 540 1108 582
mp 540 1109 582
mp 1043 1080 1110
mp 999 1041 1111
= 1 996
= 20 801
= 1 0
+ 801 0
= 295 1116
imp 1115 1117
imp 1114 1118
= 314 11
imp 1115 1120
imp 189 1121
all 1122
= 111 8
= 117 11
imp 190 1125
imp 1124 1126
all 1127
all 1128
spec 197 8 273
spec 1129 1 1130
spec 1123 368 1131
spec 1119 996 1132
mp 587 1133 836
= 1 617
= 1 720
imp 1115 1136
spec 206 1 723
spec 1137 617 1138
= 1 366
= 1 203
imp 1115 1141
spec 732 1 733
spec 1142 366 1143
= 1 1
= 1 729
imp 1115 1146
spec 742 1 743
spec 1147 1 1148
refl 1
law 1150
mp 1145 1149 1151
mp 1140 1144 1152
mp 1135 1139 1153
mp 1113 1134 1154
subst 982 997 368 1112 1155
mp 981 995 1156
subst 950 951 842 980 1157
spec 200 302 273
subst 947 948 842 1158 1159
mp 923 946 1160
mp 699 1161 795
subst 356 843 360 922 1162
subst 356 360 347 841 1163
mp 353 354 1164
intro 1165
mp 313 351 1166
= 322 119
imp 1168 83
all 1169
imp 1170 83
imp 105 1171
imp 240 1172
+ 601 0
= 1174 111
imp 1175 83
all 1176
imp 1177 83
+ 603 0
+ 111 8
= 1179 1180
imp 1181 83
all 1182
imp 1183 83
imp 92 1184
imp 1178 1185
all 1186
s 111
+ 1188 0
= 1189 96
imp 1190 83
all 1191
imp 1192 83
+ 1188 20
+ 1194 0
= 1195 119
imp 1196 83
all 1197
imp 1198 83
imp 92 1199
imp 1193 1200
all 1201
all 1202
spec 128 155 273
spec 1203 8 1204
spec 1187 8 1205
spec 1173 1 1206
mp 181 1207 273
mp 285 1208 273
mp 309 1167 1209
mp 301 303 1210
intro 1211
mp 286 294 1212
mp 280 281 1213
= 10 210
imp 1215 83
all 1216
imp 1217 83
s 209
= 10 1219
imp 1220 83
all 1221
imp 1222 83
= 131 111
imp 1224 83
all 1225
imp 1226 83
imp 1227 241
= 112 20
imp 1229 83
all 1230
imp 1231 83
imp 1232 243
imp 1233 83
imp 1228 1234
imp 1235 83
= 0 111
imp 1236 1237
imp 1223 1238
all 1239
imp 1240 83
imp 1218 1241
imp 1242 83
imp 1243 83
all 1244
imp 1245 83
spec 1244 0 273
= 112 8
imp 1248 83
all 1249
imp 1250 83
imp 1251 83
+ 210 0
= 1253 8
imp 1254 83
all 1255
imp 1256 83
imp 1257 83
imp 1258 1218
spec 183 96 273
spec 1259 0 1260
+ 1188 96
+ 1262 8
s 1263
+ 1264 0
= 1265 1263
imp 1266 83
all 1267
imp 1268 83
spec 143 1179 273
+ 601 9
+ 1271 111
+ 1272 0
= 1273 1263
imp 1274 83
all 1275
imp 1276 83
= 1265 1272
imp 1278 83
all 1279
imp 1280 83
+ 257 111
+ 1282 20
s 1283
+ 1284 0
+ 1188 130
+ 1286 210
= 1285 1287
imp 1288 83
all 1289
imp 1290 83
+ 1287 0
= 1292 8
imp 1293 83
all 1294
imp 1295 83
= 1285 8
imp 1297 83
all 1298
imp 1299 83
imp 1296 1300
imp 1291 1301
+ 1219 210
+ 1303 96
s 1304
+ 1305 0
= 1306 20
imp 1307 83
all 1308
imp 1309 83
= 1306 8
imp 1311 83
all 1312
imp 1313 83
imp 92 1314
imp 1310 1315
all 1316
+ 130 155
+ 1318 96
s 1179
spec 109 1320 273
spec 1317 1319 1321
spec 1302 1179 1322
+ 1320 1
= 1324 1319
spec 1279 1 273
+ 1264 1
= 1327 0
s 54
+ 393 1329
+ 377 1330
+ 363 1331
+ 55 1332
= 0 1272
= 1272 0
+ 374 1329
+ 377 1336
+ 363 1337
+ 55 1338
+ 393 1
+ 202 1340
+ 363 1341
+ 51 1342
+ 1339 1343
+ 1338 1342
= 1345 1332
+ 390 1329
+ 393 1347
+ 202 1348
+ 410 1
+ 374 1350
+ 202 1351
+ 1349 1352
+ 410 1329
+ 393 1354
+ 202 1355
= 1353 1356
+ 55 1349
+ 51 1352
+ 1358 1359
+ 55 1356
= 1360 1361
imp 1357 1362
imp 373 1363
+ 407 1329
+ 410 1365
+ 374 1366
+ 872 1
+ 390 1368
+ 374 1369
+ 1367 1370
= 1371 8
+ 55 1367
+ 51 1370
+ 1373 1374
= 1375 401
imp 1372 1376
imp 373 1377
all 1378
+ 423 1329
+ 872 1380
+ 390 1381
* 54 209
+ 1383 1
+ 407 1384
+ 390 1385
+ 1382 1386
= 1387 8
+ 55 1382
+ 51 1386
+ 1389 1390
= 1391 220
imp 1388 1392
imp 406 1393
all 1394
all 1395
v n7
* 1 1397
+ 1398 1329
+ 1383 1399
+ 407 1400
+ 1401 96
= 1402 8
+ 55 1401
+ 1404 429
= 1405 220
imp 1403 1406
imp 406 1407
all 1408
all 1409
all 1410
spec 445 1338 458
spec 1411 1342 1412
spec 1396 54 1413
spec 1379 1332 1414
spec 1364 0 1415
mp 373 1416 464
+ 1337 1341
= 1418 1331
+ 1348 1351
= 1420 1355
+ 51 1348
+ 51 1351
+ 1422 1423
+ 51 1355
= 1424 1425
imp 1421 1426
imp 540 1427
+ 1366 1369
= 1429 8
+ 51 1366
+ 51 1369
+ 1431 1432
= 1433 548
imp 1430 1434
imp 540 1435
all 1436
+ 1381 1385
= 1438 8
+ 51 1381
+ 51 1385
+ 1440 1441
= 1442 220
imp 1439 1443
imp 553 1444
all 1445
all 1446
+ 1400 96
= 1448 8
+ 51 1400
+ 1450 429
= 1451 220
imp 1449 1452
imp 553 1453
all 1454
all 1455
all 1456
spec 575 1337 576
spec 1457 1341 1458
spec 1447 1 1459
spec 1437 1331 1460
spec 1428 8 1461
mp 540 1462 582
+ 1336 1340
= 1464 1330
+ 1347 1350
= 1466 1354
+ 55 1347
+ 51 1350
+ 1468 1469
+ 55 1354
= 1470 1471
imp 1467 1472
imp 373 1473
+ 1365 1368
= 1475 8
+ 55 1365
+ 51 1368
+ 1477 1478
= 1479 401
imp 1476 1480
imp 373 1481
all 1482
+ 1380 1384
= 1484 8
+ 55 1380
+ 51 1384
+ 1486 1487
= 1488 220
imp 1485 1489
imp 406 1490
all 1491
all 1492
+ 1399 96
= 1494 8
+ 55 1399
+ 1496 429
= 1497 220
imp 1495 1498
imp 406 1499
all 1500
all 1501
all 1502
spec 445 1336 458
spec 1503 1340 1504
spec 1493 54 1505
spec 1483 1330 1506
spec 1474 20 1507
mp 373 1508 464
+ 1329 1
= 1510 1329
+ 51 1329
+ 55 1
+ 1512 1513
+ 55 1329
= 1514 1515
imp 1511 1516
imp 469 1517
= 1510 8
= 1514 401
imp 1519 1520
imp 469 1521
all 1522
= 1514 220
imp 1519 1524
imp 488 1525
all 1526
all 1527
+ 1329 96
= 1529 8
+ 1512 502
= 1531 220
imp 1530 1532
imp 488 1533
all 1534
all 1535
all 1536
spec 518 1329 531
spec 1537 1 1538
spec 1528 54 1539
spec 1523 1329 1540
spec 1518 96 1541
mp 469 1542 537
spec 3 1329 273
mp 1511 1543 1544
mp 1465 1509 1545
mp 1419 1463 1546
mp 1346 1417 1547
= 96 1343
= 1318 1339
+ 357 1349
= 1271 1551
= 111 0
+ 1551 0
= 1272 1554
imp 1553 1555
imp 1552 1556
= 1286 8
= 210 0
= 1287 11
imp 1559 1560
imp 1558 1561
all 1562
+ 257 601
= 1564 8
+ 1564 20
= 1566 11
imp 190 1567
imp 1565 1568
all 1569
all 1570
spec 197 1318 273
spec 1571 96 1572
spec 1563 1339 1573
spec 1557 1343 1574
= 1271 0
+ 51 924
+ 55 701
+ 1577 1578
+ 924 701
= 1580 1338
+ 202 853
+ 202 392
+ 1582 1583
= 1584 1349
+ 51 1582
+ 55 1583
+ 1586 1587
= 1588 1358
imp 1585 1589
imp 469 1590
+ 374 862
+ 374 409
+ 1592 1593
= 1594 8
+ 51 1592
+ 55 1593
+ 1596 1597
= 1598 401
imp 1595 1599
imp 469 1600
all 1601
+ 390 873
+ 390 425
+ 1603 1604
= 1605 8
+ 51 1603
+ 55 1604
+ 1607 1608
= 1609 220
imp 1606 1610
imp 488 1611
all 1612
all 1613
+ 1398 54
+ 1383 1615
+ 407 1616
+ 1617 96
= 1618 8
+ 51 1617
+ 1620 502
= 1621 220
imp 1619 1622
imp 488 1623
all 1624
all 1625
all 1626
spec 518 924 531
spec 1627 701 1628
spec 1614 54 1629
spec 1602 1338 1630
spec 1591 0 1631
mp 469 1632 537
+ 381 376
= 1634 1337
+ 853 392
= 1636 1348
+ 856 634
= 1638 1422
imp 1637 1639
imp 540 1640
+ 862 409
= 1642 8
+ 865 644
= 1644 548
imp 1643 1645
imp 540 1646
all 1647
+ 873 425
= 1649 8
+ 876 652
= 1651 220
imp 1650 1652
imp 553 1653
all 1654
all 1655
+ 1616 96
= 1657 8
+ 51 1616
+ 1659 429
= 1660 220
imp 1658 1661
imp 553 1662
all 1663
all 1664
all 1665
spec 575 381 576
spec 1666 376 1667
spec 1656 1 1668
spec 1648 1337 1669
spec 1641 8 1670
mp 540 1671 582
+ 375 375
= 1673 1336
+ 391 391
= 1675 1347
+ 894 481
= 1677 1468
imp 1676 1678
imp 373 1679
+ 408 408
= 1681 8
+ 900 491
= 1683 401
imp 1682 1684
imp 373 1685
all 1686
+ 424 424
= 1688 8
+ 907 501
= 1690 220
imp 1689 1691
imp 406 1692
all 1693
all 1694
+ 1615 96
= 1696 8
+ 55 1615
+ 1698 429
= 1699 220
imp 1697 1700
imp 406 1701
all 1702
all 1703
all 1704
spec 445 375 458
spec 1705 375 1706
spec 1695 54 1707
spec 1687 1336 1708
spec 1680 20 1709
mp 373 1710 464
+ 54 54
= 1712 1329
+ 541 541
= 1714 1512
imp 1713 1715
imp 540 1716
= 1712 8
= 1714 548
imp 1718 1719
imp 540 1720
all 1721
= 1714 220
imp 1718 1723
imp 553 1724
all 1725
all 1726
spec 567 54 577
spec 1727 1 1728
spec 1722 1329 1729
spec 1717 96 1730
mp 540 1731 582
= 1712 0
s 372
= 1734 155
refl 1734
law 1736
subst 1735 372 54 464 1737
addS 54 1
law 1739
subst 1733 1734 1329 1738 1740
mp 1713 1732 1741
mp 1674 1711 1742
mp 1635 1672 1743
mp 1581 1633 1744
= 155 1578
= 130 1577
+ 363 1582
= 601 1748
+ 1748 0
= 1271 1750
imp 613 1751
imp 1749 1752
= 1188 8
= 130 0
= 1286 11
imp 1755 1756
imp 1754 1757
all 1758
= 257 8
+ 257 20
= 1761 11
imp 190 1762
imp 1760 1763
all 1764
all 1765
spec 197 130 273
spec 1766 155 1767
spec 1759 1577 1768
spec 1753 1578 1769
= 601 0
= 559 0
+ 51 701
+ 51 801
+ 1773 1774
+ 701 801
= 1776 924
+ 202 395
+ 1583 1778
= 1779 1582
+ 51 1583
+ 51 1778
+ 1781 1782
= 1783 1586
imp 1780 1784
imp 540 1785
+ 374 412
+ 1593 1787
= 1788 8
+ 51 1593
+ 51 1787
+ 1790 1791
= 1792 548
imp 1789 1793
imp 540 1794
all 1795
+ 390 1025
+ 1604 1797
= 1798 8
+ 51 1604
+ 51 1797
+ 1800 1801
= 1802 220
imp 1799 1803
imp 553 1804
all 1805
all 1806
+ 423 1615
+ 407 1808
+ 1809 96
= 1810 8
+ 51 1809
+ 1812 429
= 1813 220
imp 1811 1814
imp 553 1815
all 1816
all 1817
all 1818
spec 575 701 576
spec 1819 801 1820
spec 1807 1 1821
spec 1796 924 1822
spec 1786 0 1823
mp 540 1824 582
= 396 853
= 956 856
imp 1826 1827
imp 540 1828
= 961 548
imp 414 1830
imp 540 1831
all 1832
+ 425 1025
= 1834 8
+ 652 1028
= 1836 220
imp 1835 1837
imp 553 1838
all 1839
all 1840
+ 1808 96
= 1842 8
+ 51 1808
+ 1844 429
= 1845 220
imp 1843 1846
imp 553 1847
all 1848
all 1849
all 1850
spec 575 376 576
spec 1851 379 1852
spec 1841 1 1853
spec 1833 381 1854
spec 1829 8 1855
mp 540 1856 582
= 479 391
= 483 894
imp 1858 1859
imp 469 1860
= 493 401
imp 490 1862
imp 469 1863
all 1864
+ 424 1024
= 1866 8
+ 501 1067
= 1868 220
imp 1867 1869
imp 488 1870
all 1871
all 1872
+ 51 1615
+ 1874 502
= 1875 220
imp 1697 1876
imp 488 1877
all 1878
all 1879
all 1880
spec 518 375 531
spec 1881 378 1882
spec 1873 54 1883
spec 1865 375 1884
spec 1861 20 1885
mp 469 1886 537
spec 546 96 580
mp 540 1888 582
mp 373 1889 464
mp 471 1887 1890
mp 382 1857 1891
mp 1777 1825 1892
= 20 1774
= 54 1773
+ 363 1583
= 54 1896
+ 1896 0
= 559 1898
imp 596 1899
imp 1897 1900
+ 54 111
= 1902 11
imp 1553 1903
imp 707 1904
all 1905
spec 713 20 714
spec 1906 1773 1907
spec 1901 1774 1908
spec 722 701 724
= 54 376
spec 728 376 734
= 54 375
spec 738 375 744
= 54 739
imp 719 1915
+ 407 0
= 8 1917
imp 88 1918
all 1919
spec 207 96 273
spec 1920 54 1921
spec 1916 54 1922
mp 736 1923 747
mp 1913 1914 1924
mp 1911 1912 1925
mp 702 1910 1926
mp 1895 1909 1927
+ 363 1778
= 0 1929
= 1929 0
+ 1 20
spec 6 20 273
+ 1 801
+ 1 1778
= 1935 5
= 1778 0
+ 1 395
= 1938 5
= 395 0
add0 20
law 1941
+ 96 394
= 1943 97
= 394 0
= 394 2
spec 52 96 273
refl 378
law 1948
subst 1946 374 1 1947 1949
subst 1945 539 1 762 1950
refl 813
law 1952
subst 1944 378 1 1951 1953
+ 0 394
= 395 1955
spec 56 20 273
refl 379
law 1958
subst 1956 377 20 1957 1959
subst 1940 813 295 1954 1960
subst 1940 295 20 1942 1961
refl 807
law 1963
subst 1939 379 20 1962 1964
+ 0 395
= 1778 1966
refl 801
law 1968
subst 1967 363 1 778 1969
subst 1937 807 1932 1965 1970
subst 1937 1932 20 1933 1971
refl 1934
law 1973
subst 1936 801 20 1972 1974
+ 0 1778
= 1929 1976
refl 1774
law 1978
subst 1977 51 1 830 1979
subst 1931 1934 1932 1975 1980
subst 1931 1932 20 1933 1981
subst 1930 1774 20 1982 1979
mp 1894 1928 1983
subst 1772 1775 1577 1893 1984
spec 200 20 273
subst 1771 708 1577 1985 1986
mp 1747 1770 1987
+ 363 622
+ 55 1989
+ 1773 1990
+ 701 1989
= 1992 701
+ 202 631
+ 1583 1994
= 1995 1583
+ 55 1994
+ 1781 1997
= 1998 1587
imp 1996 1999
imp 469 2000
+ 374 641
+ 1593 2002
= 2003 8
+ 55 2002
+ 1790 2005
= 2006 401
imp 2004 2007
imp 469 2008
all 2009
+ 407 1024
+ 390 2011
+ 1604 2012
= 2013 8
+ 55 2012
+ 1800 2015
= 2016 220
imp 2014 2017
imp 488 2018
all 2019
all 2020
+ 1812 502
= 2022 220
imp 1811 2023
imp 488 2024
all 2025
all 2026
all 2027
spec 518 701 531
spec 2028 1989 2029
spec 2021 54 2030
spec 2010 701 2031
spec 2001 0 2032
mp 469 2033 537
= 632 392
+ 634 1009
= 2036 634
imp 2035 2037
imp 540 2038
+ 644 1017
= 2040 548
imp 643 2041
imp 540 2042
all 2043
+ 425 2011
= 2045 8
+ 51 2011
+ 652 2047
= 2048 220
imp 2046 2049
imp 553 2050
all 2051
all 2052
spec 1851 622 1852
spec 2053 1 2054
spec 2044 376 2055
spec 2039 8 2056
mp 540 2057 582
= 672 481
imp 1858 2059
imp 540 2060
= 678 548
imp 490 2062
imp 540 2063
all 2064
+ 51 1024
+ 501 2066
= 2067 220
imp 1867 2068
imp 553 2069
all 2070
all 2071
+ 1874 429
= 2073 220
imp 1697 2074
imp 553 2075
all 2076
all 2077
all 2078
spec 575 375 576
spec 2079 378 2080
spec 2072 1 2081
spec 2065 375 2082
spec 2061 20 2083
mp 540 2084 582
mp 471 2085 1890
mp 624 2058 2086
mp 1993 2034 2087
= 0 1990
= 614 1898
imp 88 2090
imp 1897 2091
spec 712 1773 715
spec 2092 1990 2093
mp 1895 2094 1927
+ 357 1994
= 0 2096
= 2096 0
+ 0 1989
+ 8 1994
= 2100 11
= 1994 0
+ 1 622
+ 1 631
= 2104 5
= 631 0
+ 1 394
= 2107 5
refl 764
law 2109
subst 2108 378 1 1951 2110
= 631 1955
refl 622
law 2113
subst 2112 202 1 768 2114
subst 2106 764 539 2111 2115
subst 2106 539 1 762 2116
refl 2103
law 2118
subst 2105 622 1 2117 2119
+ 0 631
= 1994 2121
refl 1989
law 2123
subst 2122 363 1 778 2124
subst 2102 2103 539 2120 2125
subst 2102 539 1 762 2126
refl 2099
law 2128
subst 2101 1989 1 2127 2129
+ 0 1994
= 2096 2131
refl 1990
law 2133
subst 2132 55 0 789 2134
subst 2098 2099 2 2130 2135
subst 2098 2 0 756 2136
subst 2097 1990 0 2137 2134
mp 2089 2095 2138
subst 615 1991 1578 2088 2139
subst 613 199 1578 2140 798
mp 1746 1988 2141
subst 1576 1579 1339 1745 2142
mp 1550 1575 2143
+ 363 1352
= 0 2145
= 2145 0
spec 6 96 273
+ 1 1342
+ 1 1352
= 2150 5
= 1352 0
+ 1 1341
+ 1 1351
= 2154 5
= 1351 0
+ 1 1340
+ 1 1350
= 2158 5
= 1350 0
add0 96
law 2161
= 1350 2
spec 56 96 273
refl 1340
law 2165
subst 2163 393 96 2164 2166
subst 2160 314 96 2162 2167
refl 2157
law 2169
subst 2159 1340 96 2168 2170
+ 0 1350
= 1351 2172
refl 1341
law 2174
subst 2173 202 1 768 2175
subst 2156 2157 1095 2171 2176
subst 2156 1095 96 2148 2177
refl 2153
law 2179
subst 2155 1341 96 2178 2180
+ 0 1351
= 1352 2182
refl 1342
law 2184
subst 2183 363 1 778 2185
subst 2152 2153 1095 2181 2186
subst 2152 1095 96 2148 2187
refl 2149
law 2189
subst 2151 1342 96 2188 2190
+ 0 1352
= 2145 2192
refl 1343
law 2194
subst 2193 51 1 830 2195
subst 2147 2149 1095 2191 2196
subst 2147 1095 96 2148 2197
subst 2146 1343 96 2198 2195
mp 1549 2144 2199
subst 1335 1344 1333 1548 2200
refl 1319
law 2202
subst 1334 1319 1333 2201 2203
+ 51 1989
+ 1333 2205
+ 1332 1989
= 2207 1332
+ 1356 1994
= 2209 1356
+ 51 1994
+ 1361 2211
= 2212 1361
imp 2210 2213
imp 373 2214
+ 872 1329
+ 410 2216
+ 374 2217
+ 2218 2002
= 2219 8
+ 55 2218
+ 51 2002
+ 2221 2222
= 2223 401
imp 2220 2224
imp 373 2225
all 2226
+ 1383 1329
+ 872 2228
+ 390 2229
+ 2230 2012
= 2231 8
+ 55 2230
+ 51 2012
+ 2233 2234
= 2235 220
imp 2232 2236
imp 406 2237
all 2238
all 2239
* 54 1397
+ 2241 1329
+ 1383 2242
+ 407 2243
+ 2244 96
= 2245 8
+ 55 2244
+ 2247 429
= 2248 220
imp 2246 2249
imp 406 2250
all 2251
all 2252
all 2253
spec 445 1332 458
spec 2254 1989 2255
spec 2240 54 2256
spec 2227 1332 2257
spec 2215 0 2258
mp 373 2259 464
+ 1331 622
= 2261 1331
+ 1355 631
= 2263 1355
+ 1425 1009
= 2265 1425
imp 2264 2266
imp 540 2267
+ 2217 641
= 2269 8
+ 51 2217
+ 2271 1017
= 2272 548
imp 2270 2273
imp 540 2274
all 2275
+ 2229 2011
= 2277 8
+ 51 2229
+ 2279 2047
= 2280 220
imp 2278 2281
imp 553 2282
all 2283
all 2284
+ 2243 96
= 2286 8
+ 51 2243
+ 2288 429
= 2289 220
imp 2287 2290
imp 553 2291
all 2292
all 2293
all 2294
spec 575 1331 576
spec 2295 622 2296
spec 2285 1 2297
spec 2276 1331 2298
spec 2268 8 2299
mp 540 2300 582
+ 1330 378
= 2302 1330
+ 1354 394
= 2304 1354
+ 1471 671
= 2306 1471
imp 2305 2307
imp 373 2308
+ 2216 411
= 2310 8
+ 55 2216
+ 2312 677
= 2313 401
imp 2311 2314
imp 373 2315
all 2316
+ 2228 1024
= 2318 8
+ 55 2228
+ 2320 2066
= 2321 220
imp 2319 2322
imp 406 2323
all 2324
all 2325
+ 2242 96
= 2327 8
+ 55 2242
+ 2329 429
= 2330 220
imp 2328 2331
imp 406 2332
all 2333
all 2334
all 2335
spec 445 1330 458
spec 2336 378 2337
spec 2326 54 2338
spec 2317 1330 2339
spec 2309 20 2340
mp 373 2341 464
+ 1515 542
= 2343 1515
imp 1511 2344
imp 373 2345
= 2343 401
imp 1519 2347
imp 373 2348
all 2349
= 2343 220
imp 1519 2351
imp 406 2352
all 2353
all 2354
+ 1515 429
= 2356 220
imp 1530 2357
imp 406 2358
all 2359
all 2360
all 2361
spec 445 1329 458
spec 2362 1 2363
spec 2355 54 2364
spec 2350 1329 2365
spec 2346 96 2366
mp 373 2367 464
mp 1511 2368 1544
mp 2303 2342 2369
mp 2262 2301 2370
mp 2208 2260 2371
= 1 2205
= 1320 1333
+ 357 1356
= 1264 2375
+ 2375 0
= 1327 2377
imp 1115 2378
imp 2376 2379
= 1284 8
+ 1284 1
= 2382 11
imp 1115 2383
imp 2381 2384
all 2385
= 1305 8
+ 1305 20
= 2388 11
imp 190 2389
imp 2387 2390
all 2391
all 2392
spec 197 1320 273
spec 2393 1 2394
spec 2386 1333 2395
spec 2380 2205 2396
= 1264 0
+ 54 1179
+ 54 1263
= 2400 0
+ 393 54
+ 377 2402
+ 363 2403
+ 55 2404
+ 1773 2405
+ 701 2404
= 2407 1332
+ 410 54
+ 393 2409
+ 202 2410
+ 1583 2411
= 2412 1356
+ 55 2411
+ 1781 2414
= 2415 1361
imp 2413 2416
imp 469 2417
+ 872 54
+ 410 2419
+ 374 2420
+ 1593 2421
= 2422 8
+ 55 2421
+ 1790 2424
= 2425 401
imp 2423 2426
imp 469 2427
all 2428
+ 1383 54
+ 872 2430
+ 390 2431
+ 1604 2432
= 2433 8
+ 55 2432
+ 1800 2435
= 2436 220
imp 2434 2437
imp 488 2438
all 2439
all 2440
spec 2028 2404 2029
spec 2441 54 2442
spec 2429 1332 2443
spec 2418 0 2444
mp 469 2445 537
+ 376 2403
= 2447 1331
+ 392 2410
= 2449 1355
+ 51 2410
+ 634 2451
= 2452 1425
imp 2450 2453
imp 540 2454
+ 409 2420
= 2456 8
+ 51 2420
+ 644 2458
= 2459 548
imp 2457 2460
imp 540 2461
all 2462
+ 425 2431
= 2464 8
+ 51 2431
+ 652 2466
= 2467 220
imp 2465 2468
imp 553 2469
all 2470
all 2471
spec 1851 2403 1852
spec 2472 1 2473
spec 2463 1331 2474
spec 2455 8 2475
mp 540 2476 582
+ 375 2402
= 2478 1330
+ 391 2409
= 2480 1354
+ 55 2409
+ 481 2482
= 2483 1471
imp 2481 2484
imp 469 2485
+ 408 2419
= 2487 8
+ 55 2419
+ 491 2489
= 2490 401
imp 2488 2491
imp 469 2492
all 2493
+ 424 2430
= 2495 8
+ 55 2430
+ 501 2497
= 2498 220
imp 2496 2499
imp 488 2500
all 2501
all 2502
spec 1881 2402 1882
spec 2503 54 2504
spec 2494 1330 2505
spec 2486 20 2506
mp 469 2507 537
+ 55 54
+ 541 2509
= 2510 1515
imp 1713 2511
imp 469 2512
= 2510 401
imp 1718 2514
imp 469 2515
all 2516
= 2510 220
imp 1718 2518
imp 488 2519
all 2520
all 2521
+ 541 502
= 2523 220
imp 560 2524
imp 488 2525
all 2526
all 2527
all 2528
spec 518 54 531
spec 2529 54 2530
spec 2522 54 2531
spec 2517 1329 2532
spec 2513 96 2533
mp 469 2534 537
mp 1713 2535 1741
mp 2479 2508 2536
mp 2448 2477 2537
mp 2408 2446 2538
= 1179 2405
= 1263 0
= 2400 1898
imp 2541 2542
imp 1897 2543
= 1283 0
+ 54 1283
= 2546 11
imp 2545 2547
imp 707 2548
all 2549
spec 713 1179 714
spec 2550 1773 2551
spec 2544 2405 2552
mp 1895 2553 1927
+ 51 2404
+ 2555 1990
+ 2404 1989
= 2557 2404
+ 2411 1994
= 2559 2411
+ 51 2411
+ 2561 1997
= 2562 2414
imp 2560 2563
imp 469 2564
+ 2421 2002
= 2566 8
+ 51 2421
+ 2568 2005
= 2569 401
imp 2567 2570
imp 469 2571
all 2572
+ 2432 2012
= 2574 8
+ 51 2432
+ 2576 2015
= 2577 220
imp 2575 2578
imp 488 2579
all 2580
all 2581
+ 2241 54
+ 1383 2583
+ 407 2584
+ 2585 96
= 2586 8
+ 51 2585
+ 2588 502
= 2589 220
imp 2587 2590
imp 488 2591
all 2592
all 2593
all 2594
spec 518 2404 531
spec 2595 1989 2596
spec 2582 54 2597
spec 2573 2404 2598
spec 2565 0 2599
mp 469 2600 537
+ 2403 622
= 2602 2403
+ 2410 631
= 2604 2410
+ 2451 1009
= 2606 2451
imp 2605 2607
imp 540 2608
+ 2420 641
= 2610 8
+ 2458 1017
= 2612 548
imp 2611 2613
imp 540 2614
all 2615
+ 2431 2011
= 2617 8
+ 2466 2047
= 2619 220
imp 2618 2620
imp 553 2621
all 2622
all 2623
+ 2584 96
= 2625 8
+ 51 2584
+ 2627 429
= 2628 220
imp 2626 2629
imp 553 2630
all 2631
all 2632
all 2633
spec 575 2403 576
spec 2634 622 2635
spec 2624 1 2636
spec 2616 2403 2637
spec 2609 8 2638
mp 540 2639 582
+ 2402 378
= 2641 2402
+ 2409 394
= 2643 2409
+ 2482 671
= 2645 2482
imp 2644 2646
imp 373 2647
+ 2419 411
= 2649 8
+ 2489 677
= 2651 401
imp 2650 2652
imp 373 2653
all 2654
+ 2430 1024
= 2656 8
+ 2497 2066
= 2658 220
imp 2657 2659
imp 406 2660
all 2661
all 2662
+ 2583 96
= 2664 8
+ 55 2583
+ 2666 429
= 2667 220
imp 2665 2668
imp 406 2669
all 2670
all 2671
all 2672
spec 445 2402 458
spec 2673 378 2674
spec 2663 54 2675
spec 2655 2402 2676
spec 2648 20 2677
mp 373 2678 464
+ 2509 542
= 2680 2509
imp 373 2681
imp 373 2682
= 2680 401
imp 547 2684
imp 373 2685
all 2686
= 2680 220
imp 547 2688
imp 406 2689
all 2690
all 2691
+ 2509 429
= 2693 220
imp 560 2694
imp 406 2695
all 2696
all 2697
all 2698
spec 445 54 458
spec 2699 1 2700
spec 2692 54 2701
spec 2687 54 2702
spec 2683 96 2703
mp 373 2704 464
mp 373 2705 464
mp 2642 2679 2706
mp 2603 2640 2707
mp 2558 2601 2708
= 603 2555
+ 363 2411
= 1262 2711
+ 2711 0
= 1263 2713
imp 88 2714
imp 2712 2715
= 1282 8
= 1283 11
imp 190 2718
imp 2717 2719
all 2720
= 1303 8
+ 1303 20
= 2723 11
imp 190 2724
imp 2722 2725
all 2726
all 2727
spec 197 603 273
spec 2728 0 2729
spec 2721 2555 2730
spec 2716 1990 2731
= 1262 0
+ 202 2402
+ 363 2734
+ 51 2735
+ 2736 1774
+ 2735 801
= 2738 2404
+ 374 2409
+ 202 2740
+ 2741 1778
= 2742 2411
+ 51 2741
+ 2744 1782
= 2745 2561
imp 2743 2746
imp 540 2747
+ 390 2419
+ 374 2749
+ 2750 1787
= 2751 8
+ 51 2750
+ 2753 1791
= 2754 548
imp 2752 2755
imp 540 2756
all 2757
+ 407 2430
+ 390 2759
+ 2760 1797
= 2761 8
+ 51 2760
+ 2763 1801
= 2764 220
imp 2762 2765
imp 553 2766
all 2767
all 2768
+ 423 2583
+ 407 2770
+ 2771 96
= 2772 8
+ 51 2771
+ 2774 429
= 2775 220
imp 2773 2776
imp 553 2777
all 2778
all 2779
all 2780
spec 575 2735 576
spec 2781 801 2782
spec 2769 1 2783
spec 2758 2404 2784
spec 2748 0 2785
mp 540 2786 582
+ 2734 379
= 2788 2403
+ 2740 395
= 2790 2410
+ 51 2740
+ 2792 399
= 2793 2451
imp 2791 2794
imp 540 2795
+ 2749 412
= 2797 8
+ 51 2749
+ 2799 416
= 2800 548
imp 2798 2801
imp 540 2802
all 2803
+ 2759 1025
= 2805 8
+ 51 2759
+ 2807 1028
= 2808 220
imp 2806 2809
imp 553 2810
all 2811
all 2812
+ 2770 96
= 2814 8
+ 51 2770
+ 2816 429
= 2817 220
imp 2815 2818
imp 553 2819
all 2820
all 2821
all 2822
spec 575 2734 576
spec 2823 379 2824
spec 2813 1 2825
spec 2804 2403 2826
spec 2796 8 2827
mp 540 2828 582
+ 51 2409
+ 2830 482
= 2831 2482
imp 2644 2832
imp 469 2833
+ 51 2419
+ 2835 492
= 2836 401
imp 2650 2837
imp 469 2838
all 2839
+ 51 2430
+ 2841 1067
= 2842 220
imp 2657 2843
imp 488 2844
all 2845
all 2846
+ 51 2583
+ 2848 502
= 2849 220
imp 2665 2850
imp 488 2851
all 2852
all 2853
all 2854
spec 518 2402 531
spec 2855 378 2856
spec 2847 54 2857
spec 2840 2402 2858
spec 2834 20 2859
mp 469 2860 537
mp 2642 2861 2706
mp 2789 2829 2862
mp 2739 2787 2863
= 601 2736
+ 363 2741
= 1188 2866
+ 2866 0
= 1262 2868
imp 596 2869
imp 2867 2870
= 1282 11
imp 1553 2872
imp 1760 2873
all 2874
= 1219 8
+ 1219 20
= 2877 11
imp 190 2878
imp 2876 2879
all 2880
all 2881
spec 197 601 273
spec 2882 20 2883
spec 2875 2736 2884
spec 2871 1774 2885
= 1188 0
= 1902 0
+ 1773 1343
+ 701 1342
= 2890 2735
+ 1583 1352
= 2892 2741
+ 1781 1359
= 2894 2744
imp 2893 2895
imp 540 2896
+ 1593 1370
= 2898 8
+ 1790 1374
= 2900 548
imp 2899 2901
imp 540 2902
all 2903
+ 1604 1386
= 2905 8
+ 1800 1390
= 2907 220
imp 2906 2908
imp 553 2909
all 2910
all 2911
spec 1819 1342 1820
spec 2912 1 2913
spec 2904 2735 2914
spec 2897 0 2915
mp 540 2916 582
+ 376 1341
= 2918 2734
+ 392 1351
= 2920 2740
+ 634 1423
= 2922 2792
imp 2921 2923
imp 540 2924
+ 409 1369
= 2926 8
+ 644 1432
= 2928 548
imp 2927 2929
imp 540 2930
all 2931
+ 425 1385
= 2933 8
+ 652 1441
= 2935 220
imp 2934 2936
imp 553 2937
all 2938
all 2939
spec 1851 1341 1852
spec 2940 1 2941
spec 2932 2734 2942
spec 2925 8 2943
mp 540 2944 582
+ 375 1340
= 2946 2402
+ 391 1350
= 2948 2409
+ 481 1469
= 2950 2830
imp 2949 2951
imp 540 2952
+ 408 1368
= 2954 8
+ 491 1478
= 2956 548
imp 2955 2957
imp 540 2958
all 2959
+ 424 1384
= 2961 8
+ 501 1487
= 2963 220
imp 2962 2964
imp 553 2965
all 2966
all 2967
spec 2079 1340 2080
spec 2968 1 2969
spec 2960 2402 2970
spec 2953 20 2971
mp 540 2972 582
+ 541 1513
= 2974 2509
imp 373 2975
imp 469 2976
= 2974 401
imp 547 2978
imp 469 2979
all 2980
= 2974 220
imp 547 2982
imp 488 2983
all 2984
all 2985
spec 2529 1 2530
spec 2986 54 2987
spec 2981 54 2988
spec 2977 96 2989
mp 469 2990 537
mp 373 2991 464
mp 2947 2973 2992
mp 2919 2945 2993
mp 2891 2917 2994
= 1902 1898
imp 1553 2996
imp 1897 2997
= 446 11
imp 1559 2999
imp 707 3000
all 3001
spec 713 96 714
spec 3002 1773 3003
spec 2998 1343 3004
mp 1895 3005 1927
mp 1549 3006 2199
subst 2888 2889 2736 2995 3007
spec 200 96 273
subst 2887 559 2736 3008 3009
mp 2865 2886 3010
mp 1894 3011 1983
subst 2733 2737 2555 2864 3012
mp 2710 2732 3013
mp 2089 3014 2138
subst 2541 2556 2405 2709 3015
mp 2540 2554 3016
subst 2401 2406 1333 2539 3017
spec 200 1179 273
subst 2398 2399 1333 3018 3019
mp 2374 2397 3020
= 1 1989
spec 1137 1989 1138
= 1 622
spec 1142 622 1143
= 1 378
spec 1147 378 1148
= 1 739
imp 1115 3028
spec 1920 1 1921
spec 3029 1 3030
mp 1145 3031 1151
mp 3026 3027 3032
mp 3024 3025 3033
mp 3022 3023 3034
mp 2373 3021 3035
subst 1328 2206 1333 2372 3036
subst 1328 1333 1319 2204 3037
mp 1325 1326 3038
intro 3039
mp 1281 1323 3040
+ 1271 0
= 3042 1262
imp 3043 83
all 3044
imp 3045 83
+ 1286 0
= 3047 1282
imp 3048 83
all 3049
imp 3050 83
+ 1282 8
= 1292 3052
imp 3053 83
all 3054
imp 3055 83
imp 1257 3056
imp 3051 3057
+ 1564 0
= 3059 1303
imp 3060 83
all 3061
imp 3062 83
+ 1566 0
+ 1303 8
= 3064 3065
imp 3066 83
all 3067
imp 3068 83
imp 92 3069
imp 3063 3070
all 3071
+ 1219 1188
+ 3073 0
= 3074 96
imp 3075 83
all 3076
imp 3077 83
+ 3073 20
+ 3079 0
= 3080 119
imp 3081 83
all 3082
imp 3083 83
imp 92 3084
imp 3078 3085
all 3086
all 3087
spec 128 1318 273
spec 3088 603 3089
spec 3072 96 3090
spec 3058 0 3091
= 1174 1188
imp 3093 83
all 3094
imp 3095 83
= 1189 257
imp 3097 83
all 3098
imp 3099 83
+ 257 8
= 3047 3101
imp 3102 83
all 3103
imp 3104 83
imp 148 3105
imp 3100 3106
+ 257 0
= 3108 1219
imp 3109 83
all 3110
imp 3111 83
+ 1761 0
+ 1219 8
= 3113 3114
imp 3115 83
all 3116
imp 3117 83
imp 92 3118
imp 3112 3119
all 3120
+ 1219 0
= 3122 96
imp 3123 83
all 3124
imp 3125 83
+ 2877 0
= 3127 119
imp 3128 83
all 3129
imp 3130 83
imp 92 3131
imp 3126 3132
all 3133
all 3134
spec 128 130 273
spec 3135 601 3136
spec 3121 155 3137
spec 3107 20 3138
mp 3096 3139 273
= 155 20
imp 613 148
spec 94 155 273
spec 3142 20 3143
refl 20
law 3145
subst 262 20 155 273 3146
mp 3141 3144 3147
mp 291 3140 3148
mp 3046 3092 3149
mp 1251 3150 273
mp 1277 3041 3151
mp 1269 1270 3152
intro 3153
mp 1252 1261 3154
mp 256 273 3155
= 11 111
imp 3157 83
all 3158
imp 3159 83
spec 176 0 273
spec 175 96 3161
= 1189 8
imp 3163 83
all 3164
imp 3165 83
imp 3166 83
= 3108 8
imp 3168 83
all 3169
imp 3170 83
imp 3171 83
= 11 210
imp 3173 83
all 3174
imp 3175 83
imp 3172 3176
spec 187 96 273
spec 3177 0 3178
+ 111 130
+ 3180 8
s 3181
+ 3182 0
= 3183 3181
imp 3184 83
all 3185
imp 3186 83
+ 96 9
+ 3188 0
spec 143 3189 273
+ 130 8
+ 3191 1188
+ 3192 0
= 3193 3181
imp 3194 83
all 3195
imp 3196 83
= 3183 3192
imp 3198 83
all 3199
imp 3200 83
+ 210 601
+ 3202 20
s 3203
+ 3204 0
+ 603 257
= 3205 3206
imp 3207 83
all 3208
imp 3209 83
+ 3206 0
= 3211 8
imp 3212 83
all 3213
imp 3214 83
= 3205 8
imp 3216 83
all 3217
imp 3218 83
imp 3215 3219
imp 3210 3220
+ 209 1188
+ 3222 96
s 3223
+ 3224 0
= 3225 20
imp 3226 83
all 3227
imp 3228 83
= 3225 8
imp 3230 83
all 3231
imp 3232 83
imp 92 3233
imp 3229 3234
all 3235
+ 10 601
s 3189
spec 109 3238 273
spec 3236 3237 3239
spec 3221 3189 3240
+ 3238 1
= 3242 3237
spec 3199 1 273
+ 3182 1
= 3245 0
+ 55 1551
= 0 3192
= 3192 0
+ 357 1583
+ 55 3250
+ 51 1748
+ 3251 3252
+ 3250 1748
= 3254 1551
+ 377 1593
+ 202 1592
+ 3256 3257
+ 377 1367
= 3258 3259
+ 55 3256
+ 51 3257
+ 3261 3262
+ 55 3259
= 3263 3264
imp 3260 3265
imp 373 3266
+ 393 1604
+ 374 1603
+ 3268 3269
= 3270 8
+ 55 3268
+ 51 3269
+ 3272 3273
= 3274 401
imp 3271 3275
imp 373 3276
all 3277
+ 410 1809
+ 390 1617
+ 3279 3280
= 3281 8
+ 55 3279
+ 51 3280
+ 3283 3284
= 3285 220
imp 3282 3286
imp 406 3287
all 3288
all 3289
v n8
* 1 3291
+ 3292 54
+ 1398 3293
+ 423 3294
+ 872 3295
+ 3296 96
= 3297 8
+ 55 3296
+ 3299 429
= 3300 220
imp 3298 3301
imp 406 3302
all 3303
all 3304
all 3305
spec 445 3250 458
spec 3306 1748 3307
spec 3290 54 3308
spec 3278 1551 3309
spec 3267 0 3310
mp 373 3311 464
+ 1583 1582
= 3313 1349
+ 1593 1592
= 3315 1367
+ 1597 1596
= 3317 1373
imp 3316 3318
imp 373 3319
+ 1604 1603
= 3321 8
+ 1608 1607
= 3323 401
imp 3322 3324
imp 373 3325
all 3326
+ 1809 1617
= 3328 8
+ 55 1809
+ 3330 1620
= 3331 220
imp 3329 3332
imp 406 3333
all 3334
all 3335
+ 3295 96
= 3337 8
+ 55 3295
+ 3339 429
= 3340 220
imp 3338 3341
imp 406 3342
all 3343
all 3344
all 3345
spec 445 1583 458
spec 3346 1582 3347
spec 3336 54 3348
spec 3327 1349 3349
spec 3320 8 3350
mp 373 3351 464
+ 392 853
= 3353 1348
+ 409 862
= 3355 1366
+ 644 865
= 3357 1431
imp 3356 3358
imp 540 3359
+ 425 873
= 3361 8
+ 652 876
= 3363 548
imp 3362 3364
imp 540 3365
all 3366
+ 1808 1616
= 3368 8
+ 1844 1659
= 3370 220
imp 3369 3371
imp 553 3372
all 3373
all 3374
+ 3294 96
= 3376 8
+ 51 3294
+ 3378 429
= 3379 220
imp 3377 3380
imp 553 3381
all 3382
all 3383
all 3384
spec 575 392 576
spec 3385 853 3386
spec 3375 1 3387
spec 3367 1348 3388
spec 3360 20 3389
mp 540 3390 582
= 1681 1365
+ 491 900
= 3393 1477
imp 3392 3394
imp 469 3395
+ 501 907
= 3397 401
imp 1689 3398
imp 469 3399
all 3400
+ 1615 1615
= 3402 8
+ 1874 1698
= 3404 220
imp 3403 3405
imp 488 3406
all 3407
all 3408
+ 3293 96
= 3410 8
+ 51 3293
+ 3412 502
= 3413 220
imp 3411 3414
imp 488 3415
all 3416
all 3417
all 3418
spec 518 391 531
spec 3419 391 3420
spec 3409 54 3421
spec 3401 1347 3422
spec 3396 96 3423
mp 469 3424 537
spec 1717 111 1730
mp 540 3426 582
mp 1713 3427 1741
mp 1676 3425 3428
mp 3354 3391 3429
mp 3314 3352 3430
mp 3255 3312 3431
= 601 3252
= 10 3251
+ 357 3256
= 3191 3435
+ 3435 0
= 3192 3437
imp 2887 3438
imp 3436 3439
= 603 8
= 257 0
= 3206 11
imp 3442 3443
imp 3441 3444
all 3445
= 1262 8
+ 1262 20
= 3448 11
imp 190 3449
imp 3447 3450
all 3451
all 3452
spec 197 10 273
spec 3453 601 3454
spec 3446 3251 3455
spec 3440 3252 3456
= 3191 0
+ 51 3250
+ 363 1994
+ 55 3460
+ 3459 3461
+ 3250 3460
= 3463 3250
+ 202 2002
+ 3256 3465
= 3466 3256
+ 51 3256
+ 55 3465
+ 3468 3469
= 3470 3261
imp 3467 3471
imp 469 3472
+ 374 2012
+ 3268 3474
= 3475 8
+ 51 3268
+ 55 3474
+ 3477 3478
= 3479 401
imp 3476 3480
imp 469 3481
all 3482
+ 1398 1
+ 423 3484
+ 407 3485
+ 390 3486
+ 3279 3487
= 3488 8
+ 51 3279
+ 55 3487
+ 3490 3491
= 3492 220
imp 3489 3493
imp 488 3494
all 3495
all 3496
+ 51 3296
+ 3498 502
= 3499 220
imp 3298 3500
imp 488 3501
all 3502
all 3503
all 3504
spec 518 3250 531
spec 3505 3460 3506
spec 3497 54 3507
spec 3483 3250 3508
spec 3473 0 3509
mp 469 3510 537
= 2003 1593
+ 1597 2222
= 3513 1597
imp 3512 3514
imp 373 3515
+ 1608 2234
= 3517 401
imp 2014 3518
imp 373 3519
all 3520
+ 1809 3486
= 3522 8
+ 51 3486
+ 3330 3524
= 3525 220
imp 3523 3526
imp 406 3527
all 3528
all 3529
spec 3346 1994 3347
spec 3530 54 3531
spec 3521 1583 3532
spec 3516 8 3533
mp 373 3534 464
= 642 409
= 2040 644
imp 3536 3537
imp 540 3538
= 2048 548
imp 2046 3540
imp 540 3541
all 3542
+ 1808 3485
= 3544 8
+ 51 3485
+ 1844 3546
= 3547 220
imp 3545 3548
imp 553 3549
all 3550
all 3551
spec 3385 631 3386
spec 3552 1 3553
spec 3543 392 3554
spec 3539 20 3555
mp 540 3556 582
= 489 408
= 678 491
imp 3558 3559
imp 540 3560
= 2067 548
imp 1867 3562
imp 540 3563
all 3564
+ 1615 3484
= 3566 8
+ 51 3484
+ 1874 3568
= 3569 220
imp 3567 3570
imp 553 3571
all 3572
all 3573
+ 3412 429
= 3575 220
imp 3411 3576
imp 553 3577
all 3578
all 3579
all 3580
spec 575 391 576
spec 3581 394 3582
spec 3574 1 3583
spec 3565 391 3584
spec 3561 96 3585
mp 540 3586 582
spec 546 111 580
mp 540 3588 582
mp 373 3589 464
mp 1858 3587 3590
mp 2035 3557 3591
mp 1996 3535 3592
mp 3464 3511 3593
= 0 3461
= 9 3459
+ 363 3256
= 130 3597
+ 3597 0
= 3191 3599
imp 88 3600
imp 3598 3601
= 1194 11
imp 190 3603
imp 1754 3604
all 3605
all 3606
spec 197 9 273
spec 3607 0 3608
spec 607 3459 3609
spec 3602 3461 3610
= 708 0
+ 51 1896
+ 51 2096
+ 3613 3614
+ 1896 2096
= 3616 3250
+ 202 1593
+ 377 2002
+ 3618 3619
= 3620 3256
+ 51 3618
+ 51 3619
+ 3622 3623
= 3624 3468
imp 3621 3625
imp 540 3626
+ 374 1604
+ 393 2012
+ 3628 3629
= 3630 8
+ 51 3628
+ 51 3629
+ 3632 3633
= 3634 548
imp 3631 3635
imp 540 3636
all 3637
+ 390 1809
+ 410 3486
+ 3639 3640
= 3641 8
+ 51 3639
+ 51 3640
+ 3643 3644
= 3645 220
imp 3642 3646
imp 553 3647
all 3648
all 3649
+ 407 3295
+ 3651 96
= 3652 8
+ 51 3651
+ 3654 429
= 3655 220
imp 3653 3656
imp 553 3657
all 3658
all 3659
all 3660
spec 575 1896 576
spec 3661 2096 3662
spec 3650 1 3663
spec 3638 3250 3664
spec 3627 0 3665
mp 540 3666 582
= 2006 1597
imp 3512 3668
imp 469 3669
= 2016 401
imp 2014 3671
imp 469 3672
all 3673
+ 55 3486
+ 1812 3675
= 3676 220
imp 3523 3677
imp 488 3678
all 3679
all 3680
+ 51 3295
+ 3682 502
= 3683 220
imp 3338 3684
imp 488 3685
all 3686
all 3687
all 3688
spec 518 1583 531
spec 3689 1994 3690
spec 3681 54 3691
spec 3674 1583 3692
spec 3670 8 3693
mp 469 3694 537
mp 1996 3695 3592
mp 3617 3667 3696
= 8 3614
= 54 3613
+ 363 3618
= 54 3700
+ 3700 0
= 708 3702
imp 190 3703
imp 3701 3704
= 559 11
imp 596 3706
imp 707 3707
all 3708
spec 713 8 714
spec 3709 3613 3710
spec 3705 3614 3711
spec 722 1896 724
= 54 1583
spec 728 1583 734
= 54 392
spec 738 392 744
= 54 391
spec 1916 391 1922
= 54 1917
imp 719 3720
+ 423 0
= 8 3722
imp 88 3723
all 3724
spec 207 111 273
spec 3725 54 3726
spec 3721 54 3727
mp 736 3728 747
mp 3718 3719 3729
mp 3716 3717 3730
mp 3714 3715 3731
mp 1897 3713 3732
mp 3699 3712 3733
+ 363 3619
= 0 3735
= 3735 0
+ 1 2096
+ 1 3619
= 3739 5
= 3619 0
+ 20 2002
= 3742 28
= 2002 0
+ 1 641
= 3745 5
= 641 0
+ 1 411
= 3748 5
= 411 0
= 411 2
spec 52 111 273
refl 394
law 3753
subst 3751 390 1 3752 3754
subst 3750 539 1 762 3755
refl 2107
law 3757
subst 3749 394 1 3756 3758
+ 0 411
= 641 3760
refl 631
law 3762
subst 3761 374 1 1947 3763
subst 3747 2107 539 3759 3764
subst 3747 539 1 762 3765
refl 2104
law 3767
subst 3746 631 1 3766 3768
+ 0 641
= 2002 3770
refl 1994
law 3772
subst 3771 202 1 768 3773
subst 3744 2104 539 3769 3774
subst 3744 539 1 762 3775
refl 2100
law 3777
subst 3743 1994 1 3776 3778
+ 0 2002
= 3619 3780
refl 2096
law 3782
subst 3781 357 8 819 3783
subst 3741 2100 302 3779 3784
subst 3741 302 8 811 3785
refl 3738
law 3787
subst 3740 2096 8 3786 3788
+ 0 3619
= 3735 3790
refl 3614
law 3792
subst 3791 51 1 830 3793
subst 3737 3738 804 3789 3794
subst 3737 804 8 805 3795
subst 3736 3614 8 3796 3793
mp 3698 3734 3797
subst 3612 3615 3459 3697 3798
spec 200 8 273
subst 1755 614 3459 3799 3800
mp 3596 3611 3801
+ 357 3465
= 0 3803
= 3803 0
+ 0 3460
+ 8 3465
= 3807 11
= 3465 0
+ 1 1994
+ 1 2002
= 3811 5
refl 3810
law 3813
subst 3812 1994 1 3776 3814
= 3465 3780
refl 3460
law 3817
subst 3816 363 1 778 3818
subst 3809 3810 539 3815 3819
subst 3809 539 1 762 3820
refl 3806
law 3822
subst 3808 3460 1 3821 3823
+ 0 3465
= 3803 3825
refl 3461
law 3827
subst 3826 55 0 789 3828
subst 3805 3806 2 3824 3829
subst 3805 2 0 756 3830
subst 3804 3461 0 3831 3828
mp 3595 3802 3832
subst 3458 3462 3251 3594 3833
mp 3434 3457 3834
+ 51 1929
+ 3613 3836
+ 1896 1929
= 3838 1748
+ 202 1787
+ 3618 3840
= 3841 3257
+ 51 3840
+ 3622 3843
= 3844 3262
imp 3842 3845
imp 540 3846
+ 374 1797
+ 3628 3848
= 3849 8
+ 51 3848
+ 3632 3851
= 3852 548
imp 3850 3853
imp 540 3854
all 3855
+ 1383 3484
+ 407 3857
+ 390 3858
+ 3639 3859
= 3860 8
+ 51 3859
+ 3643 3862
= 3863 220
imp 3861 3864
imp 553 3865
all 3866
all 3867
spec 3661 1929 3662
spec 3868 1 3869
spec 3856 1748 3870
spec 3847 0 3871
mp 540 3872 582
= 1788 1592
= 1792 1596
imp 3874 3875
imp 540 3876
= 1802 548
imp 1799 3878
imp 540 3879
all 3880
+ 1809 3858
= 3882 8
+ 51 3858
+ 1812 3884
= 3885 220
imp 3883 3886
imp 553 3887
all 3888
all 3889
+ 3682 429
= 3891 220
imp 3338 3892
imp 553 3893
all 3894
all 3895
all 3896
spec 575 1583 576
spec 3897 1778 3898
spec 3890 1 3899
spec 3881 1582 3900
spec 3877 8 3901
mp 540 3902 582
= 413 862
= 961 865
imp 3904 3905
imp 540 3906
= 1836 548
imp 1835 3908
imp 540 3909
all 3910
+ 1808 3857
= 3912 8
+ 51 3857
+ 1844 3914
= 3915 220
imp 3913 3916
imp 553 3917
all 3918
all 3919
spec 3385 395 3386
spec 3920 1 3921
spec 3911 853 3922
spec 3907 20 3923
mp 540 3924 582
= 493 900
imp 3558 3926
imp 469 3927
= 1868 401
imp 1867 3929
imp 469 3930
all 3931
+ 55 3484
+ 1874 3933
= 3934 220
imp 3567 3935
imp 488 3936
all 3937
all 3938
spec 3419 394 3420
spec 3939 54 3940
spec 3932 391 3941
spec 3928 96 3942
mp 469 3943 537
mp 1858 3944 3590
mp 1826 3925 3945
mp 1780 3903 3946
mp 3839 3873 3947
= 96 3836
= 1902 3702
imp 1553 3950
imp 3701 3951
spec 3002 3613 3003
spec 3952 3836 3953
mp 3699 3954 3733
+ 363 3840
= 0 3956
= 3956 0
+ 1 1929
+ 1 3840
= 3960 5
= 3840 0
+ 1 1787
= 3963 5
= 1787 0
+ 1 412
= 3966 5
= 412 0
+ 111 411
= 3969 112
refl 1943
law 3971
subst 3970 394 1 3756 3972
= 412 3760
refl 395
law 3975
subst 3974 393 96 2164 3976
subst 3968 1943 314 3973 3977
subst 3968 314 96 2162 3978
refl 1938
law 3980
subst 3967 395 96 3979 3981
+ 0 412
= 1787 3983
refl 1778
law 3985
subst 3984 202 1 768 3986
subst 3965 1938 1095 3982 3987
subst 3965 1095 96 2148 3988
refl 1935
law 3990
subst 3964 1778 96 3989 3991
+ 0 1787
= 3840 3993
refl 1929
law 3995
subst 3994 363 1 778 3996
subst 3962 1935 1095 3992 3997
subst 3962 1095 96 2148 3998
refl 3959
law 4000
subst 3961 1929 96 3999 4001
+ 0 3840
= 3956 4003
refl 3836
law 4005
subst 4004 51 1 830 4006
subst 3958 3959 1095 4002 4007
subst 3958 1095 96 2148 4008
subst 3957 3836 96 4009 4006
mp 3949 3955 4010
subst 2888 3837 3252 3948 4011
subst 2887 559 3252 4012 3009
mp 3433 3835 4013
subst 3249 3253 3247 3432 4014
refl 3237
law 4016
subst 3248 3237 3247 4015 4017
+ 51 3460
+ 3247 4019
+ 1551 3460
= 4021 1551
+ 3259 3465
= 4023 3259
+ 51 3465
+ 3264 4025
= 4026 3264
imp 4024 4027
imp 373 4028
+ 393 1382
+ 4030 3474
= 4031 8
+ 55 4030
+ 51 3474
+ 4033 4034
= 4035 401
imp 4032 4036
imp 373 4037
all 4038
+ 410 1401
+ 4040 3487
= 4041 8
+ 55 4040
+ 51 3487
+ 4043 4044
= 4045 220
imp 4042 4046
imp 406 4047
all 4048
all 4049
+ 3292 1329
+ 2241 4051
+ 423 4052
+ 872 4053
+ 4054 96
= 4055 8
+ 55 4054
+ 4057 429
= 4058 220
imp 4056 4059
imp 406 4060
all 4061
all 4062
all 4063
spec 445 1551 458
spec 4064 3460 4065
spec 4050 54 4066
spec 4039 1551 4067
spec 4029 0 4068
mp 373 4069 464
+ 1349 1994
= 4071 1349
+ 1367 2002
= 4073 1367
+ 1373 2222
= 4075 1373
imp 4074 4076
imp 373 4077
+ 1382 2012
= 4079 8
+ 1389 2234
= 4081 401
imp 4080 4082
imp 373 4083
all 4084
+ 1401 3486
= 4086 8
+ 1404 3524
= 4088 220
imp 4087 4089
imp 406 4090
all 4091
all 4092
+ 4053 96
= 4094 8
+ 55 4053
+ 4096 429
= 4097 220
imp 4095 4098
imp 406 4099
all 4100
all 4101
all 4102
spec 445 1349 458
spec 4103 1994 4104
spec 4093 54 4105
spec 4085 1349 4106
spec 4078 8 4107
mp 373 4108 464
+ 1348 631
= 4110 1348
+ 1366 641
= 4112 1366
+ 1431 1017
= 4114 1431
imp 4113 4115
imp 540 4116
+ 1381 2011
= 4118 8
+ 1440 2047
= 4120 548
imp 4119 4121
imp 540 4122
all 4123
+ 1400 3485
= 4125 8
+ 1450 3546
= 4127 220
imp 4126 4128
imp 553 4129
all 4130
all 4131
+ 4052 96
= 4133 8
+ 51 4052
+ 4135 429
= 4136 220
imp 4134 4137
imp 553 4138
all 4139
all 4140
all 4141
spec 575 1348 576
spec 4142 631 4143
spec 4132 1 4144
spec 4124 1348 4145
spec 4117 20 4146
mp 540 4147 582
+ 1347 394
= 4149 1347
+ 1365 411
= 4151 1365
+ 1477 677
= 4153 1477
imp 4152 4154
imp 373 4155
+ 1380 1024
= 4157 8
+ 1486 2066
= 4159 401
imp 4158 4160
imp 373 4161
all 4162
+ 1399 3484
= 4164 8
+ 1496 3568
= 4166 220
imp 4165 4167
imp 406 4168
all 4169
all 4170
+ 4051 96
= 4172 8
+ 55 4051
+ 4174 429
= 4175 220
imp 4173 4176
imp 406 4177
all 4178
all 4179
all 4180
spec 445 1347 458
spec 4181 394 4182
spec 4171 54 4183
spec 4163 1347 4184
spec 4156 96 4185
mp 373 4186 464
+ 1512 542
= 4188 1512
imp 1511 4189
imp 540 4190
= 4188 548
imp 1519 4192
imp 540 4193
all 4194
= 4188 220
imp 1519 4196
imp 553 4197
all 4198
all 4199
+ 1512 429
= 4201 220
imp 1530 4202
imp 553 4203
all 4204
all 4205
all 4206
spec 575 1329 576
spec 4207 1 4208
spec 4200 1 4209
spec 4195 1329 4210
spec 4191 111 4211
mp 540 4212 582
mp 1511 4213 1544
mp 4150 4187 4214
mp 4111 4148 4215
mp 4072 4109 4216
mp 4022 4070 4217
= 1 4019
= 3238 3247
+ 357 3259
= 3182 4221
+ 4221 0
= 3245 4223
imp 1115 4224
imp 4222 4225
= 3204 8
+ 3204 1
= 4228 11
imp 1115 4229
imp 4227 4230
all 4231
= 3224 8
+ 3224 20
= 4234 11
imp 190 4235
imp 4233 4236
all 4237
all 4238
spec 197 3238 273
spec 4239 1 4240
spec 4232 3247 4241
spec 4226 4019 4242
= 3182 0
+ 54 3189
+ 54 3181
= 4246 0
+ 357 1582
+ 55 4248
+ 3613 4249
+ 1896 4248
= 4251 1551
+ 377 1592
+ 3618 4253
= 4254 3259
+ 55 4253
+ 3622 4256
= 4257 3264
imp 4255 4258
imp 469 4259
+ 393 1603
+ 3628 4261
= 4262 8
+ 55 4261
+ 3632 4264
= 4265 401
imp 4263 4266
imp 469 4267
all 4268
+ 410 1617
+ 3639 4270
= 4271 8
+ 55 4270
+ 3643 4273
= 4274 220
imp 4272 4275
imp 488 4276
all 4277
all 4278
+ 3654 502
= 4280 220
imp 3653 4281
imp 488 4282
all 4283
all 4284
all 4285
spec 518 1896 531
spec 4286 4248 4287
spec 4279 54 4288
spec 4269 1551 4289
spec 4260 0 4290
mp 469 4291 537
+ 55 1592
+ 1790 4293
= 4294 1373
imp 3316 4295
imp 469 4296
+ 55 1603
+ 1800 4298
= 4299 401
imp 3322 4300
imp 469 4301
all 4302
+ 55 1617
+ 1812 4304
= 4305 220
imp 3329 4306
imp 488 4307
all 4308
all 4309
spec 3689 1582 3690
spec 4310 54 4311
spec 4303 1349 4312
spec 4297 8 4313
mp 469 4314 537
mp 3314 4315 3430
mp 4252 4292 4316
= 3189 4249
= 3181 0
= 4246 3702
imp 4319 4320
imp 3701 4321
= 3203 0
+ 54 3203
= 4324 11
imp 4323 4325
imp 707 4326
all 4327
spec 713 3189 714
spec 4328 3613 4329
spec 4322 4249 4330
mp 3699 4331 3733
+ 51 4248
+ 4333 3461
+ 4248 3460
= 4335 4248
+ 4253 3465
= 4337 4253
+ 51 4253
+ 4339 3469
= 4340 4256
imp 4338 4341
imp 469 4342
+ 4261 3474
= 4344 8
+ 51 4261
+ 4346 3478
= 4347 401
imp 4345 4348
imp 469 4349
all 4350
+ 4270 3487
= 4352 8
+ 51 4270
+ 4354 3491
= 4355 220
imp 4353 4356
imp 488 4357
all 4358
all 4359
+ 2241 3293
+ 423 4361
+ 872 4362
+ 4363 96
= 4364 8
+ 51 4363
+ 4366 502
= 4367 220
imp 4365 4368
imp 488 4369
all 4370
all 4371
all 4372
spec 518 4248 531
spec 4373 3460 4374
spec 4360 54 4375
spec 4351 4248 4376
spec 4343 0 4377
mp 469 4378 537
+ 1582 1994
= 4380 1582
+ 1592 2002
= 4382 1592
+ 4293 2222
= 4384 4293
imp 4383 4385
imp 373 4386
+ 1603 2012
= 4388 8
+ 4298 2234
= 4390 401
imp 4389 4391
imp 373 4392
all 4393
+ 1617 3486
= 4395 8
+ 4304 3524
= 4397 220
imp 4396 4398
imp 406 4399
all 4400
all 4401
+ 4362 96
= 4403 8
+ 55 4362
+ 4405 429
= 4406 220
imp 4404 4407
imp 406 4408
all 4409
all 4410
all 4411
spec 445 1582 458
spec 4412 1994 4413
spec 4402 54 4414
spec 4394 1582 4415
spec 4387 8 4416
mp 373 4417 464
= 854 853
= 863 862
+ 865 1017
= 4421 865
imp 4420 4422
imp 540 4423
+ 873 2011
= 4425 8
+ 876 2047
= 4427 548
imp 4426 4428
imp 540 4429
all 4430
+ 1616 3485
= 4432 8
+ 1659 3546
= 4434 220
imp 4433 4435
imp 553 4436
all 4437
all 4438
+ 4361 96
= 4440 8
+ 51 4361
+ 4442 429
= 4443 220
imp 4441 4444
imp 553 4445
all 4446
all 4447
all 4448
spec 575 853 576
spec 4449 631 4450
spec 4439 1 4451
spec 4431 853 4452
spec 4424 20 4453
mp 540 4454 582
= 901 900
imp 3558 4456
imp 373 4457
+ 907 2066
= 4459 401
imp 1867 4460
imp 373 4461
all 4462
+ 1698 3568
= 4464 220
imp 3567 4465
imp 406 4466
all 4467
all 4468
+ 55 3293
+ 4470 429
= 4471 220
imp 3411 4472
imp 406 4473
all 4474
all 4475
all 4476
spec 445 391 458
spec 4477 394 4478
spec 4469 54 4479
spec 4463 391 4480
spec 4458 96 4481
mp 373 4482 464
mp 1858 4483 3590
mp 4419 4455 4484
mp 4381 4418 4485
mp 4336 4379 4486
= 3188 4333
+ 363 4253
= 3180 4489
+ 4489 0
= 3181 4491
imp 88 4492
imp 4490 4493
= 3202 8
= 3203 11
imp 190 4496
imp 4495 4497
all 4498
= 3222 8
+ 3222 20
= 4501 11
imp 190 4502
imp 4500 4503
all 4504
all 4505
spec 197 3188 273
spec 4506 0 4507
spec 4499 4333 4508
spec 4494 3461 4509
= 3180 0
+ 3836 3459
+ 1929 3250
= 4513 4248
+ 3840 3256
= 4515 4253
+ 3843 3468
= 4517 4339
imp 4516 4518
imp 540 4519
+ 3848 3268
= 4521 8
+ 3851 3477
= 4523 548
imp 4522 4524
imp 540 4525
all 4526
+ 3859 3279
= 4528 8
+ 3862 3490
= 4530 220
imp 4529 4531
imp 553 4532
all 4533
all 4534
+ 3292 1
+ 2241 4536
+ 423 4537
+ 407 4538
+ 4539 96
= 4540 8
+ 51 4539
+ 4542 429
= 4543 220
imp 4541 4544
imp 553 4545
all 4546
all 4547
all 4548
spec 575 1929 576
spec 4549 3250 4550
spec 4535 1 4551
spec 4527 4248 4552
spec 4520 0 4553
mp 540 4554 582
+ 1778 1583
= 4556 1582
+ 1787 1593
= 4558 1592
+ 1791 1597
= 4560 4293
imp 4559 4561
imp 469 4562
+ 1797 1604
= 4564 8
+ 1801 1608
= 4566 401
imp 4565 4567
imp 469 4568
all 4569
+ 3858 1809
= 4571 8
+ 3884 3330
= 4573 220
imp 4572 4574
imp 488 4575
all 4576
all 4577
+ 4538 96
= 4579 8
+ 51 4538
+ 4581 502
= 4582 220
imp 4580 4583
imp 488 4584
all 4585
all 4586
all 4587
spec 518 1778 531
spec 4588 1583 4589
spec 4578 54 4590
spec 4570 1582 4591
spec 4563 8 4592
mp 469 4593 537
+ 395 392
= 4595 853
+ 412 409
= 4597 862
+ 416 644
= 4599 865
imp 4598 4600
imp 540 4601
+ 1025 425
= 4603 8
+ 1028 652
= 4605 548
imp 4604 4606
imp 540 4607
all 4608
+ 3857 1808
= 4610 8
+ 3914 1844
= 4612 220
imp 4611 4613
imp 553 4614
all 4615
all 4616
+ 4537 96
= 4618 8
+ 51 4537
+ 4620 429
= 4621 220
imp 4619 4622
imp 553 4623
all 4624
all 4625
all 4626
spec 575 395 576
spec 4627 392 4628
spec 4617 1 4629
spec 4609 853 4630
spec 4602 20 4631
mp 540 4632 582
+ 394 391
= 4634 391
+ 411 408
= 4636 408
+ 492 491
= 4638 900
imp 4637 4639
imp 373 4640
+ 1024 424
= 4642 8
+ 1067 501
= 4644 401
imp 4643 4645
imp 373 4646
all 4647
+ 3484 1615
= 4649 8
+ 3933 1874
= 4651 220
imp 4650 4652
imp 406 4653
all 4654
all 4655
+ 4536 96
= 4657 8
+ 55 4536
+ 4659 429
= 4660 220
imp 4658 4661
imp 406 4662
all 4663
all 4664
all 4665
spec 445 394 458
spec 4666 391 4667
spec 4656 54 4668
spec 4648 391 4669
spec 4641 96 4670
mp 373 4671 464
+ 542 541
= 4673 541
imp 469 4674
imp 540 4675
= 468 8
= 4673 548
imp 4677 4678
imp 540 4679
all 4680
= 4673 220
imp 4677 4682
imp 553 4683
all 4684
all 4685
spec 1103 54 1104
spec 4686 1 4687
spec 4681 54 4688
spec 4676 111 4689
mp 540 4690 582
mp 469 4691 537
mp 4635 4672 4692
mp 4596 4633 4693
mp 4557 4594 4694
mp 4514 4555 4695
= 111 3956
+ 3956 0
= 3180 4698
imp 1755 4699
imp 4697 4700
= 210 8
= 3202 11
imp 1771 4703
imp 4702 4704
all 4705
= 209 8
+ 209 20
= 4708 11
imp 190 4709
imp 4707 4710
all 4711
all 4712
spec 197 96 273
spec 4713 9 4714
spec 4706 3836 4715
spec 4701 3459 4716
mp 3949 4717 4010
mp 3596 4718 3801
subst 4511 4512 4333 4696 4719
mp 4488 4510 4720
mp 3595 4721 3832
subst 4319 4334 4249 4487 4722
mp 4318 4332 4723
subst 4247 4250 3247 4317 4724
spec 200 3189 273
subst 4244 4245 3247 4725 4726
mp 4220 4243 4727
= 1 3460
spec 1137 3460 1138
= 1 1994
spec 1142 1994 1143
= 1 631
spec 1147 631 1148
= 1 394
spec 3029 394 3030
= 1 1917
imp 1115 4737
spec 3725 1 3726
spec 4738 1 4739
mp 1145 4740 1151
mp 4735 4736 4741
mp 4733 4734 4742
mp 4731 4732 4743
mp 4729 4730 4744
mp 4219 4728 4745
subst 3246 4020 3247 4218 4746
subst 3246 3247 3237 4018 4747
mp 3243 3244 4748
intro 4749
mp 3201 3241 4750
+ 3191 0
= 4752 3180
imp 4753 83
all 4754
imp 4755 83
= 1179 3202
imp 4757 83
all 4758
imp 4759 83
+ 3202 8
= 3211 4761
imp 4762 83
all 4763
imp 4764 83
imp 3171 4765
imp 4760 4766
+ 1262 0
= 4768 3222
imp 4769 83
all 4770
imp 4771 83
+ 3448 0
+ 3222 8
= 4773 4774
imp 4775 83
all 4776
imp 4777 83
imp 92 4778
imp 4772 4779
all 4780
+ 1282 0
= 4782 96
imp 4783 83
all 4784
imp 4785 83
+ 1283 0
= 4787 119
imp 4788 83
all 4789
imp 4790 83
imp 92 4791
imp 4786 4792
all 4793
all 4794
spec 128 10 273
spec 4795 3188 4796
spec 4781 601 4797
spec 4767 0 4798
= 11 130
imp 4800 83
all 4801
imp 4802 83
= 1174 210
imp 4804 83
all 4805
imp 4806 83
+ 210 8
= 1179 4808
imp 4809 83
all 4810
imp 4811 83
imp 92 4812
imp 4807 4813
= 1189 209
imp 4815 83
all 4816
imp 4817 83
+ 209 8
= 1195 4819
imp 4820 83
all 4821
imp 4822 83
imp 92 4823
imp 4818 4824
all 4825
= 3108 96
imp 4827 83
all 4828
imp 4829 83
= 3113 119
imp 4831 83
all 4832
imp 4833 83
imp 92 4834
imp 4830 4835
all 4836
all 4837
spec 128 9 273
spec 4838 96 4839
spec 4826 0 4840
spec 4814 9 4841
= 9 96
= 1174 8
imp 4844 83
all 4845
imp 4846 83
imp 1755 4847
spec 94 9 273
spec 4848 96 4849
refl 96
law 4851
subst 1237 96 9 273 4852
mp 4843 4850 4853
mp 1227 4842 4854
spec 94 0 273
spec 93 9 4856
mp 243 4857 273
mp 4803 4855 4858
mp 4756 4799 4859
mp 3166 4860 273
mp 3197 4751 4861
mp 3187 3190 4862
intro 4863
mp 3167 3179 4864
mp 3160 3162 4865
imp 256 83
spec 187 0 273
spec 186 96 4868
+ 3191 111
s 4870
+ 4871 0
= 4872 4870
imp 4873 83
all 4874
imp 4875 83
+ 10 96
spec 143 4877 273
+ 3180 9
+ 4879 0
= 4880 4870
imp 4881 83
all 4882
imp 4883 83
= 4872 4879
imp 4885 83
all 4886
imp 4887 83
+ 603 210
s 4889
+ 4890 0
+ 3202 130
= 4891 4892
imp 4893 83
all 4894
imp 4895 83
+ 4892 0
= 4897 8
imp 4898 83
all 4899
imp 4900 83
= 4891 8
imp 4902 83
all 4903
imp 4904 83
imp 4901 4905
imp 4896 4906
+ 1262 209
s 4908
+ 4909 0
= 4910 20
imp 4911 83
all 4912
imp 4913 83
= 4910 8
imp 4915 83
all 4916
imp 4917 83
imp 92 4918
imp 4914 4919
all 4920
+ 3188 155
s 4877
spec 109 4923 273
spec 4921 4922 4924
spec 4907 4877 4925
+ 4923 1
= 4927 4922
spec 4886 1 273
+ 4871 1
= 4930 0
= 0 4879
= 4879 0
+ 55 1896
+ 4333 4934
+ 4248 1896
= 4936 1551
+ 4253 3618
= 4938 3259
+ 55 3618
+ 4339 4940
= 4941 3264
imp 4939 4942
imp 469 4943
+ 4261 3628
= 4945 8
+ 55 3628
+ 4346 4947
= 4948 401
imp 4946 4949
imp 469 4950
all 4951
+ 4270 3639
= 4953 8
+ 55 3639
+ 4354 4955
= 4956 220
imp 4954 4957
imp 488 4958
all 4959
all 4960
spec 4373 1896 4374
spec 4961 54 4962
spec 4952 1551 4963
spec 4944 0 4964
mp 469 4965 537
= 1594 1367
+ 4293 1790
= 4968 1373
imp 4967 4969
imp 373 4970
+ 4298 1800
= 4972 401
imp 1606 4973
imp 373 4974
all 4975
+ 1617 1809
= 4977 8
+ 4304 1812
= 4979 220
imp 4978 4980
imp 406 4981
all 4982
all 4983
spec 4412 1583 4413
spec 4984 54 4985
spec 4976 1349 4986
spec 4971 8 4987
mp 373 4988 464
= 1642 1366
= 1644 1431
imp 4990 4991
imp 540 4992
= 1651 548
imp 1650 4994
imp 540 4995
all 4996
+ 1616 1808
= 4998 8
+ 1659 1844
= 5000 220
imp 4999 5001
imp 553 5002
all 5003
all 5004
spec 4449 392 4450
spec 5005 1 5006
spec 4997 1348 5007
spec 4993 20 5008
mp 540 5009 582
= 1683 1477
imp 3392 5011
imp 373 5012
= 1690 401
imp 1689 5014
imp 373 5015
all 5016
+ 1698 1874
= 5018 220
imp 3403 5019
imp 406 5020
all 5021
all 5022
spec 4477 391 4478
spec 5023 54 5024
spec 5017 1347 5025
spec 5013 96 5026
mp 373 5027 464
mp 1676 5028 3428
mp 1637 5010 5029
mp 1585 4989 5030
mp 4937 4966 5031
= 155 4934
= 4879 4491
imp 613 5034
imp 4490 5035
= 4892 11
imp 1755 5037
imp 4495 5038
all 5039
spec 4506 155 4507
spec 5040 4333 5041
spec 5036 4934 5042
mp 4488 5043 4720
+ 3613 3461
+ 1896 3460
= 5046 1896
+ 3618 3465
= 5048 3618
+ 3622 3469
= 5050 4940
imp 5049 5051
imp 469 5052
+ 3628 3474
= 5054 8
+ 3632 3478
= 5056 401
imp 5055 5057
imp 469 5058
all 5059
+ 3639 3487
= 5061 8
+ 3643 3491
= 5063 220
imp 5062 5064
imp 488 5065
all 5066
all 5067
spec 4286 3460 4287
spec 5068 54 5069
spec 5060 1896 5070
spec 5053 0 5071
mp 469 5072 537
+ 1790 2222
= 5074 1790
imp 3512 5075
imp 540 5076
+ 1800 2234
= 5078 548
imp 2014 5079
imp 540 5080
all 5081
+ 1812 3524
= 5083 220
imp 3523 5084
imp 553 5085
all 5086
all 5087
spec 3897 1994 3898
spec 5088 1 5089
spec 5082 1583 5090
spec 5077 8 5091
mp 540 5092 582
mp 1996 5093 3592
mp 5047 5073 5094
= 614 3702
imp 88 5096
imp 3701 5097
spec 712 3613 715
spec 5098 3461 5099
mp 3699 5100 3733
mp 3595 5101 3832
subst 615 5045 4934 5095 5102
subst 613 199 4934 5103 798
mp 5033 5044 5104
subst 4933 4935 3247 5032 5105
refl 4922
law 5107
subst 4932 4922 3247 5106 5108
= 4923 3247
= 4871 4221
= 4930 4223
imp 1115 5112
imp 5111 5113
= 4890 8
+ 4890 1
= 5116 11
imp 1115 5117
imp 5115 5118
all 5119
= 4909 8
+ 4909 20
= 5122 11
imp 190 5123
imp 5121 5124
all 5125
all 5126
spec 197 4923 273
spec 5127 1 5128
spec 5120 3247 5129
spec 5114 4019 5130
= 4871 0
+ 54 4877
+ 54 4870
= 5134 0
= 4877 4249
= 4870 0
= 5134 3702
imp 5137 5138
imp 3701 5139
= 4889 0
+ 54 4889
= 5142 11
imp 5141 5143
imp 707 5144
all 5145
spec 713 4877 714
spec 5146 3613 5147
spec 5140 4249 5148
mp 3699 5149 3733
+ 3251 3836
+ 3250 1929
= 5152 4248
+ 3256 3840
= 5154 4253
+ 3261 3843
= 5156 4256
imp 5155 5157
imp 373 5158
+ 3268 3848
= 5160 8
+ 3272 3851
= 5162 401
imp 5161 5163
imp 373 5164
all 5165
+ 3279 3859
= 5167 8
+ 3283 3862
= 5169 220
imp 5168 5170
imp 406 5171
all 5172
all 5173
spec 3306 1929 3307
spec 5174 54 5175
spec 5166 4248 5176
spec 5159 0 5177
mp 373 5178 464
+ 1597 1791
= 5180 4293
imp 3874 5181
imp 373 5182
+ 1608 1801
= 5184 401
imp 1799 5185
imp 373 5186
all 5187
+ 3330 3884
= 5189 220
imp 3883 5190
imp 406 5191
all 5192
all 5193
spec 3346 1778 3347
spec 5194 54 5195
spec 5188 1582 5196
spec 5183 8 5197
mp 373 5198 464
mp 1780 5199 3946
mp 5153 5179 5200
= 4870 3437
imp 1553 5202
imp 3436 5203
= 4889 11
imp 1559 5205
imp 3441 5206
all 5207
spec 3453 96 3454
spec 5208 3251 5209
spec 5204 3836 5210
mp 3434 5211 3834
mp 3949 5212 4010
subst 5137 5151 4249 5201 5213
mp 5136 5150 5214
subst 5135 4250 3247 4317 5215
spec 200 4877 273
subst 5132 5133 3247 5216 5217
mp 5110 5131 5218
mp 4219 5219 4745
subst 4931 4020 3247 4218 5220
subst 4931 3247 4922 5109 5221
mp 4928 4929 5222
intro 5223
mp 4888 4926 5224
+ 3180 0
= 5226 3191
imp 5227 83
all 5228
imp 5229 83
+ 3202 0
= 5231 603
imp 5232 83
all 5233
imp 5234 83
+ 603 8
= 4897 5236
imp 5237 83
all 5238
imp 5239 83
imp 148 5240
imp 5235 5241
+ 3222 0
= 5243 1262
imp 5244 83
all 5245
imp 5246 83
+ 4501 0
= 5248 1263
imp 5249 83
all 5250
imp 5251 83
imp 92 5252
imp 5247 5253
all 5254
+ 1397 257
+ 5256 0
= 5257 96
imp 5258 83
all 5259
imp 5260 83
+ 5256 20
+ 5262 0
= 5263 119
imp 5264 83
all 5265
imp 5266 83
imp 92 5267
imp 5261 5268
all 5269
all 5270
spec 128 3188 273
spec 5271 10 5272
spec 5255 155 5273
spec 5242 96 5274
= 112 130
imp 5276 83
all 5277
imp 5278 83
= 1253 601
imp 5280 83
all 5281
imp 5282 83
+ 601 8
= 5231 5284
imp 5285 83
all 5286
imp 5287 83
imp 4847 5288
imp 5283 5289
+ 209 0
= 5291 1188
imp 5292 83
all 5293
imp 5294 83
+ 4708 0
+ 1188 8
= 5296 5297
imp 5298 83
all 5299
imp 5300 83
imp 92 5301
imp 5295 5302
all 5303
+ 1397 0
= 5305 96
imp 5306 83
all 5307
imp 5308 83
+ 1397 20
+ 5310 0
= 5311 119
imp 5312 83
all 5313
imp 5314 83
imp 92 5315
imp 5309 5316
all 5317
all 5318
spec 128 96 273
spec 5319 9 5320
spec 5304 9 5321
spec 5290 0 5322
= 96 9
imp 1553 1257
spec 94 96 273
spec 5325 9 5326
mp 5324 5327 273
mp 5279 5323 5328
spec 4848 0 4849
refl 0
law 5331
subst 241 0 9 273 5332
mp 613 5330 5333
mp 148 5329 5334
mp 5230 5275 5335
mp 256 5336 273
mp 4884 5225 5337
mp 4876 4878 5338
intro 5339
mp 4867 4869 5340
mp 1251 4866 5341
intro 5342
mp 244 273 273
intro 5344
intro 5345
mp 246 273 5346
intro 5347
dne 5348
imp 240 83
imp 4847 83
= 11 96
imp 5352 83
all 5353
imp 5354 83
imp 5351 5355
spec 187 8 273
spec 5356 20 5357
+ 3180 96
s 5359
+ 5360 0
= 5361 5359
imp 5362 83
all 5363
imp 5364 83
+ 3188 20
spec 143 5366 273
+ 601 111
+ 5368 130
+ 5369 0
= 5370 5359
imp 5371 83
all 5372
imp 5373 83
= 5361 5369
imp 5375 83
all 5376
imp 5377 83
+ 3202 111
s 5379
+ 5380 0
+ 1188 210
+ 5382 601
= 5381 5383
imp 5384 83
all 5385
imp 5386 83
+ 5383 0
= 5388 8
imp 5389 83
all 5390
imp 5391 83
= 5381 8
imp 5393 83
all 5394
imp 5395 83
imp 5392 5396
imp 5387 5397
+ 3222 210
s 5399
+ 5400 0
= 5401 20
imp 5402 83
all 5403
imp 5404 83
= 5401 8
imp 5406 83
all 5407
imp 5408 83
imp 92 5409
imp 5405 5410
all 5411
+ 317 9
s 5366
spec 109 5414 273
spec 5412 5413 5415
spec 5398 5366 5416
+ 5414 1
= 5418 5413
spec 5376 1 273
+ 5360 1
= 5421 0
+ 377 1348
+ 357 5423
+ 51 5424
= 0 5369
= 5369 0
+ 377 853
+ 363 5428
+ 51 5429
+ 5430 3459
+ 5429 3250
= 5432 5424
+ 393 862
+ 202 5434
+ 5435 3256
+ 393 1366
+ 377 5437
= 5436 5438
+ 51 5435
+ 5440 3468
+ 51 5438
= 5441 5442
imp 5439 5443
imp 540 5444
+ 410 873
+ 374 5446
+ 5447 3268
= 5448 8
+ 51 5447
+ 5450 3477
= 5451 548
imp 5449 5452
imp 540 5453
all 5454
+ 872 1616
+ 390 5456
+ 5457 3279
= 5458 8
+ 51 5457
+ 5460 3490
= 5461 220
imp 5459 5462
imp 553 5463
all 5464
all 5465
+ 1383 4361
+ 407 5467
+ 5468 96
= 5469 8
+ 51 5468
+ 5471 429
= 5472 220
imp 5470 5473
imp 553 5474
all 5475
all 5476
all 5477
spec 575 5429 576
spec 5478 3250 5479
spec 5466 1 5480
spec 5455 5424 5481
spec 5445 0 5482
mp 540 5483 582
+ 5428 1583
= 5485 5423
+ 5434 1593
= 5487 5437
+ 51 5434
+ 5489 1597
+ 55 5437
= 5490 5491
imp 5488 5492
imp 469 5493
+ 5446 1604
= 5495 8
+ 51 5446
+ 5497 1608
= 5498 401
imp 5496 5499
imp 469 5500
all 5501
+ 5456 1809
= 5503 8
+ 51 5456
+ 5505 3330
= 5506 220
imp 5504 5507
imp 488 5508
all 5509
all 5510
+ 5467 96
= 5512 8
+ 51 5467
+ 5514 502
= 5515 220
imp 5513 5516
imp 488 5517
all 5518
all 5519
all 5520
spec 518 5428 531
spec 5521 1583 5522
spec 5511 54 5523
spec 5502 5423 5524
spec 5494 8 5525
mp 469 5526 537
+ 55 862
+ 5528 644
+ 55 1366
= 5529 5530
imp 4990 5531
imp 373 5532
+ 55 873
+ 5534 652
= 5535 401
imp 1650 5536
imp 373 5537
all 5538
+ 55 1616
+ 5540 1844
= 5541 220
imp 4999 5542
imp 406 5543
all 5544
all 5545
+ 55 4361
+ 5547 429
= 5548 220
imp 4441 5549
imp 406 5550
all 5551
all 5552
all 5553
spec 445 853 458
spec 5554 392 5555
spec 5546 54 5556
spec 5539 1348 5557
spec 5533 20 5558
mp 373 5559 464
mp 1637 5560 5029
mp 5486 5527 5561
mp 5433 5484 5562
= 317 5430
+ 363 5435
= 5368 5565
+ 5565 0
= 5369 5567
imp 1755 5568
imp 5566 5569
= 5382 8
= 5383 11
imp 1771 5572
imp 5571 5573
all 5574
+ 257 209
= 5576 8
+ 5576 20
= 5578 11
imp 190 5579
imp 5577 5580
all 5581
all 5582
spec 197 317 273
spec 5583 9 5584
spec 5575 5430 5585
spec 5570 3459 5586
= 5368 0
+ 377 392
+ 363 5589
+ 51 5590
+ 5591 3836
+ 5590 1929
= 5593 5429
+ 393 409
+ 202 5595
+ 5596 3840
= 5597 5435
+ 51 5596
+ 5599 3843
= 5600 5440
imp 5598 5601
imp 540 5602
+ 410 425
+ 374 5604
+ 5605 3848
= 5606 8
+ 51 5605
+ 5608 3851
= 5609 548
imp 5607 5610
imp 540 5611
all 5612
+ 872 1808
+ 390 5614
+ 5615 3859
= 5616 8
+ 51 5615
+ 5618 3862
= 5619 220
imp 5617 5620
imp 553 5621
all 5622
all 5623
+ 1383 3294
+ 407 5625
+ 5626 96
= 5627 8
+ 51 5626
+ 5629 429
= 5630 220
imp 5628 5631
imp 553 5632
all 5633
all 5634
all 5635
spec 575 5590 576
spec 5636 1929 5637
spec 5624 1 5638
spec 5613 5429 5639
spec 5603 0 5640
mp 540 5641 582
+ 5589 1778
= 5643 5428
+ 5595 1787
= 5645 5434
+ 51 5595
+ 5647 1791
= 5648 5489
imp 5646 5649
imp 540 5650
+ 5604 1797
= 5652 8
+ 51 5604
+ 5654 1801
= 5655 548
imp 5653 5656
imp 540 5657
all 5658
+ 5614 3858
= 5660 8
+ 51 5614
+ 5662 3884
= 5663 220
imp 5661 5664
imp 553 5665
all 5666
all 5667
+ 5625 96
= 5669 8
+ 51 5625
+ 5671 429
= 5672 220
imp 5670 5673
imp 553 5674
all 5675
all 5676
all 5677
spec 575 5589 576
spec 5678 1778 5679
spec 5668 1 5680
spec 5659 5428 5681
spec 5651 8 5682
mp 540 5683 582
= 417 5528
imp 3904 5685
imp 373 5686
+ 428 1028
= 5688 401
imp 1835 5689
imp 373 5690
all 5691
+ 55 1808
+ 5693 3914
= 5694 220
imp 3913 5695
imp 406 5696
all 5697
all 5698
+ 55 3294
+ 5700 429
= 5701 220
imp 3377 5702
imp 406 5703
all 5704
all 5705
all 5706
spec 445 392 458
spec 5707 395 5708
spec 5699 54 5709
spec 5692 853 5710
spec 5687 20 5711
mp 373 5712 464
mp 1826 5713 3945
mp 5644 5684 5714
mp 5594 5642 5715
= 130 5591
+ 363 5596
= 601 5718
+ 5718 0
= 5368 5720
imp 1553 5721
imp 5719 5722
= 5382 11
imp 1559 5724
imp 1754 5725
all 5726
spec 1766 96 1767
spec 5727 5591 5728
spec 5723 3836 5729
+ 377 631
+ 363 5731
+ 51 5732
+ 3613 5733
+ 1896 5732
= 5735 5590
+ 393 641
+ 202 5737
+ 3618 5738
= 5739 5596
+ 51 5738
+ 3622 5741
= 5742 5599
imp 5740 5743
imp 540 5744
+ 410 2011
+ 374 5746
+ 3628 5747
= 5748 8
+ 51 5747
+ 3632 5750
= 5751 548
imp 5749 5752
imp 540 5753
all 5754
+ 872 3485
+ 390 5756
+ 3639 5757
= 5758 8
+ 51 5757
+ 3643 5760
= 5761 220
imp 5759 5762
imp 553 5763
all 5764
all 5765
spec 3661 5732 3662
spec 5766 1 5767
spec 5755 5590 5768
spec 5745 0 5769
mp 540 5770 582
+ 1583 5731
= 5772 5589
+ 1593 5737
= 5774 5595
+ 51 5737
+ 1790 5776
= 5777 5647
imp 5775 5778
imp 540 5779
+ 1604 5746
= 5781 8
+ 51 5746
+ 1800 5783
= 5784 548
imp 5782 5785
imp 540 5786
all 5787
+ 1809 5756
= 5789 8
+ 51 5756
+ 1812 5791
= 5792 220
imp 5790 5793
imp 553 5794
all 5795
all 5796
spec 3897 5731 3898
spec 5797 1 5798
spec 5788 5589 5799
spec 5780 8 5800
mp 540 5801 582
= 646 415
imp 3536 5803
imp 469 5804
+ 55 2011
+ 652 5806
= 5807 401
imp 2046 5808
imp 469 5809
all 5810
+ 55 3485
+ 1844 5812
= 5813 220
imp 3545 5814
imp 488 5815
all 5816
all 5817
+ 3378 502
= 5819 220
imp 3377 5820
imp 488 5821
all 5822
all 5823
all 5824
spec 518 392 531
spec 5825 631 5826
spec 5818 54 5827
spec 5811 392 5828
spec 5805 20 5829
mp 469 5830 537
mp 2035 5831 3591
mp 5773 5802 5832
mp 5736 5771 5833
= 20 5733
= 559 3702
imp 596 5836
imp 3701 5837
spec 1906 3613 1907
spec 5838 5733 5839
mp 3699 5840 3733
+ 363 5738
= 0 5842
= 5842 0
+ 1 5732
+ 1 5738
= 5846 5
= 5738 0
+ 1 5731
+ 1 5737
= 5850 5
= 5737 0
+ 20 631
+ 96 641
= 5854 97
refl 5853
law 5856
subst 5855 631 1 3766 5857
= 5737 3770
refl 5731
law 5860
subst 5859 377 20 1957 5861
subst 5852 5853 295 5858 5862
subst 5852 295 20 1942 5863
refl 5849
law 5865
subst 5851 5731 20 5864 5866
+ 0 5737
= 5738 5868
refl 5732
law 5870
subst 5869 363 1 778 5871
subst 5848 5849 1932 5867 5872
subst 5848 1932 20 1933 5873
refl 5845
law 5875
subst 5847 5732 20 5874 5876
+ 0 5738
= 5842 5878
refl 5733
law 5880
subst 5879 51 1 830 5881
subst 5844 5845 1932 5877 5882
subst 5844 1932 20 1933 5883
subst 5843 5733 20 5884 5881
mp 5835 5841 5885
subst 1772 5734 5591 5834 5886
subst 1771 708 5591 5887 1986
mp 5717 5730 5888
mp 3949 5889 4010
subst 5588 5592 5430 5716 5890
mp 5564 5587 5891
mp 3596 5892 3801
subst 5427 5431 5425 5563 5893
refl 5413
law 5895
subst 5426 5413 5425 5894 5896
+ 5425 4019
+ 5424 3460
= 5899 5424
+ 5438 3465
= 5901 5438
+ 5442 4025
= 5903 5442
imp 5902 5904
imp 540 5905
+ 410 1381
+ 393 5907
+ 5908 3474
= 5909 8
+ 51 5908
+ 5911 4034
= 5912 548
imp 5910 5913
imp 540 5914
all 5915
+ 872 1400
+ 410 5917
+ 5918 3487
= 5919 8
+ 51 5918
+ 5921 4044
= 5922 220
imp 5920 5923
imp 553 5924
all 5925
all 5926
+ 1383 4052
+ 872 5928
+ 5929 96
= 5930 8
+ 51 5929
+ 5932 429
= 5933 220
imp 5931 5934
imp 553 5935
all 5936
all 5937
all 5938
spec 575 5424 576
spec 5939 3460 5940
spec 5927 1 5941
spec 5916 5424 5942
spec 5906 0 5943
mp 540 5944 582
+ 5423 1994
= 5946 5423
+ 5437 2002
= 5948 5437
+ 5491 2222
= 5950 5491
imp 5949 5951
imp 373 5952
+ 5907 2012
= 5954 8
+ 55 5907
+ 5956 2234
= 5957 401
imp 5955 5958
imp 373 5959
all 5960
+ 5917 3486
= 5962 8
+ 55 5917
+ 5964 3524
= 5965 220
imp 5963 5966
imp 406 5967
all 5968
all 5969
+ 5928 96
= 5971 8
+ 55 5928
+ 5973 429
= 5974 220
imp 5972 5975
imp 406 5976
all 5977
all 5978
all 5979
spec 445 5423 458
spec 5980 1994 5981
spec 5970 54 5982
spec 5961 5423 5983
spec 5953 8 5984
mp 373 5985 464
+ 5530 1017
= 5987 5530
imp 4113 5988
imp 373 5989
+ 55 1381
+ 5991 2047
= 5992 401
imp 4119 5993
imp 373 5994
all 5995
+ 55 1400
+ 5997 3546
= 5998 220
imp 4126 5999
imp 406 6000
all 6001
all 6002
+ 55 4052
+ 6004 429
= 6005 220
imp 4134 6006
imp 406 6007
all 6008
all 6009
all 6010
spec 445 1348 458
spec 6011 631 6012
spec 6003 54 6013
spec 5996 1348 6014
spec 5990 20 6015
mp 373 6016 464
mp 4111 6017 4215
mp 5947 5986 6018
mp 5900 5945 6019
= 5414 5425
+ 363 5438
= 5360 6022
+ 6022 0
= 5421 6024
imp 1115 6025
imp 6023 6026
= 5380 8
+ 5380 1
= 6029 11
imp 1115 6030
imp 6028 6031
all 6032
= 5400 8
+ 5400 20
= 6035 11
imp 190 6036
imp 6034 6037
all 6038
all 6039
spec 197 5414 273
spec 6040 1 6041
spec 6033 5425 6042
spec 6027 4019 6043
= 5360 0
+ 54 5366
+ 54 5359
= 6047 0
+ 357 5428
+ 51 6049
+ 3613 6050
+ 1896 6049
= 6052 5424
+ 377 5434
+ 3618 6054
= 6055 5438
+ 51 6054
+ 3622 6057
= 6058 5442
imp 6056 6059
imp 540 6060
+ 393 5446
+ 3628 6062
= 6063 8
+ 51 6062
+ 3632 6065
= 6066 548
imp 6064 6067
imp 540 6068
all 6069
+ 410 5456
+ 3639 6071
= 6072 8
+ 51 6071
+ 3643 6074
= 6075 220
imp 6073 6076
imp 553 6077
all 6078
all 6079
spec 3661 6049 3662
spec 6080 1 6081
spec 6070 5424 6082
spec 6061 0 6083
mp 540 6084 582
+ 1583 5428
= 6086 5423
+ 1593 5434
= 6088 5437
+ 55 5434
+ 1790 6090
= 6091 5491
imp 6089 6092
imp 469 6093
+ 1604 5446
= 6095 8
+ 55 5446
+ 1800 6097
= 6098 401
imp 6096 6099
imp 469 6100
all 6101
+ 1809 5456
= 6103 8
+ 55 5456
+ 1812 6105
= 6106 220
imp 6104 6107
imp 488 6108
all 6109
all 6110
spec 3689 5428 3690
spec 6111 54 6112
spec 6102 5423 6113
spec 6094 8 6114
mp 469 6115 537
+ 644 5528
= 6117 5530
imp 3356 6118
imp 469 6119
+ 652 5534
= 6121 401
imp 3362 6122
imp 469 6123
all 6124
+ 1844 5540
= 6126 220
imp 3369 6127
imp 488 6128
all 6129
all 6130
spec 5825 853 5826
spec 6131 54 6132
spec 6125 1348 6133
spec 6120 20 6134
mp 469 6135 537
mp 3354 6136 3429
mp 6087 6116 6137
mp 6053 6085 6138
= 5366 6050
= 5359 0
= 6047 3702
imp 6141 6142
imp 3701 6143
= 5379 0
+ 54 5379
= 6146 11
imp 6145 6147
imp 707 6148
all 6149
spec 713 5366 714
spec 6150 3613 6151
spec 6144 6050 6152
mp 3699 6153 3733
+ 4333 5733
+ 4248 5732
= 6156 6049
+ 4253 5738
= 6158 6054
+ 4339 5741
= 6160 6057
imp 6159 6161
imp 540 6162
+ 4261 5747
= 6164 8
+ 4346 5750
= 6166 548
imp 6165 6167
imp 540 6168
all 6169
+ 4270 5757
= 6171 8
+ 4354 5760
= 6173 220
imp 6172 6174
imp 553 6175
all 6176
all 6177
+ 4366 429
= 6179 220
imp 4365 6180
imp 553 6181
all 6182
all 6183
all 6184
spec 575 4248 576
spec 6185 5732 6186
spec 6178 1 6187
spec 6170 6049 6188
spec 6163 0 6189
mp 540 6190 582
+ 1582 5731
= 6192 5428
+ 1592 5737
= 6194 5434
+ 4293 5776
= 6196 6090
imp 6195 6197
imp 373 6198
+ 1603 5746
= 6200 8
+ 4298 5783
= 6202 401
imp 6201 6203
imp 373 6204
all 6205
+ 1617 5756
= 6207 8
+ 4304 5791
= 6209 220
imp 6208 6210
imp 406 6211
all 6212
all 6213
spec 4412 5731 4413
spec 6214 54 6215
spec 6206 5428 6216
spec 6199 8 6217
mp 373 6218 464
= 866 5528
imp 4420 6220
imp 469 6221
+ 876 5806
= 6223 401
imp 4426 6224
imp 469 6225
all 6226
+ 1659 5812
= 6228 220
imp 4433 6229
imp 488 6230
all 6231
all 6232
+ 4442 502
= 6234 220
imp 4441 6235
imp 488 6236
all 6237
all 6238
all 6239
spec 518 853 531
spec 6240 631 6241
spec 6233 54 6242
spec 6227 853 6243
spec 6222 20 6244
mp 469 6245 537
mp 4419 6246 4484
mp 6193 6219 6247
mp 6157 6191 6248
= 5359 4491
imp 596 6250
imp 4490 6251
= 5379 11
imp 1553 6253
imp 4495 6254
all 6255
spec 4506 20 4507
spec 6256 4333 6257
spec 6252 5733 6258
mp 4488 6259 4720
mp 5835 6260 5885
subst 6141 6155 6050 6249 6261
mp 6140 6154 6262
subst 6048 6051 5425 6139 6263
spec 200 5366 273
subst 6045 6046 5425 6264 6265
mp 6021 6044 6266
mp 4219 6267 4745
subst 5422 5898 5425 6020 6268
subst 5422 5425 5413 5897 6269
mp 5419 5420 6270
intro 6271
mp 5378 5417 6272
+ 5368 0
= 6274 3180
imp 6275 83
all 6276
imp 6277 83
+ 5382 0
= 6279 3202
imp 6280 83
all 6281
imp 6282 83
= 5388 4761
imp 6284 83
all 6285
imp 6286 83
imp 4847 6287
imp 6283 6288
+ 5576 0
= 6290 3222
imp 6291 83
all 6292
imp 6293 83
+ 5578 0
= 6295 4774
imp 6296 83
all 6297
imp 6298 83
imp 92 6299
imp 6294 6300
all 6301
+ 1219 1397
+ 6303 0
= 6304 96
imp 6305 83
all 6306
imp 6307 83
+ 6303 20
+ 6309 0
= 6310 119
imp 6311 83
all 6312
imp 6313 83
imp 92 6314
imp 6308 6315
all 6316
all 6317
spec 128 317 273
spec 6318 3188 6319
spec 6302 9 6320
spec 6289 20 6321
= 1189 210
imp 6323 83
all 6324
imp 6325 83
= 6279 4808
imp 6327 83
all 6328
imp 6329 83
imp 1257 6330
imp 6326 6331
= 3108 209
imp 6333 83
all 6334
imp 6335 83
= 3113 4819
imp 6337 83
all 6338
imp 6339 83
imp 92 6340
imp 6336 6341
all 6342
spec 3135 96 3136
spec 6343 96 6344
spec 6332 9 6345
mp 1178 6346 273
mp 5279 6347 5328
mp 6278 6322 6348
mp 240 6349 273
mp 5374 6273 6350
mp 5365 5367 6351
intro 6352
mp 5350 5358 6353
mp 101 5349 6354
mp 243 5343 6355
intro 6356
intro 6357
gen 6358
mp 265 3156 6359
intro 6360
mp 268 1247 6361
intro 6362
mp 1246 273 6363
intro 6364
gen 6365
mp 276 1214 6366
intro 6367
dne 6368
intro 6369
imp 5355 190
imp 105 6371
spec 176 8 273
spec 6372 0 6373
imp 181 83
spec 186 8 4868
+ 8 20
s 6377
+ 6378 0
= 6379 6377
imp 6380 83
all 6381
imp 6382 83
spec 143 16 273
+ 20 9
+ 6385 0
= 6386 6377
imp 6387 83
all 6388
imp 6389 83
= 6379 6385
imp 6391 83
all 6392
imp 6393 83
+ 20 96
s 6395
+ 6396 0
+ 96 130
= 6397 6398
imp 6399 83
all 6400
imp 6401 83
+ 6398 0
= 6403 8
imp 6404 83
all 6405
imp 6406 83
= 6397 8
imp 6408 83
all 6409
imp 6410 83
imp 6407 6411
imp 6402 6412
+ 96 111
s 6414
+ 6415 0
= 6416 20
imp 6417 83
all 6418
imp 6419 83
= 6416 8
imp 6421 83
all 6422
imp 6423 83
imp 92 6424
imp 6420 6425
all 6426
+ 8 155
s 16
spec 109 6429 273
spec 6427 6428 6430
spec 6413 16 6431
+ 6429 1
= 6433 6428
spec 6392 1 273
+ 6378 1
= 6436 0
= 0 6385
= 6385 0
+ 368 365
+ 367 364
= 6441 359
+ 379 376
= 6443 381
+ 384 383
= 6445 386
imp 6444 6446
imp 469 6447
= 4595 8
+ 399 398
= 6450 401
imp 6449 6451
imp 469 6452
all 6453
= 4597 8
+ 416 415
= 6456 220
imp 6455 6457
imp 488 6458
all 6459
all 6460
+ 1028 502
= 6462 220
imp 1027 6463
imp 488 6464
all 6465
all 6466
all 6467
spec 518 367 531
spec 6468 364 6469
spec 6461 54 6470
spec 6454 359 6471
spec 6448 0 6472
mp 469 6473 537
+ 366 358
= 6475 358
+ 378 375
= 6477 375
+ 473 472
= 6479 475
imp 6478 6480
imp 373 6481
= 4634 8
+ 482 481
= 6484 401
imp 6483 6485
imp 373 6486
all 6487
= 4636 8
= 4638 220
imp 6489 6490
imp 406 6491
all 6492
all 6493
spec 1074 358 1075
spec 6494 54 6495
spec 6488 358 6496
spec 6482 8 6497
mp 373 6498 464
spec 4676 20 4689
mp 540 6500 582
mp 469 6501 537
mp 6476 6499 6502
mp 6442 6474 6503
= 6385 1116
imp 613 6505
imp 1114 6506
= 6398 11
imp 1755 6508
imp 189 6509
all 6510
spec 1129 155 1130
spec 6511 368 6512
spec 6507 365 6513
mp 587 6514 836
mp 588 6515 799
subst 6439 6440 360 6504 6516
refl 6428
law 6518
subst 6438 6428 360 6517 6519
+ 360 996
+ 386 1002
= 6522 386
imp 847 6523
imp 373 6524
+ 55 853
+ 6526 1009
= 6527 401
imp 855 6528
imp 373 6529
all 6530
+ 5528 1017
= 6532 220
imp 864 6533
imp 406 6534
all 6535
all 6536
+ 5534 429
= 6538 220
imp 875 6539
imp 406 6540
all 6541
all 6542
all 6543
spec 445 359 458
spec 6544 617 6545
spec 6537 54 6546
spec 6531 359 6547
spec 6525 0 6548
mp 373 6549 464
mp 845 6550 921
= 6429 360
+ 357 381
= 6378 6553
+ 6553 0
= 6436 6555
imp 1115 6556
imp 6554 6557
= 6396 8
+ 6396 1
= 6560 11
imp 1115 6561
imp 6559 6562
all 6563
= 6415 8
+ 6415 20
= 6566 11
imp 190 6567
imp 6565 6568
all 6569
all 6570
spec 197 6429 273
spec 6571 1 6572
spec 6564 360 6573
spec 6558 996 6574
= 6378 0
+ 54 16
+ 54 6377
= 6578 0
+ 55 367
+ 616 6580
+ 55 379
+ 625 6582
= 6583 386
imp 382 6584
imp 469 6585
+ 55 395
+ 634 6587
= 6588 401
imp 397 6589
imp 469 6590
all 6591
+ 55 412
+ 644 6593
= 6594 220
imp 414 6595
imp 488 6596
all 6597
all 6598
spec 659 367 660
spec 6599 54 6600
spec 6592 359 6601
spec 6586 0 6602
mp 469 6603 537
mp 371 6604 585
= 16 6580
= 6377 0
= 6578 703
imp 6607 6608
imp 702 6609
= 6395 0
+ 54 6395
= 6612 11
imp 6611 6613
imp 707 6614
all 6615
spec 713 16 714
spec 6616 616 6617
spec 6610 6580 6618
mp 700 6619 750
+ 618 368
+ 617 367
= 6622 367
+ 622 379
= 6624 379
+ 626 384
= 6626 6582
imp 6625 6627
imp 373 6628
+ 631 395
= 6630 8
+ 635 399
= 6632 401
imp 6631 6633
imp 373 6634
all 6635
+ 641 412
= 6637 8
+ 645 416
= 6639 220
imp 6638 6640
imp 406 6641
all 6642
all 6643
+ 2011 96
= 6645 8
+ 5806 429
= 6647 220
imp 6646 6648
imp 406 6649
all 6650
all 6651
all 6652
spec 445 617 458
spec 6653 367 6654
spec 6644 54 6655
spec 6636 367 6656
spec 6629 0 6657
mp 373 6658 464
+ 666 473
= 6660 473
imp 1045 6661
imp 469 6662
+ 671 482
= 6664 401
imp 1051 6665
imp 469 6666
all 6667
+ 677 492
= 6669 220
imp 1058 6670
imp 488 6671
all 6672
all 6673
+ 2066 502
= 6675 220
imp 1066 6676
imp 488 6677
all 6678
all 6679
all 6680
spec 518 366 531
spec 6681 366 6682
spec 6674 54 6683
spec 6668 366 6684
spec 6663 8 6685
mp 469 6686 537
mp 1043 6687 1110
mp 6623 6659 6688
= 8 752
+ 752 0
= 6377 6691
imp 190 6692
imp 6690 6693
= 6395 11
imp 596 6695
imp 40 6696
all 6697
spec 197 0 273
spec 196 8 6699
spec 6698 618 6700
spec 6694 368 6701
mp 699 6702 795
mp 587 6703 836
subst 6607 6621 6580 6689 6704
mp 6606 6620 6705
subst 6579 6581 360 6605 6706
spec 200 16 273
subst 6576 6577 360 6707 6708
mp 6552 6575 6709
mp 1113 6710 1154
subst 6437 6521 360 6551 6711
subst 6437 360 6428 6520 6712
mp 6434 6435 6713
intro 6714
mp 6394 6432 6715
= 6403 21
imp 6717 83
all 6718
imp 6719 83
imp 148 6720
imp 101 6721
= 1253 96
imp 6723 83
all 6724
imp 6725 83
+ 210 20
+ 6727 0
= 6728 119
imp 6729 83
all 6730
imp 6731 83
imp 92 6732
imp 6726 6733
all 6734
all 6735
spec 128 8 273
spec 6736 0 6737
spec 126 155 6738
spec 6722 8 6739
mp 92 6740 273
mp 181 6741 273
mp 6390 6716 6742
mp 6383 6384 6743
intro 6744
mp 6375 6376 6745
mp 92 6374 6746
spec 5356 0 5357
s 21
+ 6749 0
= 6750 21
imp 6751 83
all 6752
imp 6753 83
spec 143 11 273
+ 8 130
+ 6756 0
= 6757 21
imp 6758 83
all 6759
imp 6760 83
= 6750 6756
imp 6762 83
all 6763
imp 6764 83
s 191
+ 6766 0
+ 20 601
= 6767 6768
imp 6769 83
all 6770
imp 6771 83
+ 6768 0
= 6773 8
imp 6774 83
all 6775
imp 6776 83
= 6767 8
imp 6778 83
all 6779
imp 6780 83
imp 6777 6781
imp 6772 6782
s 213
+ 6784 0
= 6785 20
imp 6786 83
all 6787
imp 6788 83
= 6785 8
imp 6790 83
all 6791
imp 6792 83
imp 92 6793
imp 6789 6794
all 6795
+ 0 9
spec 109 12 273
spec 6796 6797 6798
spec 6783 11 6799
+ 12 1
= 6801 6797
spec 6763 1 273
+ 6749 1
= 6804 0
= 0 6756
= 6756 0
+ 618 842
+ 617 359
= 6809 359
+ 622 381
= 6811 381
+ 626 848
= 6813 386
imp 6812 6814
imp 373 6815
+ 631 853
= 6817 8
+ 635 856
= 6819 401
imp 6818 6820
imp 373 6821
all 6822
+ 641 862
= 6824 8
+ 645 865
= 6826 220
imp 6825 6827
imp 406 6828
all 6829
all 6830
spec 6653 359 6654
spec 6831 54 6832
spec 6823 359 6833
spec 6816 0 6834
mp 373 6835 464
+ 666 475
= 6837 475
imp 6478 6838
imp 469 6839
+ 671 894
= 6841 401
imp 6483 6842
imp 469 6843
all 6844
+ 677 900
= 6846 220
imp 6489 6847
imp 488 6848
all 6849
all 6850
spec 6681 358 6682
spec 6851 54 6852
spec 6845 358 6853
spec 6840 8 6854
mp 469 6855 537
mp 6476 6856 6502
mp 6810 6836 6857
= 9 842
= 6756 6691
imp 1755 6860
imp 6690 6861
= 6768 11
imp 1771 6863
imp 40 6864
all 6865
spec 196 9 6699
spec 6866 618 6867
spec 6862 842 6868
mp 699 6869 795
= 708 703
imp 190 6871
imp 702 6872
spec 3709 616 3710
spec 6873 368 6874
mp 700 6875 750
mp 587 6876 836
subst 3612 951 842 980 6877
subst 1755 614 842 6878 3800
mp 6859 6870 6879
subst 6807 6808 360 6858 6880
refl 6797
law 6882
subst 6806 6797 360 6881 6883
= 12 360
= 6749 6553
= 6804 6555
imp 1115 6887
imp 6886 6888
= 6766 8
+ 6766 1
= 6891 11
imp 1115 6892
imp 6890 6893
all 6894
= 6784 8
+ 6784 20
= 6897 11
imp 190 6898
imp 6896 6899
all 6900
all 6901
spec 197 12 273
spec 6902 1 6903
spec 6895 360 6904
spec 6889 996 6905
= 6749 0
+ 54 11
+ 54 21
= 6909 0
= 11 6580
= 21 0
= 6909 703
imp 6912 6913
imp 702 6914
= 191 0
+ 54 191
= 6917 11
imp 6916 6918
imp 707 6919
all 6920
spec 713 11 714
spec 6921 616 6922
spec 6915 6580 6923
mp 700 6924 750
+ 368 618
+ 384 626
= 6927 6582
imp 1001 6928
imp 469 6929
+ 399 635
= 6931 401
imp 1008 6932
imp 469 6933
all 6934
+ 416 645
= 6936 220
imp 1016 6937
imp 488 6938
all 6939
all 6940
spec 6468 617 6469
spec 6941 54 6942
spec 6935 367 6943
spec 6930 0 6944
mp 469 6945 537
mp 999 6946 1111
= 21 1116
imp 88 6948
imp 1114 6949
spec 1129 0 1130
spec 195 368 6951
spec 6950 618 6952
mp 587 6953 836
mp 699 6954 795
subst 6912 6926 6580 6947 6955
mp 6911 6925 6956
subst 6910 6581 360 6605 6957
spec 200 11 273
subst 6907 6908 360 6958 6959
mp 6885 6906 6960
mp 1113 6961 1154
subst 6805 6521 360 6551 6962
subst 6805 360 6797 6884 6963
mp 6802 6803 6964
intro 6965
mp 6765 6800 6966
= 28 96
imp 6968 83
all 6969
imp 6970 83
= 6773 119
imp 6972 83
all 6973
imp 6974 83
imp 4847 6975
imp 6971 6976
= 97 111
imp 6978 83
all 6979
imp 6980 83
+ 191 0
= 6982 1180
imp 6983 83
all 6984
imp 6985 83
imp 92 6986
imp 6981 6987
all 6988
spec 128 0 273
spec 127 8 6990
spec 6989 9 6991
spec 6977 0 6992
mp 166 6993 273
mp 148 6994 273
mp 6761 6967 6995
mp 6754 6755 6996
intro 6997
mp 185 6748 6998
mp 166 6747 6999
mp 88 273 7000
intro 7001
mp 6375 6376 273
mp 92 7002 7003
intro 7004
dne 7005
mp 181 6370 7006
intro 7007
mp 185 6748 273
mp 166 7008 7009
mp 271 273 7010
intro 7011
= 10 1188
imp 7013 83
all 7014
imp 7015 83
= 1174 20
imp 7017 83
all 7018
imp 7019 83
imp 7020 248
= 0 130
imp 6971 7022
imp 7023 83
imp 7021 7024
imp 7025 83
imp 7026 248
imp 7016 7027
all 7028
imp 7029 83
imp 240 7030
imp 7031 83
spec 269 8 273
imp 101 83
imp 1252 256
spec 183 20 273
spec 7035 8 7036
+ 5284 20
s 7038
+ 7039 0
= 7040 7038
imp 7041 83
all 7042
imp 7043 83
+ 131 8
spec 143 7045 273
+ 9 130
+ 7047 96
+ 7048 0
= 7049 7038
imp 7050 83
all 7051
imp 7052 83
= 7040 7048
imp 7054 83
all 7055
imp 7056 83
+ 1194 96
s 7058
+ 7059 0
+ 130 601
+ 7061 111
= 7060 7062
imp 7063 83
all 7064
imp 7065 83
+ 7062 0
= 7067 8
imp 7068 83
all 7069
imp 7070 83
= 7060 8
imp 7072 83
all 7073
imp 7074 83
imp 7071 7075
imp 7066 7076
+ 257 96
+ 7078 111
s 7079
+ 7080 0
= 7081 20
imp 7082 83
all 7083
imp 7084 83
= 7081 8
imp 7086 83
all 7087
imp 7088 83
imp 92 7089
imp 7085 7090
all 7091
+ 155 9
+ 7093 20
s 7045
spec 109 7095 273
spec 7092 7094 7096
spec 7077 7045 7097
+ 7095 1
= 7099 7094
spec 7055 1 273
+ 7039 1
= 7102 0
+ 377 1329
+ 357 7104
+ 55 7105
= 0 7048
= 7048 0
+ 202 1329
+ 357 7109
+ 55 7110
+ 377 1
+ 363 7112
+ 51 7113
+ 7111 7114
+ 7110 7113
= 7116 7105
+ 55 1337
+ 51 1341
+ 7118 7119
+ 55 1331
= 7120 7121
imp 1419 7122
imp 373 7123
= 1420 8
+ 55 1348
+ 7126 1423
= 7127 401
imp 7125 7128
imp 373 7129
all 7130
+ 5530 1432
= 7132 220
imp 1430 7133
imp 406 7134
all 7135
all 7136
+ 1381 96
= 7138 8
+ 5991 429
= 7140 220
imp 7139 7141
imp 406 7142
all 7143
all 7144
all 7145
spec 445 7110 458
spec 7146 7113 7147
spec 7137 54 7148
spec 7131 7105 7149
spec 7124 0 7150
mp 373 7151 464
+ 7109 7112
= 7153 7104
+ 55 1336
+ 51 1340
+ 7155 7156
+ 55 1330
= 7157 7158
imp 1465 7159
imp 373 7160
= 1466 8
= 1470 401
imp 7162 7163
imp 373 7164
all 7165
= 1479 220
imp 1476 7167
imp 406 7168
all 7169
all 7170
+ 1380 96
= 7172 8
+ 1486 429
= 7174 220
imp 7173 7175
imp 406 7176
all 7177
all 7178
all 7179
spec 445 7109 458
spec 7180 7112 7181
spec 7171 54 7182
spec 7166 7104 7183
spec 7161 8 7184
mp 373 7185 464
spec 1518 20 1541
mp 469 7187 537
mp 1511 7188 1544
mp 7154 7186 7189
mp 7117 7152 7190
= 20 7114
= 7093 7111
+ 357 1337
= 7047 7194
+ 7194 0
= 7048 7196
imp 596 7197
imp 7195 7198
= 7061 8
= 7062 11
imp 1553 7201
imp 7200 7202
all 7203
+ 601 1188
= 7205 8
+ 7205 20
= 7207 11
imp 190 7208
imp 7206 7209
all 7210
all 7211
spec 197 7093 273
spec 7212 20 7213
spec 7204 7111 7214
spec 7199 7114 7215
= 7047 0
+ 365 842
+ 364 359
= 7219 7110
+ 376 381
= 7221 1337
+ 383 848
= 7223 7118
imp 7222 7224
imp 373 7225
= 3353 8
+ 398 856
= 7228 401
imp 7227 7229
imp 373 7230
all 7231
= 3355 8
+ 415 865
= 7234 220
imp 7233 7235
imp 406 7236
all 7237
all 7238
spec 436 359 459
spec 7239 54 7240
spec 7232 7110 7241
spec 7226 0 7242
mp 373 7243 464
+ 358 358
= 7245 7109
+ 472 475
= 7247 7155
imp 1674 7248
imp 469 7249
= 1675 8
+ 481 894
= 7252 401
imp 7251 7253
imp 469 7254
all 7255
= 3393 220
imp 1682 7257
imp 488 7258
all 7259
all 7260
spec 509 358 532
spec 7261 54 7262
spec 7256 7109 7263
spec 7250 8 7264
mp 469 7265 537
spec 1717 20 1730
mp 540 7267 582
mp 1713 7268 1741
mp 7246 7266 7269
mp 7220 7244 7270
= 7047 591
imp 1755 7272
imp 590 7273
= 7061 11
imp 1771 7275
imp 595 7276
all 7277
spec 608 9 609
spec 7278 365 7279
spec 7274 842 7280
mp 588 7281 799
mp 6859 7282 6879
subst 7217 7218 7111 7271 7283
mp 7193 7216 7284
= 0 1342
= 1342 0
+ 1 7113
= 2153 5
= 1341 0
+ 1 7112
= 2157 5
= 1340 0
= 1340 2
refl 7112
law 7295
subst 7294 377 20 1957 7296
subst 7293 295 20 1942 7297
refl 7291
law 7299
subst 7292 7112 20 7298 7300
+ 0 1340
= 1341 7302
refl 7113
law 7304
subst 7303 363 1 778 7305
subst 7290 7291 1932 7301 7306
subst 7290 1932 20 1933 7307
refl 7288
law 7309
subst 7289 7113 20 7308 7310
+ 0 1341
= 1342 7312
refl 7114
law 7314
subst 7313 51 1 830 7315
subst 7287 7288 1932 7311 7316
subst 7287 1932 20 1933 7317
subst 7286 7114 20 7318 7315
mp 7192 7285 7319
subst 7108 7115 7106 7191 7320
refl 7094
law 7322
subst 7107 7094 7106 7321 7323
+ 7106 996
+ 7105 617
= 7326 7105
+ 7121 1002
= 7328 7121
imp 2262 7329
imp 373 7330
= 2263 8
+ 55 1355
+ 7333 1009
= 7334 401
imp 7332 7335
imp 373 7336
all 7337
+ 55 2217
+ 7339 1017
= 7340 220
imp 2270 7341
imp 406 7342
all 7343
all 7344
+ 2229 96
= 7346 8
+ 55 2229
+ 7348 429
= 7349 220
imp 7347 7350
imp 406 7351
all 7352
all 7353
all 7354
spec 445 7105 458
spec 7355 617 7356
spec 7345 54 7357
spec 7338 7105 7358
spec 7331 0 7359
mp 373 7360 464
+ 7104 366
= 7362 7104
+ 7158 666
= 7364 7158
imp 2303 7365
imp 373 7366
= 2304 8
= 2306 401
imp 7368 7369
imp 373 7370
all 7371
= 2313 220
imp 2311 7373
imp 406 7374
all 7375
all 7376
+ 2228 96
= 7378 8
+ 2320 429
= 7380 220
imp 7379 7381
imp 406 7382
all 7383
all 7384
all 7385
spec 445 7104 458
spec 7386 366 7387
spec 7377 54 7388
spec 7372 7104 7389
spec 7367 8 7390
mp 373 7391 464
spec 2346 20 2366
mp 373 7393 464
mp 1511 7394 1544
mp 7363 7392 7395
mp 7327 7361 7396
= 7095 7106
+ 357 1331
= 7039 7399
+ 7399 0
= 7102 7401
imp 1115 7402
imp 7400 7403
= 7059 8
+ 7059 1
= 7406 11
imp 1115 7407
imp 7405 7408
all 7409
= 7080 8
+ 7080 20
= 7412 11
imp 190 7413
imp 7411 7414
all 7415
all 7416
spec 197 7095 273
spec 7417 1 7418
spec 7410 7106 7419
spec 7404 996 7420
= 7039 0
+ 54 7045
+ 54 7038
= 7424 0
+ 377 54
+ 357 7426
+ 55 7427
+ 616 7428
+ 364 7427
= 7430 7105
+ 55 2403
+ 625 7432
= 7433 7121
imp 2448 7434
imp 469 7435
= 2449 8
+ 55 2410
+ 634 7438
= 7439 401
imp 7437 7440
imp 469 7441
all 7442
+ 55 2420
+ 644 7444
= 7445 220
imp 2457 7446
imp 488 7447
all 7448
all 7449
spec 659 7427 660
spec 7450 54 7451
spec 7443 7105 7452
spec 7436 0 7453
mp 469 7454 537
+ 358 7426
= 7456 7104
+ 55 2402
+ 472 7458
= 7459 7158
imp 2479 7460
imp 469 7461
= 2480 8
= 2483 401
imp 7463 7464
imp 469 7465
all 7466
= 2490 220
imp 2488 7468
imp 488 7469
all 7470
all 7471
spec 509 7426 532
spec 7472 54 7473
spec 7467 7104 7474
spec 7462 8 7475
mp 469 7476 537
spec 2513 20 2533
mp 469 7478 537
mp 1713 7479 1741
mp 7457 7477 7480
mp 7431 7455 7481
= 7045 7428
= 7038 0
= 7424 703
imp 7484 7485
imp 702 7486
= 7058 0
+ 54 7058
= 7489 11
imp 7488 7490
imp 707 7491
all 7492
spec 713 7045 714
spec 7493 616 7494
spec 7487 7428 7495
mp 700 7496 750
+ 363 7426
+ 55 7498
+ 7499 368
+ 7498 367
= 7501 7427
+ 55 2734
+ 7503 384
= 7504 7432
imp 2789 7505
imp 373 7506
= 2790 8
+ 55 2740
+ 7509 399
= 7510 401
imp 7508 7511
imp 373 7512
all 7513
+ 55 2749
+ 7515 416
= 7516 220
imp 2798 7517
imp 406 7518
all 7519
all 7520
+ 2759 96
= 7522 8
+ 55 2759
+ 7524 429
= 7525 220
imp 7523 7526
imp 406 7527
all 7528
all 7529
all 7530
spec 445 7498 458
spec 7531 367 7532
spec 7521 54 7533
spec 7514 7427 7534
spec 7507 0 7535
mp 373 7536 464
+ 7426 366
= 7538 7426
+ 51 2402
+ 7540 473
= 7541 7458
imp 2642 7542
imp 469 7543
= 2643 8
= 2831 401
imp 7545 7546
imp 469 7547
all 7548
= 2836 220
imp 2650 7550
imp 488 7551
all 7552
all 7553
+ 2430 96
= 7555 8
+ 2841 502
= 7557 220
imp 7556 7558
imp 488 7559
all 7560
all 7561
all 7562
spec 518 7426 531
spec 7563 366 7564
spec 7554 54 7565
spec 7549 7426 7566
spec 7544 8 7567
mp 469 7568 537
spec 2683 20 2703
mp 373 7570 464
mp 373 7571 464
mp 7539 7569 7572
mp 7502 7537 7573
= 131 7499
+ 357 2734
= 5284 7576
+ 7576 0
= 7038 7578
imp 190 7579
imp 7577 7580
= 1194 8
= 7058 11
imp 596 7583
imp 7582 7584
all 7585
= 7078 8
+ 7078 20
= 7588 11
imp 190 7589
imp 7587 7590
all 7591
all 7592
spec 197 131 273
spec 7593 8 7594
spec 7586 7499 7595
spec 7581 368 7596
= 5284 0
+ 51 7498
+ 7599 618
+ 7498 617
= 7601 7498
+ 2734 622
= 7603 2734
+ 51 2734
+ 7605 626
= 7606 7503
imp 7604 7607
imp 469 7608
+ 2740 631
= 7610 8
+ 2792 635
= 7612 401
imp 7611 7613
imp 469 7614
all 7615
+ 2749 641
= 7617 8
+ 2799 645
= 7619 220
imp 7618 7620
imp 488 7621
all 7622
all 7623
+ 2807 502
= 7625 220
imp 7523 7626
imp 488 7627
all 7628
all 7629
all 7630
spec 518 7498 531
spec 7631 617 7632
spec 7624 54 7633
spec 7616 7498 7634
spec 7609 0 7635
mp 469 7636 537
+ 7540 666
= 7638 7540
imp 2642 7639
imp 540 7640
+ 2830 671
= 7642 548
imp 7545 7643
imp 540 7644
all 7645
+ 2835 677
= 7647 220
imp 2650 7648
imp 553 7649
all 7650
all 7651
+ 2841 429
= 7653 220
imp 7556 7654
imp 553 7655
all 7656
all 7657
all 7658
spec 575 7426 576
spec 7659 366 7660
spec 7652 1 7661
spec 7646 7426 7662
spec 7641 8 7663
mp 540 7664 582
mp 7539 7665 7572
mp 7602 7637 7666
= 130 7599
= 601 2735
+ 2735 0
= 5284 7670
imp 88 7671
imp 7669 7672
spec 1766 0 1767
spec 3606 7599 7674
spec 7673 618 7675
+ 616 7114
+ 364 7113
= 7678 7498
+ 625 7119
= 7680 7605
imp 2919 7681
imp 540 7682
= 2920 8
= 2922 548
imp 7684 7685
imp 540 7686
all 7687
= 2928 220
imp 2927 7689
imp 553 7690
all 7691
all 7692
spec 973 7113 974
spec 7693 1 7694
spec 7688 7498 7695
spec 7683 0 7696
mp 540 7697 582
+ 358 7112
= 7699 7426
+ 472 7156
= 7701 7540
imp 2947 7702
imp 540 7703
= 2948 8
= 2950 548
imp 7705 7706
imp 540 7707
all 7708
= 2956 220
imp 2955 7710
imp 553 7711
all 7712
all 7713
spec 690 7112 691
spec 7714 1 7715
spec 7709 7426 7716
spec 7704 8 7717
mp 540 7718 582
spec 2977 20 2989
mp 469 7720 537
mp 373 7721 464
mp 7700 7719 7722
mp 7679 7698 7723
= 559 703
imp 596 7725
imp 702 7726
spec 1906 616 1907
spec 7727 7114 7728
mp 700 7729 750
mp 7192 7730 7319
subst 1772 7677 7599 7724 7731
subst 1771 708 7599 7732 1986
mp 7668 7676 7733
mp 699 7734 795
subst 7598 7600 7499 7667 7735
mp 7575 7597 7736
mp 587 7737 836
subst 7484 7500 7428 7574 7738
mp 7483 7497 7739
subst 7425 7429 7106 7482 7740
spec 200 7045 273
subst 7422 7423 7106 7741 7742
mp 7398 7421 7743
mp 1113 7744 1154
subst 7103 7325 7106 7397 7745
subst 7103 7106 7094 7324 7746
mp 7100 7101 7747
intro 7748
mp 7057 7098 7749
+ 7047 0
= 7751 5284
imp 7752 83
all 7753
imp 7754 83
+ 7061 0
= 7756 1194
imp 7757 83
all 7758
imp 7759 83
+ 1194 8
= 7067 7761
imp 7762 83
all 7763
imp 7764 83
imp 1251 7765
imp 7760 7766
+ 7205 0
= 7768 7078
imp 7769 83
all 7770
imp 7771 83
+ 7207 0
+ 7078 8
= 7773 7774
imp 7775 83
all 7776
imp 7777 83
imp 92 7778
imp 7772 7779
all 7780
+ 1188 257
+ 7782 0
= 7783 96
imp 7784 83
all 7785
imp 7786 83
+ 7782 20
+ 7788 0
= 7789 119
imp 7790 83
all 7791
imp 7792 83
imp 92 7793
imp 7787 7794
all 7795
all 7796
spec 128 7093 273
spec 7797 131 7798
spec 7781 20 7799
spec 7767 8 7800
= 10 601
imp 7802 83
all 7803
imp 7804 83
= 131 1188
imp 7806 83
all 7807
imp 7808 83
= 7756 5297
imp 7810 83
all 7811
imp 7812 83
imp 4847 7813
imp 7809 7814
= 1174 257
imp 7816 83
all 7817
imp 7818 83
= 1179 3101
imp 7820 83
all 7821
imp 7822 83
imp 92 7823
imp 7819 7824
all 7825
spec 1203 130 1204
spec 7826 9 7827
spec 7815 0 7828
mp 7805 7829 273
mp 148 7830 273
mp 7755 7801 7831
mp 101 7832 273
mp 7053 7750 7833
mp 7044 7046 7834
intro 7835
mp 7034 7037 7836
mp 240 273 7837
intro 273
mp 7021 273 273
intro 7840
intro 7841
mp 7025 273 7842
intro 7843
dne 7844
mp 7020 7845 273
mp 248 7839 7846
intro 7847
intro 7848
gen 7849
mp 7029 7838 7850
intro 7851
mp 7032 7033 7852
intro 7853
mp 271 273 7854
intro 7855
mp 185 7012 7856
intro 7857
dne 7858
intro 7859
mp 272 273 7860
+ 21 96
s 7862
+ 7863 0
= 7864 7862
imp 7865 83
all 7866
imp 7867 83
+ 11 20
spec 143 7869 273
+ 6398 8
+ 7871 0
= 7872 7862
imp 7873 83
all 7874
imp 7875 83
= 7864 7871
imp 7877 83
all 7878
imp 7879 83
+ 191 111
s 7881
+ 7882 0
+ 111 601
+ 7884 20
= 7883 7885
imp 7886 83
all 7887
imp 7888 83
+ 7885 0
= 7890 8
imp 7891 83
all 7892
imp 7893 83
= 7883 8
imp 7895 83
all 7896
imp 7897 83
imp 7894 7898
imp 7889 7899
+ 213 210
s 7901
+ 7902 0
= 7903 20
imp 7904 83
all 7905
imp 7906 83
= 7903 8
imp 7908 83
all 7909
imp 7910 83
imp 92 7911
imp 7907 7912
all 7913
s 7869
spec 109 7915 273
spec 7914 6386 7916
spec 7900 7869 7917
+ 7915 1
= 7919 6386
spec 7878 1 273
+ 7863 1
= 7922 0
+ 357 5589
+ 55 7924
= 0 7871
= 7871 0
+ 51 7924
+ 7928 3461
+ 7924 3460
= 7930 7924
+ 377 5595
+ 7932 3465
= 7933 7932
+ 51 7932
+ 7935 3469
+ 55 7932
= 7936 7937
imp 7934 7938
imp 469 7939
+ 393 5604
+ 7941 3474
= 7942 8
+ 51 7941
+ 7944 3478
= 7945 401
imp 7943 7946
imp 469 7947
all 7948
+ 410 5614
+ 7950 3487
= 7951 8
+ 51 7950
+ 7953 3491
= 7954 220
imp 7952 7955
imp 488 7956
all 7957
all 7958
+ 872 5625
+ 7960 96
= 7961 8
+ 51 7960
+ 7963 502
= 7964 220
imp 7962 7965
imp 488 7966
all 7967
all 7968
all 7969
spec 518 7924 531
spec 7970 3460 7971
spec 7959 54 7972
spec 7949 7924 7973
spec 7940 0 7974
mp 469 7975 537
+ 5589 1994
= 7977 5589
+ 5595 2002
= 7979 5595
+ 55 5595
+ 7981 2222
= 7982 7981
imp 7980 7983
imp 373 7984
+ 5604 2012
= 7986 8
+ 55 5604
+ 7988 2234
= 7989 401
imp 7987 7990
imp 373 7991
all 7992
+ 5614 3486
= 7994 8
+ 55 5614
+ 7996 3524
= 7997 220
imp 7995 7998
imp 406 7999
all 8000
all 8001
+ 55 5625
+ 8003 429
= 8004 220
imp 5670 8005
imp 406 8006
all 8007
all 8008
all 8009
spec 445 5589 458
spec 8010 1994 8011
spec 8002 54 8012
spec 7993 5589 8013
spec 7985 8 8014
mp 373 8015 464
+ 415 1017
= 8017 415
imp 3536 8018
imp 373 8019
+ 428 2047
= 8021 401
imp 2046 8022
imp 373 8023
all 8024
+ 5693 3546
= 8026 220
imp 3545 8027
imp 406 8028
all 8029
all 8030
spec 5707 631 5708
spec 8031 54 8032
spec 8025 392 8033
spec 8020 20 8034
mp 373 8035 464
mp 2035 8036 3591
mp 7978 8016 8037
mp 7931 7976 8038
= 6385 7928
+ 363 7932
= 6398 8041
+ 8041 0
= 7871 8043
imp 88 8044
imp 8042 8045
= 7884 8
= 7885 11
imp 190 8048
imp 8047 8049
all 8050
+ 210 1188
= 8052 8
+ 8052 20
= 8054 11
imp 190 8055
imp 8053 8056
all 8057
all 8058
spec 197 6385 273
spec 8059 0 8060
spec 8051 7928 8061
spec 8046 3461 8062
= 6398 0
+ 5733 3459
+ 5732 3250
= 8066 7924
+ 5738 3256
= 8068 7932
+ 5741 3468
= 8070 7935
imp 8069 8071
imp 540 8072
+ 5747 3268
= 8074 8
+ 5750 3477
= 8076 548
imp 8075 8077
imp 540 8078
all 8079
+ 5757 3279
= 8081 8
+ 5760 3490
= 8083 220
imp 8082 8084
imp 553 8085
all 8086
all 8087
+ 1398 4536
+ 1383 8089
+ 407 8090
+ 8091 96
= 8092 8
+ 51 8091
+ 8094 429
= 8095 220
imp 8093 8096
imp 553 8097
all 8098
all 8099
all 8100
spec 575 5732 576
spec 8101 3250 8102
spec 8088 1 8103
spec 8080 7924 8104
spec 8073 0 8105
mp 540 8106 582
+ 5731 1583
= 8108 5589
+ 5737 1593
= 8110 5595
+ 5776 1597
= 8112 7981
imp 8111 8113
imp 469 8114
+ 5746 1604
= 8116 8
+ 5783 1608
= 8118 401
imp 8117 8119
imp 469 8120
all 8121
+ 5756 1809
= 8123 8
+ 5791 3330
= 8125 220
imp 8124 8126
imp 488 8127
all 8128
all 8129
+ 8090 96
= 8131 8
+ 51 8090
+ 8133 502
= 8134 220
imp 8132 8135
imp 488 8136
all 8137
all 8138
all 8139
spec 518 5731 531
spec 8140 1583 8141
spec 8130 54 8142
spec 8122 5589 8143
spec 8115 8 8144
mp 469 8145 537
+ 631 392
= 8147 392
+ 641 409
= 8149 409
+ 645 644
= 8151 415
imp 8150 8152
imp 373 8153
+ 2011 425
= 8155 8
+ 5806 652
= 8157 401
imp 8156 8158
imp 373 8159
all 8160
+ 3485 1808
= 8162 8
+ 5812 1844
= 8164 220
imp 8163 8165
imp 406 8166
all 8167
all 8168
+ 8089 96
= 8170 8
+ 55 8089
+ 8172 429
= 8173 220
imp 8171 8174
imp 406 8175
all 8176
all 8177
all 8178
spec 445 631 458
spec 8179 392 8180
spec 8169 54 8181
spec 8161 392 8182
spec 8154 20 8183
mp 373 8184 464
+ 677 491
= 8186 491
imp 4637 8187
imp 540 8188
+ 2066 501
= 8190 548
imp 4643 8191
imp 540 8192
all 8193
+ 3568 1874
= 8195 220
imp 4650 8196
imp 553 8197
all 8198
all 8199
+ 51 4536
+ 8201 429
= 8202 220
imp 4658 8203
imp 553 8204
all 8205
all 8206
all 8207
spec 575 394 576
spec 8208 391 8209
spec 8200 1 8210
spec 8194 391 8211
spec 8189 96 8212
mp 540 8213 582
mp 4635 8214 4692
mp 8148 8185 8215
mp 8109 8146 8216
mp 8067 8107 8217
= 96 5842
+ 5842 0
= 6398 8220
imp 1755 8221
imp 8219 8222
= 7884 11
imp 1771 8224
imp 1124 8225
all 8226
= 6727 11
imp 190 8228
imp 4702 8229
all 8230
all 8231
spec 197 20 273
spec 8232 9 8233
spec 8227 5733 8234
spec 8223 3459 8235
mp 5835 8236 5885
mp 3596 8237 3801
subst 8064 8065 7928 8218 8238
mp 8040 8063 8239
mp 3595 8240 3832
subst 7927 7929 7925 8039 8241
refl 6386
law 8243
subst 7926 6386 7925 8242 8244
+ 7925 4019
+ 7937 4025
= 8247 7937
imp 7934 8248
imp 373 8249
+ 55 7941
+ 8251 4034
= 8252 401
imp 7943 8253
imp 373 8254
all 8255
+ 55 7950
+ 8257 4044
= 8258 220
imp 7952 8259
imp 406 8260
all 8261
all 8262
+ 55 7960
+ 8264 429
= 8265 220
imp 7962 8266
imp 406 8267
all 8268
all 8269
all 8270
spec 445 7924 458
spec 8271 3460 8272
spec 8263 54 8273
spec 8256 7924 8274
spec 8250 0 8275
mp 373 8276 464
mp 7931 8277 8038
= 7915 7925
+ 357 7932
= 7863 8280
+ 8280 0
= 7922 8282
imp 1115 8283
imp 8281 8284
= 7882 8
+ 7882 1
= 8287 11
imp 1115 8288
imp 8286 8289
all 8290
= 7902 8
+ 7902 20
= 8293 11
imp 190 8294
imp 8292 8295
all 8296
all 8297
spec 197 7915 273
spec 8298 1 8299
spec 8291 7925 8300
spec 8285 4019 8301
= 7863 0
+ 54 7869
+ 54 7862
= 8305 0
+ 357 5731
+ 55 8307
+ 3613 8308
+ 1896 8307
= 8310 7924
+ 377 5737
+ 3618 8312
= 8313 7932
+ 55 8312
+ 3622 8315
= 8316 7937
imp 8314 8317
imp 469 8318
+ 393 5746
+ 3628 8320
= 8321 8
+ 55 8320
+ 3632 8323
= 8324 401
imp 8322 8325
imp 469 8326
all 8327
+ 410 5756
+ 3639 8329
= 8330 8
+ 55 8329
+ 3643 8332
= 8333 220
imp 8331 8334
imp 488 8335
all 8336
all 8337
spec 4286 8307 4287
spec 8338 54 8339
spec 8328 7924 8340
spec 8319 0 8341
mp 469 8342 537
+ 55 5737
+ 1790 8344
= 8345 7981
imp 5775 8346
imp 469 8347
+ 55 5746
+ 1800 8349
= 8350 401
imp 5782 8351
imp 469 8352
all 8353
+ 55 5756
+ 1812 8355
= 8356 220
imp 5790 8357
imp 488 8358
all 8359
all 8360
spec 3689 5731 3690
spec 8361 54 8362
spec 8354 5589 8363
spec 8348 8 8364
mp 469 8365 537
mp 5773 8366 5832
mp 8311 8343 8367
= 7869 8308
= 7862 0
= 8305 3702
imp 8370 8371
imp 3701 8372
= 7881 0
+ 54 7881
= 8375 11
imp 8374 8376
imp 707 8377
all 8378
spec 713 7869 714
spec 8379 3613 8380
spec 8373 8308 8381
mp 3699 8382 3733
+ 55 2096
+ 8384 5733
+ 2096 5732
= 8386 8307
+ 3619 5738
= 8388 8312
+ 55 3619
+ 8390 5741
= 8391 8315
imp 8389 8392
imp 373 8393
+ 3629 5747
= 8395 8
+ 55 3629
+ 8397 5750
= 8398 401
imp 8396 8399
imp 373 8400
all 8401
+ 3640 5757
= 8403 8
+ 55 3640
+ 8405 5760
= 8406 220
imp 8404 8407
imp 406 8408
all 8409
all 8410
+ 423 8089
+ 872 8412
+ 8413 96
= 8414 8
+ 55 8413
+ 8416 429
= 8417 220
imp 8415 8418
imp 406 8419
all 8420
all 8421
all 8422
spec 445 2096 458
spec 8423 5732 8424
spec 8411 54 8425
spec 8402 8307 8426
spec 8394 0 8427
mp 373 8428 464
+ 1994 5731
= 8430 5731
+ 2002 5737
= 8432 5737
+ 2005 5776
= 8434 8344
imp 8433 8435
imp 373 8436
+ 2012 5746
= 8438 8
+ 2015 5783
= 8440 401
imp 8439 8441
imp 373 8442
all 8443
+ 3486 5756
= 8445 8
+ 3675 5791
= 8447 220
imp 8446 8448
imp 406 8449
all 8450
all 8451
+ 8412 96
= 8453 8
+ 55 8412
+ 8455 429
= 8456 220
imp 8454 8457
imp 406 8458
all 8459
all 8460
all 8461
spec 445 1994 458
spec 8462 5731 8463
spec 8452 54 8464
spec 8444 5731 8465
spec 8437 8 8466
mp 373 8467 464
+ 631 631
= 8469 631
+ 641 641
= 8471 641
+ 1017 645
= 8473 645
imp 8472 8474
imp 469 8475
+ 2011 2011
= 8477 8
+ 2047 5806
= 8479 401
imp 8478 8480
imp 469 8481
all 8482
+ 3485 3485
= 8484 8
+ 3546 5812
= 8486 220
imp 8485 8487
imp 488 8488
all 8489
all 8490
+ 51 8089
+ 8492 502
= 8493 220
imp 8171 8494
imp 488 8495
all 8496
all 8497
all 8498
spec 518 631 531
spec 8499 631 8500
spec 8491 54 8501
spec 8483 631 8502
spec 8476 20 8503
mp 469 8504 537
= 1050 394
= 1057 411
+ 677 677
= 8508 677
imp 8507 8509
imp 540 8510
+ 1024 1024
= 8512 8
+ 2066 2066
= 8514 548
imp 8513 8515
imp 540 8516
all 8517
+ 3484 3484
= 8519 8
+ 3568 3568
= 8521 220
imp 8520 8522
imp 553 8523
all 8524
all 8525
spec 8208 394 8209
spec 8526 1 8527
spec 8518 394 8528
spec 8511 96 8529
mp 540 8530 582
spec 1084 111 1107
mp 540 8532 582
mp 540 8533 582
mp 8506 8531 8534
mp 8470 8505 8535
mp 8431 8468 8536
mp 8387 8429 8537
= 11 8384
+ 357 3619
= 21 8540
+ 8540 0
= 7862 8542
imp 596 8543
imp 8541 8544
= 191 8
= 7881 11
imp 1553 8547
imp 8546 8548
all 8549
+ 213 20
= 8551 11
imp 190 8552
imp 214 8553
all 8554
all 8555
spec 197 11 273
spec 8556 20 8557
spec 8550 8384 8558
spec 8545 5733 8559
+ 3614 3461
+ 2096 3460
= 8562 2096
+ 3619 3465
= 8564 3619
+ 3623 3469
= 8566 8390
imp 8565 8567
imp 469 8568
+ 3629 3474
= 8570 8
+ 3633 3478
= 8572 401
imp 8571 8573
imp 469 8574
all 8575
+ 3640 3487
= 8577 8
+ 3644 3491
= 8579 220
imp 8578 8580
imp 488 8581
all 8582
all 8583
+ 51 8413
+ 8585 502
= 8586 220
imp 8415 8587
imp 488 8588
all 8589
all 8590
all 8591
spec 518 2096 531
spec 8592 3460 8593
spec 8584 54 8594
spec 8576 2096 8595
spec 8569 0 8596
mp 469 8597 537
+ 1994 1994
= 8599 1994
+ 2002 2002
= 8601 2002
+ 2005 2222
= 8603 2005
imp 8602 8604
imp 373 8605
+ 2012 2012
= 8607 8
+ 2015 2234
= 8609 401
imp 8608 8610
imp 373 8611
all 8612
+ 3486 3486
= 8614 8
+ 3675 3524
= 8616 220
imp 8615 8617
imp 406 8618
all 8619
all 8620
spec 8462 1994 8463
spec 8621 54 8622
spec 8613 1994 8623
spec 8606 8 8624
mp 373 8625 464
+ 1017 1017
= 8627 1017
imp 8472 8628
imp 540 8629
+ 2047 2047
= 8631 548
imp 8478 8632
imp 540 8633
all 8634
+ 3546 3546
= 8636 220
imp 8485 8637
imp 553 8638
all 8639
all 8640
+ 8492 429
= 8642 220
imp 8171 8643
imp 553 8644
all 8645
all 8646
all 8647
spec 575 631 576
spec 8648 631 8649
spec 8641 1 8650
spec 8635 631 8651
spec 8630 20 8652
mp 540 8653 582
mp 8470 8654 8535
mp 8600 8626 8655
mp 8563 8598 8656
= 20 3735
+ 3735 0
= 21 8659
imp 88 8660
imp 8658 8661
spec 195 3614 6951
spec 8662 3461 8663
mp 3698 8664 3797
mp 3595 8665 3832
subst 6912 8561 8384 8657 8666
mp 8539 8560 8667
mp 5835 8668 5885
subst 8370 8385 8308 8538 8669
mp 8369 8383 8670
subst 8306 8309 7925 8368 8671
spec 200 7869 273
subst 8303 8304 7925 8672 8673
mp 8279 8302 8674
mp 4219 8675 4745
subst 7923 8246 7925 8278 8676
subst 7923 7925 6386 8245 8677
mp 7920 7921 8678
intro 8679
mp 7880 7918 8680
+ 7884 0
= 8682 191
imp 8683 83
all 8684
imp 8685 83
+ 191 8
= 7890 8687
imp 8688 83
all 8689
imp 8690 83
imp 92 8691
imp 8686 8692
+ 8052 0
= 8694 213
imp 8695 83
all 8696
imp 8697 83
+ 8054 0
+ 213 8
= 8699 8700
imp 8701 83
all 8702
imp 8703 83
imp 92 8704
imp 8698 8705
all 8706
+ 209 257
+ 8708 0
= 8709 96
imp 8710 83
all 8711
imp 8712 83
+ 8708 20
+ 8714 0
= 8715 119
imp 8716 83
all 8717
imp 8718 83
imp 92 8719
imp 8713 8720
all 8721
all 8722
spec 128 6385 273
spec 8723 11 8724
spec 8707 0 8725
spec 8693 20 8726
= 8682 119
imp 8728 83
all 8729
imp 8730 83
imp 4847 8731
imp 116 8732
= 1253 111
imp 8734 83
all 8735
imp 8736 83
= 6728 1180
imp 8738 83
all 8739
imp 8740 83
imp 92 8741
imp 8737 8742
all 8743
= 5291 96
imp 8745 83
all 8746
imp 8747 83
= 5296 119
imp 8749 83
all 8750
imp 8751 83
imp 92 8752
imp 8748 8753
all 8754
all 8755
spec 128 20 273
spec 8756 8 8757
spec 8744 9 8758
spec 8733 0 8759
mp 101 8760 273
mp 148 8761 5334
mp 6720 8727 8762
spec 93 20 4856
mp 248 8764 273
mp 5355 8763 8765
mp 7876 8681 8766
mp 7868 7870 8767
intro 8768
intro 8769
mp 101 5349 273
mp 243 8770 8771
intro 8772
mp 5350 5358 273
mp 101 8773 8774
mp 249 273 8775
intro 8776
s 8687
+ 8778 0
= 8779 8687
imp 8780 83
all 8781
imp 8782 83
spec 143 22 273
+ 3191 96
+ 8785 0
= 8786 8687
imp 8787 83
all 8788
imp 8789 83
= 8779 8785
imp 8791 83
all 8792
imp 8793 83
s 8551
+ 8795 0
+ 603 111
= 8796 8797
imp 8798 83
all 8799
imp 8800 83
+ 8797 0
= 8802 8
imp 8803 83
all 8804
imp 8805 83
= 8796 8
imp 8807 83
all 8808
imp 8809 83
imp 8806 8810
imp 8801 8811
+ 210 111
+ 8813 96
s 8814
+ 8815 0
= 8816 20
imp 8817 83
all 8818
imp 8819 83
= 8816 8
imp 8821 83
all 8822
imp 8823 83
imp 92 8824
imp 8820 8825
all 8826
+ 10 20
s 22
spec 109 8829 273
spec 8827 8828 8830
spec 8812 22 8831
+ 8829 1
= 8833 8828
spec 8792 1 273
+ 8778 1
= 8836 0
= 0 8785
= 8785 0
+ 3251 5733
+ 3250 5732
= 8841 7924
+ 3256 5738
= 8843 7932
+ 3261 5741
= 8845 7937
imp 8844 8846
imp 373 8847
+ 3268 5747
= 8849 8
+ 3272 5750
= 8851 401
imp 8850 8852
imp 373 8853
all 8854
+ 3279 5757
= 8856 8
+ 3283 5760
= 8858 220
imp 8857 8859
imp 406 8860
all 8861
all 8862
spec 3306 5732 3307
spec 8863 54 8864
spec 8855 7924 8865
spec 8848 0 8866
mp 373 8867 464
+ 1597 5776
= 8869 7981
imp 5775 8870
imp 373 8871
+ 1608 5783
= 8873 401
imp 5782 8874
imp 373 8875
all 8876
+ 3330 5791
= 8878 220
imp 5790 8879
imp 406 8880
all 8881
all 8882
spec 3346 5731 3347
spec 8883 54 8884
spec 8877 5589 8885
spec 8872 8 8886
mp 373 8887 464
mp 5773 8888 5832
mp 8842 8868 8889
= 8785 3437
imp 596 8891
imp 3436 8892
= 8797 11
imp 1553 8894
imp 3441 8895
all 8896
spec 3453 20 3454
spec 8897 3251 8898
spec 8893 5733 8899
mp 3434 8900 3834
mp 5835 8901 5885
subst 8839 8840 7925 8890 8902
refl 8828
law 8904
subst 8838 8828 7925 8903 8905
= 8829 7925
= 8778 8280
= 8836 8282
imp 1115 8909
imp 8908 8910
= 8795 8
+ 8795 1
= 8913 11
imp 1115 8914
imp 8912 8915
all 8916
= 8815 8
+ 8815 20
= 8919 11
imp 190 8920
imp 8918 8921
all 8922
all 8923
spec 197 8829 273
spec 8924 1 8925
spec 8917 7925 8926
spec 8911 4019 8927
= 8778 0
+ 54 22
+ 54 8687
= 8931 0
= 22 8308
= 8687 0
= 8931 3702
imp 8934 8935
imp 3701 8936
= 8551 0
+ 54 8551
= 8939 11
imp 8938 8940
imp 707 8941
all 8942
spec 713 22 714
spec 8943 3613 8944
spec 8937 8308 8945
mp 3699 8946 3733
+ 51 8307
+ 8948 3461
+ 8307 3460
= 8950 8307
+ 8312 3465
= 8952 8312
+ 51 8312
+ 8954 3469
= 8955 8315
imp 8953 8956
imp 469 8957
+ 8320 3474
= 8959 8
+ 51 8320
+ 8961 3478
= 8962 401
imp 8960 8963
imp 469 8964
all 8965
+ 8329 3487
= 8967 8
+ 51 8329
+ 8969 3491
= 8970 220
imp 8968 8971
imp 488 8972
all 8973
all 8974
+ 872 8090
+ 8976 96
= 8977 8
+ 51 8976
+ 8979 502
= 8980 220
imp 8978 8981
imp 488 8982
all 8983
all 8984
all 8985
spec 518 8307 531
spec 8986 3460 8987
spec 8975 54 8988
spec 8966 8307 8989
spec 8958 0 8990
mp 469 8991 537
+ 5731 1994
= 8993 5731
+ 5737 2002
= 8995 5737
+ 8344 2222
= 8997 8344
imp 8996 8998
imp 373 8999
+ 5746 2012
= 9001 8
+ 8349 2234
= 9003 401
imp 9002 9004
imp 373 9005
all 9006
+ 5756 3486
= 9008 8
+ 8355 3524
= 9010 220
imp 9009 9011
imp 406 9012
all 9013
all 9014
+ 55 8090
+ 9016 429
= 9017 220
imp 8132 9018
imp 406 9019
all 9020
all 9021
all 9022
spec 445 5731 458
spec 9023 1994 9024
spec 9015 54 9025
spec 9007 5731 9026
spec 9000 8 9027
mp 373 9028 464
+ 645 1017
= 9030 645
imp 8472 9031
imp 373 9032
+ 5806 2047
= 9034 401
imp 8478 9035
imp 373 9036
all 9037
+ 5812 3546
= 9039 220
imp 8485 9040
imp 406 9041
all 9042
all 9043
spec 8179 631 8180
spec 9044 54 9045
spec 9038 631 9046
spec 9033 20 9047
mp 373 9048 464
mp 8470 9049 8535
mp 8994 9029 9050
mp 8951 8992 9051
= 21 8948
+ 363 8312
= 191 9054
+ 9054 0
= 8687 9056
imp 88 9057
imp 9055 9058
= 8813 8
+ 8813 20
= 9061 11
imp 190 9062
imp 9060 9063
all 9064
all 9065
spec 197 21 273
spec 9066 0 9067
spec 8555 8948 9068
spec 9059 3461 9069
+ 5733 3614
+ 5732 2096
= 9072 8307
+ 5738 3619
= 9074 8312
+ 5741 3623
= 9076 8954
imp 9075 9077
imp 540 9078
+ 5747 3629
= 9080 8
+ 5750 3633
= 9082 548
imp 9081 9083
imp 540 9084
all 9085
+ 5757 3640
= 9087 8
+ 5760 3644
= 9089 220
imp 9088 9090
imp 553 9091
all 9092
all 9093
spec 8101 2096 8102
spec 9094 1 9095
spec 9086 8307 9096
spec 9079 0 9097
mp 540 9098 582
+ 5776 2005
= 9100 8344
imp 8996 9101
imp 469 9102
+ 5783 2015
= 9104 401
imp 9002 9105
imp 469 9106
all 9107
+ 5791 3675
= 9109 220
imp 9009 9110
imp 488 9111
all 9112
all 9113
spec 8140 1994 8141
spec 9114 54 9115
spec 9108 5731 9116
spec 9103 8 9117
mp 469 9118 537
mp 8994 9119 9050
mp 9073 9099 9120
= 191 8220
imp 190 9122
imp 8219 9123
= 213 11
imp 596 9125
imp 1124 9126
all 9127
spec 8232 8 8233
spec 9128 5733 9129
spec 9124 3614 9130
mp 5835 9131 5885
mp 3698 9132 3797
subst 6916 9071 8948 9121 9133
mp 9053 9070 9134
mp 3595 9135 3832
subst 8934 8949 8308 9052 9136
mp 8933 8947 9137
subst 8932 8309 7925 8368 9138
spec 200 22 273
subst 8929 8930 7925 9139 9140
mp 8907 8928 9141
mp 4219 9142 4745
subst 8837 8246 7925 8278 9143
subst 8837 7925 8828 8906 9144
mp 8834 8835 9145
intro 9146
mp 8794 8832 9147
= 4752 191
imp 9149 83
all 9150
imp 9151 83
= 1179 213
imp 9153 83
all 9154
imp 9155 83
= 8802 8700
imp 9157 83
all 9158
imp 9159 83
imp 1251 9160
imp 9156 9161
= 4768 8813
imp 9163 83
all 9164
imp 9165 83
+ 8813 8
= 4773 9167
imp 9168 83
all 9169
imp 9170 83
imp 92 9171
imp 9166 9172
all 9173
spec 4795 21 4796
spec 9174 20 9175
spec 9162 0 9176
= 1195 4808
imp 9178 83
all 9179
imp 9180 83
imp 92 9181
imp 6326 9182
all 9183
spec 4838 20 4839
spec 9184 0 9185
spec 1186 8 9186
mp 240 9187 273
spec 93 8 4856
mp 241 9189 273
mp 166 9188 9190
mp 9152 9177 9191
imp 596 1251
spec 94 20 273
spec 9193 0 9194
subst 241 0 20 273 5332
mp 190 9195 9196
mp 105 9192 9197
mp 8790 9148 9198
mp 8783 8784 9199
intro 9200
intro 9201
mp 242 273 273
intro 9203
intro 9204
mp 246 273 9205
intro 9206
dne 9207
mp 240 9208 273
mp 241 9202 9209
mp 249 273 9210
intro 9211
mp 5350 8777 9212
intro 9213
dne 9214
intro 9215
gen 9216
gen 9217
mp 252 7861 9218
intro 9219
intro 9220
intro 9221
gen 9222
gen 9223
gen 9224
intro 9225
spec 160 0 273
imp 1115 83
imp 234 9228
spec 151 1 273
spec 9229 0 9230
mp 234 9231 273
subst 241 0 1 273 5332
mp 1115 9232 9233
intro 9234
mp 154 9227 9235
intro 9236
gen 9237
mp 236 9226 9238
intro 9239
* 1397 8
+ 9241 210
* 209 8
+ 9243 111
+ 9242 9244
= 9245 0
* 211 0
+ 9247 213
+ 1397 209
* 9249 8
+ 9250 8813
= 9251 0
+ 70 213
* 96 8
+ 9254 8813
+ 9254 0
= 9255 9256
refl 9253
law 9258
subst 9257 213 8 273 9259
+ 64 8813
= 9251 9261
refl 9248
law 9263
subst 9262 211 20 273 9264
subst 9252 9253 220 9260 9265
* 0 210
* 0 209
+ 9268 6414
+ 9267 9269
= 0 9251
+ 9267 9268
+ 9272 6414
* 8 209
* 8 1397
+ 9274 9275
+ 9276 0
+ 9275 0
+ 9274 9278
= 9277 9279
* 20 1397
+ 9281 8
+ 9282 0
+ 9281 11
= 9283 9284
all 9285
spec 26 9267 273
spec 9286 9268 9287
spec 9280 6414 9288
+ 9272 213
+ 9276 8813
= 9291 9277
+ 0 210
= 1253 9293
spec 18 111 273
spec 9294 96 9295
refl 9290
law 9297
subst 9292 213 6414 9296 9298
+ 0 8813
= 9251 9300
= 9250 0
+ 210 209
* 9303 0
+ 209 1397
* 9305 8
= 9306 0
+ 217 215
+ 9243 9241
= 9309 0
+ 9267 215
+ 9274 9241
+ 9274 0
= 9312 9313
* 1397 0
* 0 1397
= 9315 9316
spec 66 209 273
spec 9317 0 9318
refl 9311
law 9320
subst 9314 215 9268 9319 9321
+ 0 9241
= 9309 9323
= 215 9268
spec 66 210 273
spec 9325 0 9326
refl 9308
law 9328
subst 9324 217 9267 9327 9329
subst 9310 9311 9272 9322 9330
* 9305 0
+ 215 9315
= 9332 9333
+ 1397 8
* 9335 0
+ 9315 59
= 9336 9337
all 9338
spec 80 210 273
spec 9339 209 9340
spec 9334 0 9341
subst 9307 9308 9272 9331 9342
= 9250 64
+ 0 1397
= 5305 9345
spec 18 209 273
spec 9346 210 9347
refl 9247
law 9349
subst 9344 211 9303 9348 9350
subst 9302 9304 9272 9343 9351
subst 9301 9247 9272 9352 9264
subst 9252 9290 9273 9299 9353
subst 9252 9273 9270 9289 9354
subst 9271 9248 9270 9355 9264
+ 9268 111
+ 9267 96
+ 9357 9358
+ 9275 210
+ 9274 111
+ 9360 9361
= 9362 0
+ 9267 6414
+ 9268 9364
+ 9275 9313
= 9366 9279
* 20 3291
+ 9368 11
+ 9368 0
+ 8 9370
= 9369 9371
all 9372
spec 37 9268 273
spec 9373 9267 9374
spec 9367 6414 9375
+ 111 9358
+ 9268 9377
+ 210 9361
+ 9275 9379
= 9380 9278
= 9379 0
+ 9267 213
+ 9274 8813
= 9384 9313
refl 9383
law 9386
subst 9385 213 6414 9296 9387
+ 210 9313
+ 9274 1253
= 9389 9390
+ 209 11
+ 8 5291
= 9392 9393
all 9394
spec 37 111 273
spec 9395 9267 9396
spec 9391 96 9397
subst 9382 9383 9364 9388 9398
refl 9378
law 9400
subst 9381 9377 9364 9399 9401
+ 9360 0
+ 9275 1253
= 9403 9404
+ 9368 8
+ 9406 0
= 9407 9369
all 9408
spec 26 9268 273
spec 9409 111 9410
spec 9405 9358 9411
subst 9363 9378 9365 9402 9412
subst 9363 9365 9270 9376 9413
+ 9357 218
+ 9360 9244
= 9416 9403
+ 0 111
= 9244 9418
refl 218
law 9420
subst 9419 217 9267 9327 9421
refl 9415
law 9423
subst 9417 218 9358 9422 9424
+ 0 9244
= 9245 9426
= 9242 9293
refl 216
law 9429
subst 9428 215 9268 9319 9430
refl 219
law 9432
subst 9427 216 9357 9431 9433
subst 9246 9415 9359 9425 9434
subst 9246 9359 9270 9414 9435
subst 9246 9270 9248 9356 9436
subst 9246 9248 220 9266 9437
intro 9438
intro 9439
gen 9440
gen 9441
gen 9442
gen 9443
gen 9444
gen 9445
gen 9446
mp 230 9240 9447
intro 9448
+ 374 8
= 0 9450
= 9450 0
spec 6 0 273
= 9450 16
refl 203
law 9455
subst 9454 202 1 768 9456
subst 9452 5 0 9453 9457
subst 9451 203 0 9458 9456
subst 190 0 203 9459 273
intro 9460
gen 9461
gen 9462
gen 9463
mp 208 9449 9464
intro 9465
+ 0 54
spec 18 0 273
spec 17 54 9468
+ 8 54
= 0 9470
= 9470 0
s 2
= 348 155
refl 9473
law 9475
subst 9474 2 0 756 9476
addS 0 1
law 9478
subst 9472 9473 155 9477 9479
refl 9467
law 9481
subst 9471 9467 155 9480 9482
subst 613 9467 199 9469 9483
gen 9484
mp 201 9466 9485
intro 9486
= 213 0
= 6395 28
refl 6377
law 9490
subst 9489 20 0 273 9491
+ 0 96
= 213 9493
refl 191
law 9495
subst 9494 96 8 273 9496
subst 9488 6377 11 9492 9497
intro 9498
intro 9499
gen 9500
gen 9501
gen 9502
gen 9503
mp 198 9487 9504
intro 9505
imp 166 83
spec 183 0 273
spec 182 8 9508
mp 9507 9509 273
mp 148 273 9510
intro 9511
dne 9512
intro 9513
gen 9514
gen 9515
mp 188 9506 9516
intro 9517
imp 241 83
spec 172 0 273
spec 171 8 9520
imp 287 5355
spec 168 8 273
spec 9522 0 9523
mp 162 9524 273
mp 166 9521 9525
imp 190 105
spec 94 8 273
spec 9527 0 9528
subst 241 0 8 273 5332
mp 88 9529 9530
mp 92 273 9531
intro 9532
mp 9519 9526 9533
intro 9534
gen 9535
gen 9536
mp 184 9518 9537
intro 9538
= 131 20
imp 9540 83
all 9541
imp 9542 83
spec 143 8 273
imp 92 4847
imp 7020 9545
= 1189 20
imp 9547 83
all 9548
imp 9549 83
imp 92 3166
imp 9550 9551
all 9552
spec 109 9 273
spec 9553 0 9554
spec 9546 8 9555
imp 190 83
imp 9557 4847
imp 105 9558
spec 172 8 273
spec 9559 0 9560
mp 92 9561 273
mp 149 9562 273
mp 148 9556 9563
mp 166 9564 273
mp 9543 9544 9565
intro 9566
dne 9567
intro 9568
intro 9569
gen 9570
gen 9571
mp 177 9539 9572
intro 9573
mp 154 9227 273
spec 1191 0 273
= 5297 0
= 0 117
refl 119
law 9579
subst 9578 119 20 273 9580
subst 262 20 119 9581 3146
= 5297 112
refl 8
law 9584
subst 248 8 155 273 9585
+ 54 9493
+ 96 155
+ 111 9
= 0 9589
= 9589 0
+ 96 199
+ 111 614
= 9593 0
+ 54 97
+ 54 1180
= 9596 199
= 112 9418
spec 18 96 273
spec 9598 0 9599
refl 9595
law 9601
subst 9597 97 9493 9600 9602
+ 111 199
+ 54 112
= 9604 9605
+ 210 11
+ 8 1253
= 9607 9608
all 9609
spec 37 96 273
spec 9610 54 9611
spec 9606 0 9612
subst 9594 9595 9587 9603 9613
= 9589 112
refl 9588
law 9616
subst 9615 155 199 9484 9617
subst 9591 9592 9587 9614 9618
subst 9590 9588 9587 9619 9617
+ 559 0
+ 1902 8
= 9622 0
+ 1902 0
= 9624 9605
+ 614 0
= 9626 6908
all 9627
spec 26 54 273
spec 9628 96 9629
spec 9625 0 9630
subst 9623 9595 9587 9603 9631
= 5297 16
+ 96 54
spec 9598 54 9599
+ 111 54
= 0 9636
= 9636 0
= 334 155
refl 315
law 9640
subst 9639 314 96 2162 9641
addS 96 1
law 9643
subst 9638 315 601 9642 9644
refl 9634
law 9646
subst 9637 9634 601 9645 9647
subst 2887 9634 559 9635 9648
refl 1174
law 9650
subst 9633 601 559 9649 9651
subst 9577 9621 9587 9632 9652
subst 9577 9587 9588 9620 9653
subst 9583 155 8 9586 9654
subst 9577 119 20 9582 9655
mp 7017 9576 9656
intro 9657
mp 1193 273 9658
intro 9659
gen 9660
mp 158 9575 9661
intro 9662
dne 9663
mp 7020 273 9664
intro 9665
= 96 97
= 0 314
refl 295
law 9669
subst 9668 295 20 1942 9670
subst 9667 1 0 9233 9671
subst 596 28 8 273 9672
mp 40 273 9673
intro 9674
dne 9675
mp 7020 273 9676
intro 9677
mp 154 9666 9678
intro 9679
dne 9680
mp 7020 273 9681
intro 9682
gen 9683
mp 91 273 9684
intro 9685
dne 9686
intro 9687
intro 9688
gen 9689
gen 9690
mp 173 9574 9691
intro 9692
imp 185 4803
all 9694
imp 168 9695
all 9696
imp 86 83
= 11 1
imp 9699 83
all 9700
imp 9701 83
imp 9698 9702
all 9703
ind 168
spec 86 0 273
mp 86 273 9706
intro 9707
dne 9708
intro 9709
gen 9710
mp 9704 9705 9711
= 28 601
imp 9713 83
all 9714
imp 9715 83
= 11 1188
imp 9717 83
all 9718
imp 9719 83
spec 137 0 273
spec 136 20 9721
imp 1252 3160
spec 9723 0 273
= 1189 9
imp 9725 83
all 9726
imp 9727 83
imp 1251 9728
spec 137 20 273
spec 9729 0 9730
mp 105 9731 273
subst 3166 155 8 9586 9732
mp 7020 273 9733
intro 9734
mp 287 9724 9735
mp 5355 9722 9736
subst 9720 155 8 9586 9737
mp 9716 273 9738
intro 9739
gen 9740
mp 158 9575 9741
intro 9742
dne 9743
mp 4803 273 9744
intro 9745
= 11 601
imp 9747 83
all 9748
imp 9749 83
spec 86 9 273
subst 9750 1 0 9233 9751
mp 4803 273 9752
intro 9753
mp 154 9746 9754
intro 9755
dne 9756
intro 9757
gen 9758
intro 9759
gen 9760
mp 9697 9712 9761
mp 169 9693 9762
intro 9763
= 155 1
imp 9765 83
= 9 155
imp 9767 83
all 9768
imp 9769 83
imp 9766 9770
imp 160 9771
all 9772
imp 1145 83
= 1 155
imp 9775 83
all 9776
imp 9777 83
imp 9774 9778
ind 160
mp 1145 273 1151
intro 9781
dne 9782
intro 9783
mp 9779 9780 9784
= 155 155
spec 9768 0 273
refl 155
law 9788
mp 9786 9787 9789
intro 9790
intro 9791
intro 9792
gen 9793
mp 9773 9785 9794
mp 161 9764 9795
intro 9796
mp 148 9556 273
subst 248 8 0 273 9585
mp 241 9189 9799
mp 166 9798 9800
mp 9543 9544 9801
intro 9802
intro 9803
gen 9804
gen 9805
mp 152 9797 9806
intro 9807
nz 0
law 9809
= 6428 302
= 6797 2
= 9 1
imp 9812 9813
+ 0 130
= 9815 16
imp 9816 595
all 9817
spec 49 155 273
spec 9818 1 9819
spec 9814 8 9820
= 0 295
refl 302
law 9823
subst 9822 302 8 811 9824
subst 3458 8 302 9825 273
= 0 3191
+ 708 8
= 9828 0
= 6909 199
= 28 45
spec 18 8 273
spec 9831 0 9832
refl 6908
law 9834
subst 9830 11 16 9833 9835
+ 708 0
+ 54 28
= 9837 9838
spec 9628 8 9629
spec 9839 0 9840
subst 9829 6908 6577 9836 9841
= 3191 16
spec 9831 54 9832
+ 20 54
= 0 9845
= 9845 0
= 296 155
refl 348
law 9849
subst 9848 302 8 811 9850
addS 8 1
law 9852
subst 9847 348 9 9851 9853
refl 9470
law 9855
subst 9846 9470 9 9854 9856
subst 1755 9470 614 9844 9857
refl 10
law 9859
subst 9843 9 614 9858 9860
subst 3458 9626 6577 9842 9861
subst 9827 10 6577 9862 9860
+ 8 199
+ 20 614
= 9865 0
+ 20 199
= 9867 9838
+ 96 11
+ 8 97
= 9869 9870
all 9871
spec 37 8 273
spec 9872 54 9873
spec 9868 0 9874
subst 9866 6908 6577 9836 9875
= 6385 28
subst 9877 155 199 9484 6519
subst 6439 9864 6577 9876 9878
subst 6439 6577 10 9863 9879
subst 6439 10 302 9826 9880
mp 9811 9821 9881
mp 9765 9810 9882
mp 83 273 9883
intro 9884
gen 9885
mp 141 273 9886
intro 9887
dne 9888
intro 9889
gen 9890
mp 144 9808 9891
intro 9892
= 1174 130
imp 9894 83
all 9895
imp 9896 83
spec 9895 0 273
= 5284 155
= 0 119
refl 28
law 9901
subst 9900 28 8 273 9902
subst 248 8 28 9903 9585
+ 54 45
s 28
s 119
= 0 9907
= 9907 0
+ 45 54
+ 8 96
+ 9911 54
= 9912 0
+ 0 708
= 9864 6908
spec 37 0 273
spec 36 54 9916
spec 9915 20 9917
+ 0 9845
+ 8 9634
= 9920 11
= 97 9493
spec 18 20 273
spec 9922 54 9923
refl 9919
law 9925
subst 9921 9845 708 9924 9926
+ 9911 0
= 9928 9870
spec 26 0 273
spec 25 20 9930
spec 9929 54 9931
subst 9913 9919 9914 9927 9932
subst 9913 9914 9905 9918 9933
s 45
= 0 9912
+ 45 1
s 9937
+ 9911 1
s 9939
= 9940 155
add0 45
law 9942
refl 9938
law 9944
subst 9941 9937 45 9943 9945
addS 45 1
law 9947
subst 9913 9938 9935 9946 9948
refl 9910
law 9950
subst 9936 9910 9935 9949 9951
= 9907 155
spec 9922 0 9923
refl 9906
law 9955
subst 9953 28 45 9954 9956
subst 9909 9935 9910 9952 9957
subst 9909 9910 9905 9934 9958
subst 9908 9906 9905 9959 9956
+ 559 8
= 9961 0
+ 54 119
= 9963 199
refl 9838
law 9965
subst 9964 28 45 9954 9966
= 9621 9595
spec 9628 20 9629
spec 9968 0 9969
subst 9962 9838 9905 9967 9970
= 5284 16
= 0 9634
= 9634 0
= 315 155
refl 296
law 9976
subst 9975 295 20 1942 9977
addS 20 1
law 9979
subst 9974 296 130 9978 9980
refl 9845
law 9982
subst 9973 9845 130 9981 9983
subst 1771 9845 708 9924 9984
refl 131
law 9986
subst 9972 130 708 9985 9987
subst 7598 9837 9905 9971 9988
subst 7598 9905 9906 9960 9989
subst 9899 28 8 9904 9990
mp 132 9898 9991
intro 9992
mp 9897 273 9993
intro 9994
gen 9995
mp 91 273 9996
intro 9997
dne 9998
intro 9999
gen 10000
gen 10001
mp 138 9893 10002
intro 10003
+ 210 96
+ 10005 0
= 10006 117
imp 10007 83
all 10008
imp 10009 83
+ 209 111
+ 10011 0
= 10012 10005
imp 10013 83
all 10014
imp 10015 83
+ 10005 11
= 10017 117
spec 10014 11 273
+ 10011 21
= 10020 9493
= 0 210
= 0 4708
refl 4808
law 10024
subst 10023 4808 111 273 10025
refl 111
law 10027
subst 10022 111 4808 10026 10028
= 10020 5296
= 0 1180
refl 97
law 10032
subst 10031 97 20 273 10033
subst 262 20 97 10034 3146
= 10020 0
+ 96 210
+ 8 10037
+ 0 10038
+ 4808 97
+ 4708 1180
= 0 10041
= 10041 0
+ 8 210
+ 10044 9493
+ 20 209
+ 8 111
+ 10046 10047
= 10048 0
+ 0 10037
+ 8 10050
spec 9872 0 9873
spec 35 10037 10052
+ 210 9493
+ 8 10054
+ 209 10047
+ 20 10056
= 10057 28
= 10056 0
+ 0 10005
+ 8 10011
= 10061 11
+ 0 209
= 5291 10063
spec 18 210 273
spec 10064 96 10065
refl 10060
law 10067
subst 10062 10005 10037 10066 10068
+ 1397 11
+ 8 5305
= 10070 10071
all 10072
spec 37 210 273
spec 10073 0 10074
spec 9394 96 10075
subst 10059 10060 10050 10069 10076
refl 10055
law 10078
subst 10058 10054 10050 10077 10079
+ 10046 0
+ 20 5291
= 10081 10082
+ 119 0
= 10084 9869
all 10085
spec 26 8 273
spec 10086 210 10087
spec 10083 9493 10088
subst 10049 10055 10051 10080 10089
subst 10049 10051 10039 10053 10090
+ 10044 97
+ 10046 1180
= 10093 10081
refl 10092
law 10095
subst 10094 97 9493 9600 10096
+ 0 1180
= 10041 10098
spec 10064 8 10065
refl 10040
law 10101
subst 10099 4808 10044 10100 10102
subst 10043 10092 10045 10097 10103
subst 10043 10045 10039 10091 10104
subst 10042 10040 10039 10105 10102
+ 10037 16
+ 111 209
+ 10108 6377
= 10109 0
+ 0 10044
+ 96 10111
+ 8 10046
+ 111 10113
= 10114 0
+ 96 10044
+ 0 10116
+ 111 10046
+ 8 10118
= 10119 11
+ 111 28
+ 20 112
= 10121 10122
spec 9610 8 9611
spec 10123 210 10124
refl 10117
law 10126
subst 10120 10116 10038 10125 10127
+ 111 11
+ 8 112
= 10129 10130
spec 9610 0 9611
spec 10131 10044 10132
subst 10115 10117 10039 10128 10133
+ 210 16
+ 96 10135
+ 209 6377
+ 111 10137
= 10138 112
= 10137 0
+ 0 4808
+ 8 4708
= 10142 11
refl 10141
law 10144
subst 10143 4808 10044 10100 10145
spec 9394 8 10075
subst 10140 10141 10111 10146 10147
refl 10136
law 10149
subst 10139 10135 10111 10148 10150
+ 10108 0
+ 111 5291
= 10152 10153
+ 4808 0
= 10155 9607
all 10156
spec 26 96 273
spec 10157 210 10158
spec 10154 16 10159
subst 10110 10136 10112 10151 10160
subst 10110 10112 10039 10134 10161
+ 10037 11
+ 10108 21
= 10164 10152
refl 10163
law 10166
subst 10165 11 16 9833 10167
+ 0 21
= 10020 10169
refl 10017
law 10171
subst 10170 10005 10037 10066 10172
subst 10036 10163 10107 10168 10173
subst 10036 10107 10039 10162 10174
subst 10036 10039 10040 10106 10175
subst 10030 97 20 10035 10176
subst 10021 4808 111 10029 10177
mp 10018 10019 10178
intro 10179
mp 10016 273 10180
intro 10181
gen 10182
mp 100 273 10183
intro 10184
dne 10185
mp 10010 273 10186
intro 10187
gen 10188
mp 115 273 10189
intro 10190
dne 10191
intro 10192
intro 10193
gen 10194
gen 10195
gen 10196
gen 10197
mp 129 10004 10198
intro 10199
= 10129 20
spec 6724 11 273
+ 210 21
= 10203 0
= 10203 16
= 0 6727
refl 1180
law 10207
subst 10206 1180 96 273 10208
subst 1237 96 1180 10209 4852
+ 0 10047
+ 1180 0
+ 6727 8
= 0 10213
= 10213 0
+ 10047 0
+ 20 210
+ 10217 8
= 10218 0
+ 8 9418
spec 35 111 10052
+ 20 4808
= 10222 28
spec 9294 0 9295
refl 10130
law 10225
subst 10223 112 9418 10224 10226
+ 10217 0
+ 20 1253
= 10228 10229
spec 10086 111 10087
spec 10230 0 10231
subst 10219 10130 10220 10227 10232
subst 10219 10220 10211 10221 10233
= 10213 16
spec 9294 8 9295
refl 10212
law 10237
subst 10235 1180 10047 10236 10238
subst 10215 10216 10211 10234 10239
subst 10214 10212 10211 10240 10238
+ 111 16
+ 210 6377
= 10243 0
+ 8 6727
= 10245 11
refl 10098
law 10247
subst 10246 1180 10047 10236 10248
spec 9395 0 9396
spec 9609 8 10250
subst 10244 10098 10211 10249 10251
= 10203 1253
refl 10129
law 10254
subst 10253 11 16 9833 10255
subst 10204 10242 10211 10252 10256
subst 10204 10211 10212 10241 10257
subst 10205 1180 96 10210 10258
subst 10204 97 20 10035 10259
mp 10201 10202 10260
intro 10261
mp 6726 273 10262
intro 10263
gen 10264
mp 100 273 10265
intro 10266
dne 10267
mp 1232 273 10268
intro 10269
gen 10270
mp 100 273 10271
intro 10272
dne 10273
intro 10274
intro 10275
gen 10276
gen 10277
gen 10278
mp 110 10200 10279
intro 10280
= 302 0
spec 90 1 273
subst 982 8 0 273 811
mp 10282 10283 10284
intro 10285
intro 10286
gen 10287
gen 10288
mp 95 10281 10289
intro 10290
spec 84 0 273
mp 6 10292 9453
intro 10293
gen 10294
mp 87 10291 10295
intro 10296
* 191 8
= 10298 0
* 0 21
* 8 191
= 10301 0
* 0 20
+ 10303 64
* 8 96
* 8 20
+ 10305 10306
= 10307 0
+ 70 64
+ 9254 10306
= 10310 9256
spec 66 0 273
spec 65 8 10312
refl 10309
law 10314
subst 10311 64 59 10313 10315
+ 0 10306
= 10307 10317
spec 65 20 10312
refl 10304
law 10320
subst 10318 10303 70 10319 10321
subst 10308 10309 77 10316 10322
* 8 97
+ 10305 59
= 10324 10325
spec 74 0 273
spec 73 20 10327
spec 10326 8 10328
subst 10302 10304 77 10323 10329
* 191 0
* 0 191
= 10331 10332
spec 66 21 273
spec 10333 0 10334
subst 10299 10300 77 10330 10335
gen 10336
gen 10337
gen 10338
mp 81 10297 10339
intro 10340
* 20 6428
* 20 155
+ 69 10343
= 10342 10344
imp 72 10345
all 10346
* 8 2
* 8 1
+ 59 10349
= 10348 10350
ind 72
* 20 302
= 10353 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 10357 10358
* 20 1
= 0 10360
mul0 8
law 10362
refl 10349
law 10364
subst 10361 10349 1 10363 10365
refl 10356
law 10367
subst 10359 1 10349 10366 10368
= 0 10357
add0 59
law 10371
subst 10370 10356 59 10372 10368
subst 10355 10356 10350 10369 10373
= 10353 70
refl 10348
law 10376
subst 10375 2 0 756 10377
subst 10354 59 10350 10374 10378
mp 10351 10352 10379
* 96 6385
= 10381 0
* 20 12
* 96 6749
= 10384 0
+ 68 20
* 96 21
+ 10387 96
= 10388 0
+ 71 20
* 96 20
+ 10391 9254
+ 10392 96
= 10393 0
+ 70 20
+ 69 10395
+ 9254 96
+ 10391 10397
+ 10391 0
= 10398 10399
* 96 9
= 0 10401
mulS 20 0
law 10403
refl 10343
law 10405
subst 10402 10343 10395 10404 10406
refl 10396
law 10408
subst 10400 10395 10343 10407 10409
+ 10392 0
+ 10391 9256
= 10411 10412
* 111 96
+ 10414 8
+ 10415 0
+ 10414 11
= 10416 10417
all 10418
spec 26 69 273
spec 10419 70 10420
spec 10413 20 10421
subst 10394 10396 10344 10410 10422
= 10388 9493
refl 10386
law 10425
subst 10424 68 71 273 10426
subst 10389 10390 10344 10423 10427
mulS 20 11
law 10429
subst 10385 10386 10344 10428 10430
* 96 0
= 10381 10432
addS 8 0
law 10434
refl 10342
law 10436
subst 10433 6428 12 10435 10437
subst 10382 10383 10344 10431 10438
intro 10439
gen 10440
mp 10347 10380 10441
gen 10442
gen 10443
mp 75 10341 10444
intro 10445
* 8 155
* 155 8
= 10447 10448
imp 65 10449
all 10450
* 0 1
= 10452 51
ind 65
= 10349 0
= 0 363
refl 51
law 10457
subst 10456 51 1 830 10458
mul0 0
law 10460
subst 10455 1 51 10459 10461
mp 10453 10454 10462
* 20 9
= 10464 0
+ 59 8
+ 69 20
= 10467 0
+ 64 8
* 9 20
= 0 10470
spec 62 0 273
spec 61 8 10472
refl 10448
law 10474
subst 10471 10448 10469 10473 10475
= 10467 45
refl 10466
law 10478
subst 10477 59 64 273 10479
subst 10468 10469 10448 10476 10480
mulS 8 0
law 10482
subst 10465 10466 10448 10481 10483
intro 10484
gen 10485
mp 10451 10463 10486
gen 10487
mp 67 10446 10488
intro 10489
* 9 155
+ 10447 155
= 10491 10492
imp 61 10493
all 10494
* 155 1
+ 10452 1
= 10496 10497
ind 61
* 9 1
= 10500 0
+ 10349 1
= 0 10502
add0 10452
law 10504
refl 10497
law 10506
subst 10503 10497 10452 10505 10507
= 0 10349
refl 10452
law 10510
subst 10509 10452 1 10461 10511
subst 1115 10452 10497 10508 10512
mul0 155
law 10514
subst 10501 1 10497 10513 10515
mp 10498 10499 10516
* 130 9
= 10518 0
+ 58 9
* 130 8
+ 10521 130
= 10522 0
+ 60 9
+ 69 8
+ 10525 130
= 10526 0
+ 60 8
s 10528
+ 10525 20
s 10530
= 10531 0
+ 10466 0
s 10533
+ 10467 8
s 10535
= 10536 0
+ 10466 155
+ 10467 9
= 10539 6797
= 0 10464
refl 10447
law 10542
subst 10541 10447 10466 10483 10543
refl 10538
law 10545
subst 10540 10466 10447 10544 10546
= 0 10539
addS 10466 0
law 10549
subst 10548 10538 10534 10550 10546
subst 10537 10538 10492 10547 10551
= 10531 155
+ 10525 0
+ 10358 8
= 10554 10555
+ 10391 8
+ 10557 0
+ 10399 8
= 10558 10559
all 10560
spec 32 59 273
spec 10561 0 10562
spec 10556 8 10563
refl 10529
law 10565
subst 10553 10528 10533 10564 10566
subst 10532 10534 10492 10552 10567
addS 60 8
law 10569
subst 10527 10529 10492 10568 10570
= 10522 9815
refl 10520
law 10573
subst 10572 58 60 273 10574
subst 10523 10524 10492 10571 10575
mulS 9 0
law 10577
subst 10519 10520 10492 10576 10578
intro 10579
gen 10580
mp 10495 10517 10581
gen 10582
mp 63 10490 10583
intro 10584
* 54 155
= 10586 155
imp 56 10587
all 10588
* 54 1
= 10590 1
ind 56
mul0 54
law 10593
mp 10591 10592 10594
* 54 9
= 10596 0
+ 357 54
= 10598 0
s 1513
+ 357 1
s 10601
= 10602 0
s 55
s 357
= 10605 155
refl 10604
law 10607
subst 10606 55 0 273 10608
= 10602 155
add0 55
law 10611
refl 10600
law 10613
subst 10610 1513 55 10612 10614
subst 10603 10604 155 10609 10615
addS 55 1
law 10617
subst 10599 10600 155 10616 10618
mulS 54 0
law 10620
subst 10597 2509 155 10619 10621
intro 10622
gen 10623
mp 10589 10595 10624
mp 57 10585 10625
intro 10626
* 1 155
= 10628 1
imp 52 10629
all 10630
* 1 1
= 10632 1
ind 52
mul0 1
law 10635
mp 10633 10634 10636
* 1 9
= 10638 0
+ 363 1
= 10640 0
add0 51
law 10642
subst 10641 51 1 273 10643
mulS 1 0
law 10645
subst 10639 542 1 10644 10646
intro 10647
gen 10648
mp 10631 10637 10649
mp 53 10627 10650
intro 10651
= 97 28
= 96 20
imp 10653 10654
= 112 11
imp 10656 1124
all 10657
spec 43 20 273
spec 10658 8 10659
spec 10655 0 10660
= 119 0
= 9911 0
spec 17 8 9468
subst 10663 16 11 10664 273
subst 10662 45 11 10665 9954
mp 39 10661 10666
intro 10667
gen 10668
gen 10669
gen 10670
mp 50 10652 10671
intro 10672
+ 20 155
= 10674 6428
imp 10675 40
imp 41 10676
all 10677
= 302 2
imp 10679 88
ind 41
subst 982 2 0 756 273
subst 190 302 0 10682 9825
intro 10683
mp 10680 10681 10684
= 9906 12
inj 28 11
law 10687
= 3188 0
subst 10689 6428 12 10435 273
= 0 3188
addS 20 0
law 10692
refl 10674
law 10694
subst 10691 10674 9906 10693 10695
subst 9909 10674 12 10690 10696
mp 10686 10688 10697
mp 39 273 10698
intro 10699
intro 10700
gen 10701
mp 10678 10685 10702
gen 10703
gen 10704
mp 44 10673 10705
intro 10706
+ 96 21
= 10708 0
+ 6377 0
+ 6395 0
+ 20 97
= 10711 10712
spec 10086 20 10087
spec 10713 0 10714
= 8687 16
spec 9922 8 9923
refl 22
law 10718
subst 10716 21 6377 10717 10719
subst 8934 10710 34 10715 10720
= 0 8687
+ 96 28
= 6982 10723
= 10212 10129
all 10725
spec 26 20 273
spec 10726 8 10727
spec 10724 0 10728
subst 10722 22 23 10729 10719
subst 10709 22 34 10721 10730
gen 10731
gen 10732
gen 10733
mp 38 10707 10734
intro 10735
+ 20 16
+ 119 20
= 0 10738
spec 10726 0 10727
spec 10085 8 10740
refl 29
law 10742
subst 10739 29 10737 10741 10743
= 10708 97
refl 23
law 10746
subst 10745 11 16 9833 10747
subst 10709 10737 29 10744 10748
subst 8934 23 29 10749 10729
gen 10750
gen 10751
gen 10752
mp 33 10736 10753
intro 10754
+ 21 155
+ 20 6428
= 10756 10757
imp 24 10758
all 10759
+ 11 1
+ 8 2
= 10761 10762
ind 24
+ 21 1
= 10765 0
= 21 28
= 0 302
refl 2
law 10769
subst 10768 2 0 756 10770
refl 11
law 10772
subst 10767 0 2 10771 10773
add0 11
law 10775
subst 10766 11 10762 10774 10776
mp 10763 10764 10777
+ 191 9
= 10779 0
s 23
s 10708
= 10782 0
+ 20 12
+ 96 6749
= 10785 97
subst 6438 6428 12 10435 6519
refl 10784
law 10788
subst 10786 12 6428 10787 10789
= 0 10785
addS 20 11
law 10792
subst 10791 10784 10781 10793 10789
subst 10783 10784 10757 10790 10794
= 8778 155
refl 8829
law 10797
subst 10796 22 23 273 10798
subst 8929 10781 10757 10795 10799
addS 21 0
law 10801
subst 10780 8829 10757 10800 10802
intro 10803
gen 10804
mp 10760 10778 10805
gen 10806
gen 10807
mp 27 10755 10808
intro 10809
= 6428 347
imp 17 10811
all 10812
= 2 5
ind 17
= 0 804
refl 5
law 10817
subst 10816 5 0 9453 10818
subst 10282 0 5 10819 756
mp 10814 10815 10820
spec 14 0 273
spec 13 8 10822
subst 361 347 6429 10823 840
= 6749 155
refl 12
law 10826
subst 10825 11 16 273 10827
subst 6907 6429 347 10824 10828
subst 6439 12 347 10829 10435
intro 10830
gen 10831
mp 10813 10821 10832
gen 10833
mp 19 10810 10834
intro 10835
+ 9 155
s 6428
= 10837 10838
imp 13 10839
all 10840
+ 155 1
= 10842 9473
ind 13
+ 9 1
= 10845 0
subst 9767 0 2 10771 9789
add0 155
law 10848
subst 10846 155 9473 10847 10849
mp 10843 10844 10850
+ 130 9
= 10852 0
s 10
s 3191
= 10855 0
s 12
s 6749
= 10858 155
refl 10857
law 10860
subst 10859 12 6428 10787 10861
= 10855 155
refl 10854
law 10864
subst 10863 10 12 273 10865
subst 10856 10857 10838 10862 10866
addS 9 0
law 10868
subst 10853 10854 10838 10867 10869
intro 10870
gen 10871
mp 10841 10851 10872
gen 10873
mp 15 10836 10874
intro 10875
+ 1 155
= 10877 155
imp 6 10878
all 10879
ind 6
mp 540 10881 762
+ 1 9
= 10883 0
s 5
s 804
= 10886 155
refl 10885
law 10888
subst 10887 5 0 273 10889
addS 1 0
law 10891
subst 10884 10885 155 10890 10892
intro 10893
gen 10894
mp 10880 10882 10895
mp 7 10876 10896
intro 10897
gen 756
mp 4 10898 10899"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 9 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ n0)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ n0)) → False)) → False) → (((((n1 = n2) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ n0)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n2) → False)) → False) → (n4 = n3)) → ((((∀ n5 : Nat, (((n2 + n5) = n3) → False)) → False) → (n4 = (Nat.succ n3))) → False)) → False) → (n4 = n1)))) → False)) → False) → False)) → False)) → ((∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n2) → False)) → False) → (n4 = n3)) → ((((∀ n5 : Nat, (((n2 + n5) = n3) → False)) → False) → (n4 = (Nat.succ n3))) → False)) → False) → ((n4 = n2) → False)))) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ n0))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ n0))) → ((((n1 = n2) → False) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ n0))) → ((((∃ n5 : Nat, (((Nat.succ n3) + n5) = n2)) → (n4 = n3)) ∧ ((∃ n5 : Nat, ((n2 + n5) = n3)) → (n4 = (Nat.succ n3)))) → (n4 = n1))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ n3) + n5) = n2)) → (n4 = n3)) ∧ ((∃ n5 : Nat, ((n2 + n5) = n3)) → (n4 = (Nat.succ n3)))) → ((n4 = n2) → False)))))))))) :=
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
