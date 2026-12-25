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
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
z
s 11
+ 2 12
v n1
s 14
= 13 15
imp 10 16
+ 5 2
= 18 0
imp 19 7
all 20
imp 21 7
= 2 15
imp 22 23
imp 24 7
imp 17 25
imp 26 7
= 4 11
= 2 14
imp 28 29
imp 27 30
all 31
all 32
all 33"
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
s 96
+ 228 0
= 229 130
imp 230 83
all 231
imp 232 83
+ 0 54
= 234 9
imp 233 235
= 131 96
imp 237 83
all 238
imp 239 83
= 0 9
imp 240 241
hyp
spec 173 0 243
spec 172 8 244
= 229 8
imp 246 83
all 247
imp 248 83
imp 249 83
= 11 96
imp 251 83
all 252
imp 253 83
imp 250 254
spec 226 8 243
spec 255 0 256
+ 130 8
s 258
+ 259 0
= 260 258
imp 261 83
all 262
imp 263 83
spec 143 10 243
+ 8 54
+ 266 130
+ 267 0
= 268 258
imp 269 83
all 270
imp 271 83
= 260 267
imp 273 83
all 274
imp 275 83
+ 228 20
s 277
+ 278 0
+ 20 54
+ 280 228
= 279 281
imp 282 83
all 283
imp 284 83
+ 281 0
= 286 8
imp 287 83
all 288
imp 289 83
= 279 8
imp 291 83
all 292
imp 293 83
imp 290 294
imp 285 295
s 111
+ 297 96
s 298
+ 299 0
= 300 20
imp 301 83
all 302
imp 303 83
= 300 8
imp 305 83
all 306
imp 307 83
imp 92 308
imp 304 309
all 310
+ 234 9
s 10
spec 109 313 243
spec 311 312 314
spec 296 10 315
+ 313 1
= 317 312
spec 274 1 243
+ 259 1
= 320 0
* 54 8
s 54
+ 195 323
+ 322 324
+ 55 325
= 0 267
= 267 0
* 1 8
+ 195 54
+ 329 330
+ 55 331
+ 322 330
+ 51 333
+ 332 334
+ 331 333
= 336 325
+ 54 1
= 338 54
* 1 96
+ 340 54
+ 195 341
* 54 20
+ 343 341
+ 342 344
+ 340 323
+ 343 346
= 345 347
+ 55 342
+ 51 344
+ 349 350
+ 55 347
= 351 352
imp 348 353
imp 339 354
* 1 111
+ 356 54
+ 340 357
* 54 96
+ 359 357
+ 358 360
= 361 8
+ 55 358
+ 51 360
+ 363 364
+ 55 8
= 365 366
imp 362 367
imp 339 368
all 369
= 338 20
* 1 203
+ 372 54
+ 356 373
* 54 111
+ 375 373
+ 374 376
= 377 8
+ 55 374
+ 51 376
+ 379 380
= 381 213
imp 378 382
imp 371 383
all 384
all 385
* 1 202
+ 387 54
+ 372 388
+ 389 96
= 390 8
+ 55 389
+ 51 96
+ 392 393
= 394 213
imp 391 395
imp 371 396
all 397
all 398
all 399
+ 55 111
+ 401 393
= 402 213
imp 207 403
imp 371 404
all 405
all 406
all 407
all 408
+ 54 203
= 410 20
+ 401 211
= 412 213
imp 207 413
imp 411 414
all 415
all 416
all 417
all 418
all 419
spec 222 54 243
spec 420 1 421
spec 409 331 422
spec 400 333 423
spec 386 54 424
spec 370 325 425
spec 355 0 426
spec 3 54 243
mp 339 427 428
+ 330 330
= 430 324
+ 1 54
= 432 54
+ 341 341
= 434 346
+ 51 341
+ 55 341
+ 436 437
+ 55 346
= 438 439
imp 435 440
imp 433 441
+ 357 357
= 443 8
+ 51 357
+ 55 357
+ 445 446
= 447 366
imp 444 448
imp 433 449
all 450
= 432 20
+ 373 373
= 453 8
+ 51 373
+ 55 373
+ 455 456
= 457 213
imp 454 458
imp 452 459
all 460
all 461
+ 388 96
= 463 8
+ 51 388
+ 55 96
+ 465 466
= 467 213
imp 464 468
imp 452 469
all 470
all 471
all 472
+ 51 111
+ 474 466
= 475 213
imp 207 476
imp 452 477
all 478
all 479
all 480
all 481
+ 1 203
= 483 20
+ 474 211
= 485 213
imp 207 486
imp 484 487
all 488
all 489
all 490
all 491
all 492
spec 222 1 243
spec 493 54 494
spec 482 330 495
spec 473 330 496
spec 462 54 497
spec 451 324 498
spec 442 8 499
spec 6 54 243
mp 433 500 501
+ 54 54
= 503 323
+ 1 1
= 505 1
+ 51 54
+ 507 507
+ 51 323
= 508 509
imp 504 510
imp 506 511
= 503 8
+ 51 8
= 508 514
imp 513 515
imp 506 516
all 517
= 505 20
= 508 213
imp 513 520
imp 519 521
all 522
all 523
+ 54 96
= 525 8
+ 507 393
= 527 213
imp 526 528
imp 519 529
all 530
all 531
all 532
+ 474 393
= 534 213
imp 207 535
imp 519 536
all 537
all 538
all 539
all 540
spec 493 1 494
spec 541 54 542
spec 533 54 543
spec 524 1 544
spec 518 323 545
spec 512 20 546
spec 3 1 243
mp 506 547 548
= 503 0
s 338
= 551 147
refl 551
law 553
subst 552 338 54 428 554
addS 54 1
law 556
subst 550 551 323 555 557
mp 504 549 558
mp 431 502 559
mp 337 429 560
= 9 334
= 234 332
+ 322 342
= 266 564
= 130 0
+ 564 0
= 267 567
imp 566 568
imp 565 569
= 280 8
= 228 0
= 281 11
imp 572 573
imp 571 574
all 575
+ 96 54
= 577 8
+ 577 20
= 579 11
imp 183 580
imp 578 581
all 582
all 583
spec 190 234 243
spec 584 9 585
spec 576 332 586
spec 570 334 587
= 266 0
+ 195 1
+ 329 590
+ 55 591
+ 51 331
+ 592 593
+ 591 331
= 595 331
+ 340 1
+ 195 597
+ 598 342
= 599 342
+ 55 598
+ 51 342
+ 601 602
= 603 349
imp 600 604
imp 339 605
+ 356 1
+ 340 607
+ 608 358
= 609 8
+ 55 608
+ 51 358
+ 611 612
= 613 366
imp 610 614
imp 339 615
all 616
+ 372 1
+ 356 618
+ 619 374
= 620 8
+ 55 619
+ 51 374
+ 622 623
= 624 213
imp 621 625
imp 371 626
all 627
all 628
+ 387 1
+ 372 630
+ 631 96
= 632 8
+ 55 631
+ 634 393
= 635 213
imp 633 636
imp 371 637
all 638
all 639
all 640
spec 409 591 422
spec 641 331 642
spec 629 54 643
spec 617 331 644
spec 606 0 645
mp 339 646 428
+ 590 330
= 648 330
+ 597 341
= 650 341
+ 51 597
+ 652 436
= 653 436
imp 651 654
imp 506 655
+ 607 357
= 657 8
+ 51 607
+ 659 445
= 660 514
imp 658 661
imp 506 662
all 663
+ 618 373
= 665 8
+ 51 618
+ 667 455
= 668 213
imp 666 669
imp 519 670
all 671
all 672
+ 630 96
= 674 8
+ 51 630
+ 676 393
= 677 213
imp 675 678
imp 519 679
all 680
all 681
all 682
spec 541 590 542
spec 683 330 684
spec 673 1 685
spec 664 330 686
spec 656 8 687
mp 506 688 548
+ 51 1
+ 690 507
= 691 507
imp 433 692
imp 506 693
= 432 8
= 691 514
imp 695 696
imp 506 697
all 698
= 691 213
imp 695 700
imp 519 701
all 702
all 703
+ 1 96
= 705 8
+ 690 393
= 707 213
imp 706 708
imp 519 709
all 710
all 711
all 712
spec 541 1 542
spec 713 54 714
spec 704 1 715
spec 699 54 716
spec 694 20 717
mp 506 718 548
mp 433 719 501
mp 649 689 720
mp 596 647 721
= 54 593
= 0 592
+ 322 598
= 8 725
= 54 0
+ 725 0
= 266 728
imp 727 729
imp 726 730
= 280 11
imp 727 732
imp 40 733
all 734
spec 190 0 243
spec 189 54 736
spec 735 592 737
spec 731 593 738
= 0 725
= 725 0
add0 0
law 742
+ 0 591
+ 8 598
= 745 11
= 598 0
add0 1
law 748
+ 1 590
+ 1 597
= 751 5
= 597 0
= 597 2
spec 52 20 243
refl 590
law 756
subst 754 195 1 755 757
subst 753 505 1 749 758
refl 750
law 760
subst 752 590 1 759 761
+ 0 597
= 598 763
spec 52 8 243
refl 591
law 766
subst 764 329 1 765 767
subst 747 750 505 762 768
subst 747 505 1 749 769
refl 744
law 771
subst 746 591 1 770 772
+ 0 598
= 725 774
spec 56 0 243
refl 592
law 777
subst 775 55 0 776 778
subst 741 744 2 773 779
subst 741 2 0 743 780
subst 740 592 0 781 778
mp 724 739 782
= 54 331
+ 329 0
= 54 785
imp 727 786
spec 200 0 243
spec 199 54 788
spec 787 331 789
= 54 330
= 54 196
imp 727 792
+ 340 0
= 8 794
imp 88 795
all 796
spec 200 8 243
spec 797 54 798
spec 793 330 799
= 54 54
= 54 794
imp 727 802
+ 356 0
= 8 804
imp 88 805
all 806
spec 200 20 243
spec 807 54 808
spec 803 54 809
refl 54
law 811
mp 801 810 812
mp 791 800 813
mp 784 790 814
mp 723 783 815
subst 589 594 332 722 816
mp 563 588 817
+ 54 8
+ 54 20
= 820 0
+ 322 590
+ 51 822
+ 593 823
+ 331 822
= 825 333
+ 343 597
+ 342 827
= 828 344
+ 51 827
+ 602 830
= 831 350
imp 829 832
imp 506 833
+ 359 607
+ 358 835
= 836 8
+ 51 835
+ 612 838
= 839 514
imp 837 840
imp 506 841
all 842
+ 375 618
+ 374 844
= 845 8
+ 51 844
+ 623 847
= 848 213
imp 846 849
imp 519 850
all 851
all 852
+ 51 389
+ 854 393
= 855 213
imp 391 856
imp 519 857
all 858
all 859
all 860
spec 541 331 542
spec 861 822 862
spec 853 1 863
spec 843 333 864
spec 834 0 865
mp 506 866 548
+ 330 590
= 868 330
+ 341 597
= 870 341
+ 55 597
+ 436 872
= 873 437
imp 871 874
imp 433 875
+ 357 607
= 877 8
+ 55 607
+ 445 879
= 880 366
imp 878 881
imp 433 882
all 883
+ 373 618
= 885 8
+ 55 618
+ 455 887
= 888 213
imp 886 889
imp 452 890
all 891
all 892
spec 473 590 496
spec 893 54 894
spec 884 330 895
spec 876 8 896
mp 433 897 501
+ 507 690
= 899 507
imp 339 900
imp 506 901
= 338 8
= 899 514
imp 903 904
imp 506 905
all 906
= 899 213
imp 903 908
imp 519 909
all 910
all 911
spec 533 1 543
spec 912 1 913
spec 907 54 914
spec 902 20 915
mp 506 916 548
mp 339 917 428
mp 869 898 918
mp 826 867 919
= 8 823
+ 329 342
= 54 922
+ 922 0
= 820 924
imp 183 925
imp 923 926
= 54 8
= 96 0
= 525 11
imp 929 930
imp 928 931
all 932
= 820 11
imp 183 934
imp 928 935
all 936
all 937
spec 190 54 243
spec 938 8 939
spec 933 593 940
spec 927 823 941
mp 723 942 815
+ 329 827
= 0 944
= 944 0
+ 1 8
spec 6 8 243
+ 1 822
+ 1 827
= 950 5
= 827 0
+ 8 1
add0 8
law 954
+ 8 590
+ 20 597
= 957 28
refl 956
law 959
subst 958 590 1 759 960
= 827 763
spec 56 8 243
refl 822
law 964
subst 962 322 8 963 965
subst 952 956 953 961 966
subst 952 953 8 955 967
refl 949
law 969
subst 951 822 8 968 970
+ 0 827
= 944 972
spec 52 0 243
refl 823
law 975
subst 973 51 1 974 976
subst 946 949 947 971 977
subst 946 947 8 948 978
subst 945 823 8 979 976
mp 921 943 980
subst 821 824 334 920 981
spec 193 8 243
subst 566 819 334 982 983
mp 562 818 984
subst 328 335 326 561 985
refl 312
law 987
subst 327 312 326 986 988
+ 51 591
+ 326 990
+ 325 591
= 992 325
+ 347 598
= 994 347
+ 51 598
+ 352 996
= 997 352
imp 995 998
imp 339 999
+ 356 323
+ 359 1001
+ 1002 608
= 1003 8
+ 55 1002
+ 51 608
+ 1005 1006
= 1007 366
imp 1004 1008
imp 339 1009
all 1010
+ 372 323
+ 375 1012
+ 1013 619
= 1014 8
+ 55 1013
+ 51 619
+ 1016 1017
= 1018 213
imp 1015 1019
imp 371 1020
all 1021
all 1022
* 54 203
+ 387 323
+ 1024 1025
+ 1026 96
= 1027 8
+ 55 1026
+ 1029 393
= 1030 213
imp 1028 1031
imp 371 1032
all 1033
all 1034
all 1035
spec 409 325 422
spec 1036 591 1037
spec 1023 54 1038
spec 1011 325 1039
spec 1000 0 1040
mp 339 1041 428
+ 324 590
= 1043 324
+ 346 597
= 1045 346
+ 439 652
= 1047 439
imp 1046 1048
imp 339 1049
+ 1001 607
= 1051 8
+ 55 1001
+ 1053 659
= 1054 366
imp 1052 1055
imp 339 1056
all 1057
+ 1012 618
= 1059 8
+ 55 1012
+ 1061 667
= 1062 213
imp 1060 1063
imp 371 1064
all 1065
all 1066
+ 1025 96
= 1068 8
+ 55 1025
+ 1070 393
= 1071 213
imp 1069 1072
imp 371 1073
all 1074
all 1075
all 1076
spec 409 324 422
spec 1077 590 1078
spec 1067 54 1079
spec 1058 324 1080
spec 1050 8 1081
mp 339 1082 428
+ 323 1
= 1084 323
+ 509 690
= 1086 509
imp 1085 1087
imp 506 1088
= 1084 8
= 1086 514
imp 1090 1091
imp 506 1092
all 1093
= 1086 213
imp 1090 1095
imp 519 1096
all 1097
all 1098
+ 323 96
= 1100 8
+ 509 393
= 1102 213
imp 1101 1103
imp 519 1104
all 1105
all 1106
all 1107
spec 541 323 542
spec 1108 1 1109
spec 1099 1 1110
spec 1094 323 1111
spec 1089 20 1112
mp 506 1113 548
spec 3 323 243
mp 1085 1114 1115
mp 1044 1083 1116
mp 993 1042 1117
= 1 990
= 313 326
+ 322 347
= 259 1121
= 1 0
+ 1121 0
= 320 1124
imp 1123 1125
imp 1122 1126
= 278 8
+ 278 1
= 1129 11
imp 1123 1130
imp 1128 1131
all 1132
= 299 8
+ 299 20
= 1135 11
imp 183 1136
imp 1134 1137
all 1138
all 1139
spec 190 313 243
spec 1140 1 1141
spec 1133 326 1142
spec 1127 990 1143
= 259 0
+ 54 10
+ 54 258
= 1147 0
+ 55 333
+ 593 1149
+ 55 344
+ 602 1151
= 1152 352
imp 348 1153
imp 433 1154
+ 55 360
+ 612 1156
= 1157 366
imp 362 1158
imp 433 1159
all 1160
+ 55 376
+ 623 1162
= 1163 213
imp 378 1164
imp 452 1165
all 1166
all 1167
+ 854 466
= 1169 213
imp 391 1170
imp 452 1171
all 1172
all 1173
all 1174
spec 482 331 495
spec 1175 333 1176
spec 1168 54 1177
spec 1161 325 1178
spec 1155 0 1179
mp 433 1180 501
mp 337 1181 560
= 10 1149
= 258 0
= 1147 924
imp 1184 1185
imp 923 1186
= 277 0
+ 54 277
= 1189 11
imp 1188 1190
imp 928 1191
all 1192
spec 938 10 939
spec 1193 593 1194
spec 1187 1149 1195
mp 723 1196 815
+ 334 592
+ 333 591
= 1199 333
+ 344 598
= 1201 344
+ 350 601
= 1203 1151
imp 1202 1204
imp 433 1205
+ 360 608
= 1207 8
+ 364 611
= 1209 366
imp 1208 1210
imp 433 1211
all 1212
+ 376 619
= 1214 8
+ 380 622
= 1216 213
imp 1215 1217
imp 452 1218
all 1219
all 1220
+ 1024 388
+ 1222 96
= 1223 8
+ 51 1222
+ 1225 466
= 1226 213
imp 1224 1227
imp 452 1228
all 1229
all 1230
all 1231
spec 482 333 495
spec 1232 591 1233
spec 1221 54 1234
spec 1213 333 1235
spec 1206 0 1236
mp 433 1237 501
+ 437 652
= 1239 437
imp 871 1240
imp 339 1241
+ 446 659
= 1243 366
imp 878 1244
imp 339 1245
all 1246
+ 456 667
= 1248 213
imp 886 1249
imp 371 1250
all 1251
all 1252
+ 55 388
+ 1254 393
= 1255 213
imp 464 1256
imp 371 1257
all 1258
all 1259
all 1260
spec 409 330 422
spec 1261 590 1262
spec 1253 54 1263
spec 1247 330 1264
spec 1242 8 1265
mp 339 1266 428
mp 869 1267 918
mp 1200 1238 1268
+ 329 344
= 130 1270
+ 1270 0
= 258 1272
imp 88 1273
imp 1271 1274
= 228 8
= 277 11
imp 183 1277
imp 1276 1278
all 1279
= 297 8
+ 297 20
= 1282 11
imp 183 1283
imp 1281 1284
all 1285
all 1286
spec 190 9 243
spec 1287 0 1288
spec 1280 334 1289
spec 1275 592 1290
mp 562 1291 984
mp 724 1292 782
subst 1184 1198 1149 1269 1293
mp 1183 1197 1294
subst 1148 1150 326 1182 1295
spec 193 10 243
subst 1145 1146 326 1296 1297
mp 1120 1144 1298
= 1 591
= 1 785
imp 1123 1301
spec 199 1 788
spec 1302 591 1303
= 1 590
= 1 196
imp 1123 1306
spec 797 1 798
spec 1307 590 1308
= 1 1
= 1 794
imp 1123 1311
spec 807 1 808
spec 1312 1 1313
refl 1
law 1315
mp 1310 1314 1316
mp 1305 1309 1317
mp 1300 1304 1318
mp 1119 1299 1319
subst 321 991 326 1118 1320
subst 321 326 312 989 1321
mp 318 319 1322
intro 1323
mp 276 316 1324
+ 266 0
= 1326 130
imp 1327 83
all 1328
imp 1329 83
+ 280 0
= 1331 228
imp 1332 83
all 1333
imp 1334 83
+ 228 8
= 286 1336
imp 1337 83
all 1338
imp 1339 83
imp 249 1340
imp 1335 1341
+ 577 0
= 1343 297
imp 1344 83
all 1345
imp 1346 83
+ 579 0
+ 297 8
= 1348 1349
imp 1350 83
all 1351
imp 1352 83
imp 92 1353
imp 1347 1354
all 1355
+ 111 54
+ 1357 0
= 1358 96
imp 1359 83
all 1360
imp 1361 83
+ 1357 20
+ 1363 0
= 1364 119
imp 1365 83
all 1366
imp 1367 83
imp 92 1368
imp 1362 1369
all 1370
all 1371
spec 128 234 243
spec 1372 9 1373
spec 1356 9 1374
spec 1342 0 1375
= 1331 8
imp 1377 83
all 1378
imp 1379 83
imp 589 1380
spec 94 234 243
spec 1381 9 1382
mp 235 1383 243
mp 1330 1376 1384
mp 166 1385 243
mp 272 1325 1386
mp 264 265 1387
intro 1388
mp 224 257 1389
mp 158 245 1390
imp 178 83
spec 226 0 243
spec 225 8 1393
+ 266 20
s 1395
+ 1396 0
= 1397 1395
imp 1398 83
all 1399
imp 1400 83
+ 234 8
spec 143 1402 243
+ 130 9
+ 1404 0
= 1405 1395
imp 1406 83
all 1407
imp 1408 83
= 1397 1404
imp 1410 83
all 1411
imp 1412 83
+ 280 96
s 1414
+ 1415 0
+ 228 130
= 1416 1417
imp 1418 83
all 1419
imp 1420 83
+ 1417 0
= 1422 8
imp 1423 83
all 1424
imp 1425 83
= 1416 8
imp 1427 83
all 1428
imp 1429 83
imp 1426 1430
imp 1421 1431
+ 577 111
s 1433
+ 1434 0
= 1435 20
imp 1436 83
all 1437
imp 1438 83
= 1435 8
imp 1440 83
all 1441
imp 1442 83
imp 92 1443
imp 1439 1444
all 1445
+ 9 147
s 1402
spec 109 1448 243
spec 1446 1447 1449
spec 1432 1402 1450
+ 1448 1
= 1452 1447
spec 1411 1 243
+ 1396 1
= 1455 0
= 0 1404
= 1404 0
+ 334 332
+ 333 331
= 1460 325
+ 344 342
= 1462 347
+ 350 349
= 1464 352
imp 1463 1465
imp 433 1466
+ 360 358
= 1468 8
+ 364 363
= 1470 366
imp 1469 1471
imp 433 1472
all 1473
+ 376 374
= 1475 8
+ 380 379
= 1477 213
imp 1476 1478
imp 452 1479
all 1480
all 1481
spec 1232 331 1233
spec 1482 54 1483
spec 1474 325 1484
spec 1467 0 1485
mp 433 1486 501
+ 437 436
= 1488 439
imp 435 1489
imp 339 1490
+ 446 445
= 1492 366
imp 444 1493
imp 339 1494
all 1495
+ 456 455
= 1497 213
imp 454 1498
imp 371 1499
all 1500
all 1501
spec 1261 330 1262
spec 1502 54 1503
spec 1496 324 1504
spec 1491 8 1505
mp 339 1506 428
mp 431 1507 559
mp 1461 1487 1508
= 147 332
= 9 0
= 1404 1272
imp 1511 1512
imp 1271 1513
= 1417 11
imp 566 1515
imp 1276 1516
all 1517
spec 1287 147 1288
spec 1518 334 1519
spec 1514 332 1520
mp 562 1521 984
= 819 0
+ 593 592
+ 331 591
= 1525 331
+ 342 598
= 1527 342
+ 602 601
= 1529 349
imp 1528 1530
imp 433 1531
+ 358 608
= 1533 8
+ 612 611
= 1535 366
imp 1534 1536
imp 433 1537
all 1538
+ 374 619
= 1540 8
+ 623 622
= 1542 213
imp 1541 1543
imp 452 1544
all 1545
all 1546
spec 1175 591 1176
spec 1547 54 1548
spec 1539 331 1549
spec 1532 0 1550
mp 433 1551 501
+ 436 652
= 1553 436
imp 871 1554
imp 506 1555
+ 445 659
= 1557 514
imp 878 1558
imp 506 1559
all 1560
+ 455 667
= 1562 213
imp 886 1563
imp 519 1564
all 1565
all 1566
+ 465 393
= 1568 213
imp 464 1569
imp 519 1570
all 1571
all 1572
all 1573
spec 541 330 542
spec 1574 590 1575
spec 1567 1 1576
spec 1561 330 1577
spec 1556 8 1578
mp 506 1579 548
mp 869 1580 918
mp 1526 1552 1581
= 819 924
imp 88 1583
imp 923 1584
spec 938 0 939
spec 937 593 1586
spec 1585 592 1587
mp 723 1588 815
mp 724 1589 782
subst 1523 1524 332 1582 1590
spec 193 0 243
subst 1511 192 332 1591 1592
mp 1510 1522 1593
subst 1458 1459 326 1509 1594
refl 1447
law 1596
subst 1457 1447 326 1595 1597
= 1448 326
= 1396 1121
= 1455 1124
imp 1123 1601
imp 1600 1602
= 1415 8
+ 1415 1
= 1605 11
imp 1123 1606
imp 1604 1607
all 1608
= 1434 8
+ 1434 20
= 1611 11
imp 183 1612
imp 1610 1613
all 1614
all 1615
spec 190 1448 243
spec 1616 1 1617
spec 1609 326 1618
spec 1603 990 1619
= 1396 0
+ 54 1402
+ 54 1395
= 1623 0
= 1402 1149
= 1395 0
= 1623 924
imp 1626 1627
imp 923 1628
= 1414 0
+ 54 1414
= 1631 11
imp 1630 1632
imp 928 1633
all 1634
spec 938 1402 939
spec 1635 593 1636
spec 1629 1149 1637
mp 723 1638 815
+ 332 823
+ 349 830
= 1641 1151
imp 829 1642
imp 339 1643
+ 363 838
= 1645 366
imp 837 1646
imp 339 1647
all 1648
+ 379 847
= 1650 213
imp 846 1651
imp 371 1652
all 1653
all 1654
spec 400 822 423
spec 1655 54 1656
spec 1649 333 1657
spec 1644 0 1658
mp 339 1659 428
mp 826 1660 919
= 1395 567
imp 183 1662
imp 565 1663
= 1414 11
imp 929 1665
imp 571 1666
all 1667
spec 584 8 585
spec 1668 332 1669
spec 1664 823 1670
mp 563 1671 817
mp 921 1672 980
subst 1626 1640 1149 1661 1673
mp 1625 1639 1674
subst 1624 1150 326 1182 1675
spec 193 1402 243
subst 1621 1622 326 1676 1677
mp 1599 1620 1678
mp 1119 1679 1319
subst 1456 991 326 1118 1680
subst 1456 326 1447 1598 1681
mp 1453 1454 1682
intro 1683
mp 1413 1451 1684
= 131 266
imp 1686 83
all 1687
imp 1688 83
= 229 280
imp 1690 83
all 1691
imp 1692 83
+ 280 8
= 1422 1694
imp 1695 83
all 1696
imp 1697 83
imp 166 1698
imp 1693 1699
+ 297 0
= 1701 577
imp 1702 83
all 1703
imp 1704 83
+ 1282 0
+ 577 8
= 1706 1707
imp 1708 83
all 1709
imp 1710 83
imp 92 1711
imp 1705 1712
all 1713
s 203
+ 1715 0
= 1716 96
imp 1717 83
all 1718
imp 1719 83
+ 1715 20
+ 1721 0
= 1722 119
imp 1723 83
all 1724
imp 1725 83
imp 92 1726
imp 1720 1727
all 1728
all 1729
spec 128 9 243
spec 1730 234 1731
spec 1714 147 1732
spec 1700 8 1733
= 9 234
imp 566 249
spec 94 9 243
spec 1736 234 1737
= 0 266
refl 234
law 1740
subst 1739 234 9 243 1741
mp 1735 1738 1742
mp 1689 1734 1743
mp 178 1744 243
mp 1409 1685 1745
mp 1401 1403 1746
intro 1747
mp 1392 1394 1748
mp 92 1391 1749
intro 1750
imp 240 83
= 10 228
imp 1753 83
all 1754
imp 1755 83
imp 250 1756
spec 180 9 243
spec 1757 20 1758
s 705
+ 1760 0
= 1761 705
imp 1762 83
all 1763
imp 1764 83
+ 1 20
spec 143 1766 243
+ 96 130
+ 1768 0
= 1769 705
imp 1770 83
all 1771
imp 1772 83
= 1761 1768
imp 1774 83
all 1775
imp 1776 83
+ 1 111
s 1778
+ 1779 0
+ 111 228
= 1780 1781
imp 1782 83
all 1783
imp 1784 83
+ 1781 0
= 1786 8
imp 1787 83
all 1788
imp 1789 83
= 1780 8
imp 1791 83
all 1792
imp 1793 83
imp 1790 1794
imp 1785 1795
s 483
+ 1797 0
= 1798 20
imp 1799 83
all 1800
imp 1801 83
= 1798 8
imp 1803 83
all 1804
imp 1805 83
imp 92 1806
imp 1802 1807
all 1808
+ 20 9
s 1766
spec 109 1811 243
spec 1809 1810 1812
spec 1796 1766 1813
+ 1811 8
= 1815 1810
spec 1775 8 243
+ 1760 20
= 1818 0
+ 343 54
+ 322 1820
+ 51 1821
= 0 1768
= 1768 0
+ 343 1
+ 329 1825
+ 51 1826
+ 1827 334
+ 1826 333
= 1829 1821
+ 359 1
+ 195 1831
+ 1832 344
+ 359 54
+ 343 1834
= 1833 1835
+ 51 1832
+ 1837 350
+ 51 1835
= 1838 1839
imp 1836 1840
imp 506 1841
+ 375 1
+ 340 1843
+ 1844 360
= 1845 8
+ 51 1844
+ 1847 364
= 1848 514
imp 1846 1849
imp 506 1850
all 1851
+ 1024 1
+ 356 1853
+ 1854 376
= 1855 8
+ 51 1854
+ 1857 380
= 1858 213
imp 1856 1859
imp 519 1860
all 1861
all 1862
* 54 202
+ 1864 1
+ 372 1865
+ 1866 96
= 1867 8
+ 51 1866
+ 1869 393
= 1870 213
imp 1868 1871
imp 519 1872
all 1873
all 1874
all 1875
spec 541 1826 542
spec 1876 333 1877
spec 1863 1 1878
spec 1852 1821 1879
spec 1842 0 1880
mp 506 1881 548
+ 1825 330
= 1883 1820
+ 1831 341
= 1885 1834
+ 51 1831
+ 1887 437
+ 55 1834
= 1888 1889
imp 1886 1890
imp 433 1891
+ 1843 357
= 1893 8
+ 51 1843
+ 1895 446
= 1896 366
imp 1894 1897
imp 433 1898
all 1899
+ 1853 373
= 1901 8
+ 51 1853
+ 1903 456
= 1904 213
imp 1902 1905
imp 452 1906
all 1907
all 1908
+ 1865 96
= 1910 8
+ 51 1865
+ 1912 466
= 1913 213
imp 1911 1914
imp 452 1915
all 1916
all 1917
all 1918
spec 482 1825 495
spec 1919 330 1920
spec 1909 54 1921
spec 1900 1820 1922
spec 1892 8 1923
mp 433 1924 501
+ 55 1
+ 1926 507
+ 55 54
= 1927 1928
imp 433 1929
imp 339 1930
= 1927 366
imp 695 1932
imp 339 1933
all 1934
= 1927 213
imp 695 1936
imp 371 1937
all 1938
all 1939
+ 1926 393
= 1941 213
imp 706 1942
imp 371 1943
all 1944
all 1945
all 1946
spec 409 1 422
spec 1947 54 1948
spec 1940 54 1949
spec 1935 54 1950
spec 1931 20 1951
mp 339 1952 428
mp 433 1953 501
mp 1884 1925 1954
mp 1830 1882 1955
= 20 1827
+ 329 1832
= 96 1958
+ 1958 0
= 1768 1960
imp 566 1961
imp 1959 1962
= 111 8
= 1781 11
imp 572 1965
imp 1964 1966
all 1967
= 203 8
+ 203 20
= 1970 11
imp 183 1971
imp 1969 1972
all 1973
all 1974
spec 190 20 243
spec 1975 9 1976
spec 1968 1827 1977
spec 1963 334 1978
= 0 1958
= 1958 0
spec 6 20 243
+ 1 1826
+ 1 1832
= 1984 5
= 1832 0
+ 1 1825
+ 1 1831
= 1988 5
= 1831 0
+ 20 1
add0 20
law 1992
= 1831 2
spec 56 20 243
refl 1825
law 1996
subst 1994 343 20 1995 1997
subst 1990 1991 20 1993 1998
refl 1987
law 2000
subst 1989 1825 20 1999 2001
+ 0 1831
= 1832 2003
refl 1826
law 2005
subst 2004 329 1 765 2006
subst 1986 1987 1766 2002 2007
subst 1986 1766 20 1982 2008
refl 1983
law 2010
subst 1985 1826 20 2009 2011
+ 0 1832
= 1958 2013
refl 1827
law 2015
subst 2014 51 1 974 2016
subst 1981 1983 1766 2012 2017
subst 1981 1766 20 1982 2018
subst 1980 1827 20 2019 2016
mp 1957 1979 2020
mp 562 2021 984
subst 1824 1828 1822 1956 2022
refl 1810
law 2024
subst 1823 1810 1822 2023 2025
+ 329 1820
+ 51 2027
+ 2028 823
+ 2027 822
= 2030 1821
+ 195 1834
+ 2032 827
= 2033 1835
+ 51 2032
+ 2035 830
= 2036 1839
imp 2034 2037
imp 506 2038
+ 375 54
+ 340 2040
+ 2041 835
= 2042 8
+ 51 2041
+ 2044 838
= 2045 514
imp 2043 2046
imp 506 2047
all 2048
+ 1024 54
+ 356 2050
+ 2051 844
= 2052 8
+ 51 2051
+ 2054 847
= 2055 213
imp 2053 2056
imp 519 2057
all 2058
all 2059
+ 1864 54
+ 372 2061
+ 2062 96
= 2063 8
+ 51 2062
+ 2065 393
= 2066 213
imp 2064 2067
imp 519 2068
all 2069
all 2070
all 2071
spec 541 2027 542
spec 2072 822 2073
spec 2060 1 2074
spec 2049 1821 2075
spec 2039 0 2076
mp 506 2077 548
+ 1820 590
= 2079 1820
+ 1834 597
= 2081 1834
+ 51 1834
+ 2083 872
= 2084 1889
imp 2082 2085
imp 433 2086
+ 2040 607
= 2088 8
+ 51 2040
+ 2090 879
= 2091 366
imp 2089 2092
imp 433 2093
all 2094
+ 2050 618
= 2096 8
+ 51 2050
+ 2098 887
= 2099 213
imp 2097 2100
imp 452 2101
all 2102
all 2103
+ 2061 96
= 2105 8
+ 51 2061
+ 2107 466
= 2108 213
imp 2106 2109
imp 452 2110
all 2111
all 2112
all 2113
spec 482 1820 495
spec 2114 590 2115
spec 2104 54 2116
spec 2095 1820 2117
spec 2087 8 2118
mp 433 2119 501
+ 1928 690
= 2121 1928
imp 339 2122
imp 339 2123
= 2121 366
imp 903 2125
imp 339 2126
all 2127
= 2121 213
imp 903 2129
imp 371 2130
all 2131
all 2132
+ 1928 393
= 2134 213
imp 526 2135
imp 371 2136
all 2137
all 2138
all 2139
spec 409 54 422
spec 2140 1 2141
spec 2133 54 2142
spec 2128 54 2143
spec 2124 20 2144
mp 339 2145 428
mp 339 2146 428
mp 2080 2120 2147
mp 2031 2078 2148
= 1811 2028
+ 329 2032
= 1760 2151
+ 2151 0
= 1818 2153
imp 183 2154
imp 2152 2155
= 1779 8
+ 1779 96
= 2158 11
imp 929 2159
imp 2157 2160
all 2161
= 1797 8
+ 1797 20
= 2164 11
imp 183 2165
imp 2163 2166
all 2167
all 2168
spec 190 1811 243
spec 2169 8 2170
spec 2162 2028 2171
spec 2156 823 2172
= 1760 0
+ 54 1766
+ 54 705
= 2176 0
+ 593 1827
+ 331 1826
= 2179 2027
+ 342 1832
= 2181 2032
+ 602 1837
= 2183 2035
imp 2182 2184
imp 506 2185
+ 358 1844
= 2187 8
+ 612 1847
= 2189 514
imp 2188 2190
imp 506 2191
all 2192
+ 374 1854
= 2194 8
+ 623 1857
= 2196 213
imp 2195 2197
imp 519 2198
all 2199
all 2200
spec 861 1826 862
spec 2201 1 2202
spec 2193 2027 2203
spec 2186 0 2204
mp 506 2205 548
+ 330 1825
= 2207 1820
+ 341 1831
= 2209 1834
+ 436 1887
= 2211 2083
imp 2210 2212
imp 506 2213
+ 357 1843
= 2215 8
+ 445 1895
= 2217 514
imp 2216 2218
imp 506 2219
all 2220
+ 373 1853
= 2222 8
+ 455 1903
= 2224 213
imp 2223 2225
imp 519 2226
all 2227
all 2228
spec 1574 1825 1575
spec 2229 1 2230
spec 2221 1820 2231
spec 2214 8 2232
mp 506 2233 548
+ 507 1926
= 2235 1928
imp 339 2236
imp 433 2237
= 2235 366
imp 903 2239
imp 433 2240
all 2241
= 2235 213
imp 903 2243
imp 452 2244
all 2245
all 2246
+ 507 466
= 2248 213
imp 526 2249
imp 452 2250
all 2251
all 2252
all 2253
spec 482 54 495
spec 2254 1 2255
spec 2247 54 2256
spec 2242 54 2257
spec 2238 20 2258
mp 433 2259 501
mp 339 2260 428
mp 2208 2234 2261
mp 2180 2206 2262
= 1766 1827
= 705 0
= 2176 924
imp 2265 2266
imp 923 2267
= 1778 0
+ 54 1778
= 2270 11
imp 2269 2271
imp 928 2272
all 2273
spec 938 1766 939
spec 2274 593 2275
spec 2268 1827 2276
mp 723 2277 815
+ 990 1827
+ 591 1826
= 2280 1826
+ 598 1832
= 2282 1832
+ 996 1837
= 2284 1837
imp 2283 2285
imp 506 2286
+ 608 1844
= 2288 8
+ 1006 1847
= 2290 514
imp 2289 2291
imp 506 2292
all 2293
+ 619 1854
= 2295 8
+ 1017 1857
= 2297 213
imp 2296 2298
imp 519 2299
all 2300
all 2301
+ 51 631
+ 2303 393
= 2304 213
imp 633 2305
imp 519 2306
all 2307
all 2308
all 2309
spec 541 591 542
spec 2310 1826 2311
spec 2302 1 2312
spec 2294 1826 2313
spec 2287 0 2314
mp 506 2315 548
+ 590 1825
= 2317 1825
+ 597 1831
= 2319 1831
+ 652 1887
= 2321 1887
imp 2320 2322
imp 506 2323
+ 607 1843
= 2325 8
+ 659 1895
= 2327 514
imp 2326 2328
imp 506 2329
all 2330
+ 618 1853
= 2332 8
+ 667 1903
= 2334 213
imp 2333 2335
imp 519 2336
all 2337
all 2338
spec 683 1825 684
spec 2339 1 2340
spec 2331 1825 2341
spec 2324 8 2342
mp 506 2343 548
+ 690 1926
= 2345 1926
imp 506 2346
imp 433 2347
= 505 8
= 2345 366
imp 2349 2350
imp 433 2351
all 2352
= 2345 213
imp 2349 2354
imp 452 2355
all 2356
all 2357
+ 690 466
= 2359 213
imp 706 2360
imp 452 2361
all 2362
all 2363
all 2364
spec 482 1 495
spec 2365 1 2366
spec 2358 54 2367
spec 2353 1 2368
spec 2348 20 2369
mp 433 2370 501
mp 506 2371 548
mp 2318 2344 2372
mp 2281 2316 2373
+ 329 598
= 1 2375
+ 2375 0
= 705 2377
imp 929 2378
imp 2376 2379
= 1 8
= 111 0
= 1778 11
imp 2382 2383
imp 2381 2384
all 2385
= 1766 11
imp 183 2387
imp 2381 2388
all 2389
all 2390
spec 190 1 243
spec 2391 20 2392
spec 2386 990 2393
spec 2380 1827 2394
mp 1119 2395 1319
mp 1957 2396 2020
subst 2265 2279 1827 2374 2397
mp 2264 2278 2398
subst 2177 2178 2028 2263 2399
spec 193 1766 243
subst 2174 2175 2028 2400 2401
mp 2150 2173 2402
mp 921 2403 980
subst 1819 2029 1822 2149 2404
subst 1819 1822 1810 2026 2405
mp 1816 1817 2406
intro 2407
mp 1777 1814 2408
= 97 1
imp 2410 83
all 2411
imp 2412 83
= 112 1
imp 2414 83
all 2415
imp 2416 83
= 1786 947
imp 2418 83
all 2419
imp 2420 83
imp 249 2421
imp 2417 2422
+ 203 0
= 2424 1
imp 2425 83
all 2426
imp 2427 83
+ 1970 0
= 2429 947
imp 2430 83
all 2431
imp 2432 83
imp 92 2433
imp 2428 2434
all 2435
+ 202 0
= 2437 96
imp 2438 83
all 2439
imp 2440 83
+ 202 20
+ 2442 0
= 2443 119
imp 2444 83
all 2445
imp 2446 83
imp 92 2447
imp 2441 2448
all 2449
all 2450
spec 128 20 243
spec 2451 1 2452
spec 2436 9 2453
spec 2423 20 2454
= 20 1
= 112 8
imp 2457 83
all 2458
imp 2459 83
imp 929 2460
spec 94 20 243
spec 2461 1 2462
mp 2456 2463 243
mp 2413 2455 2464
mp 240 2465 243
mp 1773 2409 2466
mp 1765 1767 2467
intro 2468
mp 1752 1759 2469
mp 233 243 2470
mp 235 1751 2471
intro 2472
imp 242 83
imp 236 2474
mp 242 243 243
intro 2476
intro 2477
mp 2475 243 2478
intro 2479
dne 2480
mp 242 2473 2481
intro 2482
mp 236 243 243
intro 2484
intro 2485
mp 2475 243 2486
intro 2487
dne 2488
mp 236 2483 2489
intro 2490
intro 2491
gen 2492
gen 2493
gen 2494
intro 2495
imp 158 83
spec 180 0 243
spec 179 8 2498
mp 2497 2499 243
mp 166 243 2500
intro 2501
dne 2502
intro 2503
gen 2504
gen 2505
mp 227 2496 2506
intro 2507
v n7
* 2509 8
+ 2510 203
* 202 8
+ 2512 111
+ 2511 2513
= 2514 0
* 204 0
+ 2516 206
+ 2509 202
* 2518 8
+ 203 111
+ 2519 2520
= 2521 0
+ 70 206
* 96 8
+ 2524 2520
+ 2524 0
= 2525 2526
refl 2523
law 2528
subst 2527 206 8 243 2529
+ 64 2520
= 2521 2531
refl 2517
law 2533
subst 2532 204 20 243 2534
subst 2522 2523 213 2530 2535
* 0 203
* 0 202
+ 96 111
+ 2538 2539
+ 2537 2540
= 0 2521
+ 2537 2538
+ 2543 2539
* 8 202
* 8 2509
+ 2545 2546
+ 2547 0
+ 2546 0
+ 2545 2549
= 2548 2550
* 20 2509
+ 2552 8
+ 2553 0
+ 2552 11
= 2554 2555
all 2556
spec 26 2537 243
spec 2557 2538 2558
spec 2551 2539 2559
+ 2543 206
+ 2547 2520
= 2562 2548
+ 0 203
= 2424 2564
spec 18 111 243
spec 2565 96 2566
refl 2561
law 2568
subst 2563 206 2539 2567 2569
+ 0 2520
= 2521 2571
= 2519 0
+ 203 202
* 2574 0
+ 202 2509
* 2576 8
= 2577 0
+ 210 208
+ 2512 2510
= 2580 0
+ 2537 208
+ 2545 2510
+ 2545 0
= 2583 2584
* 2509 0
* 0 2509
= 2586 2587
spec 66 202 243
spec 2588 0 2589
refl 2582
law 2591
subst 2585 208 2538 2590 2592
+ 0 2510
= 2580 2594
= 208 2538
spec 66 203 243
spec 2596 0 2597
refl 2579
law 2599
subst 2595 210 2537 2598 2600
subst 2581 2582 2543 2593 2601
* 2576 0
+ 208 2586
= 2603 2604
+ 2509 8
* 2606 0
+ 2586 59
= 2607 2608
all 2609
spec 80 203 243
spec 2610 202 2611
spec 2605 0 2612
subst 2578 2579 2543 2602 2613
= 2519 64
+ 2509 0
+ 0 2509
= 2616 2617
spec 18 202 243
spec 2618 203 2619
refl 2516
law 2621
subst 2615 204 2574 2620 2622
subst 2573 2575 2543 2614 2623
subst 2572 2516 2543 2624 2534
subst 2522 2561 2544 2570 2625
subst 2522 2544 2541 2560 2626
subst 2542 2517 2541 2627 2534
+ 2538 111
+ 2537 96
+ 2629 2630
+ 2546 203
+ 2545 111
+ 2632 2633
= 2634 0
+ 2537 2539
+ 2538 2636
+ 2546 2584
= 2638 2550
v n8
* 20 2640
+ 2641 11
+ 2641 0
+ 8 2643
= 2642 2644
all 2645
spec 37 2538 243
spec 2646 2537 2647
spec 2639 2539 2648
+ 111 2630
+ 2538 2650
+ 203 2633
+ 2546 2652
= 2653 2549
= 2652 0
+ 2537 206
+ 2545 2520
= 2657 2584
refl 2656
law 2659
subst 2658 206 2539 2567 2660
+ 203 2584
+ 2545 2424
= 2662 2663
+ 202 11
+ 8 2437
= 2665 2666
all 2667
spec 37 111 243
spec 2668 2537 2669
spec 2664 96 2670
subst 2655 2656 2636 2661 2671
refl 2651
law 2673
subst 2654 2650 2636 2672 2674
+ 2632 0
+ 2546 2424
= 2676 2677
+ 2641 8
+ 2679 0
= 2680 2642
all 2681
spec 26 2538 243
spec 2682 111 2683
spec 2678 2630 2684
subst 2635 2651 2637 2675 2685
subst 2635 2637 2541 2649 2686
+ 2629 211
+ 2632 2513
= 2689 2676
+ 0 111
= 2513 2691
refl 211
law 2693
subst 2692 210 2537 2598 2694
refl 2688
law 2696
subst 2690 211 2630 2695 2697
+ 0 2513
= 2514 2699
= 2511 2564
refl 209
law 2702
subst 2701 208 2538 2590 2703
refl 212
law 2705
subst 2700 209 2629 2704 2706
subst 2515 2688 2631 2698 2707
subst 2515 2631 2541 2687 2708
subst 2515 2541 2517 2628 2709
subst 2515 2517 213 2536 2710
intro 2711
intro 2712
gen 2713
gen 2714
gen 2715
gen 2716
gen 2717
gen 2718
gen 2719
mp 223 2508 2720
intro 2721
+ 340 8
= 0 2723
= 2723 0
spec 6 0 243
= 2723 16
refl 196
law 2728
subst 2727 195 1 755 2729
subst 2725 5 0 2726 2730
subst 2724 196 0 2731 2729
subst 183 0 196 2732 243
intro 2733
gen 2734
gen 2735
gen 2736
mp 201 2722 2737
intro 2738
spec 18 0 243
spec 17 54 2740
s 2
s 953
= 2743 147
refl 2742
law 2745
subst 2744 2 0 743 2746
addS 0 1
law 2748
subst 589 2742 147 2747 2749
subst 1739 234 147 2750 1741
subst 1511 234 192 2741 2751
gen 2752
mp 194 2739 2753
intro 2754
= 206 0
+ 8 20
+ 20 96
= 2758 28
refl 2757
law 2760
subst 2759 20 0 243 2761
+ 0 96
= 206 2763
refl 184
law 2765
subst 2764 96 8 243 2766
subst 2756 2757 11 2762 2767
intro 2768
intro 2769
gen 2770
gen 2771
gen 2772
gen 2773
mp 191 2755 2774
intro 2775
= 0 8
imp 2777 83
spec 169 0 243
spec 168 8 2779
imp 105 83
imp 2781 254
spec 160 8 243
spec 2782 0 2783
mp 154 2784 243
mp 158 2780 2785
imp 183 105
spec 94 8 243
spec 2787 0 2788
refl 0
law 2790
subst 2777 0 8 243 2791
mp 88 2789 2792
mp 92 243 2793
intro 2794
mp 2778 2786 2795
intro 2796
gen 2797
gen 2798
mp 181 2776 2799
intro 2800
= 131 20
imp 2802 83
all 2803
imp 2804 83
spec 143 8 243
= 229 20
imp 2807 83
all 2808
imp 2809 83
imp 92 249
imp 2810 2811
= 1701 20
imp 2813 83
all 2814
imp 2815 83
= 1701 8
imp 2817 83
all 2818
imp 2819 83
imp 92 2820
imp 2816 2821
all 2822
spec 109 9 243
spec 2823 0 2824
spec 2812 8 2825
imp 183 83
imp 2827 249
imp 105 2828
spec 169 8 243
spec 2829 0 2830
mp 92 2831 243
mp 162 2832 243
mp 166 2826 2833
mp 158 2834 243
mp 2805 2806 2835
intro 2836
dne 2837
intro 2838
intro 2839
gen 2840
gen 2841
mp 174 2801 2842
intro 2843
spec 152 0 243
mp 146 2845 243
= 1701 96
imp 2847 83
all 2848
imp 2849 83
spec 2848 0 243
= 1349 0
= 0 96
= 0 117
refl 119
law 2855
subst 2854 119 20 243 2856
refl 20
law 2858
subst 2853 20 119 2857 2859
= 1349 112
= 0 20
refl 8
law 2863
subst 2862 8 147 243 2864
+ 54 2763
+ 96 147
+ 111 9
= 0 2868
= 2868 0
+ 96 192
+ 111 819
= 2872 0
+ 54 97
+ 111 8
+ 54 2875
= 2876 192
= 112 2691
spec 18 96 243
spec 2878 0 2879
refl 2874
law 2881
subst 2877 97 2763 2880 2882
+ 111 192
+ 54 112
= 2884 2885
+ 203 11
+ 8 2424
= 2887 2888
all 2889
spec 37 96 243
spec 2890 54 2891
spec 2886 0 2892
subst 2873 2874 2866 2883 2893
= 2868 112
refl 2867
law 2896
subst 2895 147 192 2752 2897
subst 2870 2871 2866 2894 2898
subst 2869 2867 2866 2899 2897
+ 525 0
+ 54 111
+ 2902 8
= 2903 0
+ 2902 0
= 2905 2885
+ 819 0
+ 54 11
= 2907 2908
all 2909
spec 26 54 243
spec 2910 96 2911
spec 2906 0 2912
subst 2904 2874 2866 2883 2913
= 1349 16
= 297 0
spec 2878 54 2879
= 0 1357
= 1357 0
+ 96 1
s 2920
+ 111 1
s 2922
= 2923 147
add0 96
law 2925
refl 2921
law 2927
subst 2924 2920 96 2926 2928
addS 96 1
law 2930
subst 2919 2921 228 2929 2931
refl 577
law 2933
subst 2918 577 228 2932 2934
subst 2916 577 525 2917 2935
refl 229
law 2937
subst 2915 228 525 2936 2938
subst 2852 2901 2866 2914 2939
subst 2852 2866 2867 2900 2940
subst 2861 147 8 2865 2941
subst 2852 119 20 2860 2942
mp 2807 2851 2943
intro 2944
mp 2850 243 2945
intro 2946
gen 2947
mp 150 2846 2948
intro 2949
dne 2950
mp 2810 243 2951
intro 2952
= 96 97
subst 2777 0 1 243 2791
= 0 2920
refl 1991
law 2957
subst 2956 1991 20 1993 2958
subst 2954 1 0 2955 2959
subst 929 28 8 243 2960
mp 40 243 2961
intro 2962
dne 2963
mp 2810 243 2964
intro 2965
mp 146 2953 2966
intro 2967
dne 2968
mp 2810 243 2969
intro 2970
gen 2971
mp 91 243 2972
intro 2973
dne 2974
intro 2975
intro 2976
gen 2977
gen 2978
mp 170 2844 2979
intro 2980
= 11 130
imp 2982 83
all 2983
imp 2984 83
imp 224 2985
all 2986
imp 160 2987
all 2988
imp 86 83
= 11 1
imp 2991 83
all 2992
imp 2993 83
imp 2990 2994
all 2995
ind 160
spec 86 0 243
mp 86 243 2998
intro 2999
dne 3000
intro 3001
gen 3002
mp 2996 2997 3003
= 28 228
imp 3005 83
all 3006
imp 3007 83
= 11 297
imp 3009 83
all 3010
imp 3011 83
spec 137 0 243
spec 136 20 3013
imp 2460 83
= 11 111
imp 3016 83
all 3017
imp 3018 83
imp 3015 3019
spec 3020 0 243
= 1701 9
imp 3022 83
all 3023
imp 3024 83
imp 2460 3025
spec 137 20 243
spec 3026 0 3027
mp 105 3028 243
subst 2820 147 8 2865 3029
mp 2810 243 3030
intro 3031
mp 2781 3021 3032
mp 254 3014 3033
subst 3012 147 8 2865 3034
mp 3008 243 3035
intro 3036
gen 3037
mp 150 2846 3038
intro 3039
dne 3040
mp 2985 243 3041
intro 3042
= 11 228
imp 3044 83
all 3045
imp 3046 83
spec 86 9 243
subst 3047 1 0 2955 3048
mp 2985 243 3049
intro 3050
mp 146 3043 3051
intro 3052
dne 3053
intro 3054
gen 3055
intro 3056
gen 3057
mp 2989 3004 3058
mp 161 2981 3059
intro 3060
= 147 1
imp 3062 83
= 9 147
imp 3064 83
all 3065
imp 3066 83
imp 3063 3067
imp 152 3068
all 3069
imp 1310 83
= 1 147
imp 3072 83
all 3073
imp 3074 83
imp 3071 3075
ind 152
mp 1310 243 1316
intro 3078
dne 3079
intro 3080
mp 3076 3077 3081
= 147 147
spec 3065 0 243
refl 147
law 3085
mp 3083 3084 3086
intro 3087
intro 3088
intro 3089
gen 3090
mp 3070 3082 3091
mp 153 3061 3092
intro 3093
nz 0
law 3095
+ 8 147
= 3097 953
+ 0 9
= 3099 2
= 9 1
imp 3100 3101
+ 0 130
= 3103 16
= 130 8
imp 3104 3105
all 3106
spec 49 147 243
spec 3107 1 3108
spec 3102 8 3109
= 1810 0
= 0 1991
refl 953
law 3113
subst 3112 953 8 955 3114
subst 1184 8 953 3115 243
+ 54 16
= 0 258
+ 820 8
= 3119 0
+ 54 21
= 3121 192
= 28 45
spec 18 8 243
spec 3123 0 3124
refl 2908
law 3126
subst 3122 11 16 3125 3127
+ 820 0
+ 54 28
= 3129 3130
spec 2910 8 2911
spec 3131 0 3132
subst 3120 2908 3117 3128 3133
= 258 16
spec 3123 54 3124
= 0 280
= 280 0
s 1991
= 3139 147
refl 2743
law 3141
subst 3140 953 8 955 3142
addS 8 1
law 3144
subst 3138 2743 9 3143 3145
refl 266
law 3147
subst 3137 266 9 3146 3148
subst 566 266 819 3136 3149
refl 10
law 3151
subst 3135 9 819 3150 3152
subst 1184 2907 3117 3134 3153
subst 3118 10 3117 3154 3152
+ 8 192
+ 20 819
= 3157 0
+ 20 192
= 3159 3130
+ 96 11
+ 8 97
= 3161 3162
all 3163
spec 37 8 243
spec 3164 54 3165
spec 3160 0 3166
subst 3158 2908 3117 3128 3167
= 1810 28
refl 3097
law 3170
subst 3169 147 192 2752 3171
subst 3111 3156 3117 3168 3172
subst 3111 3117 10 3155 3173
subst 3111 10 953 3116 3174
mp 3098 3110 3175
mp 3062 3096 3176
mp 83 243 3177
intro 3178
gen 3179
mp 141 243 3180
intro 3181
dne 3182
intro 3183
gen 3184
mp 144 3094 3185
intro 3186
spec 231 0 243
= 1336 147
= 0 119
refl 28
law 3191
subst 3190 28 8 243 3192
subst 2862 8 28 3193 2864
= 1336 0
+ 54 45
s 28
s 119
= 0 3198
= 3198 0
+ 45 54
+ 8 96
+ 3202 54
= 3203 0
+ 0 820
= 3156 2908
spec 37 0 243
spec 36 54 3207
spec 3206 20 3208
+ 0 280
+ 8 577
= 3211 11
= 97 2763
spec 18 20 243
spec 3213 54 3214
refl 3210
law 3216
subst 3212 280 820 3215 3217
+ 3202 0
= 3219 3162
spec 26 0 243
spec 25 20 3221
spec 3220 54 3222
subst 3204 3210 3205 3218 3223
subst 3204 3205 3196 3209 3224
s 45
= 0 3203
+ 45 1
s 3228
+ 3202 1
s 3230
= 3231 147
add0 45
law 3233
refl 3229
law 3235
subst 3232 3228 45 3234 3236
addS 45 1
law 3238
subst 3204 3229 3226 3237 3239
refl 3201
law 3241
subst 3227 3201 3226 3240 3242
= 3198 147
spec 3213 0 3214
refl 3197
law 3246
subst 3244 28 45 3245 3247
subst 3200 3226 3201 3243 3248
subst 3200 3201 3196 3225 3249
subst 3199 3197 3196 3250 3247
+ 525 8
= 3252 0
+ 54 119
= 3254 192
refl 3130
law 3256
subst 3255 28 45 3245 3257
= 2901 2874
spec 2910 20 2911
spec 3259 0 3260
subst 3253 3130 3196 3258 3261
= 1336 16
= 0 577
= 577 0
= 2921 147
refl 3139
law 3267
subst 3266 1991 20 1993 3268
addS 20 1
law 3270
subst 3265 3139 130 3269 3271
refl 280
law 3273
subst 3264 280 130 3272 3274
subst 572 280 820 3215 3275
refl 131
law 3277
subst 3263 130 820 3276 3278
subst 3195 3129 3196 3262 3279
subst 3195 3196 3197 3251 3280
subst 3189 28 8 3194 3281
mp 132 3188 3282
intro 3283
mp 233 243 3284
intro 3285
gen 3286
mp 91 243 3287
intro 3288
dne 3289
intro 3290
gen 3291
gen 3292
mp 138 3187 3293
intro 3294
+ 203 96
+ 3296 0
= 3297 117
imp 3298 83
all 3299
imp 3300 83
+ 202 111
+ 3302 0
= 3303 3296
imp 3304 83
all 3305
imp 3306 83
+ 3296 11
= 3308 117
spec 3305 11 243
+ 3302 21
= 3311 2763
+ 203 8
= 0 203
= 0 2442
refl 3313
law 3316
subst 3315 3313 111 243 3317
refl 111
law 3319
subst 3314 111 3313 3318 3320
= 3311 2443
= 0 2875
refl 97
law 3324
subst 3323 97 20 243 3325
subst 2853 20 97 3326 2859
= 3311 0
+ 96 203
+ 8 3329
+ 0 3330
+ 3313 97
+ 2442 2875
= 0 3333
= 3333 0
+ 8 203
+ 3336 2763
+ 20 202
+ 8 111
+ 3338 3339
= 3340 0
+ 0 3329
+ 8 3342
spec 3164 0 3165
spec 35 3329 3344
+ 203 2763
+ 8 3346
+ 202 3339
+ 20 3348
= 3349 28
= 3348 0
+ 0 3296
+ 8 3302
= 3353 11
+ 0 202
= 2437 3355
spec 18 203 243
spec 3356 96 3357
refl 3352
law 3359
subst 3354 3296 3329 3358 3360
+ 2509 11
+ 8 2616
= 3362 3363
all 3364
spec 37 203 243
spec 3365 0 3366
spec 2667 96 3367
subst 3351 3352 3342 3361 3368
refl 3347
law 3370
subst 3350 3346 3342 3369 3371
+ 3338 0
+ 20 2437
= 3373 3374
+ 119 0
= 3376 3161
all 3377
spec 26 8 243
spec 3378 203 3379
spec 3375 2763 3380
subst 3341 3347 3343 3372 3381
subst 3341 3343 3331 3345 3382
+ 3336 97
+ 3338 2875
= 3385 3373
refl 3384
law 3387
subst 3386 97 2763 2880 3388
+ 0 2875
= 3333 3390
spec 3356 8 3357
refl 3332
law 3393
subst 3391 3313 3336 3392 3394
subst 3335 3384 3337 3389 3395
subst 3335 3337 3331 3383 3396
subst 3334 3332 3331 3397 3394
+ 3329 16
+ 111 202
+ 3400 2757
= 3401 0
+ 0 3336
+ 96 3403
+ 8 3338
+ 111 3405
= 3406 0
+ 96 3336
+ 0 3408
+ 111 3338
+ 8 3410
= 3411 11
+ 111 28
+ 20 112
= 3413 3414
spec 2890 8 2891
spec 3415 203 3416
refl 3409
law 3418
subst 3412 3408 3330 3417 3419
+ 111 11
+ 8 112
= 3421 3422
spec 2890 0 2891
spec 3423 3336 3424
subst 3407 3409 3331 3420 3425
+ 203 16
+ 96 3427
+ 202 2757
+ 111 3429
= 3430 112
= 3429 0
+ 0 3313
+ 8 2442
= 3434 11
refl 3433
law 3436
subst 3435 3313 3336 3392 3437
spec 2667 8 3367
subst 3432 3433 3403 3438 3439
refl 3428
law 3441
subst 3431 3427 3403 3440 3442
+ 3400 0
+ 111 2437
= 3444 3445
+ 3313 0
= 3447 2887
all 3448
spec 26 96 243
spec 3449 203 3450
spec 3446 16 3451
subst 3402 3428 3404 3443 3452
subst 3402 3404 3331 3426 3453
+ 3329 11
+ 3400 21
= 3456 3444
refl 3455
law 3458
subst 3457 11 16 3125 3459
+ 0 21
= 3311 3461
refl 3308
law 3463
subst 3462 3296 3329 3358 3464
subst 3328 3455 3399 3460 3465
subst 3328 3399 3331 3454 3466
subst 3328 3331 3332 3398 3467
subst 3322 97 20 3327 3468
subst 3312 3313 111 3321 3469
mp 3309 3310 3470
intro 3471
mp 3307 243 3472
intro 3473
gen 3474
mp 100 243 3475
intro 3476
dne 3477
mp 3301 243 3478
intro 3479
gen 3480
mp 115 243 3481
intro 3482
dne 3483
intro 3484
intro 3485
gen 3486
gen 3487
gen 3488
gen 3489
mp 129 3295 3490
intro 3491
= 112 20
imp 3493 83
all 3494
imp 3495 83
= 2424 96
imp 3497 83
all 3498
imp 3499 83
= 3421 20
spec 3498 11 243
+ 203 21
= 3503 0
= 3503 16
= 0 111
= 0 1970
refl 2875
law 3508
subst 3507 2875 96 243 3509
refl 96
law 3511
subst 3506 96 2875 3510 3512
+ 0 3339
+ 2875 0
+ 1970 8
= 0 3516
= 3516 0
+ 3339 0
+ 20 203
+ 3520 8
= 3521 0
+ 8 2691
spec 35 111 3344
+ 20 3313
= 3525 28
spec 2565 0 2566
refl 3422
law 3528
subst 3526 112 2691 3527 3529
+ 3520 0
+ 20 2424
= 3531 3532
spec 3378 111 3379
spec 3533 0 3534
subst 3522 3422 3523 3530 3535
subst 3522 3523 3514 3524 3536
= 3516 16
spec 2565 8 2566
refl 3515
law 3540
subst 3538 2875 3339 3539 3541
subst 3518 3519 3514 3537 3542
subst 3517 3515 3514 3543 3541
+ 111 16
+ 203 2757
= 3546 0
+ 8 1970
= 3548 11
refl 3390
law 3550
subst 3549 2875 3339 3539 3551
spec 2668 0 2669
spec 2889 8 3553
subst 3547 3390 3514 3552 3554
= 3503 2424
refl 3421
law 3557
subst 3556 11 16 3125 3558
subst 3504 3545 3514 3555 3559
subst 3504 3514 3515 3544 3560
subst 3505 2875 96 3513 3561
subst 3504 97 20 3327 3562
mp 3501 3502 3563
intro 3564
mp 3500 243 3565
intro 3566
gen 3567
mp 100 243 3568
intro 3569
dne 3570
mp 3496 243 3571
intro 3572
gen 3573
mp 100 243 3574
intro 3575
dne 3576
intro 3577
intro 3578
gen 3579
gen 3580
gen 3581
mp 110 3492 3582
intro 3583
= 953 0
spec 90 1 243
= 1991 0
subst 3587 8 0 243 955
mp 3585 3586 3588
intro 3589
intro 3590
gen 3591
gen 3592
mp 95 3584 3593
intro 3594
spec 84 0 243
mp 6 3596 2726
intro 3597
gen 3598
mp 87 3595 3599
intro 3600
* 184 8
= 3602 0
* 0 21
* 8 184
= 3605 0
* 0 20
+ 3607 64
* 8 96
* 8 20
+ 3609 3610
= 3611 0
+ 70 64
+ 2524 3610
= 3614 2526
spec 66 0 243
spec 65 8 3616
refl 3613
law 3618
subst 3615 64 59 3617 3619
+ 0 3610
= 3611 3621
spec 65 20 3616
refl 3608
law 3624
subst 3622 3607 70 3623 3625
subst 3612 3613 77 3620 3626
* 8 97
+ 3609 59
= 3628 3629
spec 74 0 243
spec 73 20 3631
spec 3630 8 3632
subst 3606 3608 77 3627 3633
* 184 0
* 0 184
= 3635 3636
spec 66 21 243
spec 3637 0 3638
subst 3603 3604 77 3634 3639
gen 3640
gen 3641
gen 3642
mp 81 3601 3643
intro 3644
* 20 3097
* 20 147
+ 69 3647
= 3646 3648
imp 72 3649
all 3650
* 8 2
* 8 1
+ 59 3653
= 3652 3654
ind 72
* 20 953
= 3657 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3661 3662
* 20 1
= 0 3664
mul0 8
law 3666
refl 3653
law 3668
subst 3665 3653 1 3667 3669
refl 3660
law 3671
subst 3663 1 3653 3670 3672
= 0 3661
add0 59
law 3675
subst 3674 3660 59 3676 3672
subst 3659 3660 3654 3673 3677
= 3657 70
refl 3652
law 3680
subst 3679 2 0 743 3681
subst 3658 59 3654 3678 3682
mp 3655 3656 3683
* 96 1810
= 3685 0
* 20 12
s 21
* 96 3688
= 3689 0
+ 68 20
* 96 21
+ 3692 96
= 3693 0
+ 71 20
* 96 20
+ 3696 2524
+ 3697 96
= 3698 0
+ 70 20
+ 69 3700
+ 2524 96
+ 3696 3702
+ 3696 0
= 3703 3704
* 96 9
= 0 3706
mulS 20 0
law 3708
refl 3647
law 3710
subst 3707 3647 3700 3709 3711
refl 3701
law 3713
subst 3705 3700 3647 3712 3714
+ 3697 0
+ 3696 2526
= 3716 3717
* 111 96
+ 3719 8
+ 3720 0
+ 3719 11
= 3721 3722
all 3723
spec 26 69 243
spec 3724 70 3725
spec 3718 20 3726
subst 3699 3701 3648 3715 3727
= 3693 2763
refl 3691
law 3730
subst 3729 68 71 243 3731
subst 3694 3695 3648 3728 3732
mulS 20 11
law 3734
subst 3690 3691 3648 3733 3735
* 96 0
= 3685 3737
addS 8 0
law 3739
refl 3646
law 3741
subst 3738 3097 12 3740 3742
subst 3686 3687 3648 3736 3743
intro 3744
gen 3745
mp 3651 3684 3746
gen 3747
gen 3748
mp 75 3645 3749
intro 3750
* 8 147
* 147 8
= 3752 3753
imp 65 3754
all 3755
* 0 1
= 3757 51
ind 65
= 3653 0
= 0 329
refl 51
law 3762
subst 3761 51 1 974 3763
mul0 0
law 3765
subst 3760 1 51 3764 3766
mp 3758 3759 3767
* 20 9
= 3769 0
+ 59 8
+ 69 20
= 3772 0
+ 64 8
* 9 20
= 0 3775
spec 62 0 243
spec 61 8 3777
refl 3753
law 3779
subst 3776 3753 3774 3778 3780
= 3772 45
refl 3771
law 3783
subst 3782 59 64 243 3784
subst 3773 3774 3753 3781 3785
mulS 8 0
law 3787
subst 3770 3771 3753 3786 3788
intro 3789
gen 3790
mp 3756 3768 3791
gen 3792
mp 67 3751 3793
intro 3794
* 9 147
+ 3752 147
= 3796 3797
imp 61 3798
all 3799
* 147 1
+ 3757 1
= 3801 3802
ind 61
* 9 1
= 3805 0
+ 3653 1
= 0 3807
add0 3757
law 3809
refl 3802
law 3811
subst 3808 3802 3757 3810 3812
= 0 3653
refl 3757
law 3815
subst 3814 3757 1 3766 3816
subst 1123 3757 3802 3813 3817
mul0 147
law 3819
subst 3806 1 3802 3818 3820
mp 3803 3804 3821
* 130 9
= 3823 0
+ 58 9
* 130 8
+ 3826 130
= 3827 0
+ 60 9
+ 69 8
+ 3830 130
= 3831 0
+ 60 8
s 3833
+ 3830 20
s 3835
= 3836 0
+ 3771 0
s 3838
+ 3772 8
s 3840
= 3841 0
+ 3771 147
+ 3772 9
= 3844 3099
= 0 3769
refl 3752
law 3847
subst 3846 3752 3771 3788 3848
refl 3843
law 3850
subst 3845 3771 3752 3849 3851
= 0 3844
addS 3771 0
law 3854
subst 3853 3843 3839 3855 3851
subst 3842 3843 3797 3852 3856
= 3836 147
+ 3830 0
+ 3662 8
= 3859 3860
+ 3696 8
+ 3862 0
+ 3704 8
= 3863 3864
all 3865
spec 32 59 243
spec 3866 0 3867
spec 3861 8 3868
refl 3834
law 3870
subst 3858 3833 3838 3869 3871
subst 3837 3839 3797 3857 3872
addS 60 8
law 3874
subst 3832 3834 3797 3873 3875
= 3827 3103
refl 3825
law 3878
subst 3877 58 60 243 3879
subst 3828 3829 3797 3876 3880
mulS 9 0
law 3882
subst 3824 3825 3797 3881 3883
intro 3884
gen 3885
mp 3800 3822 3886
gen 3887
mp 63 3795 3888
intro 3889
* 54 147
= 3891 147
imp 56 3892
all 3893
* 54 1
= 3895 1
ind 56
mul0 54
law 3898
mp 3896 3897 3899
* 54 9
= 3901 0
+ 322 54
= 3903 0
s 1926
+ 322 1
s 3906
= 3907 0
s 55
s 322
= 3910 147
refl 3909
law 3912
subst 3911 55 0 243 3913
= 3907 147
add0 55
law 3916
refl 3905
law 3918
subst 3915 1926 55 3917 3919
subst 3908 3909 147 3914 3920
addS 55 1
law 3922
subst 3904 3905 147 3921 3923
mulS 54 0
law 3925
subst 3902 1928 147 3924 3926
intro 3927
gen 3928
mp 3894 3900 3929
mp 57 3890 3930
intro 3931
* 1 147
= 3933 1
imp 52 3934
all 3935
* 1 1
= 3937 1
ind 52
mul0 1
law 3940
mp 3938 3939 3941
* 1 9
= 3943 0
+ 329 1
= 3945 0
add0 51
law 3947
subst 3946 51 1 243 3948
mulS 1 0
law 3950
subst 3944 690 1 3949 3951
intro 3952
gen 3953
mp 3936 3942 3954
mp 53 3932 3955
intro 3956
= 97 28
= 96 20
imp 3958 3959
= 112 11
imp 3961 1964
all 3962
spec 43 20 243
spec 3963 8 3964
spec 3960 0 3965
= 119 0
= 3202 0
spec 17 8 2740
subst 3968 16 11 3969 243
subst 3967 45 11 3970 3245
mp 39 3966 3971
intro 3972
gen 3973
gen 3974
gen 3975
mp 50 3957 3976
intro 3977
+ 20 147
= 3979 3097
imp 3980 40
imp 41 3981
all 3982
= 953 2
imp 3984 88
ind 41
subst 3587 2 0 743 243
subst 183 953 0 3987 3115
intro 3988
mp 3985 3986 3989
= 3197 12
inj 28 11
law 3992
+ 96 9
= 3994 0
subst 3995 3097 12 3740 243
= 0 3994
addS 20 0
law 3998
refl 3979
law 4000
subst 3997 3979 3197 3999 4001
subst 3200 3979 12 3996 4002
mp 3991 3993 4003
mp 39 243 4004
intro 4005
intro 4006
gen 4007
mp 3983 3990 4008
gen 4009
gen 4010
mp 44 3978 4011
intro 4012
+ 96 21
= 4014 0
+ 184 8
= 4016 0
+ 2757 0
+ 2758 0
+ 20 97
= 4019 4020
spec 3378 20 3379
spec 4021 0 4022
= 4016 16
spec 3213 8 3214
refl 22
law 4026
subst 4024 21 2757 4025 4027
subst 4017 4018 34 4023 4028
= 0 4016
+ 184 0
+ 96 28
= 4031 4032
= 3515 3421
all 4034
spec 26 20 243
spec 4035 8 4036
spec 4033 0 4037
subst 4030 22 23 4038 4027
subst 4015 22 34 4029 4039
gen 4040
gen 4041
gen 4042
mp 38 4013 4043
intro 4044
+ 20 16
+ 119 20
= 0 4047
spec 4035 0 4036
spec 3377 8 4049
refl 29
law 4051
subst 4048 29 4046 4050 4052
= 4014 97
refl 23
law 4055
subst 4054 11 16 3125 4056
subst 4015 4046 29 4053 4057
subst 4017 23 29 4058 4038
gen 4059
gen 4060
gen 4061
mp 33 4045 4062
intro 4063
+ 21 147
+ 20 3097
= 4065 4066
imp 24 4067
all 4068
+ 11 1
+ 8 2
= 4070 4071
ind 24
+ 21 1
= 4074 0
= 21 28
= 0 953
refl 2
law 4078
subst 4077 2 0 743 4079
refl 11
law 4081
subst 4076 0 2 4080 4082
add0 11
law 4084
subst 4075 11 4071 4083 4085
mp 4072 4073 4086
+ 184 9
= 4088 0
s 22
s 4016
= 4091 0
s 23
s 4014
= 4094 0
+ 20 12
+ 96 3688
= 4097 97
= 0 1810
subst 4099 3097 12 3740 3171
refl 4096
law 4101
subst 4098 12 3097 4100 4102
= 0 4097
addS 20 11
law 4105
subst 4104 4096 4093 4106 4102
subst 4095 4096 4066 4103 4107
= 4091 147
refl 4090
law 4110
subst 4109 22 23 243 4111
subst 4092 4093 4066 4108 4112
addS 21 0
law 4114
subst 4089 4090 4066 4113 4115
intro 4116
gen 4117
mp 4069 4087 4118
gen 4119
gen 4120
mp 27 4064 4121
intro 4122
+ 147 8
= 3097 4124
imp 17 4125
all 4126
= 2 5
ind 17
= 0 947
refl 5
law 4131
subst 4130 5 0 2726 4132
subst 3585 0 5 4133 743
mp 4128 4129 4134
= 3688 0
s 16
+ 9 20
= 0 4138
spec 14 0 243
spec 13 8 4140
refl 4124
law 4142
subst 4139 4124 4137 4141 4143
= 3688 147
refl 12
law 4146
subst 4145 11 16 243 4147
subst 4136 4137 4124 4144 4148
subst 3111 12 4124 4149 3740
intro 4150
gen 4151
mp 4127 4135 4152
gen 4153
mp 19 4123 4154
intro 4155
s 3097
= 1447 4157
imp 13 4158
all 4159
+ 147 1
= 4161 2742
ind 13
+ 9 1
= 4164 0
subst 3064 0 2 4080 3086
add0 147
law 4167
subst 4165 147 2742 4166 4168
mp 4162 4163 4169
s 12
s 3688
= 4172 147
refl 4171
law 4174
subst 4173 12 3097 4100 4175
= 259 147
refl 313
law 4178
subst 4177 10 12 243 4179
subst 1145 4171 4157 4176 4180
addS 9 0
law 4182
subst 1458 313 4157 4181 4183
intro 4184
gen 4185
mp 4160 4170 4186
gen 4187
mp 15 4156 4188
intro 4189
+ 1 147
= 4191 147
imp 6 4192
all 4193
ind 6
mp 506 4195 749
+ 1 9
= 4197 0
s 5
s 947
= 4200 147
refl 4199
law 4202
subst 4201 5 0 243 4203
addS 1 0
law 4205
subst 4198 4199 147 4204 4206
intro 4207
gen 4208
mp 4194 4196 4209
mp 7 4190 4210
intro 4211
gen 743
mp 4 4212 4213"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ n1)) → False)) → False) → ((n2 + (Nat.succ 0)) = (Nat.succ n1))) → ((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → ((n0 = 0) → (n2 = n1)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ n1))) → ((n2 + (Nat.succ 0)) = (Nat.succ n1))) ∧ ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = (Nat.succ n1)))) → ((n0 = 0) → (n2 = n1)))))) :=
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
