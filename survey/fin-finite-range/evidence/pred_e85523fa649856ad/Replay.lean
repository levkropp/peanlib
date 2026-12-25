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
s 1
+ 0 2
v n1
s 4
= 3 5
= 0 4
imp 6 7
all 8
all 9"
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
hyp
spec 173 0 228
spec 172 8 229
s 96
+ 231 0
= 232 8
imp 233 83
all 234
imp 235 83
imp 236 83
= 11 96
imp 238 83
all 239
imp 240 83
imp 237 241
spec 184 8 228
spec 242 0 243
+ 130 8
s 245
+ 246 0
= 247 245
imp 248 83
all 249
imp 250 83
spec 143 10 228
+ 8 54
+ 253 130
+ 254 0
= 255 245
imp 256 83
all 257
imp 258 83
= 247 254
imp 260 83
all 261
imp 262 83
+ 231 20
s 264
+ 265 0
+ 20 54
+ 267 231
= 266 268
imp 269 83
all 270
imp 271 83
+ 268 0
= 273 8
imp 274 83
all 275
imp 276 83
= 266 8
imp 278 83
all 279
imp 280 83
imp 277 281
imp 272 282
s 111
+ 284 96
s 285
+ 286 0
= 287 20
imp 288 83
all 289
imp 290 83
= 287 8
imp 292 83
all 293
imp 294 83
imp 92 295
imp 291 296
all 297
+ 0 54
+ 299 9
s 10
spec 109 301 228
spec 298 300 302
spec 283 10 303
+ 301 1
= 305 300
spec 261 1 228
+ 246 1
= 308 0
* 54 8
s 54
+ 310 311
+ 55 312
= 0 254
= 254 0
* 1 8
+ 316 54
+ 55 317
+ 310 54
+ 51 319
+ 318 320
+ 317 319
= 322 312
+ 54 1
= 324 54
+ 199 54
* 54 20
+ 327 54
+ 326 328
+ 327 311
= 329 330
+ 55 326
+ 51 328
+ 332 333
+ 55 330
= 334 335
imp 331 336
imp 325 337
* 1 96
+ 339 54
* 54 96
+ 341 54
+ 340 342
= 343 8
+ 55 340
+ 51 342
+ 345 346
+ 55 8
= 347 348
imp 344 349
imp 325 350
all 351
= 324 20
* 1 111
+ 354 54
* 54 111
+ 356 54
+ 355 357
= 358 8
+ 55 355
+ 51 357
+ 360 361
= 362 217
imp 359 363
imp 353 364
all 365
all 366
* 1 207
+ 368 54
+ 369 96
= 370 8
+ 55 369
+ 51 96
+ 372 373
= 374 217
imp 371 375
imp 353 376
all 377
all 378
all 379
+ 55 111
+ 381 373
= 382 217
imp 211 383
imp 353 384
all 385
all 386
all 387
all 388
+ 54 207
= 390 20
+ 381 215
= 392 217
imp 211 393
imp 391 394
all 395
all 396
all 397
all 398
all 399
spec 226 54 228
spec 400 1 401
spec 389 317 402
spec 380 319 403
spec 367 54 404
spec 352 312 405
spec 338 0 406
spec 3 54 228
mp 325 407 408
+ 54 54
= 410 311
+ 1 54
= 412 54
+ 51 54
+ 55 54
+ 414 415
+ 55 311
= 416 417
imp 411 418
imp 413 419
= 410 8
= 416 348
imp 421 422
imp 413 423
all 424
= 412 20
= 416 217
imp 421 427
imp 426 428
all 429
all 430
+ 54 96
= 432 8
+ 55 96
+ 414 434
= 435 217
imp 433 436
imp 426 437
all 438
all 439
all 440
+ 51 111
+ 442 434
= 443 217
imp 211 444
imp 426 445
all 446
all 447
all 448
all 449
+ 1 207
= 451 20
+ 442 215
= 453 217
imp 211 454
imp 452 455
all 456
all 457
all 458
all 459
all 460
spec 226 1 228
spec 461 54 462
spec 450 54 463
spec 441 54 464
spec 431 54 465
spec 425 311 466
spec 420 8 467
spec 6 54 228
mp 413 468 469
= 410 0
s 324
= 472 147
refl 472
law 474
subst 473 324 54 408 475
addS 54 1
law 477
subst 471 472 311 476 478
mp 411 470 479
mp 323 409 480
= 9 320
= 299 318
+ 310 326
= 253 484
= 130 0
+ 484 0
= 254 487
imp 486 488
imp 485 489
= 267 8
= 231 0
= 268 11
imp 492 493
imp 491 494
all 495
+ 96 54
= 497 8
+ 497 20
= 499 11
imp 187 500
imp 498 501
all 502
all 503
spec 194 299 228
spec 504 9 505
spec 496 318 506
spec 490 320 507
= 253 0
+ 316 1
+ 55 510
+ 51 317
+ 511 512
+ 510 317
= 514 317
+ 199 1
+ 516 326
= 517 326
+ 55 516
+ 51 326
+ 519 520
= 521 332
imp 518 522
imp 325 523
+ 339 1
+ 525 340
= 526 8
+ 55 525
+ 51 340
+ 528 529
= 530 348
imp 527 531
imp 325 532
all 533
+ 354 1
+ 535 355
= 536 8
+ 55 535
+ 51 355
+ 538 539
= 540 217
imp 537 541
imp 353 542
all 543
all 544
+ 368 1
+ 546 96
= 547 8
+ 55 546
+ 549 373
= 550 217
imp 548 551
imp 353 552
all 553
all 554
all 555
spec 389 510 402
spec 556 317 557
spec 545 54 558
spec 534 317 559
spec 524 0 560
mp 325 561 408
+ 1 1
= 563 1
+ 51 1
+ 565 414
= 566 414
imp 413 567
imp 564 568
= 412 8
+ 51 8
= 566 571
imp 570 572
imp 564 573
all 574
= 563 20
= 566 217
imp 570 577
imp 576 578
all 579
all 580
+ 1 96
= 582 8
+ 565 373
= 584 217
imp 583 585
imp 576 586
all 587
all 588
all 589
+ 442 373
= 591 217
imp 211 592
imp 576 593
all 594
all 595
all 596
all 597
spec 461 1 462
spec 598 1 599
spec 590 54 600
spec 581 1 601
spec 575 54 602
spec 569 8 603
spec 3 1 228
mp 564 604 605
mp 413 606 469
mp 515 562 607
= 54 512
= 0 511
+ 310 516
= 8 611
= 54 0
+ 611 0
= 253 614
imp 613 615
imp 612 616
= 267 11
imp 613 618
imp 40 619
all 620
spec 194 0 228
spec 193 54 622
spec 621 511 623
spec 617 512 624
= 0 611
= 611 0
add0 0
law 628
+ 0 510
+ 8 516
= 631 11
= 516 0
add0 1
law 634
= 516 2
spec 52 8 228
refl 510
law 638
subst 636 316 1 637 639
subst 633 563 1 635 640
refl 630
law 642
subst 632 510 1 641 643
+ 0 516
= 611 645
spec 56 0 228
refl 511
law 648
subst 646 55 0 647 649
subst 627 630 2 644 650
subst 627 2 0 629 651
subst 626 511 0 652 649
mp 610 625 653
= 54 317
+ 316 0
= 54 656
imp 613 657
spec 204 0 228
spec 203 54 659
spec 658 317 660
= 54 54
= 54 200
imp 613 663
+ 339 0
= 8 665
imp 88 666
all 667
spec 204 8 228
spec 668 54 669
spec 664 54 670
refl 54
law 672
mp 662 671 673
mp 655 661 674
mp 609 654 675
subst 509 513 318 608 676
mp 483 508 677
+ 54 8
+ 54 20
= 680 0
+ 310 1
+ 51 682
+ 512 683
+ 317 682
= 685 319
+ 327 1
+ 326 687
= 688 328
+ 51 687
+ 520 690
= 691 333
imp 689 692
imp 564 693
+ 341 1
+ 340 695
= 696 8
+ 51 695
+ 529 698
= 699 571
imp 697 700
imp 564 701
all 702
+ 356 1
+ 355 704
= 705 8
+ 51 704
+ 539 707
= 708 217
imp 706 709
imp 576 710
all 711
all 712
+ 51 369
+ 714 373
= 715 217
imp 371 716
imp 576 717
all 718
all 719
all 720
spec 598 317 599
spec 721 682 722
spec 713 1 723
spec 703 319 724
spec 694 0 725
mp 564 726 605
+ 55 1
+ 414 728
= 729 415
imp 325 730
imp 413 731
= 324 8
= 729 348
imp 733 734
imp 413 735
all 736
= 729 217
imp 733 738
imp 426 739
all 740
all 741
spec 441 1 464
spec 742 54 743
spec 737 54 744
spec 732 8 745
mp 413 746 469
mp 325 747 408
mp 686 727 748
= 8 683
+ 316 326
= 54 751
+ 751 0
= 680 753
imp 187 754
imp 752 755
= 54 8
= 96 0
= 432 11
imp 758 759
imp 757 760
all 761
= 680 11
imp 187 763
imp 757 764
all 765
all 766
spec 194 54 228
spec 767 8 768
spec 762 512 769
spec 756 683 770
mp 609 771 675
+ 316 687
= 0 773
= 773 0
+ 1 8
spec 6 8 228
+ 1 682
+ 1 687
= 779 5
= 687 0
+ 8 1
add0 8
law 783
= 687 2
spec 56 8 228
refl 682
law 787
subst 785 310 8 786 788
subst 781 782 8 784 789
refl 778
law 791
subst 780 682 8 790 792
+ 0 687
= 773 794
spec 52 0 228
refl 683
law 797
subst 795 51 1 796 798
subst 775 778 776 793 799
subst 775 776 8 777 800
subst 774 683 8 801 798
mp 750 772 802
subst 681 684 320 749 803
spec 197 8 228
subst 486 679 320 804 805
mp 482 678 806
subst 315 321 313 481 807
refl 300
law 809
subst 314 300 313 808 810
+ 51 510
+ 313 812
+ 312 510
= 814 312
+ 330 516
= 816 330
+ 51 516
+ 335 818
= 819 335
imp 817 820
imp 325 821
+ 341 311
+ 823 525
= 824 8
+ 55 823
+ 51 525
+ 826 827
= 828 348
imp 825 829
imp 325 830
all 831
+ 356 311
+ 833 535
= 834 8
+ 55 833
+ 51 535
+ 836 837
= 838 217
imp 835 839
imp 353 840
all 841
all 842
* 54 207
+ 844 311
+ 845 96
= 846 8
+ 55 845
+ 848 373
= 849 217
imp 847 850
imp 353 851
all 852
all 853
all 854
spec 389 312 402
spec 855 510 856
spec 843 54 857
spec 832 312 858
spec 822 0 859
mp 325 860 408
+ 311 1
= 862 311
+ 417 565
= 864 417
imp 863 865
imp 325 866
= 862 8
= 864 348
imp 868 869
imp 325 870
all 871
= 864 217
imp 868 873
imp 353 874
all 875
all 876
+ 311 96
= 878 8
+ 417 373
= 880 217
imp 879 881
imp 353 882
all 883
all 884
all 885
spec 389 311 402
spec 886 1 887
spec 877 54 888
spec 872 311 889
spec 867 8 890
mp 325 891 408
spec 3 311 228
mp 863 892 893
mp 815 861 894
= 1 812
= 301 313
+ 310 330
= 246 898
= 1 0
+ 898 0
= 308 901
imp 900 902
imp 899 903
= 265 8
+ 265 1
= 906 11
imp 900 907
imp 905 908
all 909
= 286 8
+ 286 20
= 912 11
imp 187 913
imp 911 914
all 915
all 916
spec 194 301 228
spec 917 1 918
spec 910 313 919
spec 904 812 920
= 246 0
+ 54 10
+ 54 245
= 924 0
+ 55 319
+ 512 926
+ 55 328
+ 520 928
= 929 335
imp 331 930
imp 413 931
+ 55 342
+ 529 933
= 934 348
imp 344 935
imp 413 936
all 937
+ 55 357
+ 539 939
= 940 217
imp 359 941
imp 426 942
all 943
all 944
+ 714 434
= 946 217
imp 371 947
imp 426 948
all 949
all 950
all 951
spec 450 317 463
spec 952 319 953
spec 945 54 954
spec 938 312 955
spec 932 0 956
mp 413 957 469
mp 323 958 480
= 10 926
= 245 0
= 924 753
imp 961 962
imp 752 963
= 264 0
+ 54 264
= 966 11
imp 965 967
imp 757 968
all 969
spec 767 10 768
spec 970 512 971
spec 964 926 972
mp 609 973 675
+ 320 511
+ 319 510
= 976 319
+ 328 516
= 978 328
+ 333 519
= 980 928
imp 979 981
imp 413 982
+ 342 525
= 984 8
+ 346 528
= 986 348
imp 985 987
imp 413 988
all 989
+ 357 535
= 991 8
+ 361 538
= 993 217
imp 992 994
imp 426 995
all 996
all 997
+ 844 54
+ 999 96
= 1000 8
+ 51 999
+ 1002 434
= 1003 217
imp 1001 1004
imp 426 1005
all 1006
all 1007
all 1008
spec 450 319 463
spec 1009 510 1010
spec 998 54 1011
spec 990 319 1012
spec 983 0 1013
mp 413 1014 469
+ 415 565
= 1016 415
imp 325 1017
imp 325 1018
= 1016 348
imp 733 1020
imp 325 1021
all 1022
= 1016 217
imp 733 1024
imp 353 1025
all 1026
all 1027
+ 415 373
= 1029 217
imp 433 1030
imp 353 1031
all 1032
all 1033
all 1034
spec 389 54 402
spec 1035 1 1036
spec 1028 54 1037
spec 1023 54 1038
spec 1019 8 1039
mp 325 1040 408
mp 325 1041 408
mp 977 1015 1042
+ 316 328
= 130 1044
+ 1044 0
= 245 1046
imp 88 1047
imp 1045 1048
= 231 8
= 264 11
imp 187 1051
imp 1050 1052
all 1053
= 284 8
+ 284 20
= 1056 11
imp 187 1057
imp 1055 1058
all 1059
all 1060
spec 194 9 228
spec 1061 0 1062
spec 1054 320 1063
spec 1049 511 1064
mp 482 1065 806
mp 610 1066 653
subst 961 975 926 1043 1067
mp 960 974 1068
subst 925 927 313 959 1069
spec 197 10 228
subst 922 923 313 1070 1071
mp 897 921 1072
= 1 510
= 1 656
imp 900 1075
spec 203 1 659
spec 1076 510 1077
= 1 1
= 1 200
imp 900 1080
spec 668 1 669
spec 1081 1 1082
refl 1
law 1084
mp 1079 1083 1085
mp 1074 1078 1086
mp 896 1073 1087
subst 309 813 313 895 1088
subst 309 313 300 811 1089
mp 306 307 1090
intro 1091
mp 263 304 1092
+ 253 0
= 1094 130
imp 1095 83
all 1096
imp 1097 83
+ 267 0
= 1099 231
imp 1100 83
all 1101
imp 1102 83
+ 231 8
= 273 1104
imp 1105 83
all 1106
imp 1107 83
imp 236 1108
imp 1103 1109
+ 497 0
= 1111 284
imp 1112 83
all 1113
imp 1114 83
+ 499 0
+ 284 8
= 1116 1117
imp 1118 83
all 1119
imp 1120 83
imp 92 1121
imp 1115 1122
all 1123
+ 111 54
+ 1125 0
= 1126 96
imp 1127 83
all 1128
imp 1129 83
+ 1125 20
+ 1131 0
= 1132 119
imp 1133 83
all 1134
imp 1135 83
imp 92 1136
imp 1130 1137
all 1138
all 1139
spec 128 299 228
spec 1140 9 1141
spec 1124 9 1142
spec 1110 0 1143
= 299 9
= 1099 8
imp 1146 83
all 1147
imp 1148 83
imp 509 1149
spec 94 299 228
spec 1150 9 1151
mp 1145 1152 228
mp 1098 1144 1153
mp 166 1154 228
mp 259 1093 1155
mp 251 252 1156
intro 1157
mp 182 244 1158
mp 158 230 1159
imp 178 83
spec 184 0 228
spec 183 8 1162
+ 253 20
s 1164
+ 1165 0
= 1166 1164
imp 1167 83
all 1168
imp 1169 83
+ 299 8
spec 143 1171 228
+ 130 9
+ 1173 0
= 1174 1164
imp 1175 83
all 1176
imp 1177 83
= 1166 1173
imp 1179 83
all 1180
imp 1181 83
+ 267 96
s 1183
+ 1184 0
+ 231 130
= 1185 1186
imp 1187 83
all 1188
imp 1189 83
+ 1186 0
= 1191 8
imp 1192 83
all 1193
imp 1194 83
= 1185 8
imp 1196 83
all 1197
imp 1198 83
imp 1195 1199
imp 1190 1200
+ 497 111
s 1202
+ 1203 0
= 1204 20
imp 1205 83
all 1206
imp 1207 83
= 1204 8
imp 1209 83
all 1210
imp 1211 83
imp 92 1212
imp 1208 1213
all 1214
+ 9 147
s 1171
spec 109 1217 228
spec 1215 1216 1218
spec 1201 1171 1219
+ 1217 1
= 1221 1216
spec 1180 1 228
+ 1165 1
= 1224 0
= 0 1173
= 1173 0
+ 320 318
+ 319 317
= 1229 312
+ 328 326
= 1231 330
+ 333 332
= 1233 335
imp 1232 1234
imp 413 1235
+ 342 340
= 1237 8
+ 346 345
= 1239 348
imp 1238 1240
imp 413 1241
all 1242
+ 357 355
= 1244 8
+ 361 360
= 1246 217
imp 1245 1247
imp 426 1248
all 1249
all 1250
spec 1009 317 1010
spec 1251 54 1252
spec 1243 312 1253
spec 1236 0 1254
mp 413 1255 469
+ 415 414
= 1257 417
imp 411 1258
imp 325 1259
= 1257 348
imp 421 1261
imp 325 1262
all 1263
= 1257 217
imp 421 1265
imp 353 1266
all 1267
all 1268
spec 1035 54 1036
spec 1269 54 1270
spec 1264 311 1271
spec 1260 8 1272
mp 325 1273 408
mp 411 1274 479
mp 1230 1256 1275
= 147 318
= 9 0
= 1173 1046
imp 1278 1279
imp 1045 1280
= 1186 11
imp 486 1282
imp 1050 1283
all 1284
spec 1061 147 1062
spec 1285 320 1286
spec 1281 318 1287
mp 482 1288 806
= 679 0
+ 512 511
+ 317 510
= 1292 317
+ 326 516
= 1294 326
+ 520 519
= 1296 332
imp 1295 1297
imp 413 1298
+ 340 525
= 1300 8
+ 529 528
= 1302 348
imp 1301 1303
imp 413 1304
all 1305
+ 355 535
= 1307 8
+ 539 538
= 1309 217
imp 1308 1310
imp 426 1311
all 1312
all 1313
spec 952 510 953
spec 1314 54 1315
spec 1306 317 1316
spec 1299 0 1317
mp 413 1318 469
+ 414 565
= 1320 414
imp 325 1321
imp 564 1322
= 1320 571
imp 733 1324
imp 564 1325
all 1326
= 1320 217
imp 733 1328
imp 576 1329
all 1330
all 1331
+ 414 373
= 1333 217
imp 433 1334
imp 576 1335
all 1336
all 1337
all 1338
spec 598 54 599
spec 1339 1 1340
spec 1332 1 1341
spec 1327 54 1342
spec 1323 8 1343
mp 564 1344 605
mp 325 1345 408
mp 1293 1319 1346
= 679 753
imp 88 1348
imp 752 1349
spec 767 0 768
spec 766 512 1351
spec 1350 511 1352
mp 609 1353 675
mp 610 1354 653
subst 1290 1291 318 1347 1355
spec 197 0 228
subst 1278 196 318 1356 1357
mp 1277 1289 1358
subst 1227 1228 313 1276 1359
refl 1216
law 1361
subst 1226 1216 313 1360 1362
= 1217 313
= 1165 898
= 1224 901
imp 900 1366
imp 1365 1367
= 1184 8
+ 1184 1
= 1370 11
imp 900 1371
imp 1369 1372
all 1373
= 1203 8
+ 1203 20
= 1376 11
imp 187 1377
imp 1375 1378
all 1379
all 1380
spec 194 1217 228
spec 1381 1 1382
spec 1374 313 1383
spec 1368 812 1384
= 1165 0
+ 54 1171
+ 54 1164
= 1388 0
= 1171 926
= 1164 0
= 1388 753
imp 1391 1392
imp 752 1393
= 1183 0
+ 54 1183
= 1396 11
imp 1395 1397
imp 757 1398
all 1399
spec 767 1171 768
spec 1400 512 1401
spec 1394 926 1402
mp 609 1403 675
+ 318 683
+ 332 690
= 1406 928
imp 689 1407
imp 325 1408
+ 345 698
= 1410 348
imp 697 1411
imp 325 1412
all 1413
+ 360 707
= 1415 217
imp 706 1416
imp 353 1417
all 1418
all 1419
spec 380 682 403
spec 1420 54 1421
spec 1414 319 1422
spec 1409 0 1423
mp 325 1424 408
mp 686 1425 748
= 1164 487
imp 187 1427
imp 485 1428
= 1183 11
imp 758 1430
imp 491 1431
all 1432
spec 504 8 505
spec 1433 318 1434
spec 1429 683 1435
mp 483 1436 677
mp 750 1437 802
subst 1391 1405 926 1426 1438
mp 1390 1404 1439
subst 1389 927 313 959 1440
spec 197 1171 228
subst 1386 1387 313 1441 1442
mp 1364 1385 1443
mp 896 1444 1087
subst 1225 813 313 895 1445
subst 1225 313 1216 1363 1446
mp 1222 1223 1447
intro 1448
mp 1182 1220 1449
= 131 253
imp 1451 83
all 1452
imp 1453 83
= 232 267
imp 1455 83
all 1456
imp 1457 83
+ 267 8
= 1191 1459
imp 1460 83
all 1461
imp 1462 83
imp 166 1463
imp 1458 1464
+ 284 0
= 1466 497
imp 1467 83
all 1468
imp 1469 83
+ 1056 0
+ 497 8
= 1471 1472
imp 1473 83
all 1474
imp 1475 83
imp 92 1476
imp 1470 1477
all 1478
s 207
+ 1480 0
= 1481 96
imp 1482 83
all 1483
imp 1484 83
+ 1480 20
+ 1486 0
= 1487 119
imp 1488 83
all 1489
imp 1490 83
imp 92 1491
imp 1485 1492
all 1493
all 1494
spec 128 9 228
spec 1495 299 1496
spec 1479 147 1497
spec 1465 8 1498
= 9 299
imp 486 236
spec 94 9 228
spec 1501 299 1502
= 0 253
refl 299
law 1505
subst 1504 299 9 228 1506
mp 1500 1503 1507
mp 1454 1499 1508
mp 178 1509 228
mp 1178 1450 1510
mp 1170 1172 1511
intro 1512
mp 1161 1163 1513
mp 92 1160 1514
intro 1515
gen 1516
gen 1517
intro 1518
v n7
* 1520 8
+ 1521 207
* 206 8
+ 1523 111
+ 1522 1524
= 1525 0
* 208 0
+ 1527 210
+ 1520 206
* 1529 8
+ 207 111
+ 1530 1531
= 1532 0
+ 70 210
* 96 8
+ 1535 1531
+ 1535 0
= 1536 1537
refl 1534
law 1539
subst 1538 210 8 228 1540
+ 64 1531
= 1532 1542
refl 1528
law 1544
subst 1543 208 20 228 1545
subst 1533 1534 217 1541 1546
* 0 207
* 0 206
+ 96 111
+ 1549 1550
+ 1548 1551
= 0 1532
+ 1548 1549
+ 1554 1550
* 8 206
* 8 1520
+ 1556 1557
+ 1558 0
+ 1557 0
+ 1556 1560
= 1559 1561
* 20 1520
+ 1563 8
+ 1564 0
+ 1563 11
= 1565 1566
all 1567
spec 26 1548 228
spec 1568 1549 1569
spec 1562 1550 1570
+ 1554 210
+ 1558 1531
= 1573 1559
+ 207 0
+ 0 207
= 1575 1576
spec 18 111 228
spec 1577 96 1578
refl 1572
law 1580
subst 1574 210 1550 1579 1581
+ 0 1531
= 1532 1583
= 1530 0
+ 207 206
* 1586 0
+ 206 1520
* 1588 8
= 1589 0
+ 214 212
+ 1523 1521
= 1592 0
+ 1548 212
+ 1556 1521
+ 1556 0
= 1595 1596
* 1520 0
* 0 1520
= 1598 1599
spec 66 206 228
spec 1600 0 1601
refl 1594
law 1603
subst 1597 212 1549 1602 1604
+ 0 1521
= 1592 1606
= 212 1549
spec 66 207 228
spec 1608 0 1609
refl 1591
law 1611
subst 1607 214 1548 1610 1612
subst 1593 1594 1554 1605 1613
* 1588 0
+ 212 1598
= 1615 1616
+ 1520 8
* 1618 0
+ 1598 59
= 1619 1620
all 1621
spec 80 207 228
spec 1622 206 1623
spec 1617 0 1624
subst 1590 1591 1554 1614 1625
= 1530 64
+ 1520 0
+ 0 1520
= 1628 1629
spec 18 206 228
spec 1630 207 1631
refl 1527
law 1633
subst 1627 208 1586 1632 1634
subst 1585 1587 1554 1626 1635
subst 1584 1527 1554 1636 1545
subst 1533 1572 1555 1582 1637
subst 1533 1555 1552 1571 1638
subst 1553 1528 1552 1639 1545
+ 1549 111
+ 1548 96
+ 1641 1642
+ 1557 207
+ 1556 111
+ 1644 1645
= 1646 0
+ 1548 1550
+ 1549 1648
+ 1557 1596
= 1650 1561
v n8
* 20 1652
+ 1653 11
+ 1653 0
+ 8 1655
= 1654 1656
all 1657
spec 37 1549 228
spec 1658 1548 1659
spec 1651 1550 1660
+ 111 1642
+ 1549 1662
+ 207 1645
+ 1557 1664
= 1665 1560
= 1664 0
+ 1548 210
+ 1556 1531
= 1669 1596
refl 1668
law 1671
subst 1670 210 1550 1579 1672
+ 207 1596
+ 1556 1575
= 1674 1675
+ 206 11
+ 206 0
+ 8 1678
= 1677 1679
all 1680
spec 37 111 228
spec 1681 1548 1682
spec 1676 96 1683
subst 1667 1668 1648 1673 1684
refl 1663
law 1686
subst 1666 1662 1648 1685 1687
+ 1644 0
+ 1557 1575
= 1689 1690
+ 1653 8
+ 1692 0
= 1693 1654
all 1694
spec 26 1549 228
spec 1695 111 1696
spec 1691 1642 1697
subst 1647 1663 1649 1688 1698
subst 1647 1649 1552 1661 1699
+ 1641 215
+ 1644 1524
= 1702 1689
+ 0 111
= 1524 1704
refl 215
law 1706
subst 1705 214 1548 1610 1707
refl 1701
law 1709
subst 1703 215 1642 1708 1710
+ 0 1524
= 1525 1712
= 1522 1576
refl 213
law 1715
subst 1714 212 1549 1602 1716
refl 216
law 1718
subst 1713 213 1641 1717 1719
subst 1526 1701 1643 1711 1720
subst 1526 1643 1552 1700 1721
subst 1526 1552 1528 1640 1722
subst 1526 1528 217 1547 1723
intro 1724
intro 1725
gen 1726
gen 1727
gen 1728
gen 1729
gen 1730
gen 1731
gen 1732
mp 227 1519 1733
intro 1734
+ 339 8
= 0 1736
= 1736 0
spec 6 0 228
= 1736 16
spec 52 20 228
refl 200
law 1742
subst 1740 199 1 1741 1743
subst 1738 5 0 1739 1744
subst 1737 200 0 1745 1743
subst 187 0 200 1746 228
intro 1747
gen 1748
gen 1749
gen 1750
mp 205 1735 1751
intro 1752
spec 18 0 228
spec 17 54 1754
s 2
s 782
= 1757 147
refl 1756
law 1759
subst 1758 2 0 629 1760
addS 0 1
law 1762
subst 509 1756 147 1761 1763
subst 1504 299 147 1764 1506
subst 1278 299 196 1755 1765
gen 1766
mp 198 1753 1767
intro 1768
= 210 0
+ 8 20
+ 20 96
= 1772 28
refl 1771
law 1774
subst 1773 20 0 228 1775
+ 0 96
= 210 1777
refl 188
law 1779
subst 1778 96 8 228 1780
subst 1770 1771 11 1776 1781
intro 1782
intro 1783
gen 1784
gen 1785
gen 1786
gen 1787
mp 195 1769 1788
intro 1789
imp 158 83
spec 180 0 228
spec 179 8 1792
mp 1791 1793 228
mp 166 228 1794
intro 1795
dne 1796
intro 1797
gen 1798
gen 1799
mp 185 1790 1800
intro 1801
= 0 8
imp 1803 83
spec 169 0 228
spec 168 8 1805
imp 105 83
imp 1807 241
spec 160 8 228
spec 1808 0 1809
mp 154 1810 228
mp 158 1806 1811
imp 187 105
spec 94 8 228
spec 1813 0 1814
refl 0
law 1816
subst 1803 0 8 228 1817
mp 88 1815 1818
mp 92 228 1819
intro 1820
mp 1804 1812 1821
intro 1822
gen 1823
gen 1824
mp 181 1802 1825
intro 1826
= 131 20
imp 1828 83
all 1829
imp 1830 83
spec 143 8 228
= 232 20
imp 1833 83
all 1834
imp 1835 83
imp 92 236
imp 1836 1837
= 1466 20
imp 1839 83
all 1840
imp 1841 83
= 1466 8
imp 1843 83
all 1844
imp 1845 83
imp 92 1846
imp 1842 1847
all 1848
spec 109 9 228
spec 1849 0 1850
spec 1838 8 1851
imp 187 83
imp 1853 236
imp 105 1854
spec 169 8 228
spec 1855 0 1856
mp 92 1857 228
mp 162 1858 228
mp 166 1852 1859
mp 158 1860 228
mp 1831 1832 1861
intro 1862
dne 1863
intro 1864
intro 1865
gen 1866
gen 1867
mp 174 1827 1868
intro 1869
spec 152 0 228
mp 146 1871 228
= 1466 96
imp 1873 83
all 1874
imp 1875 83
spec 1874 0 228
= 1117 0
= 0 96
= 0 117
refl 119
law 1881
subst 1880 119 20 228 1882
refl 20
law 1884
subst 1879 20 119 1883 1885
= 1117 112
= 0 20
refl 8
law 1889
subst 1888 8 147 228 1890
+ 54 1777
+ 96 147
+ 111 9
= 0 1894
= 1894 0
+ 96 196
+ 111 679
= 1898 0
+ 54 97
+ 111 8
+ 54 1901
= 1902 196
= 112 1704
spec 18 96 228
spec 1904 0 1905
refl 1900
law 1907
subst 1903 97 1777 1906 1908
+ 111 196
+ 54 112
= 1910 1911
+ 207 11
+ 8 1575
= 1913 1914
all 1915
spec 37 96 228
spec 1916 54 1917
spec 1912 0 1918
subst 1899 1900 1892 1909 1919
= 1894 112
refl 1893
law 1922
subst 1921 147 196 1766 1923
subst 1896 1897 1892 1920 1924
subst 1895 1893 1892 1925 1923
+ 432 0
+ 54 111
+ 1928 8
= 1929 0
+ 1928 0
= 1931 1911
+ 679 0
+ 54 11
= 1933 1934
all 1935
spec 26 54 228
spec 1936 96 1937
spec 1932 0 1938
subst 1930 1900 1892 1909 1939
= 1117 16
= 284 0
spec 1904 54 1905
= 0 1125
= 1125 0
+ 96 1
s 1946
+ 111 1
s 1948
= 1949 147
add0 96
law 1951
refl 1947
law 1953
subst 1950 1946 96 1952 1954
addS 96 1
law 1956
subst 1945 1947 231 1955 1957
refl 497
law 1959
subst 1944 497 231 1958 1960
subst 1942 497 432 1943 1961
refl 232
law 1963
subst 1941 231 432 1962 1964
subst 1878 1927 1892 1940 1965
subst 1878 1892 1893 1926 1966
subst 1887 147 8 1891 1967
subst 1878 119 20 1886 1968
mp 1833 1877 1969
intro 1970
mp 1876 228 1971
intro 1972
gen 1973
mp 150 1872 1974
intro 1975
dne 1976
mp 1836 228 1977
intro 1978
= 96 97
subst 1803 0 1 228 1817
= 0 1946
+ 20 1
add0 20
law 1984
refl 1983
law 1986
subst 1982 1983 20 1985 1987
subst 1980 1 0 1981 1988
subst 758 28 8 228 1989
mp 40 228 1990
intro 1991
dne 1992
mp 1836 228 1993
intro 1994
mp 146 1979 1995
intro 1996
dne 1997
mp 1836 228 1998
intro 1999
gen 2000
mp 91 228 2001
intro 2002
dne 2003
intro 2004
intro 2005
gen 2006
gen 2007
mp 170 1870 2008
intro 2009
= 11 130
imp 2011 83
all 2012
imp 2013 83
imp 182 2014
all 2015
imp 160 2016
all 2017
imp 86 83
= 11 1
imp 2020 83
all 2021
imp 2022 83
imp 2019 2023
all 2024
ind 160
spec 86 0 228
mp 86 228 2027
intro 2028
dne 2029
intro 2030
gen 2031
mp 2025 2026 2032
= 28 231
imp 2034 83
all 2035
imp 2036 83
= 11 284
imp 2038 83
all 2039
imp 2040 83
spec 137 0 228
spec 136 20 2042
= 112 8
imp 2044 83
all 2045
imp 2046 83
imp 2047 83
= 11 111
imp 2049 83
all 2050
imp 2051 83
imp 2048 2052
spec 2053 0 228
= 1466 9
imp 2055 83
all 2056
imp 2057 83
imp 2047 2058
spec 137 20 228
spec 2059 0 2060
mp 105 2061 228
subst 1846 147 8 1891 2062
mp 1836 228 2063
intro 2064
mp 1807 2054 2065
mp 241 2043 2066
subst 2041 147 8 1891 2067
mp 2037 228 2068
intro 2069
gen 2070
mp 150 1872 2071
intro 2072
dne 2073
mp 2014 228 2074
intro 2075
= 11 231
imp 2077 83
all 2078
imp 2079 83
spec 86 9 228
subst 2080 1 0 1981 2081
mp 2014 228 2082
intro 2083
mp 146 2076 2084
intro 2085
dne 2086
intro 2087
gen 2088
intro 2089
gen 2090
mp 2018 2033 2091
mp 161 2010 2092
intro 2093
= 147 1
imp 2095 83
= 9 147
imp 2097 83
all 2098
imp 2099 83
imp 2096 2100
imp 152 2101
all 2102
imp 1079 83
= 1 147
imp 2105 83
all 2106
imp 2107 83
imp 2104 2108
ind 152
mp 1079 228 1085
intro 2111
dne 2112
intro 2113
mp 2109 2110 2114
= 147 147
spec 2098 0 228
refl 147
law 2118
mp 2116 2117 2119
intro 2120
intro 2121
intro 2122
gen 2123
mp 2103 2115 2124
mp 153 2094 2125
intro 2126
nz 0
law 2128
+ 8 147
= 2130 782
+ 0 9
= 2132 2
= 9 1
imp 2133 2134
+ 0 130
= 2136 16
= 130 8
imp 2137 2138
all 2139
spec 49 147 228
spec 2140 1 2141
spec 2135 8 2142
+ 20 9
= 2144 0
= 0 1983
refl 782
law 2147
subst 2146 782 8 784 2148
subst 961 8 782 2149 228
+ 54 16
= 0 245
+ 680 8
= 2153 0
+ 54 21
= 2155 196
= 28 45
spec 18 8 228
spec 2157 0 2158
refl 1934
law 2160
subst 2156 11 16 2159 2161
+ 680 0
+ 54 28
= 2163 2164
spec 1936 8 1937
spec 2165 0 2166
subst 2154 1934 2151 2162 2167
= 245 16
spec 2157 54 2158
= 0 267
= 267 0
s 1983
= 2173 147
refl 1757
law 2175
subst 2174 782 8 784 2176
addS 8 1
law 2178
subst 2172 1757 9 2177 2179
refl 253
law 2181
subst 2171 253 9 2180 2182
subst 486 253 679 2170 2183
refl 10
law 2185
subst 2169 9 679 2184 2186
subst 961 1933 2151 2168 2187
subst 2152 10 2151 2188 2186
+ 8 196
+ 20 679
= 2191 0
+ 20 196
= 2193 2164
+ 96 11
+ 8 97
= 2195 2196
all 2197
spec 37 8 228
spec 2198 54 2199
spec 2194 0 2200
subst 2192 1934 2151 2162 2201
= 2144 28
refl 2130
law 2204
subst 2203 147 196 1766 2205
subst 2145 2190 2151 2202 2206
subst 2145 2151 10 2189 2207
subst 2145 10 782 2150 2208
mp 2131 2143 2209
mp 2095 2129 2210
mp 83 228 2211
intro 2212
gen 2213
mp 141 228 2214
intro 2215
dne 2216
intro 2217
gen 2218
mp 144 2127 2219
intro 2220
= 232 130
imp 2222 83
all 2223
imp 2224 83
spec 2223 0 228
= 1104 147
= 0 119
refl 28
law 2229
subst 2228 28 8 228 2230
subst 1888 8 28 2231 1890
= 1104 0
+ 54 45
s 28
s 119
= 0 2236
= 2236 0
+ 45 54
+ 8 96
+ 2240 54
= 2241 0
+ 0 680
= 2190 1934
spec 37 0 228
spec 36 54 2245
spec 2244 20 2246
+ 0 267
+ 8 497
= 2249 11
= 97 1777
spec 18 20 228
spec 2251 54 2252
refl 2248
law 2254
subst 2250 267 680 2253 2255
+ 2240 0
= 2257 2196
spec 26 0 228
spec 25 20 2259
spec 2258 54 2260
subst 2242 2248 2243 2256 2261
subst 2242 2243 2234 2247 2262
s 45
= 0 2241
+ 45 1
s 2266
+ 2240 1
s 2268
= 2269 147
add0 45
law 2271
refl 2267
law 2273
subst 2270 2266 45 2272 2274
addS 45 1
law 2276
subst 2242 2267 2264 2275 2277
refl 2239
law 2279
subst 2265 2239 2264 2278 2280
= 2236 147
spec 2251 0 2252
refl 2235
law 2284
subst 2282 28 45 2283 2285
subst 2238 2264 2239 2281 2286
subst 2238 2239 2234 2263 2287
subst 2237 2235 2234 2288 2285
+ 432 8
= 2290 0
+ 54 119
= 2292 196
refl 2164
law 2294
subst 2293 28 45 2283 2295
= 1927 1900
spec 1936 20 1937
spec 2297 0 2298
subst 2291 2164 2234 2296 2299
= 1104 16
= 0 497
= 497 0
= 1947 147
refl 2173
law 2305
subst 2304 1983 20 1985 2306
addS 20 1
law 2308
subst 2303 2173 130 2307 2309
refl 267
law 2311
subst 2302 267 130 2310 2312
subst 492 267 680 2253 2313
refl 131
law 2315
subst 2301 130 680 2314 2316
subst 2233 2163 2234 2300 2317
subst 2233 2234 2235 2289 2318
subst 2227 28 8 2232 2319
mp 132 2226 2320
intro 2321
mp 2225 228 2322
intro 2323
gen 2324
mp 91 228 2325
intro 2326
dne 2327
intro 2328
gen 2329
gen 2330
mp 138 2221 2331
intro 2332
+ 207 96
+ 2334 0
= 2335 117
imp 2336 83
all 2337
imp 2338 83
+ 206 111
+ 2340 0
= 2341 2334
imp 2342 83
all 2343
imp 2344 83
+ 2334 11
= 2346 117
spec 2343 11 228
+ 2340 21
= 2349 1777
+ 207 8
= 0 207
+ 206 20
= 0 2353
refl 2351
law 2355
subst 2354 2351 111 228 2356
refl 111
law 2358
subst 2352 111 2351 2357 2359
+ 2353 0
= 2349 2361
= 0 1901
refl 97
law 2364
subst 2363 97 20 228 2365
subst 1879 20 97 2366 1885
= 2349 0
+ 96 207
+ 8 2369
+ 0 2370
+ 2351 97
+ 2353 1901
= 0 2373
= 2373 0
+ 8 207
+ 2376 1777
+ 20 206
+ 8 111
+ 2378 2379
= 2380 0
+ 0 2369
+ 8 2382
spec 2198 0 2199
spec 35 2369 2384
+ 207 1777
+ 8 2386
+ 206 2379
+ 20 2388
= 2389 28
= 2388 0
+ 0 2334
+ 8 2340
= 2393 11
+ 0 206
= 1678 2395
spec 18 207 228
spec 2396 96 2397
refl 2392
law 2399
subst 2394 2334 2369 2398 2400
+ 1520 11
+ 8 1628
= 2402 2403
all 2404
spec 37 207 228
spec 2405 0 2406
spec 1680 96 2407
subst 2391 2392 2382 2401 2408
refl 2387
law 2410
subst 2390 2386 2382 2409 2411
+ 2378 0
+ 20 1678
= 2413 2414
+ 119 0
= 2416 2195
all 2417
spec 26 8 228
spec 2418 207 2419
spec 2415 1777 2420
subst 2381 2387 2383 2412 2421
subst 2381 2383 2371 2385 2422
+ 2376 97
+ 2378 1901
= 2425 2413
refl 2424
law 2427
subst 2426 97 1777 1906 2428
+ 0 1901
= 2373 2430
spec 2396 8 2397
refl 2372
law 2433
subst 2431 2351 2376 2432 2434
subst 2375 2424 2377 2429 2435
subst 2375 2377 2371 2423 2436
subst 2374 2372 2371 2437 2434
+ 2369 16
+ 111 206
+ 2440 1771
= 2441 0
+ 0 2376
+ 96 2443
+ 8 2378
+ 111 2445
= 2446 0
+ 96 2376
+ 0 2448
+ 111 2378
+ 8 2450
= 2451 11
+ 111 28
+ 20 112
= 2453 2454
spec 1916 8 1917
spec 2455 207 2456
refl 2449
law 2458
subst 2452 2448 2370 2457 2459
+ 111 11
+ 8 112
= 2461 2462
spec 1916 0 1917
spec 2463 2376 2464
subst 2447 2449 2371 2460 2465
+ 207 16
+ 96 2467
+ 206 1771
+ 111 2469
= 2470 112
= 2469 0
+ 0 2351
+ 8 2353
= 2474 11
refl 2473
law 2476
subst 2475 2351 2376 2432 2477
spec 1680 8 2407
subst 2472 2473 2443 2478 2479
refl 2468
law 2481
subst 2471 2467 2443 2480 2482
+ 2440 0
+ 111 1678
= 2484 2485
+ 2351 0
= 2487 1913
all 2488
spec 26 96 228
spec 2489 207 2490
spec 2486 16 2491
subst 2442 2468 2444 2483 2492
subst 2442 2444 2371 2466 2493
+ 2369 11
+ 2440 21
= 2496 2484
refl 2495
law 2498
subst 2497 11 16 2159 2499
+ 0 21
= 2349 2501
refl 2346
law 2503
subst 2502 2334 2369 2398 2504
subst 2368 2495 2439 2500 2505
subst 2368 2439 2371 2494 2506
subst 2368 2371 2372 2438 2507
subst 2362 97 20 2367 2508
subst 2350 2351 111 2360 2509
mp 2347 2348 2510
intro 2511
mp 2345 228 2512
intro 2513
gen 2514
mp 100 228 2515
intro 2516
dne 2517
mp 2339 228 2518
intro 2519
gen 2520
mp 115 228 2521
intro 2522
dne 2523
intro 2524
intro 2525
gen 2526
gen 2527
gen 2528
gen 2529
mp 129 2333 2530
intro 2531
= 112 20
imp 2533 83
all 2534
imp 2535 83
= 1575 96
imp 2537 83
all 2538
imp 2539 83
= 2461 20
spec 2538 11 228
+ 207 21
= 2543 0
= 2543 16
= 0 111
+ 207 20
= 0 2547
refl 1901
law 2549
subst 2548 1901 96 228 2550
refl 96
law 2552
subst 2546 96 1901 2551 2553
+ 0 2379
+ 1901 0
+ 2547 8
= 0 2557
= 2557 0
+ 2379 0
+ 20 207
+ 2561 8
= 2562 0
+ 8 1704
spec 35 111 2384
+ 20 2351
= 2566 28
spec 1577 0 1578
refl 2462
law 2569
subst 2567 112 1704 2568 2570
+ 2561 0
+ 20 1575
= 2572 2573
spec 2418 111 2419
spec 2574 0 2575
subst 2563 2462 2564 2571 2576
subst 2563 2564 2555 2565 2577
= 2557 16
spec 1577 8 1578
refl 2556
law 2581
subst 2579 1901 2379 2580 2582
subst 2559 2560 2555 2578 2583
subst 2558 2556 2555 2584 2582
+ 111 16
+ 207 1771
= 2587 0
+ 8 2547
= 2589 11
refl 2430
law 2591
subst 2590 1901 2379 2580 2592
spec 1681 0 1682
spec 1915 8 2594
subst 2588 2430 2555 2593 2595
= 2543 1575
refl 2461
law 2598
subst 2597 11 16 2159 2599
subst 2544 2586 2555 2596 2600
subst 2544 2555 2556 2585 2601
subst 2545 1901 96 2554 2602
subst 2544 97 20 2367 2603
mp 2541 2542 2604
intro 2605
mp 2540 228 2606
intro 2607
gen 2608
mp 100 228 2609
intro 2610
dne 2611
mp 2536 228 2612
intro 2613
gen 2614
mp 100 228 2615
intro 2616
dne 2617
intro 2618
intro 2619
gen 2620
gen 2621
gen 2622
mp 110 2532 2623
intro 2624
= 782 0
spec 90 1 228
= 1983 0
subst 2628 8 0 228 784
mp 2626 2627 2629
intro 2630
intro 2631
gen 2632
gen 2633
mp 95 2625 2634
intro 2635
spec 84 0 228
mp 6 2637 1739
intro 2638
gen 2639
mp 87 2636 2640
intro 2641
* 188 8
= 2643 0
* 0 21
* 8 188
= 2646 0
* 0 20
+ 2648 64
* 8 96
* 8 20
+ 2650 2651
= 2652 0
+ 70 64
+ 1535 2651
= 2655 1537
spec 66 0 228
spec 65 8 2657
refl 2654
law 2659
subst 2656 64 59 2658 2660
+ 0 2651
= 2652 2662
spec 65 20 2657
refl 2649
law 2665
subst 2663 2648 70 2664 2666
subst 2653 2654 77 2661 2667
* 8 97
+ 2650 59
= 2669 2670
spec 74 0 228
spec 73 20 2672
spec 2671 8 2673
subst 2647 2649 77 2668 2674
* 188 0
* 0 188
= 2676 2677
spec 66 21 228
spec 2678 0 2679
subst 2644 2645 77 2675 2680
gen 2681
gen 2682
gen 2683
mp 81 2642 2684
intro 2685
* 20 2130
* 20 147
+ 69 2688
= 2687 2689
imp 72 2690
all 2691
* 8 2
* 8 1
+ 59 2694
= 2693 2695
ind 72
* 20 782
= 2698 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2702 2703
* 20 1
= 0 2705
mul0 8
law 2707
refl 2694
law 2709
subst 2706 2694 1 2708 2710
refl 2701
law 2712
subst 2704 1 2694 2711 2713
= 0 2702
add0 59
law 2716
subst 2715 2701 59 2717 2713
subst 2700 2701 2695 2714 2718
= 2698 70
refl 2693
law 2721
subst 2720 2 0 629 2722
subst 2699 59 2695 2719 2723
mp 2696 2697 2724
* 96 2144
= 2726 0
* 20 12
s 21
* 96 2729
= 2730 0
+ 68 20
* 96 21
+ 2733 96
= 2734 0
+ 71 20
* 96 20
+ 2737 1535
+ 2738 96
= 2739 0
+ 70 20
+ 69 2741
+ 1535 96
+ 2737 2743
+ 2737 0
= 2744 2745
* 96 9
= 0 2747
mulS 20 0
law 2749
refl 2688
law 2751
subst 2748 2688 2741 2750 2752
refl 2742
law 2754
subst 2746 2741 2688 2753 2755
+ 2738 0
+ 2737 1537
= 2757 2758
* 111 96
+ 2760 8
+ 2761 0
+ 2760 11
= 2762 2763
all 2764
spec 26 69 228
spec 2765 70 2766
spec 2759 20 2767
subst 2740 2742 2689 2756 2768
= 2734 1777
refl 2732
law 2771
subst 2770 68 71 228 2772
subst 2735 2736 2689 2769 2773
mulS 20 11
law 2775
subst 2731 2732 2689 2774 2776
* 96 0
= 2726 2778
addS 8 0
law 2780
refl 2687
law 2782
subst 2779 2130 12 2781 2783
subst 2727 2728 2689 2777 2784
intro 2785
gen 2786
mp 2692 2725 2787
gen 2788
gen 2789
mp 75 2686 2790
intro 2791
* 8 147
* 147 8
= 2793 2794
imp 65 2795
all 2796
* 0 1
= 2798 51
ind 65
= 2694 0
= 0 316
refl 51
law 2803
subst 2802 51 1 796 2804
mul0 0
law 2806
subst 2801 1 51 2805 2807
mp 2799 2800 2808
* 20 9
= 2810 0
+ 59 8
+ 69 20
= 2813 0
+ 64 8
* 9 20
= 0 2816
spec 62 0 228
spec 61 8 2818
refl 2794
law 2820
subst 2817 2794 2815 2819 2821
= 2813 45
refl 2812
law 2824
subst 2823 59 64 228 2825
subst 2814 2815 2794 2822 2826
mulS 8 0
law 2828
subst 2811 2812 2794 2827 2829
intro 2830
gen 2831
mp 2797 2809 2832
gen 2833
mp 67 2792 2834
intro 2835
* 9 147
+ 2793 147
= 2837 2838
imp 61 2839
all 2840
* 147 1
+ 2798 1
= 2842 2843
ind 61
* 9 1
= 2846 0
+ 2694 1
= 0 2848
add0 2798
law 2850
refl 2843
law 2852
subst 2849 2843 2798 2851 2853
= 0 2694
refl 2798
law 2856
subst 2855 2798 1 2807 2857
subst 900 2798 2843 2854 2858
mul0 147
law 2860
subst 2847 1 2843 2859 2861
mp 2844 2845 2862
* 130 9
= 2864 0
+ 58 9
* 130 8
+ 2867 130
= 2868 0
+ 60 9
+ 69 8
+ 2871 130
= 2872 0
+ 60 8
s 2874
+ 2871 20
s 2876
= 2877 0
+ 2812 0
s 2879
+ 2813 8
s 2881
= 2882 0
+ 2812 147
+ 2813 9
= 2885 2132
= 0 2810
refl 2793
law 2888
subst 2887 2793 2812 2829 2889
refl 2884
law 2891
subst 2886 2812 2793 2890 2892
= 0 2885
addS 2812 0
law 2895
subst 2894 2884 2880 2896 2892
subst 2883 2884 2838 2893 2897
= 2877 147
+ 2871 0
+ 2703 8
= 2900 2901
+ 2737 8
+ 2903 0
+ 2745 8
= 2904 2905
all 2906
spec 32 59 228
spec 2907 0 2908
spec 2902 8 2909
refl 2875
law 2911
subst 2899 2874 2879 2910 2912
subst 2878 2880 2838 2898 2913
addS 60 8
law 2915
subst 2873 2875 2838 2914 2916
= 2868 2136
refl 2866
law 2919
subst 2918 58 60 228 2920
subst 2869 2870 2838 2917 2921
mulS 9 0
law 2923
subst 2865 2866 2838 2922 2924
intro 2925
gen 2926
mp 2841 2863 2927
gen 2928
mp 63 2836 2929
intro 2930
* 54 147
= 2932 147
imp 56 2933
all 2934
* 54 1
= 2936 1
ind 56
mul0 54
law 2939
mp 2937 2938 2940
* 54 9
= 2942 0
= 319 0
s 728
s 682
= 2946 0
s 55
s 310
= 2949 147
refl 2948
law 2951
subst 2950 55 0 228 2952
= 2946 147
add0 55
law 2955
refl 2945
law 2957
subst 2954 728 55 2956 2958
subst 2947 2948 147 2953 2959
addS 55 1
law 2961
subst 2944 2945 147 2960 2962
mulS 54 0
law 2964
subst 2943 415 147 2963 2965
intro 2966
gen 2967
mp 2935 2941 2968
mp 57 2931 2969
intro 2970
* 1 147
= 2972 1
imp 52 2973
all 2974
* 1 1
= 2976 1
ind 52
mul0 1
law 2979
mp 2977 2978 2980
* 1 9
= 2982 0
= 510 0
add0 51
law 2985
subst 2984 51 1 228 2986
mulS 1 0
law 2988
subst 2983 565 1 2987 2989
intro 2990
gen 2991
mp 2975 2981 2992
mp 53 2971 2993
intro 2994
= 97 28
= 96 20
imp 2996 2997
= 112 11
= 111 8
imp 2999 3000
all 3001
spec 43 20 228
spec 3002 8 3003
spec 2998 0 3004
= 119 0
= 2240 0
spec 17 8 1754
subst 3007 16 11 3008 228
subst 3006 45 11 3009 2283
mp 39 3005 3010
intro 3011
gen 3012
gen 3013
gen 3014
mp 50 2995 3015
intro 3016
+ 20 147
= 3018 2130
imp 3019 40
imp 41 3020
all 3021
= 782 2
imp 3023 88
ind 41
subst 2628 2 0 629 228
subst 187 782 0 3026 2149
intro 3027
mp 3024 3025 3028
= 2235 12
inj 28 11
law 3031
+ 96 9
= 3033 0
subst 3034 2130 12 2781 228
= 0 3033
addS 20 0
law 3037
refl 3018
law 3039
subst 3036 3018 2235 3038 3040
subst 2238 3018 12 3035 3041
mp 3030 3032 3042
mp 39 228 3043
intro 3044
intro 3045
gen 3046
mp 3022 3029 3047
gen 3048
gen 3049
mp 44 3017 3050
intro 3051
+ 96 21
= 3053 0
+ 188 8
= 3055 0
+ 1771 0
+ 1772 0
+ 20 97
= 3058 3059
spec 2418 20 2419
spec 3060 0 3061
= 3055 16
spec 2251 8 2252
refl 22
law 3065
subst 3063 21 1771 3064 3066
subst 3056 3057 34 3062 3067
= 0 3055
+ 188 0
+ 96 28
= 3070 3071
= 2556 2461
all 3073
spec 26 20 228
spec 3074 8 3075
spec 3072 0 3076
subst 3069 22 23 3077 3066
subst 3054 22 34 3068 3078
gen 3079
gen 3080
gen 3081
mp 38 3052 3082
intro 3083
+ 20 16
+ 119 20
= 0 3086
spec 3074 0 3075
spec 2417 8 3088
refl 29
law 3090
subst 3087 29 3085 3089 3091
= 3053 97
refl 23
law 3094
subst 3093 11 16 2159 3095
subst 3054 3085 29 3092 3096
subst 3056 23 29 3097 3077
gen 3098
gen 3099
gen 3100
mp 33 3084 3101
intro 3102
+ 21 147
+ 20 2130
= 3104 3105
imp 24 3106
all 3107
+ 11 1
+ 8 2
= 3109 3110
ind 24
+ 21 1
= 3113 0
= 21 28
= 0 782
refl 2
law 3117
subst 3116 2 0 629 3118
refl 11
law 3120
subst 3115 0 2 3119 3121
add0 11
law 3123
subst 3114 11 3110 3122 3124
mp 3111 3112 3125
+ 188 9
= 3127 0
s 22
s 3055
= 3130 0
s 23
s 3053
= 3133 0
+ 20 12
+ 96 2729
= 3136 97
= 0 2144
subst 3138 2130 12 2781 2205
refl 3135
law 3140
subst 3137 12 2130 3139 3141
= 0 3136
addS 20 11
law 3144
subst 3143 3135 3132 3145 3141
subst 3134 3135 3105 3142 3146
= 3130 147
refl 3129
law 3149
subst 3148 22 23 228 3150
subst 3131 3132 3105 3147 3151
addS 21 0
law 3153
subst 3128 3129 3105 3152 3154
intro 3155
gen 3156
mp 3108 3126 3157
gen 3158
gen 3159
mp 27 3103 3160
intro 3161
+ 147 8
= 2130 3163
imp 17 3164
all 3165
= 2 5
ind 17
= 0 776
refl 5
law 3170
subst 3169 5 0 1739 3171
subst 2626 0 5 3172 629
mp 3167 3168 3173
= 2729 0
s 16
+ 9 20
= 0 3177
spec 14 0 228
spec 13 8 3179
refl 3163
law 3181
subst 3178 3163 3176 3180 3182
= 2729 147
refl 12
law 3185
subst 3184 11 16 228 3186
subst 3175 3176 3163 3183 3187
subst 2145 12 3163 3188 2781
intro 3189
gen 3190
mp 3166 3174 3191
gen 3192
mp 19 3162 3193
intro 3194
s 2130
= 1216 3196
imp 13 3197
all 3198
+ 147 1
= 3200 1756
ind 13
+ 9 1
= 3203 0
subst 2097 0 2 3119 2119
add0 147
law 3206
subst 3204 147 1756 3205 3207
mp 3201 3202 3208
s 12
s 2729
= 3211 147
refl 3210
law 3213
subst 3212 12 2130 3139 3214
= 246 147
refl 301
law 3217
subst 3216 10 12 228 3218
subst 922 3210 3196 3215 3219
addS 9 0
law 3221
subst 1227 301 3196 3220 3222
intro 3223
gen 3224
mp 3199 3209 3225
gen 3226
mp 15 3195 3227
intro 3228
+ 1 147
= 3230 147
imp 6 3231
all 3232
ind 6
mp 564 3234 635
+ 1 9
= 3236 0
s 5
s 776
= 3239 147
refl 3238
law 3241
subst 3240 5 0 228 3242
addS 1 0
law 3244
subst 3237 3238 147 3243 3245
intro 3246
gen 3247
mp 3233 3235 3248
mp 7 3229 3249
intro 3250
gen 629
mp 4 3251 3252"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 + (Nat.succ 0)) = (Nat.succ n0)) → (n1 = n0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 + (Nat.succ 0)) = (Nat.succ n0)) → (n1 = n0)))) :=
  exportedNegative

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
