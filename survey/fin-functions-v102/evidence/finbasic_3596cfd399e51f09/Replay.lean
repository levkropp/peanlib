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
  peanis_table% "v n1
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
+ 11 2
= 12 4
imp 13 6
all 14
imp 15 6
imp 9 16
all 17
all 18
s 4
+ 20 2
= 21 0
imp 22 6
all 23
imp 24 6
imp 25 6
+ 0 2
= 27 4
imp 28 6
all 29
imp 30 6
imp 26 31
all 32
all 33
+ 4 2
= 35 0
imp 36 6
all 37
imp 38 6
imp 39 6
imp 40 9
all 41
all 42
v n3
+ 44 2
= 45 11
imp 46 6
all 47
imp 48 6
= 21 44
imp 50 6
all 51
imp 52 6
= 3 44
imp 54 6
all 55
imp 56 6
= 0 2
imp 57 58
imp 53 59
imp 49 60
all 61
all 62
all 63
s 11
+ 65 2
= 66 0
imp 67 6
all 68
imp 69 6
= 12 0
imp 71 6
all 72
imp 73 6
imp 70 74
all 75
imp 70 70
all 77
= 3 65
imp 79 6
all 80
imp 81 6
= 2 11
imp 74 83
imp 82 84
all 85
s 1
+ 87 2
= 88 20
imp 89 6
all 90
imp 91 6
imp 92 9
all 93
all 94
= 3 20
imp 96 6
all 97
imp 98 6
imp 9 99
all 100
all 101
imp 36 31
all 103
all 104
all 105
s 2
+ 4 107
= 108 0
imp 109 9
all 110
all 111
all 112
= 4 10
= 2 0
imp 114 115
= 12 44
imp 117 6
all 118
imp 119 6
* 44 2
+ 121 0
= 122 4
imp 123 6
all 124
imp 125 6
imp 126 6
imp 57 127
imp 128 6
imp 120 129
imp 130 6
imp 116 131
imp 132 6
imp 53 115
imp 133 134
all 135
all 136
all 137
= 0 10
imp 139 115
* 4 2
+ 141 0
= 142 4
imp 143 6
all 144
imp 145 6
imp 146 6
imp 9 147
imp 148 6
imp 16 149
imp 150 6
imp 140 151
imp 152 6
= 2 10
imp 16 154
imp 153 155
all 156
all 157
imp 139 154
= 142 10
imp 160 6
all 161
imp 162 6
imp 163 6
imp 9 164
imp 165 6
imp 16 166
imp 167 6
imp 159 168
imp 169 6
imp 170 154
all 171
all 172
* 44 0
+ 4 174
+ 10 121
= 175 176
imp 177 6
all 178
imp 179 6
imp 180 6
all 181
imp 182 6
= 141 0
imp 184 6
all 185
imp 186 6
imp 183 187
imp 187 183
imp 189 6
imp 188 190
imp 191 6
all 192
all 193
= 2 4
imp 139 195
= 142 44
imp 197 6
all 198
imp 199 6
imp 200 6
imp 9 201
imp 202 6
imp 16 203
imp 204 6
imp 196 205
imp 206 6
v n4
+ 208 121
= 175 209
imp 210 6
all 211
imp 212 6
imp 213 6
all 214
imp 215 6
imp 207 216
all 217
all 218
all 219
imp 220 6
imp 194 221
imp 222 6
imp 223 6
imp 173 224
imp 225 6
imp 226 6
imp 158 227
imp 228 6
imp 229 6
imp 138 230
imp 231 6
imp 232 6
imp 113 233
imp 234 6
imp 235 6
imp 113 236
imp 237 6
imp 238 6
imp 106 239
imp 240 6
imp 241 6
imp 102 242
imp 243 6
imp 244 6
imp 95 245
imp 246 6
imp 247 6
imp 86 248
imp 249 6
imp 250 6
imp 78 251
imp 252 6
imp 253 6
imp 76 254
imp 255 6
imp 256 6
imp 64 257
imp 258 6
imp 259 6
imp 43 260
imp 261 6
imp 262 6
imp 34 263
imp 264 6
imp 265 6
imp 19 266
imp 267 6"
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
= 62 1
bot
imp 85 86
all 87
imp 88 86
all 89
= 11 8
imp 91 86
all 92
imp 93 86
all 94
= 5 8
imp 96 86
all 97
imp 98 86
all 99
= 8 0
= 28 8
imp 102 86
all 103
imp 104 86
imp 101 105
all 106
all 107
v n3
+ 109 0
= 110 20
imp 111 86
all 112
imp 113 86
= 110 8
imp 115 86
all 116
imp 117 86
imp 105 118
imp 114 119
all 120
all 121
all 122
v n4
+ 124 0
= 125 109
imp 126 86
all 127
imp 128 86
+ 124 20
+ 130 0
+ 109 8
= 131 132
imp 133 86
all 134
imp 135 86
imp 105 136
imp 129 137
all 138
all 139
all 140
all 141
* 124 20
+ 143 0
* 109 8
= 144 145
imp 146 86
all 147
imp 148 86
imp 105 149
imp 129 150
all 151
all 152
all 153
all 154
+ 132 0
= 156 21
imp 157 86
all 158
imp 159 86
imp 160 114
all 161
all 162
all 163
s 20
+ 165 0
= 166 9
imp 167 86
all 168
imp 169 86
imp 105 170
all 171
all 172
= 10 8
imp 174 86
all 175
imp 176 86
imp 177 86
all 178
= 166 8
imp 180 86
all 181
imp 182 86
imp 101 86
imp 183 184
all 185
all 186
= 0 1
imp 188 86
s 0
= 8 190
imp 191 86
all 192
imp 193 86
imp 189 194
all 195
imp 105 86
= 11 20
imp 198 86
all 199
imp 200 86
imp 197 201
all 202
all 203
imp 184 183
imp 105 205
all 206
all 207
imp 201 101
imp 105 209
all 210
all 211
= 10 20
imp 213 86
all 214
imp 215 86
imp 197 216
all 217
all 218
= 109 8
= 20 0
+ 109 20
= 222 11
imp 221 223
imp 220 224
all 225
all 226
all 227
all 228
+ 54 0
= 190 230
all 231
* 1 20
+ 233 0
= 8 234
imp 101 235
all 236
all 237
all 238
v n6
v n5
+ 240 241
= 242 20
+ 124 109
= 244 8
* 240 0
+ 246 124
* 241 0
+ 248 109
+ 247 249
+ 73 8
= 250 251
imp 245 252
imp 243 253
all 254
all 255
all 256
all 257
all 258
all 259
all 260
imp 183 86
imp 262 201
all 263
all 264
= 230 8
imp 266 86
all 267
imp 268 86
imp 269 194
all 270
s 124
+ 272 0
s 241
= 273 274
imp 275 86
all 276
imp 277 86
* 272 8
+ 279 109
= 280 241
* 272 0
+ 282 20
= 283 241
imp 284 201
imp 281 285
imp 278 286
all 287
all 288
all 289
all 290
all 291
all 292
s 109
+ 294 0
= 295 241
imp 296 86
all 297
imp 298 86
* 124 109
+ 300 20
= 301 241
imp 302 86
imp 299 303
imp 304 86
= 10 241
imp 306 86
all 307
imp 308 86
* 124 8
+ 310 0
= 311 241
imp 312 86
imp 309 313
imp 314 86
imp 221 86
imp 220 316
imp 317 86
imp 315 318
imp 305 319
all 320
all 321
all 322
all 323
all 324
all 325
= 20 1
= 8 109
imp 327 328
= 230 109
imp 330 86
all 331
imp 332 86
= 166 109
imp 334 86
all 335
imp 336 86
* 109 0
+ 338 20
= 339 124
imp 340 86
all 341
imp 342 86
imp 343 86
imp 337 344
imp 345 86
imp 333 346
imp 347 86
imp 329 348
imp 349 86
= 0 109
imp 327 351
= 10 109
imp 353 86
all 354
imp 355 86
+ 338 8
= 357 124
imp 358 86
all 359
imp 360 86
imp 361 86
imp 356 362
imp 363 86
imp 333 364
imp 365 86
imp 352 366
imp 367 86
imp 368 101
imp 350 369
all 370
all 371
all 372
all 373
= 11 1
imp 375 86
all 376
imp 377 86
imp 378 188
all 379
= 338 20
imp 381 86
all 382
imp 383 86
= 338 21
imp 385 86
all 386
imp 387 86
= 338 8
imp 389 86
all 390
imp 391 86
imp 388 392
imp 384 393
all 394
all 395
all 396
imp 388 384
imp 392 398
all 399
all 400
all 401
+ 20 145
+ 1 338
= 403 404
imp 405 86
all 406
imp 407 86
imp 408 86
all 409
imp 410 86
= 73 8
imp 412 86
all 413
imp 414 86
imp 411 415
all 416
all 417
imp 415 411
all 419
all 420
= 230 9
imp 422 86
all 423
imp 424 86
all 425
= 10 294
imp 427 86
all 428
imp 429 86
* 294 0
+ 431 8
= 432 20
imp 433 86
all 434
imp 435 86
imp 436 86
imp 430 437
imp 438 86
imp 439 86
all 440
imp 441 86
all 442
all 443
+ 72 0
= 445 109
imp 446 86
imp 356 447
imp 448 86
imp 449 86
all 450
imp 451 86
imp 452 86
all 453
imp 454 86
imp 269 455
all 456
all 457
= 8 1
imp 327 459
= 10 124
imp 461 86
all 462
imp 463 86
* 109 20
+ 465 0
= 466 124
imp 467 86
imp 464 468
imp 469 86
imp 470 86
all 471
imp 472 86
imp 333 473
imp 474 86
imp 460 475
imp 476 86
imp 449 477
all 478
all 479
all 480
all 481
imp 459 188
= 230 20
imp 484 86
all 485
imp 486 86
imp 487 452
imp 488 86
imp 483 489
imp 490 86
imp 491 86
all 492
imp 493 86
all 494
all 495
imp 368 449
imp 477 497
imp 333 498
all 499
all 500
all 501
all 502
imp 368 446
imp 477 504
all 505
all 506
all 507
all 508
= 110 54
imp 510 86
all 511
imp 512 86
imp 356 101
imp 337 514
imp 513 515
all 516
all 517
all 518
s 54
+ 520 0
= 521 8
imp 522 86
all 523
imp 524 86
imp 525 269
all 526
imp 525 525
all 528
= 10 520
imp 530 86
all 531
imp 532 86
= 0 54
imp 269 534
imp 533 535
all 536
s 9
+ 538 0
= 539 165
imp 540 86
all 541
imp 542 86
imp 543 216
all 544
all 545
= 10 165
imp 547 86
all 548
imp 549 86
imp 216 550
all 551
all 552
imp 102 201
all 554
all 555
all 556
+ 20 190
= 558 8
imp 559 216
all 560
all 561
all 562
= 0 8
imp 327 564
= 357 20
imp 566 86
all 567
imp 568 86
imp 569 86
imp 356 570
imp 571 86
imp 333 572
imp 573 86
imp 565 574
imp 575 86
imp 337 564
imp 576 577
all 578
all 579
all 580
imp 459 564
= 251 20
imp 583 86
all 584
imp 585 86
imp 586 86
imp 216 587
imp 588 86
imp 487 589
imp 590 86
imp 582 591
imp 592 86
imp 487 188
imp 593 594
all 595
all 596
= 251 1
imp 598 86
all 599
imp 600 86
imp 601 86
imp 216 602
imp 603 86
imp 487 604
imp 605 86
imp 483 606
imp 607 86
imp 608 188
all 609
all 610
imp 419 86
imp 416 612
imp 613 86
all 614
all 615
= 0 20
imp 459 617
= 251 109
imp 619 86
all 620
imp 621 86
imp 622 86
imp 216 623
imp 624 86
imp 487 625
imp 626 86
imp 618 627
imp 628 86
+ 124 338
= 403 630
imp 631 86
all 632
imp 633 86
imp 634 86
all 635
imp 636 86
imp 629 637
all 638
all 639
all 640
imp 641 86
imp 616 642
imp 643 86
imp 644 86
imp 611 645
imp 646 86
imp 647 86
imp 597 648
imp 649 86
imp 650 86
imp 581 651
imp 652 86
imp 653 86
imp 563 654
imp 655 86
imp 656 86
imp 563 657
imp 658 86
imp 659 86
imp 557 660
imp 661 86
imp 662 86
imp 553 663
imp 664 86
imp 665 86
imp 546 666
imp 667 86
imp 668 86
imp 537 669
imp 670 86
imp 671 86
imp 529 672
imp 673 86
imp 674 86
imp 527 675
imp 676 86
imp 677 86
imp 519 678
imp 679 86
imp 680 86
imp 219 681
imp 682 86
imp 683 86
imp 265 684
imp 685 86
imp 216 487
all 687
all 688
hyp
= 28 1
imp 691 86
all 692
imp 693 86
imp 694 86
imp 118 86
imp 696 356
spec 218 8 690
spec 697 1 698
+ 20 1
s 700
+ 701 0
= 702 700
imp 703 86
all 704
imp 705 86
+ 8 1
spec 178 707 690
+ 9 20
+ 709 0
= 710 700
imp 711 86
all 712
imp 713 86
= 702 709
imp 715 86
all 716
imp 717 86
+ 109 1
s 719
+ 720 0
+ 165 109
= 721 722
imp 723 86
all 724
imp 725 86
+ 722 0
= 727 8
imp 728 86
all 729
imp 730 86
= 721 8
imp 732 86
all 733
imp 734 86
imp 731 735
imp 726 736
+ 124 1
s 738
+ 739 0
= 740 20
imp 741 86
all 742
imp 743 86
= 740 8
imp 745 86
all 746
imp 747 86
imp 105 748
imp 744 749
all 750
+ 190 8
s 707
spec 122 753 690
spec 751 752 754
spec 737 707 755
+ 753 0
= 757 752
spec 716 0 690
+ 701 8
= 760 0
* 54 8
+ 762 54
+ 58 763
= 0 709
= 709 0
* 1 8
+ 767 54
+ 58 768
+ 762 1
+ 51 770
+ 769 771
+ 768 770
= 773 763
+ 54 1
= 775 54
+ 233 54
* 54 20
+ 778 1
+ 777 779
+ 778 54
= 780 781
+ 58 777
+ 51 779
+ 783 784
+ 58 781
= 785 786
imp 782 787
imp 776 788
* 1 109
+ 790 54
* 54 109
+ 792 1
+ 791 793
= 794 8
+ 58 791
+ 51 793
+ 796 797
+ 58 8
= 798 799
imp 795 800
imp 776 801
all 802
= 775 20
* 1 124
+ 805 54
* 54 124
+ 807 1
+ 806 808
= 809 8
+ 58 806
+ 51 808
+ 811 812
= 813 251
imp 810 814
imp 804 815
all 816
all 817
* 1 241
+ 819 54
+ 820 109
= 821 8
+ 58 820
+ 51 109
+ 823 824
= 825 251
imp 822 826
imp 804 827
all 828
all 829
all 830
+ 58 124
+ 832 824
= 833 251
imp 245 834
imp 804 835
all 836
all 837
all 838
all 839
+ 54 241
= 841 20
+ 832 249
= 843 251
imp 245 844
imp 842 845
all 846
all 847
all 848
all 849
all 850
spec 260 54 690
spec 851 1 852
spec 840 768 853
spec 831 770 854
spec 818 54 855
spec 803 763 856
spec 789 0 857
spec 3 54 690
mp 776 858 859
+ 1 54
= 861 54
+ 51 54
+ 58 1
+ 863 864
+ 58 54
= 865 866
imp 776 867
imp 862 868
= 775 8
= 865 799
imp 870 871
imp 862 872
all 873
= 861 20
= 865 251
imp 870 876
imp 875 877
all 878
all 879
+ 54 109
= 881 8
+ 58 109
+ 863 883
= 884 251
imp 882 885
imp 875 886
all 887
all 888
all 889
+ 51 124
+ 891 883
= 892 251
imp 245 893
imp 875 894
all 895
all 896
all 897
all 898
+ 1 241
= 900 20
+ 891 249
= 902 251
imp 245 903
imp 901 904
all 905
all 906
all 907
all 908
all 909
spec 260 1 690
spec 910 54 911
spec 899 54 912
spec 890 1 913
spec 880 54 914
spec 874 54 915
spec 869 8 916
spec 6 54 690
mp 862 917 918
mp 776 919 859
mp 774 860 920
= 8 771
= 190 769
+ 762 777
= 9 924
+ 924 0
= 709 926
imp 221 927
imp 925 928
= 165 8
= 109 0
= 722 11
imp 931 932
imp 930 933
all 934
= 294 8
+ 294 20
= 937 11
imp 221 938
imp 936 939
all 940
all 941
spec 228 190 690
spec 942 8 943
spec 935 769 944
spec 929 771 945
= 9 0
+ 54 8
= 948 0
+ 51 768
+ 767 1
+ 58 951
+ 950 952
+ 768 951
= 954 768
+ 233 1
+ 777 956
= 957 777
+ 51 777
+ 58 956
+ 959 960
= 961 783
imp 958 962
imp 862 963
+ 790 1
+ 791 965
= 966 8
+ 51 791
+ 58 965
+ 968 969
= 970 799
imp 967 971
imp 862 972
all 973
+ 805 1
+ 806 975
= 976 8
+ 51 806
+ 58 975
+ 978 979
= 980 251
imp 977 981
imp 875 982
all 983
all 984
+ 51 820
+ 986 883
= 987 251
imp 822 988
imp 875 989
all 990
all 991
all 992
spec 899 768 912
spec 993 951 994
spec 985 54 995
spec 974 768 996
spec 964 0 997
mp 862 998 918
+ 1 1
= 1000 1
+ 51 1
+ 863 1002
= 1003 863
imp 776 1004
imp 1001 1005
+ 51 8
= 1003 1007
imp 870 1008
imp 1001 1009
all 1010
= 1000 20
= 1003 251
imp 870 1013
imp 1012 1014
all 1015
all 1016
+ 863 824
= 1018 251
imp 882 1019
imp 1012 1020
all 1021
all 1022
all 1023
+ 891 824
= 1025 251
imp 245 1026
imp 1012 1027
all 1028
all 1029
all 1030
all 1031
spec 910 1 911
spec 1032 54 1033
spec 1024 1 1034
spec 1017 1 1035
spec 1011 54 1036
spec 1006 8 1037
spec 3 1 690
mp 1001 1038 1039
mp 776 1040 859
mp 955 999 1041
= 0 952
= 54 950
+ 767 777
= 54 1045
+ 1045 0
= 948 1047
imp 101 1048
imp 1046 1049
= 54 8
+ 54 20
= 1052 11
imp 221 1053
imp 1051 1054
all 1055
all 1056
spec 228 54 690
spec 1057 0 1058
spec 1056 950 1059
spec 1050 952 1060
= 54 768
= 54 0
+ 767 0
= 54 1064
imp 1063 1065
spec 238 0 690
spec 237 54 1067
spec 1066 768 1068
= 54 54
= 54 234
imp 1063 1071
+ 790 0
= 8 1073
imp 101 1074
all 1075
spec 238 8 690
spec 1076 54 1077
spec 1072 54 1078
refl 54
law 1080
mp 1070 1079 1081
mp 1062 1069 1082
mp 1044 1061 1083
+ 762 956
= 0 1085
= 1085 0
add0 0
law 1088
+ 0 951
+ 8 956
= 1091 11
= 956 0
add0 1
law 1094
= 956 2
spec 52 8 690
refl 951
law 1098
subst 1096 767 1 1097 1099
subst 1093 1000 1 1095 1100
refl 1090
law 1102
subst 1092 951 1 1101 1103
+ 0 956
= 1085 1105
spec 59 0 690
refl 952
law 1108
subst 1106 58 0 1107 1109
subst 1087 1090 2 1104 1110
subst 1087 2 0 1089 1111
subst 1086 952 0 1112 1109
mp 1043 1084 1113
subst 949 953 769 1042 1114
spec 231 0 690
subst 947 230 769 1115 1116
mp 923 946 1117
+ 767 779
= 0 1119
= 1119 0
+ 1 8
spec 6 8 690
+ 1 770
+ 1 779
= 1125 5
= 779 0
add0 8
law 1128
= 779 2
spec 59 8 690
refl 770
law 1132
subst 1130 762 8 1131 1133
subst 1127 707 8 1129 1134
refl 1124
law 1136
subst 1126 770 8 1135 1137
+ 0 779
= 1119 1139
spec 52 0 690
refl 771
law 1142
subst 1140 51 1 1141 1143
subst 1121 1124 1122 1138 1144
subst 1121 1122 8 1123 1145
subst 1120 771 8 1146 1143
mp 922 1118 1147
subst 766 772 764 921 1148
refl 752
law 1150
subst 765 752 764 1149 1151
+ 51 763
+ 1153 952
+ 763 951
= 1155 763
+ 781 956
= 1157 781
+ 51 781
+ 1159 960
= 1160 786
imp 1158 1161
imp 862 1162
+ 792 54
+ 1164 965
= 1165 8
+ 51 1164
+ 1167 969
= 1168 799
imp 1166 1169
imp 862 1170
all 1171
+ 807 54
+ 1173 975
= 1174 8
+ 51 1173
+ 1176 979
= 1177 251
imp 1175 1178
imp 875 1179
all 1180
all 1181
* 54 241
+ 1183 54
+ 1184 109
= 1185 8
+ 51 1184
+ 1187 883
= 1188 251
imp 1186 1189
imp 875 1190
all 1191
all 1192
all 1193
spec 899 763 912
spec 1194 951 1195
spec 1182 54 1196
spec 1172 763 1197
spec 1163 0 1198
mp 862 1199 918
+ 866 1002
= 1201 866
imp 776 1202
imp 776 1203
= 1201 799
imp 870 1205
imp 776 1206
all 1207
= 1201 251
imp 870 1209
imp 804 1210
all 1211
all 1212
+ 866 824
= 1214 251
imp 882 1215
imp 804 1216
all 1217
all 1218
all 1219
spec 840 54 853
spec 1220 1 1221
spec 1213 54 1222
spec 1208 54 1223
spec 1204 8 1224
mp 776 1225 859
mp 776 1226 859
mp 1156 1200 1227
= 753 1153
+ 767 781
= 701 1230
+ 1230 0
= 760 1232
imp 101 1233
imp 1231 1234
= 720 8
+ 720 20
= 1237 11
imp 221 1238
imp 1236 1239
all 1240
= 739 8
+ 739 20
= 1243 11
imp 221 1244
imp 1242 1245
all 1246
all 1247
spec 228 753 690
spec 1248 0 1249
spec 1241 1153 1250
spec 1235 952 1251
= 701 0
+ 54 707
+ 54 700
= 1255 0
+ 950 771
+ 959 784
= 1258 1159
imp 782 1259
imp 1001 1260
+ 968 797
= 1262 1007
imp 795 1263
imp 1001 1264
all 1265
+ 978 812
= 1267 251
imp 810 1268
imp 1012 1269
all 1270
all 1271
+ 986 824
= 1273 251
imp 822 1274
imp 1012 1275
all 1276
all 1277
all 1278
spec 1032 768 1033
spec 1279 770 1280
spec 1272 1 1281
spec 1266 763 1282
spec 1261 0 1283
mp 1001 1284 1039
mp 774 1285 920
= 707 771
= 700 0
= 1255 1047
imp 1288 1289
imp 1046 1290
= 719 0
+ 54 719
= 1293 11
imp 1292 1294
imp 1051 1295
all 1296
spec 1057 707 1058
spec 1297 950 1298
spec 1291 771 1299
mp 1044 1300 1083
+ 51 951
+ 771 1302
+ 770 951
= 1304 770
+ 779 956
= 1306 779
+ 51 956
+ 784 1308
= 1309 784
imp 1307 1310
imp 1001 1311
+ 793 965
= 1313 8
+ 51 965
+ 797 1315
= 1316 1007
imp 1314 1317
imp 1001 1318
all 1319
+ 808 975
= 1321 8
+ 51 975
+ 812 1323
= 1324 251
imp 1322 1325
imp 1012 1326
all 1327
all 1328
+ 1183 1
+ 1330 109
= 1331 8
+ 51 1330
+ 1333 824
= 1334 251
imp 1332 1335
imp 1012 1336
all 1337
all 1338
all 1339
spec 1032 770 1033
spec 1340 951 1341
spec 1329 1 1342
spec 1320 770 1343
spec 1312 0 1344
mp 1001 1345 1039
+ 864 1002
= 1347 864
imp 1001 1348
imp 776 1349
= 1000 8
= 1347 799
imp 1351 1352
imp 776 1353
all 1354
= 1347 251
imp 1351 1356
imp 804 1357
all 1358
all 1359
+ 1 109
= 1361 8
+ 864 824
= 1363 251
imp 1362 1364
imp 804 1365
all 1366
all 1367
all 1368
spec 840 1 853
spec 1369 1 1370
spec 1360 54 1371
spec 1355 1 1372
spec 1350 8 1373
mp 776 1374 859
mp 1001 1375 1039
mp 1305 1346 1376
= 1 1302
= 20 1119
= 1 0
+ 1119 0
= 700 1381
imp 1380 1382
imp 1379 1383
= 719 11
imp 1380 1385
imp 220 1386
all 1387
= 124 8
= 130 11
imp 221 1390
imp 1389 1391
all 1392
all 1393
spec 228 8 690
spec 1394 1 1395
spec 1388 771 1396
spec 1384 1302 1397
mp 922 1398 1147
= 1 951
= 1 1064
imp 1380 1401
spec 237 1 1067
spec 1402 951 1403
= 1 1
= 1 234
imp 1380 1406
spec 1076 1 1077
spec 1407 1 1408
refl 1
law 1410
mp 1405 1409 1411
mp 1400 1404 1412
mp 1378 1399 1413
subst 1288 1303 771 1377 1414
mp 1287 1301 1415
subst 1256 1257 1153 1286 1416
spec 231 707 690
subst 1253 1254 1153 1417 1418
mp 1229 1252 1419
mp 1043 1420 1113
subst 761 1154 764 1228 1421
subst 761 764 752 1152 1422
mp 758 759 1423
intro 1424
mp 718 756 1425
= 727 132
imp 1427 86
all 1428
imp 1429 86
imp 118 1430
imp 337 1431
= 295 124
imp 1433 86
all 1434
imp 1435 86
+ 937 0
+ 124 8
= 1437 1438
imp 1439 86
all 1440
imp 1441 86
imp 105 1442
imp 1436 1443
all 1444
= 273 109
imp 1446 86
all 1447
imp 1448 86
+ 272 20
+ 1450 0
= 1451 132
imp 1452 86
all 1453
imp 1454 86
imp 105 1455
imp 1449 1456
all 1457
all 1458
spec 141 190 690
spec 1459 8 1460
spec 1445 8 1461
spec 1432 1 1462
mp 216 1463 690
mp 694 1464 690
mp 714 1426 1465
mp 706 708 1466
intro 1467
mp 695 699 1468
intro 1469
gen 1470
gen 1471
mp 689 690 1472
imp 201 86
spec 218 0 690
spec 217 8 1475
mp 1474 1476 690
mp 183 690 1477
intro 1478
dne 1479
intro 1480
gen 1481
gen 1482
mp 265 690 1483
imp 564 86
spec 207 0 690
spec 206 8 1486
= 11 109
imp 1488 86
all 1489
imp 1490 86
imp 696 1491
spec 203 8 690
spec 1492 0 1493
mp 197 1494 690
mp 201 1487 1495
imp 221 118
spec 107 8 690
spec 1497 0 1498
refl 0
law 1500
subst 564 0 8 690 1501
mp 101 1499 1502
mp 105 690 1503
intro 1504
mp 1485 1496 1505
intro 1506
gen 1507
gen 1508
mp 219 690 1509
imp 1491 221
imp 118 1511
spec 211 8 690
spec 1512 0 1513
imp 216 86
spec 264 0 690
spec 263 8 1516
+ 881 20
s 1518
+ 1519 0
= 1520 1518
imp 1521 86
all 1522
imp 1523 86
+ 1052 8
spec 178 1525 690
+ 109 165
+ 1527 9
+ 1528 0
= 1529 1518
imp 1530 86
all 1531
imp 1532 86
= 1520 1528
imp 1534 86
all 1535
imp 1536 86
+ 54 124
+ 1538 109
s 1539
+ 1540 0
+ 124 294
+ 1542 165
= 1541 1543
imp 1544 86
all 1545
imp 1546 86
+ 1543 0
= 1548 8
imp 1549 86
all 1550
imp 1551 86
= 1541 8
imp 1553 86
all 1554
imp 1555 86
imp 1552 1556
imp 1547 1557
+ 841 124
s 1559
+ 1560 0
= 1561 20
imp 1562 86
all 1563
imp 1564 86
= 1561 8
imp 1566 86
all 1567
imp 1568 86
imp 105 1569
imp 1565 1570
all 1571
+ 20 9
+ 1573 190
s 1525
spec 122 1575 690
spec 1572 1574 1576
spec 1558 1525 1577
+ 1575 0
= 1579 1574
spec 1535 0 690
+ 1519 8
= 1582 0
+ 778 520
+ 762 1584
+ 58 1585
= 0 1528
= 1528 0
+ 762 781
+ 51 1589
+ 58 1045
+ 1590 1591
+ 1589 1045
= 1593 1585
+ 778 1164
+ 233 791
+ 1595 1596
+ 792 520
+ 778 1598
= 1597 1599
+ 51 1595
+ 58 1596
+ 1601 1602
+ 58 1599
= 1603 1604
imp 1600 1605
imp 862 1606
+ 792 1173
+ 790 806
+ 1608 1609
= 1610 8
+ 51 1608
+ 58 1609
+ 1612 1613
= 1614 799
imp 1611 1615
imp 862 1616
all 1617
+ 807 1184
+ 805 820
+ 1619 1620
= 1621 8
+ 51 1619
+ 58 1620
+ 1623 1624
= 1625 251
imp 1622 1626
imp 875 1627
all 1628
all 1629
* 54 240
+ 1631 54
+ 1183 1632
+ 1633 109
= 1634 8
+ 51 1633
+ 1636 883
= 1637 251
imp 1635 1638
imp 875 1639
all 1640
all 1641
all 1642
spec 899 1589 912
spec 1643 1045 1644
spec 1630 54 1645
spec 1618 1585 1646
spec 1607 0 1647
mp 862 1648 918
+ 781 777
= 1650 1584
+ 1164 791
= 1652 1598
+ 58 1164
+ 1654 968
+ 58 1598
= 1655 1656
imp 1653 1657
imp 776 1658
+ 1173 806
= 1660 8
+ 58 1173
+ 1662 978
= 1663 799
imp 1661 1664
imp 776 1665
all 1666
+ 1184 820
= 1668 8
+ 58 1184
+ 1670 986
= 1671 251
imp 1669 1672
imp 804 1673
all 1674
all 1675
+ 1632 109
= 1677 8
+ 58 1632
+ 1679 824
= 1680 251
imp 1678 1681
imp 804 1682
all 1683
all 1684
all 1685
spec 840 781 853
spec 1686 777 1687
spec 1676 54 1688
spec 1667 1584 1689
spec 1659 8 1690
mp 776 1691 859
+ 54 54
= 1693 520
+ 866 863
+ 58 520
= 1695 1696
imp 1694 1697
imp 776 1698
= 1693 8
= 1695 799
imp 1700 1701
imp 776 1702
all 1703
= 1695 251
imp 1700 1705
imp 804 1706
all 1707
all 1708
spec 1220 54 1221
spec 1709 54 1710
spec 1704 520 1711
spec 1699 20 1712
mp 776 1713 859
= 1693 0
s 775
= 1716 190
refl 1716
law 1718
subst 1717 775 54 859 1719
addS 54 1
law 1721
subst 1715 1716 520 1720 1722
mp 1694 1714 1723
mp 1651 1692 1724
mp 1594 1649 1725
= 190 1591
= 1573 1590
+ 767 1595
= 1527 1729
+ 1729 0
= 1528 1731
imp 947 1732
imp 1730 1733
= 1542 8
= 165 0
= 1543 11
imp 1736 1737
imp 1735 1738
all 1739
+ 241 272
= 1741 8
+ 1741 20
= 1743 11
imp 221 1744
imp 1742 1745
all 1746
all 1747
spec 228 1573 690
spec 1748 190 1749
spec 1740 1590 1750
spec 1734 1591 1751
= 1527 0
+ 51 1119
+ 51 924
+ 1754 1755
+ 1119 924
= 1757 1589
+ 233 793
+ 778 791
+ 1759 1760
= 1761 1595
+ 51 1759
+ 51 1760
+ 1763 1764
= 1765 1601
imp 1762 1766
imp 1001 1767
+ 790 808
+ 792 806
+ 1769 1770
= 1771 8
+ 51 1769
+ 51 1770
+ 1773 1774
= 1775 1007
imp 1772 1776
imp 1001 1777
all 1778
+ 805 1330
+ 807 820
+ 1780 1781
= 1782 8
+ 51 1780
+ 51 1781
+ 1784 1785
= 1786 251
imp 1783 1787
imp 1012 1788
all 1789
all 1790
+ 1631 1
+ 819 1792
+ 1793 109
= 1794 8
+ 51 1793
+ 1796 824
= 1797 251
imp 1795 1798
imp 1012 1799
all 1800
all 1801
all 1802
spec 1032 1119 1033
spec 1803 924 1804
spec 1791 1 1805
spec 1779 1589 1806
spec 1768 0 1807
mp 1001 1808 1039
+ 779 777
= 1810 781
+ 793 791
= 1812 1164
+ 797 796
= 1814 1654
imp 1813 1815
imp 862 1816
+ 808 806
= 1818 8
+ 812 811
= 1820 799
imp 1819 1821
imp 862 1822
all 1823
+ 1330 820
= 1825 8
+ 1333 823
= 1827 251
imp 1826 1828
imp 875 1829
all 1830
all 1831
+ 1792 109
= 1833 8
+ 51 1792
+ 1835 883
= 1836 251
imp 1834 1837
imp 875 1838
all 1839
all 1840
all 1841
spec 899 779 912
spec 1842 777 1843
spec 1832 54 1844
spec 1824 781 1845
spec 1817 8 1846
mp 862 1847 918
+ 864 863
= 1849 866
imp 862 1850
imp 776 1851
= 861 8
= 1849 799
imp 1853 1854
imp 776 1855
all 1856
= 1849 251
imp 1853 1858
imp 804 1859
all 1860
all 1861
spec 1369 54 1370
spec 1862 54 1863
spec 1857 54 1864
spec 1852 20 1865
mp 776 1866 859
mp 862 1867 918
mp 1811 1848 1868
mp 1758 1809 1869
= 9 1755
= 20 1754
+ 767 1759
= 109 1873
+ 1873 0
= 1527 1875
imp 1736 1876
imp 1874 1877
= 294 0
= 1542 11
imp 1879 1880
imp 1389 1881
all 1882
= 241 8
+ 241 20
= 1885 11
imp 221 1886
imp 1884 1887
all 1888
all 1889
spec 228 20 690
spec 1890 9 1891
spec 1883 1754 1892
spec 1878 1755 1893
= 0 1873
= 1873 0
+ 1 20
spec 6 20 690
+ 1 1119
+ 1 1759
= 1900 5
= 1759 0
+ 1 793
= 1903 5
= 793 0
add0 20
law 1906
= 793 2
spec 59 20 690
refl 779
law 1910
subst 1908 778 20 1909 1911
subst 1905 700 20 1907 1912
refl 1125
law 1914
subst 1904 779 20 1913 1915
+ 0 793
= 1759 1917
refl 1119
law 1919
subst 1918 767 1 1097 1920
subst 1902 1125 1897 1916 1921
subst 1902 1897 20 1898 1922
refl 1899
law 1924
subst 1901 1119 20 1923 1925
+ 0 1759
= 1873 1927
refl 1754
law 1929
subst 1928 51 1 1141 1930
subst 1896 1899 1897 1926 1931
subst 1896 1897 20 1898 1932
subst 1895 1754 20 1933 1930
mp 1872 1894 1934
= 1052 0
+ 51 1045
+ 51 1085
+ 1937 1938
+ 1045 1085
= 1940 924
+ 778 965
+ 1596 1942
= 1943 1760
+ 51 1596
+ 51 1942
+ 1945 1946
= 1947 1764
imp 1944 1948
imp 1001 1949
+ 792 975
+ 1609 1951
= 1952 8
+ 51 1609
+ 51 1951
+ 1954 1955
= 1956 1007
imp 1953 1957
imp 1001 1958
all 1959
+ 819 1
+ 807 1961
+ 1620 1962
= 1963 8
+ 51 1620
+ 51 1962
+ 1965 1966
= 1967 251
imp 1964 1968
imp 1012 1969
all 1970
all 1971
* 1 240
+ 1973 54
+ 819 1974
+ 1975 109
= 1976 8
+ 51 1975
+ 1978 824
= 1979 251
imp 1977 1980
imp 1012 1981
all 1982
all 1983
all 1984
spec 1032 1045 1033
spec 1985 1085 1986
spec 1972 1 1987
spec 1960 924 1988
spec 1950 0 1989
mp 1001 1990 1039
= 966 791
= 970 796
imp 1992 1993
imp 862 1994
= 980 799
imp 977 1996
imp 862 1997
all 1998
+ 820 1961
= 2000 8
+ 58 1961
+ 986 2002
= 2003 251
imp 2001 2004
imp 875 2005
all 2006
all 2007
+ 1974 109
= 2009 8
+ 51 1974
+ 2011 883
= 2012 251
imp 2010 2013
imp 875 2014
all 2015
all 2016
all 2017
spec 899 777 912
spec 2018 956 2019
spec 2008 54 2020
spec 1999 777 2021
spec 1995 8 2022
mp 862 2023 918
spec 1006 20 1037
mp 1001 2025 1039
mp 776 2026 859
mp 958 2024 2027
mp 1941 1991 2028
= 8 1938
= 54 1937
+ 767 1596
= 54 2032
+ 2032 0
= 1052 2034
imp 221 2035
imp 2033 2036
= 881 11
imp 931 2038
imp 1051 2039
all 2040
spec 1057 8 1058
spec 2041 1937 2042
spec 2037 1938 2043
spec 1066 1045 1068
= 54 777
spec 1072 777 1078
= 54 1073
imp 1063 2048
+ 805 0
= 8 2050
imp 101 2051
all 2052
spec 238 20 690
spec 2053 54 2054
spec 2049 54 2055
mp 1070 2056 1081
mp 2046 2047 2057
mp 1046 2045 2058
mp 2031 2044 2059
+ 767 1942
= 0 2061
= 2061 0
+ 1 1085
+ 1 1942
= 2065 5
= 1942 0
+ 20 965
= 2068 28
= 965 0
= 965 2
spec 52 20 690
refl 956
law 2073
subst 2071 233 1 2072 2074
subst 2070 1000 1 1095 2075
refl 1091
law 2077
subst 2069 956 1 2076 2078
+ 0 965
= 1942 2080
refl 1085
law 2082
subst 2081 762 8 1131 2083
subst 2067 1091 707 2079 2084
subst 2067 707 8 1129 2085
refl 2064
law 2087
subst 2066 1085 8 2086 2088
+ 0 1942
= 2061 2090
refl 1938
law 2092
subst 2091 51 1 1141 2093
subst 2063 2064 1122 2089 2094
subst 2063 1122 8 1123 2095
subst 2062 1938 8 2096 2093
mp 2030 2060 2097
subst 1936 1939 1755 2029 2098
spec 231 8 690
subst 1736 948 1755 2099 2100
mp 1871 1935 2101
subst 1753 1756 1590 1870 2102
mp 1728 1752 2103
+ 767 956
+ 58 2105
+ 1937 2106
+ 1045 2105
= 2108 1045
+ 233 965
+ 1596 2110
= 2111 1596
+ 58 2110
+ 1945 2113
= 2114 1602
imp 2112 2115
imp 862 2116
+ 790 975
+ 1609 2118
= 2119 8
+ 58 2118
+ 1954 2121
= 2122 799
imp 2120 2123
imp 862 2124
all 2125
+ 805 1961
+ 1620 2127
= 2128 8
+ 58 2127
+ 1965 2130
= 2131 251
imp 2129 2132
imp 875 2133
all 2134
all 2135
+ 1978 883
= 2137 251
imp 1977 2138
imp 875 2139
all 2140
all 2141
all 2142
spec 899 1045 912
spec 2143 2105 2144
spec 2136 54 2145
spec 2126 1045 2146
spec 2117 0 2147
mp 862 2148 918
+ 968 1315
= 2150 968
imp 1992 2151
imp 1001 2152
+ 978 1323
= 2154 1007
imp 977 2155
imp 1001 2156
all 2157
+ 51 1961
+ 986 2159
= 2160 251
imp 2001 2161
imp 1012 2162
all 2163
all 2164
+ 2011 824
= 2166 251
imp 2010 2167
imp 1012 2168
all 2169
all 2170
all 2171
spec 1032 777 1033
spec 2172 956 2173
spec 2165 1 2174
spec 2158 777 2175
spec 2153 8 2176
mp 1001 2177 1039
mp 958 2178 2027
mp 2109 2149 2179
= 0 2106
= 948 2034
imp 101 2182
imp 2033 2183
spec 1056 1937 1059
spec 2184 2106 2185
mp 2031 2186 2059
+ 762 2110
= 0 2188
= 2188 0
+ 0 2105
+ 8 2110
= 2192 11
= 2110 0
+ 1 956
+ 1 965
= 2196 5
refl 2195
law 2198
subst 2197 956 1 2076 2199
= 2110 2080
refl 2105
law 2202
subst 2201 767 1 1097 2203
subst 2194 2195 1000 2200 2204
subst 2194 1000 1 1095 2205
refl 2191
law 2207
subst 2193 2105 1 2206 2208
+ 0 2110
= 2188 2210
refl 2106
law 2212
subst 2211 58 0 1107 2213
subst 2190 2191 2 2209 2214
subst 2190 2 0 1089 2215
subst 2189 2106 0 2216 2213
mp 2181 2187 2217
subst 949 2107 1591 2180 2218
subst 947 230 1591 2219 1116
mp 1727 2104 2220
subst 1588 1592 1586 1726 2221
refl 1574
law 2223
subst 1587 1574 1586 2222 2224
+ 51 1585
+ 2226 2106
+ 1585 2105
= 2228 1585
+ 1599 2110
= 2230 1599
+ 51 1599
+ 2232 2113
= 2233 1604
imp 2231 2234
imp 862 2235
+ 807 520
+ 792 2237
+ 2238 2118
= 2239 8
+ 51 2238
+ 2241 2121
= 2242 799
imp 2240 2243
imp 862 2244
all 2245
+ 1183 520
+ 807 2247
+ 2248 2127
= 2249 8
+ 51 2248
+ 2251 2130
= 2252 251
imp 2250 2253
imp 875 2254
all 2255
all 2256
+ 1631 520
+ 1183 2258
+ 2259 109
= 2260 8
+ 51 2259
+ 2262 883
= 2263 251
imp 2261 2264
imp 875 2265
all 2266
all 2267
all 2268
spec 899 1585 912
spec 2269 2105 2270
spec 2257 54 2271
spec 2246 1585 2272
spec 2236 0 2273
mp 862 2274 918
+ 1584 956
= 2276 1584
+ 1598 965
= 2278 1598
+ 1656 1315
= 2280 1656
imp 2279 2281
imp 776 2282
+ 2237 975
= 2284 8
+ 58 2237
+ 2286 1323
= 2287 799
imp 2285 2288
imp 776 2289
all 2290
+ 2247 1961
= 2292 8
+ 58 2247
+ 2294 2159
= 2295 251
imp 2293 2296
imp 804 2297
all 2298
all 2299
+ 2258 109
= 2301 8
+ 58 2258
+ 2303 824
= 2304 251
imp 2302 2305
imp 804 2306
all 2307
all 2308
all 2309
spec 840 1584 853
spec 2310 956 2311
spec 2300 54 2312
spec 2291 1584 2313
spec 2283 8 2314
mp 776 2315 859
+ 520 1
= 2317 520
+ 1696 1002
= 2319 1696
imp 2318 2320
imp 776 2321
= 2317 8
= 2319 799
imp 2323 2324
imp 776 2325
all 2326
= 2319 251
imp 2323 2328
imp 804 2329
all 2330
all 2331
+ 520 109
= 2333 8
+ 1696 824
= 2335 251
imp 2334 2336
imp 804 2337
all 2338
all 2339
all 2340
spec 840 520 853
spec 2341 1 2342
spec 2332 54 2343
spec 2327 520 2344
spec 2322 20 2345
mp 776 2346 859
spec 3 520 690
mp 2318 2347 2348
mp 2277 2316 2349
mp 2229 2275 2350
= 1575 2226
+ 767 1599
= 1519 2353
+ 2353 0
= 1582 2355
imp 101 2356
imp 2354 2357
= 1540 8
+ 1540 20
= 2360 11
imp 221 2361
imp 2359 2362
all 2363
= 1560 8
+ 1560 20
= 2366 11
imp 221 2367
imp 2365 2368
all 2369
all 2370
spec 228 1575 690
spec 2371 0 2372
spec 2364 2226 2373
spec 2358 2106 2374
= 1519 0
+ 54 1525
+ 54 1518
= 2378 0
+ 1937 1590
+ 1045 1589
= 2381 1585
+ 1596 1595
= 2383 1599
+ 1945 1601
= 2385 2232
imp 2384 2386
imp 1001 2387
+ 1609 1608
= 2389 8
+ 1954 1612
= 2391 1007
imp 2390 2392
imp 1001 2393
all 2394
+ 1620 1619
= 2396 8
+ 1965 1623
= 2398 251
imp 2397 2399
imp 1012 2400
all 2401
all 2402
spec 1985 1589 1986
spec 2403 1 2404
spec 2395 1585 2405
spec 2388 0 2406
mp 1001 2407 1039
+ 777 781
= 2409 1584
+ 791 1164
= 2411 1598
+ 968 1654
= 2413 1656
imp 2412 2414
imp 862 2415
+ 806 1173
= 2417 8
+ 978 1662
= 2419 799
imp 2418 2420
imp 862 2421
all 2422
+ 820 1184
= 2424 8
+ 986 1670
= 2426 251
imp 2425 2427
imp 875 2428
all 2429
all 2430
spec 2018 781 2019
spec 2431 54 2432
spec 2423 1584 2433
spec 2416 8 2434
mp 862 2435 918
+ 863 866
= 2437 1696
imp 1694 2438
imp 862 2439
= 2437 799
imp 1700 2441
imp 862 2442
all 2443
= 2437 251
imp 1700 2445
imp 875 2446
all 2447
all 2448
spec 890 54 913
spec 2449 54 2450
spec 2444 520 2451
spec 2440 20 2452
mp 862 2453 918
mp 1694 2454 1723
mp 2410 2436 2455
mp 2382 2408 2456
= 1525 1590
= 1518 0
= 2378 2034
imp 2459 2460
imp 2033 2461
= 1539 0
+ 54 1539
= 2464 11
imp 2463 2465
imp 1051 2466
all 2467
spec 1057 1525 1058
spec 2468 1937 2469
spec 2462 1590 2470
mp 2031 2471 2059
+ 51 1230
+ 2473 1938
+ 1230 1085
= 2475 1589
+ 233 1164
+ 2477 1942
= 2478 1595
+ 51 2477
+ 2480 1946
= 2481 1601
imp 2479 2482
imp 1001 2483
+ 790 1173
+ 2485 1951
= 2486 8
+ 51 2485
+ 2488 1955
= 2489 1007
imp 2487 2490
imp 1001 2491
all 2492
+ 805 1184
+ 2494 1962
= 2495 8
+ 51 2494
+ 2497 1966
= 2498 251
imp 2496 2499
imp 1012 2500
all 2501
all 2502
+ 819 1632
+ 2504 109
= 2505 8
+ 51 2504
+ 2507 824
= 2508 251
imp 2506 2509
imp 1012 2510
all 2511
all 2512
all 2513
spec 1032 1230 1033
spec 2514 1085 2515
spec 2503 1 2516
spec 2493 1589 2517
spec 2484 0 2518
mp 1001 2519 1039
= 1165 1164
= 1168 1654
imp 2521 2522
imp 862 2523
= 1177 799
imp 1175 2525
imp 862 2526
all 2527
+ 1184 1961
= 2529 8
+ 1187 2002
= 2531 251
imp 2530 2532
imp 875 2533
all 2534
all 2535
+ 51 1632
+ 2537 883
= 2538 251
imp 1678 2539
imp 875 2540
all 2541
all 2542
all 2543
spec 899 781 912
spec 2544 956 2545
spec 2536 54 2546
spec 2528 781 2547
spec 2524 8 2548
mp 862 2549 918
spec 1204 20 1224
mp 776 2551 859
mp 776 2552 859
mp 1158 2550 2553
mp 2476 2520 2554
= 1052 2473
+ 767 2477
= 881 2557
+ 2557 0
= 1518 2559
imp 221 2560
imp 2558 2561
= 1538 8
= 1539 11
imp 931 2564
imp 2563 2565
all 2566
= 841 8
+ 841 20
= 2569 11
imp 221 2570
imp 2568 2571
all 2572
all 2573
spec 228 1052 690
spec 2574 8 2575
spec 2567 2473 2576
spec 2562 1938 2577
= 881 0
+ 1937 1754
+ 1045 1119
= 2581 1230
+ 1596 1759
= 2583 2477
+ 1945 1763
= 2585 2480
imp 2584 2586
imp 1001 2587
+ 1609 1769
= 2589 8
+ 1954 1773
= 2591 1007
imp 2590 2592
imp 1001 2593
all 2594
+ 1620 1780
= 2596 8
+ 1965 1784
= 2598 251
imp 2597 2599
imp 1012 2600
all 2601
all 2602
spec 1985 1119 1986
spec 2603 1 2604
spec 2595 1230 2605
spec 2588 0 2606
mp 1001 2607 1039
= 794 1164
= 1262 1167
imp 2609 2610
imp 1001 2611
= 1267 1007
imp 810 2613
imp 1001 2614
all 2615
+ 820 1330
= 2617 8
+ 986 1333
= 2619 251
imp 2618 2620
imp 1012 2621
all 2622
all 2623
spec 2172 779 2173
spec 2624 1 2625
spec 2616 781 2626
spec 2612 8 2627
mp 1001 2628 1039
spec 869 20 916
mp 862 2630 918
mp 776 2631 859
mp 782 2629 2632
mp 2582 2608 2633
= 881 2034
imp 931 2635
imp 2033 2636
= 124 0
= 1538 11
imp 2638 2639
imp 1051 2640
all 2641
spec 1057 20 1058
spec 2642 1937 2643
spec 2637 1754 2644
mp 2031 2645 2059
mp 1872 2646 1934
subst 2579 2580 2473 2634 2647
mp 2556 2578 2648
mp 2030 2649 2097
subst 2459 2474 1590 2555 2650
mp 2458 2472 2651
subst 2379 2380 2226 2457 2652
spec 231 1525 690
subst 2376 2377 2226 2653 2654
mp 2352 2375 2655
mp 2181 2656 2217
subst 1583 2227 1586 2351 2657
subst 1583 1586 1574 2225 2658
mp 1580 1581 2659
intro 2660
mp 1537 1578 2661
+ 1527 0
= 2663 881
imp 2664 86
all 2665
imp 2666 86
+ 1542 0
= 2668 1538
imp 2669 86
all 2670
imp 2671 86
+ 1538 8
= 1548 2673
imp 2674 86
all 2675
imp 2676 86
imp 183 2677
imp 2672 2678
+ 1741 0
= 2680 841
imp 2681 86
all 2682
imp 2683 86
+ 1743 0
+ 841 8
= 2685 2686
imp 2687 86
all 2688
imp 2689 86
imp 105 2690
imp 2684 2691
all 2692
+ 240 274
+ 2694 0
= 2695 109
imp 2696 86
all 2697
imp 2698 86
+ 2694 20
+ 2700 0
= 2701 132
imp 2702 86
all 2703
imp 2704 86
imp 105 2705
imp 2699 2706
all 2707
all 2708
spec 141 1573 690
spec 2709 1052 2710
spec 2693 190 2711
spec 2679 8 2712
= 125 54
imp 2714 86
all 2715
imp 2716 86
= 295 8
imp 2718 86
all 2719
imp 2720 86
= 2668 948
imp 2722 86
all 2723
imp 2724 86
imp 2721 2725
imp 2717 2726
+ 241 0
= 2728 54
imp 2729 86
all 2730
imp 2731 86
+ 1885 0
= 2733 948
imp 2734 86
all 2735
imp 2736 86
imp 105 2737
imp 2732 2738
all 2739
+ 240 0
= 2741 109
imp 2742 86
all 2743
imp 2744 86
+ 240 20
+ 2746 0
= 2747 132
imp 2748 86
all 2749
imp 2750 86
imp 105 2751
imp 2745 2752
all 2753
all 2754
spec 141 20 690
spec 2755 54 2756
spec 2740 9 2757
spec 2727 20 2758
mp 513 2759 690
mp 337 2760 690
mp 2667 2713 2761
mp 216 2762 690
mp 1533 2662 2763
mp 1524 1526 2764
intro 2765
mp 1515 1517 2766
mp 105 1514 2767
imp 2721 86
imp 2769 1491
spec 264 8 690
spec 2770 0 2771
+ 881 8
s 2773
+ 2774 0
= 2775 2773
imp 2776 86
all 2777
imp 2778 86
+ 1052 0
spec 178 2780 690
+ 109 9
+ 2782 165
+ 2783 0
= 2784 2773
imp 2785 86
all 2786
imp 2787 86
= 2775 2783
imp 2789 86
all 2790
imp 2791 86
+ 1538 20
s 2793
+ 2794 0
+ 124 165
+ 2796 294
= 2795 2797
imp 2798 86
all 2799
imp 2800 86
+ 2797 0
= 2802 8
imp 2803 86
all 2804
imp 2805 86
= 2795 8
imp 2807 86
all 2808
imp 2809 86
imp 2806 2810
imp 2801 2811
+ 841 109
s 2813
+ 2814 0
= 2815 20
imp 2816 86
all 2817
imp 2818 86
= 2815 8
imp 2820 86
all 2821
imp 2822 86
imp 105 2823
imp 2819 2824
all 2825
+ 558 9
s 2780
spec 122 2828 690
spec 2826 2827 2829
spec 2812 2780 2830
+ 2828 8
= 2832 2827
spec 2790 8 690
+ 2774 20
= 2835 0
= 0 2783
= 2783 0
+ 58 1230
+ 2839 1755
+ 1230 924
= 2841 1585
+ 2477 1760
= 2843 1599
+ 58 2477
+ 2845 1764
= 2846 1604
imp 2844 2847
imp 776 2848
+ 2485 1770
= 2850 8
+ 58 2485
+ 2852 1774
= 2853 799
imp 2851 2854
imp 776 2855
all 2856
+ 2494 1781
= 2858 8
+ 58 2494
+ 2860 1785
= 2861 251
imp 2859 2862
imp 804 2863
all 2864
all 2865
+ 58 2504
+ 2867 824
= 2868 251
imp 2506 2869
imp 804 2870
all 2871
all 2872
all 2873
spec 840 1230 853
spec 2874 924 2875
spec 2866 54 2876
spec 2857 1585 2877
spec 2849 0 2878
mp 776 2879 859
+ 1167 796
= 2881 1656
imp 1653 2882
imp 862 2883
+ 1176 811
= 2885 799
imp 1661 2886
imp 862 2887
all 2888
+ 1187 823
= 2890 251
imp 1669 2891
imp 875 2892
all 2893
all 2894
spec 2544 777 2545
spec 2895 54 2896
spec 2889 1584 2897
spec 2884 8 2898
mp 862 2899 918
mp 1651 2900 1724
mp 2842 2880 2901
= 558 2839
+ 762 2477
= 2782 2904
+ 2904 0
= 2783 2906
imp 1736 2907
imp 2905 2908
= 2796 8
= 2797 11
imp 1879 2911
imp 2910 2912
all 2913
+ 241 294
= 2915 8
+ 2915 20
= 2917 11
imp 221 2918
imp 2916 2919
all 2920
all 2921
spec 228 558 690
spec 2922 9 2923
spec 2914 2839 2924
spec 2909 1755 2925
= 2782 0
+ 1754 1591
+ 1119 1045
= 2929 1230
+ 1759 1596
= 2931 2477
+ 1763 1602
= 2933 2845
imp 2932 2934
imp 862 2935
+ 1769 1609
= 2937 8
+ 1773 1613
= 2939 799
imp 2938 2940
imp 862 2941
all 2942
+ 1780 1620
= 2944 8
+ 1784 1624
= 2946 251
imp 2945 2947
imp 875 2948
all 2949
all 2950
+ 1796 883
= 2952 251
imp 1795 2953
imp 875 2954
all 2955
all 2956
all 2957
spec 899 1119 912
spec 2958 1045 2959
spec 2951 54 2960
spec 2943 1230 2961
spec 2936 0 2962
mp 862 2963 918
+ 797 968
= 2965 1167
imp 1813 2966
imp 1001 2967
+ 812 978
= 2969 1007
imp 1819 2970
imp 1001 2971
all 2972
+ 1333 986
= 2974 251
imp 1826 2975
imp 1012 2976
all 2977
all 2978
+ 1835 824
= 2980 251
imp 1834 2981
imp 1012 2982
all 2983
all 2984
all 2985
spec 1032 779 1033
spec 2986 777 2987
spec 2979 1 2988
spec 2973 781 2989
spec 2968 8 2990
mp 1001 2991 1039
mp 1811 2992 1868
mp 2930 2964 2993
= 2782 1875
imp 947 2995
imp 1874 2996
= 2796 11
imp 1736 2998
imp 1389 2999
all 3000
spec 1890 190 1891
spec 3001 1754 3002
spec 2997 1591 3003
mp 1872 3004 1934
mp 1727 3005 2220
subst 2927 2928 2839 2994 3006
mp 2903 2926 3007
mp 1871 3008 2101
subst 2838 2840 1586 2902 3009
refl 2827
law 3011
subst 2837 2827 1586 3010 3012
+ 767 1584
+ 58 3014
+ 3015 1938
+ 3014 1085
= 3017 1585
+ 233 1598
+ 3019 1942
= 3020 1599
+ 58 3019
+ 3022 1946
= 3023 1604
imp 3021 3024
imp 776 3025
+ 790 2237
+ 3027 1951
= 3028 8
+ 58 3027
+ 3030 1955
= 3031 799
imp 3029 3032
imp 776 3033
all 3034
+ 805 2247
+ 3036 1962
= 3037 8
+ 58 3036
+ 3039 1966
= 3040 251
imp 3038 3041
imp 804 3042
all 3043
all 3044
+ 819 2258
+ 3046 109
= 3047 8
+ 58 3046
+ 3049 824
= 3050 251
imp 3048 3051
imp 804 3052
all 3053
all 3054
all 3055
spec 840 3014 853
spec 3056 1085 3057
spec 3045 54 3058
spec 3035 1585 3059
spec 3026 0 3060
mp 776 3061 859
+ 51 1598
+ 3063 969
= 3064 1656
imp 2279 3065
imp 862 3066
+ 51 2237
+ 3068 979
= 3069 799
imp 2285 3070
imp 862 3071
all 3072
+ 51 2247
+ 3074 2002
= 3075 251
imp 2293 3076
imp 875 3077
all 3078
all 3079
+ 51 2258
+ 3081 883
= 3082 251
imp 2302 3083
imp 875 3084
all 3085
all 3086
all 3087
spec 899 1584 912
spec 3088 956 3089
spec 3080 54 3090
spec 3073 1584 3091
spec 3067 8 3092
mp 862 3093 918
mp 2277 3094 2349
mp 3018 3062 3095
= 2828 3015
+ 762 3019
= 2774 3098
+ 3098 0
= 2835 3100
imp 221 3101
imp 3099 3102
= 2794 8
+ 2794 109
= 3105 11
imp 931 3106
imp 3104 3107
all 3108
= 2814 8
+ 2814 20
= 3111 11
imp 221 3112
imp 3110 3113
all 3114
all 3115
spec 228 2828 690
spec 3116 8 3117
spec 3109 3015 3118
spec 3103 1938 3119
= 2774 0
+ 54 2780
+ 54 2773
= 3123 0
+ 1937 2839
+ 1045 1230
= 3126 3014
+ 1596 2477
= 3128 3019
+ 1945 2845
= 3130 3022
imp 3129 3131
imp 862 3132
+ 1609 2485
= 3134 8
+ 1954 2852
= 3136 799
imp 3135 3137
imp 862 3138
all 3139
+ 1620 2494
= 3141 8
+ 1965 2860
= 3143 251
imp 3142 3144
imp 875 3145
all 3146
all 3147
spec 2143 1230 2144
spec 3148 54 3149
spec 3140 3014 3150
spec 3133 0 3151
mp 862 3152 918
+ 968 1167
= 3154 3063
imp 2412 3155
imp 1001 3156
+ 978 1176
= 3158 1007
imp 2418 3159
imp 1001 3160
all 3161
+ 986 1187
= 3163 251
imp 2425 3164
imp 1012 3165
all 3166
all 3167
spec 2172 781 2173
spec 3168 1 3169
spec 3162 1584 3170
spec 3157 8 3171
mp 1001 3172 1039
mp 2410 3173 2455
mp 3127 3153 3174
= 2780 2839
= 2773 0
= 3123 2034
imp 3177 3178
imp 2033 3179
= 2793 0
+ 54 2793
= 3182 11
imp 3181 3183
imp 1051 3184
all 3185
spec 1057 2780 1058
spec 3186 1937 3187
spec 3180 2839 3188
mp 2031 3189 2059
+ 2473 2106
+ 1230 2105
= 3192 1230
+ 2477 2110
= 3194 2477
+ 2480 2113
= 3196 2845
imp 3195 3197
imp 862 3198
+ 2485 2118
= 3200 8
+ 2488 2121
= 3202 799
imp 3201 3203
imp 862 3204
all 3205
+ 2494 2127
= 3207 8
+ 2497 2130
= 3209 251
imp 3208 3210
imp 875 3211
all 3212
all 3213
+ 2507 883
= 3215 251
imp 2506 3216
imp 875 3217
all 3218
all 3219
all 3220
spec 899 1230 912
spec 3221 2105 3222
spec 3214 54 3223
spec 3206 1230 3224
spec 3199 0 3225
mp 862 3226 918
+ 1167 1315
= 3228 1167
imp 2521 3229
imp 1001 3230
+ 1176 1323
= 3232 1007
imp 1175 3233
imp 1001 3234
all 3235
+ 1187 2159
= 3237 251
imp 2530 3238
imp 1012 3239
all 3240
all 3241
+ 2537 824
= 3243 251
imp 1678 3244
imp 1012 3245
all 3246
all 3247
all 3248
spec 1032 781 1033
spec 3249 956 3250
spec 3242 1 3251
spec 3236 781 3252
spec 3231 8 3253
mp 1001 3254 1039
mp 1158 3255 2553
mp 3193 3227 3256
= 2773 2559
imp 101 3258
imp 2558 3259
= 2793 11
imp 221 3261
imp 2563 3262
all 3263
spec 2574 0 2575
spec 3264 2473 3265
spec 3260 2106 3266
mp 2556 3267 2648
mp 2181 3268 2217
subst 3177 3191 2839 3257 3269
mp 3176 3190 3270
subst 3124 3125 3015 3175 3271
spec 231 2780 690
subst 3121 3122 3015 3272 3273
mp 3097 3120 3274
mp 2030 3275 2097
subst 2836 3016 1586 3096 3276
subst 2836 1586 2827 3013 3277
mp 2833 2834 3278
intro 3279
mp 2792 2831 3280
+ 2782 0
= 3282 881
imp 3283 86
all 3284
imp 3285 86
+ 2796 0
= 3287 1538
imp 3288 86
all 3289
imp 3290 86
= 2802 2673
imp 3292 86
all 3293
imp 3294 86
imp 2721 3295
imp 3291 3296
+ 2915 0
= 3298 841
imp 3299 86
all 3300
imp 3301 86
+ 2917 0
= 3303 2686
imp 3304 86
all 3305
imp 3306 86
imp 105 3307
imp 3302 3308
all 3309
+ 240 272
+ 3311 0
= 3312 109
imp 3313 86
all 3314
imp 3315 86
+ 3311 20
+ 3317 0
= 3318 132
imp 3319 86
all 3320
imp 3321 86
imp 105 3322
imp 3316 3323
all 3324
all 3325
spec 141 558 690
spec 3326 1052 3327
spec 3310 9 3328
spec 3297 0 3329
= 3287 948
imp 3331 86
all 3332
imp 3333 86
imp 183 3334
imp 2717 3335
spec 2740 190 2757
spec 3336 20 3337
mp 513 3338 690
mp 356 3339 690
mp 3286 3330 3340
mp 183 3341 690
mp 2788 3281 3342
mp 2779 2781 3343
intro 3344
mp 262 2772 3345
mp 201 2768 3346
intro 3347
intro 3348
intro 3349
gen 3350
gen 3351
gen 3352
mp 519 690 3353
imp 378 86
spec 217 1 1475
= 757 707
imp 3357 86
all 3358
imp 3359 86
spec 178 2 690
+ 520 8
+ 3362 0
= 3363 707
imp 3364 86
all 3365
imp 3366 86
= 757 3362
imp 3368 86
all 3369
imp 3370 86
+ 520 20
= 702 3372
imp 3373 86
all 3374
imp 3375 86
+ 3372 0
= 3377 8
imp 3378 86
all 3379
imp 3380 86
= 702 8
imp 3382 86
all 3383
imp 3384 86
imp 3381 3385
imp 3376 3386
= 721 20
imp 3388 86
all 3389
imp 3390 86
imp 105 735
imp 3391 3392
all 3393
s 2
spec 122 3395 690
spec 3394 521 3396
spec 3387 2 3397
+ 3395 54
= 3399 521
spec 3369 54 690
+ 753 54
= 3402 0
= 0 3362
= 3362 0
+ 51 520
+ 3406 864
= 3407 1696
imp 2318 3408
imp 862 3409
= 3407 799
imp 2323 3411
imp 862 3412
all 3413
= 3407 251
imp 2323 3415
imp 875 3416
all 3417
all 3418
+ 3406 883
= 3420 251
imp 2334 3421
imp 875 3422
all 3423
all 3424
all 3425
spec 899 520 912
spec 3426 1 3427
spec 3419 54 3428
spec 3414 520 3429
spec 3410 0 3430
mp 862 3431 918
mp 2318 3432 2348
= 0 864
= 520 3406
+ 767 520
= 520 3436
+ 3436 0
= 3362 3438
imp 101 3439
imp 3437 3440
= 520 8
= 3372 11
imp 221 3443
imp 3442 3444
all 3445
all 3446
spec 228 520 690
spec 3447 0 3448
spec 3446 3406 3449
spec 3441 864 3450
= 520 520
= 520 0
= 520 1064
imp 3453 3454
spec 237 520 1067
spec 3455 520 3456
refl 520
law 3458
mp 3452 3457 3459
mp 3435 3451 3460
= 0 770
= 770 0
= 770 2
refl 864
law 3465
subst 3464 58 0 1107 3466
subst 3463 2 0 1089 3467
subst 3462 864 0 3468 3466
mp 3434 3461 3469
subst 3405 3407 1696 3433 3470
refl 521
law 3472
subst 3404 521 1696 3471 3473
spec 1699 0 1712
mp 776 3475 859
mp 1694 3476 1723
= 54 863
= 3395 866
= 753 763
+ 763 0
= 3402 3481
imp 1063 3482
imp 3480 3483
= 701 8
+ 701 54
= 3486 11
imp 1063 3487
imp 3485 3488
all 3489
all 1241
spec 228 3395 690
spec 3491 54 3492
spec 3490 866 3493
spec 3484 863 3494
= 753 0
+ 54 2
= 1254 0
spec 869 0 916
mp 862 3499 918
mp 776 3500 859
= 2 864
= 707 0
+ 768 0
= 1254 3504
imp 3503 3505
imp 1062 3506
= 1255 11
imp 1288 3508
imp 1051 3509
all 3510
spec 1057 2 1058
spec 3511 863 3512
spec 3507 864 3513
spec 1066 54 1068
mp 1070 3515 1081
mp 3478 3514 3516
spec 1350 0 1373
mp 776 3518 859
mp 1001 3519 1039
= 1 1002
= 8 770
+ 770 0
= 707 3523
imp 1380 3524
imp 3522 3525
= 700 11
imp 1380 3527
imp 40 3528
all 3529
spec 228 0 690
spec 227 1 3531
spec 3530 864 3532
spec 3526 1002 3533
mp 3434 3534 3469
spec 1402 1 1403
mp 1405 3536 1411
mp 3521 3535 3537
subst 3503 1347 864 3520 3538
mp 3502 3517 3539
subst 3498 865 866 3501 3540
spec 231 2 690
subst 3496 3497 866 3541 3542
mp 3479 3495 3543
mp 3478 3544 3516
subst 3403 1695 1696 3477 3545
subst 3403 1696 521 3474 3546
mp 3400 3401 3547
intro 3548
mp 3371 3398 3549
= 521 20
imp 3551 86
all 3552
imp 3553 86
= 3377 21
imp 3555 86
all 3556
imp 3557 86
imp 105 3558
imp 3554 3559
= 521 109
imp 3561 86
all 3562
imp 3563 86
= 3377 132
imp 3565 86
all 3566
imp 3567 86
imp 105 3568
imp 3564 3569
all 3570
all 3571
spec 141 520 690
spec 3572 0 3573
spec 3571 0 3574
spec 3560 1 3575
mp 525 3576 690
mp 378 3577 690
mp 3367 3550 3578
mp 3360 3361 3579
intro 3580
mp 3355 3356 3581
intro 3582
gen 3583
mp 527 690 3584
= 11 54
imp 3586 86
all 3587
imp 3588 86
imp 3589 86
spec 217 54 1475
+ 8 54
s 3592
+ 3593 0
= 3594 3592
imp 3595 86
all 3596
imp 3597 86
+ 0 54
spec 178 3599 690
= 3363 3592
imp 3601 86
all 3602
imp 3603 86
= 3594 3362
imp 3605 86
all 3606
imp 3607 86
+ 20 54
s 3609
+ 3610 0
= 3611 3372
imp 3612 86
all 3613
imp 3614 86
= 3611 8
imp 3616 86
all 3617
imp 3618 86
imp 3381 3619
imp 3615 3620
+ 109 54
s 3622
+ 3623 0
= 3624 20
imp 3625 86
all 3626
imp 3627 86
= 3624 8
imp 3629 86
all 3630
imp 3631 86
imp 105 3632
imp 3628 3633
all 3634
s 3599
spec 122 3636 690
spec 3635 521 3637
spec 3621 3599 3638
+ 3636 1
= 3640 521
spec 3606 1 690
+ 3593 1
= 3643 0
spec 2322 0 2345
mp 776 3645 859
mp 2318 3646 2348
= 3636 1696
+ 762 520
= 3593 3649
+ 3649 0
= 3643 3651
imp 1380 3652
imp 3650 3653
= 3610 8
+ 3610 1
= 3656 11
imp 1380 3657
imp 3655 3658
all 3659
= 3623 8
+ 3623 20
= 3662 11
imp 221 3663
imp 3661 3664
all 3665
all 3666
spec 228 3636 690
spec 3667 1 3668
spec 3660 1696 3669
spec 3654 1002 3670
= 3593 0
+ 54 3599
+ 54 3592
= 3674 0
spec 2440 0 2452
mp 862 3676 918
mp 1694 3677 1723
= 3599 866
= 3592 0
= 3674 3504
imp 3680 3681
imp 1062 3682
= 3609 0
+ 54 3609
= 3685 11
imp 3684 3686
imp 1051 3687
all 3688
spec 1057 3599 1058
spec 3689 863 3690
spec 3683 866 3691
mp 3478 3692 3516
spec 1852 0 1865
mp 776 3694 859
mp 862 3695 918
= 3592 3523
imp 1063 3697
imp 3522 3698
= 3609 11
imp 1063 3700
imp 40 3701
all 3702
spec 227 54 3531
spec 3703 864 3704
spec 3699 863 3705
mp 3434 3706 3469
mp 3478 3707 3516
subst 3680 1849 866 3696 3708
mp 3679 3693 3709
subst 3675 2437 1696 3678 3710
spec 231 3599 690
subst 3672 3673 1696 3711 3712
mp 3648 3671 3713
mp 3521 3714 3537
subst 3644 2319 1696 3647 3715
subst 3644 1696 521 3474 3716
mp 3641 3642 3717
intro 3718
mp 3608 3639 3719
spec 3560 54 3575
mp 525 3721 690
mp 3589 3722 690
mp 3604 3720 3723
mp 3598 3600 3724
intro 3725
mp 3590 3591 3726
intro 3727
gen 3728
mp 529 690 3729
spec 211 0 690
spec 210 54 3731
imp 525 86
imp 3733 3589
spec 264 54 690
spec 3734 0 3735
s 3362
+ 3737 0
= 3738 3362
imp 3739 86
all 3740
imp 3741 86
spec 178 521 690
+ 9 520
+ 3744 0
= 3745 3362
imp 3746 86
all 3747
imp 3748 86
= 3738 3744
imp 3750 86
all 3751
imp 3752 86
s 3372
+ 3754 0
+ 165 520
= 3755 3756
imp 3757 86
all 3758
imp 3759 86
+ 3756 0
= 3761 8
imp 3762 86
all 3763
imp 3764 86
= 3755 8
imp 3766 86
all 3767
imp 3768 86
imp 3765 3769
imp 3760 3770
s 2333
+ 3772 0
= 3773 20
imp 3774 86
all 3775
imp 3776 86
= 3773 8
imp 3778 86
all 3779
imp 3780 86
imp 105 3781
imp 3777 3782
all 3783
+ 190 520
s 521
spec 122 3786 690
spec 3784 3785 3787
spec 3771 521 3788
+ 3786 1
= 3790 3785
spec 3751 1 690
+ 3737 1
= 3793 0
s 520
+ 58 3795
= 0 3744
= 3744 0
+ 866 3406
+ 54 520
= 3800 3795
= 3799 3796
imp 3801 3802
imp 776 3803
= 3800 8
= 3799 799
imp 3805 3806
imp 776 3807
all 3808
= 3799 251
imp 3805 3810
imp 804 3811
all 3812
all 3813
spec 1220 520 1221
spec 3814 54 3815
spec 3809 3795 3816
spec 3804 0 3817
mp 776 3818 859
= 3800 0
+ 520 54
= 3821 0
s 2317
= 3823 190
refl 3823
law 3825
subst 3824 2317 520 2348 3826
addS 520 1
law 3828
subst 3822 3823 3795 3827 3829
= 230 3599
spec 18 54 690
spec 3831 520 3832
subst 3820 3821 3795 3830 3833
mp 3801 3819 3834
= 190 866
= 9 763
= 3744 3481
imp 3453 3838
imp 3837 3839
= 3756 11
imp 3453 3841
imp 930 3842
all 3843
spec 942 520 943
spec 3844 866 3845
spec 3840 3406 3846
= 948 3504
imp 101 3848
imp 1062 3849
spec 1056 863 1059
spec 3850 864 3851
mp 3478 3852 3516
mp 3434 3853 3469
subst 949 865 866 3501 3854
subst 947 230 866 3855 1116
mp 3836 3847 3856
+ 863 863
= 3858 3406
imp 1694 3859
imp 1001 3860
= 3858 1007
imp 1700 3862
imp 1001 3863
all 3864
= 3858 251
imp 1700 3866
imp 1012 3867
all 3868
all 3869
spec 1024 54 1034
spec 3870 1 3871
spec 3865 520 3872
spec 3861 0 3873
mp 1001 3874 1039
mp 1694 3875 1723
= 1693 3504
imp 1063 3877
imp 1062 3878
= 1693 11
imp 1063 3880
imp 1051 3881
all 3882
spec 1057 54 1058
spec 3883 863 3884
spec 3879 863 3885
mp 3478 3886 3516
mp 3478 3887 3516
subst 1715 3858 3406 3876 3888
spec 231 54 690
subst 3453 1693 3406 3889 3890
mp 3435 3857 3891
subst 3798 3799 3796 3835 3892
refl 3785
law 3894
subst 3797 3785 3796 3893 3895
+ 3796 1002
+ 3795 1
= 3898 3795
= 3897 3796
imp 3899 3900
imp 776 3901
= 3898 8
= 3897 799
imp 3903 3904
imp 776 3905
all 3906
= 3897 251
imp 3903 3908
imp 804 3909
all 3910
all 3911
+ 3795 109
= 3913 8
+ 3796 824
= 3915 251
imp 3914 3916
imp 804 3917
all 3918
all 3919
all 3920
spec 840 3795 853
spec 3921 1 3922
spec 3912 54 3923
spec 3907 3795 3924
spec 3902 0 3925
mp 776 3926 859
spec 3 3795 690
mp 3899 3927 3928
= 3786 3796
+ 762 3795
= 3737 3931
+ 3931 0
= 3793 3933
imp 1380 3934
imp 3932 3935
= 3754 8
+ 3754 1
= 3938 11
imp 1380 3939
imp 3937 3940
all 3941
= 3772 8
+ 3772 20
= 3944 11
imp 221 3945
imp 3943 3946
all 3947
all 3948
spec 228 3786 690
spec 3949 1 3950
spec 3942 3796 3951
spec 3936 1002 3952
= 3737 0
+ 54 521
+ 54 3362
= 3956 0
+ 863 1696
= 3958 3796
imp 3801 3959
imp 862 3960
= 3958 799
imp 3805 3962
imp 862 3963
all 3964
= 3958 251
imp 3805 3966
imp 875 3967
all 3968
all 3969
spec 890 520 913
spec 3970 54 3971
spec 3965 3795 3972
spec 3961 0 3973
mp 862 3974 918
mp 3801 3975 3834
= 521 1696
= 3956 3504
imp 3405 3978
imp 1062 3979
= 3372 0
+ 54 3372
= 3982 11
imp 3981 3983
imp 1051 3984
all 3985
spec 1057 521 1058
spec 3986 863 3987
spec 3980 1696 3988
mp 3478 3989 3516
mp 3977 3990 3471
subst 3957 3958 3796 3976 3991
spec 231 521 690
subst 3954 3955 3796 3992 3993
mp 3930 3953 3994
mp 3521 3995 3537
subst 3794 3897 3796 3929 3996
subst 3794 3796 3785 3896 3997
mp 3791 3792 3998
intro 3999
mp 3753 3789 4000
= 166 520
imp 4002 86
all 4003
imp 4004 86
= 3761 3362
imp 4006 86
all 4007
imp 4008 86
imp 525 4009
imp 4005 4010
= 295 520
imp 4012 86
all 4013
imp 4014 86
= 1437 3362
imp 4016 86
all 4017
imp 4018 86
imp 105 4019
imp 4015 4020
all 4021
spec 1459 520 1460
spec 4022 520 4023
spec 4011 0 4024
mp 533 4025 690
mp 525 4026 690
mp 3749 4001 4027
mp 3742 3743 4028
intro 4029
mp 3733 3736 4030
mp 3589 3732 4031
= 10 54
imp 4033 86
all 4034
imp 4035 86
imp 4036 86
spec 263 54 1516
+ 54 9
+ 4039 0
= 4040 3592
imp 4041 86
all 4042
imp 4043 86
= 3594 4039
imp 4045 86
all 4046
imp 4047 86
+ 54 165
= 3611 4049
imp 4050 86
all 4051
imp 4052 86
+ 4049 0
= 4054 8
imp 4055 86
all 4056
imp 4057 86
imp 4058 3619
imp 4053 4059
+ 54 190
spec 3635 4061 3637
spec 4060 3599 4062
= 3640 4061
spec 4046 1 690
= 0 4039
= 4039 0
= 4039 3504
imp 947 4068
imp 1062 4069
= 4049 11
imp 1736 4071
imp 1051 4072
all 4073
spec 1057 190 1058
spec 4074 863 4075
spec 4070 866 4076
mp 3478 4077 3516
mp 3836 4078 3856
subst 4067 2437 1696 3678 4079
refl 4061
law 4081
subst 4066 4061 1696 4080 4082
subst 3644 1696 4061 4083 3716
mp 4064 4065 4084
intro 4085
mp 4048 4063 4086
= 4054 21
imp 4088 86
all 4089
imp 4090 86
imp 183 4091
imp 487 4092
= 2780 132
imp 4094 86
all 4095
imp 4096 86
imp 105 4097
imp 333 4098
all 4099
all 4100
spec 141 54 690
spec 4101 0 4102
spec 4100 190 4103
spec 4093 54 4104
mp 269 4105 690
mp 4036 4106 690
mp 4044 4087 4107
mp 3598 3600 4108
intro 4109
mp 4037 4038 4110
mp 269 4032 4111
intro 4112
intro 4113
gen 4114
mp 537 690 4115
spec 697 0 698
+ 165 8
s 4118
+ 4119 0
= 4120 4118
imp 4121 86
all 4122
imp 4123 86
spec 178 10 690
+ 538 20
+ 4126 0
= 4127 4118
imp 4128 86
all 4129
imp 4130 86
= 4120 4126
imp 4132 86
all 4133
imp 4134 86
s 937
+ 4136 0
s 165
+ 4138 109
= 4137 4139
imp 4140 86
all 4141
imp 4142 86
+ 4139 0
= 4144 8
imp 4145 86
all 4146
imp 4147 86
= 4137 8
imp 4149 86
all 4150
imp 4151 86
imp 4148 4152
imp 4143 4153
+ 272 109
s 4155
+ 4156 0
= 4157 20
imp 4158 86
all 4159
imp 4160 86
= 4157 8
imp 4162 86
all 4163
imp 4164 86
imp 105 4165
imp 4161 4166
all 4167
s 190
+ 4169 8
s 10
spec 122 4171 690
spec 4168 4170 4172
spec 4154 10 4173
+ 4171 1
= 4175 4170
spec 4133 1 690
+ 4119 1
= 4178 0
+ 58 3649
= 0 4126
= 4126 0
+ 58 3436
+ 4183 771
+ 3436 770
= 4185 3649
+ 233 520
+ 4187 779
= 4188 1584
+ 58 4187
+ 4190 784
+ 58 1584
= 4191 4192
imp 4189 4193
imp 776 4194
+ 790 520
+ 4196 793
= 4197 8
+ 58 4196
+ 4199 797
= 4200 799
imp 4198 4201
imp 776 4202
all 4203
+ 805 520
+ 4205 808
= 4206 8
+ 58 4205
+ 4208 812
= 4209 251
imp 4207 4210
imp 804 4211
all 4212
all 4213
+ 819 520
+ 4215 109
= 4216 8
+ 58 4215
+ 4218 824
= 4219 251
imp 4217 4220
imp 804 4221
all 4222
all 4223
all 4224
spec 840 3436 853
spec 4225 770 4226
spec 4214 54 4227
spec 4204 3649 4228
spec 4195 0 4229
mp 776 4230 859
spec 3410 8 3430
mp 862 4232 918
mp 2318 4233 2348
mp 4186 4231 4234
= 4169 4183
+ 762 4187
= 538 4237
+ 4237 0
= 4126 4239
imp 221 4240
imp 4238 4241
= 4138 8
= 4139 11
imp 931 4244
imp 4243 4245
all 4246
s 294
= 4248 8
+ 4248 20
= 4250 11
imp 221 4251
imp 4249 4252
all 4253
all 4254
spec 228 4169 690
spec 4255 8 4256
spec 4247 4183 4257
spec 4242 771 4258
= 538 0
+ 950 769
+ 768 768
= 4262 3436
+ 777 777
= 4264 4187
+ 959 783
= 4266 4190
imp 4265 4267
imp 862 4268
+ 791 791
= 4270 8
+ 968 796
= 4272 799
imp 4271 4273
imp 862 4274
all 4275
+ 806 806
= 4277 8
+ 978 811
= 4279 251
imp 4278 4280
imp 875 4281
all 4282
all 4283
spec 993 768 994
spec 4284 54 4285
spec 4276 3436 4286
spec 4269 0 4287
mp 862 4288 918
spec 3861 8 3873
mp 1001 4290 1039
mp 1694 4291 1723
mp 4263 4289 4292
= 4039 1047
imp 947 4294
imp 1046 4295
spec 4074 950 4075
spec 4296 769 4297
mp 1044 4298 1083
mp 923 4299 1117
subst 4067 4261 4183 4293 4300
spec 231 190 690
subst 4260 4061 4183 4301 4302
mp 4236 4259 4303
mp 922 4304 1147
subst 4182 4184 4180 4235 4305
refl 4170
law 4307
subst 4181 4170 4180 4306 4308
+ 4180 1302
+ 3649 951
= 4311 3649
+ 4192 1308
= 4313 4192
imp 2277 4314
imp 776 4315
= 2278 8
= 2280 799
imp 4317 4318
imp 776 4319
all 4320
= 2287 251
imp 2285 4322
imp 804 4323
all 4324
all 4325
+ 2247 109
= 4327 8
+ 2294 824
= 4329 251
imp 4328 4330
imp 804 4331
all 4332
all 4333
all 4334
spec 840 3649 853
spec 4335 951 4336
spec 4326 54 4337
spec 4321 3649 4338
spec 4316 0 4339
mp 776 4340 859
spec 2322 8 2345
mp 776 4342 859
mp 2318 4343 2348
mp 4312 4341 4344
= 4171 4180
= 4119 1585
+ 1585 0
= 4178 4348
imp 1380 4349
imp 4347 4350
= 4136 8
+ 4136 1
= 4353 11
imp 1380 4354
imp 4352 4355
all 4356
= 4156 8
+ 4156 20
= 4359 11
imp 221 4360
imp 4358 4361
all 4362
all 4363
spec 228 4171 690
spec 4364 1 4365
spec 4357 4180 4366
spec 4351 1302 4367
= 4119 0
+ 54 10
+ 54 4118
= 4371 0
+ 950 764
+ 768 763
= 4374 3649
+ 959 786
= 4376 4192
imp 2410 4377
imp 862 4378
= 2411 8
= 2413 799
imp 4380 4381
imp 862 4382
all 4383
= 2419 251
imp 2418 4385
imp 875 4386
all 4387
all 4388
spec 993 763 994
spec 4389 54 4390
spec 4384 3649 4391
spec 4379 0 4392
mp 862 4393 918
spec 2440 8 2452
mp 862 4395 918
mp 1694 4396 1723
mp 4375 4394 4397
= 10 764
= 4118 0
= 4371 1047
imp 4400 4401
imp 1046 4402
= 937 0
+ 54 937
= 4405 11
imp 4404 4406
imp 1051 4407
all 4408
spec 1057 10 1058
spec 4409 950 4410
spec 4403 764 4411
mp 1044 4412 1083
= 9 1153
= 165 1230
= 4118 1232
imp 101 4416
imp 4415 4417
= 272 8
= 1450 11
imp 221 4420
imp 4419 4421
all 4422
all 4423
spec 228 9 690
spec 4424 0 4425
spec 941 1153 4426
spec 4418 952 4427
= 1052 1047
imp 221 4429
imp 1046 4430
spec 2041 950 2042
spec 4431 771 4432
mp 1044 4433 1083
mp 922 4434 1147
subst 1936 1257 1153 1286 4435
subst 1736 948 1153 4436 2100
mp 4414 4428 4437
mp 1043 4438 1113
subst 4400 1154 764 1228 4439
mp 4399 4413 4440
subst 4372 4373 4180 4398 4441
spec 231 10 690
subst 4369 4370 4180 4442 4443
mp 4346 4368 4444
mp 1378 4445 1413
subst 4179 4310 4180 4345 4446
subst 4179 4180 4170 4309 4447
mp 4176 4177 4448
intro 4449
mp 4135 4174 4450
+ 4138 0
= 4452 294
imp 4453 86
all 4454
imp 4455 86
+ 294 8
= 4144 4457
imp 4458 86
all 4459
imp 4460 86
imp 118 4461
imp 4456 4462
+ 4248 0
= 4464 272
imp 4465 86
all 4466
imp 4467 86
+ 4250 0
+ 272 8
= 4469 4470
imp 4471 86
all 4472
imp 4473 86
imp 105 4474
imp 4468 4475
all 4476
s 272
+ 4478 0
= 4479 109
imp 4480 86
all 4481
imp 4482 86
+ 4478 20
+ 4484 0
= 4485 132
imp 4486 86
all 4487
imp 4488 86
imp 105 4489
imp 4483 4490
all 4491
all 4492
spec 141 4169 690
spec 4493 9 4494
spec 4477 8 4495
spec 4463 0 4496
mp 543 4497 690
mp 105 4498 690
mp 4131 4451 4499
mp 4124 4125 4500
intro 4501
mp 197 4117 4502
intro 4503
gen 4504
gen 4505
mp 546 690 4506
imp 2769 430
spec 218 9 690
spec 4508 0 4509
s 21
+ 4511 0
= 4512 21
imp 4513 86
all 4514
imp 4515 86
spec 178 11 690
+ 9 165
+ 4518 0
= 4519 21
imp 4520 86
all 4521
imp 4522 86
= 4512 4518
imp 4524 86
all 4525
imp 4526 86
s 222
+ 4528 0
+ 165 294
= 4529 4530
imp 4531 86
all 4532
imp 4533 86
+ 4530 0
= 4535 8
imp 4536 86
all 4537
imp 4538 86
= 4529 8
imp 4540 86
all 4541
imp 4542 86
imp 4539 4543
imp 4534 4544
s 244
+ 4546 0
= 4547 20
imp 4548 86
all 4549
imp 4550 86
= 4547 8
imp 4552 86
all 4553
imp 4554 86
imp 105 4555
imp 4551 4556
all 4557
+ 190 9
spec 122 12 690
spec 4558 4559 4560
spec 4545 11 4561
+ 12 54
= 4563 4559
spec 4525 54 690
+ 4511 54
= 4566 0
= 0 4518
= 4518 0
+ 769 1153
+ 783 1159
= 4571 4192
imp 2410 4572
imp 776 4573
+ 796 1167
= 4575 799
imp 4380 4576
imp 776 4577
all 4578
+ 811 1176
= 4580 251
imp 2418 4581
imp 804 4582
all 4583
all 4584
spec 831 763 854
spec 4585 54 4586
spec 4579 3649 4587
spec 4574 0 4588
mp 776 4589 859
mp 4375 4590 4397
= 4518 926
imp 1736 4592
imp 925 4593
= 4530 11
imp 1879 4595
imp 930 4596
all 4597
spec 942 9 943
spec 4598 769 4599
spec 4594 1153 4600
mp 923 4601 1117
mp 4414 4602 4437
subst 4569 4570 4180 4591 4603
refl 4559
law 4605
subst 4568 4559 4180 4604 4606
+ 764 950
+ 763 768
= 4609 3649
+ 786 959
= 4611 4192
imp 1651 4612
imp 776 4613
= 1652 8
= 1655 799
imp 4615 4616
imp 776 4617
all 4618
= 1663 251
imp 1661 4620
imp 804 4621
all 4622
all 4623
+ 1670 824
= 4625 251
imp 1186 4626
imp 804 4627
all 4628
all 4629
all 4630
spec 840 763 853
spec 4631 768 4632
spec 4624 54 4633
spec 4619 3649 4634
spec 4614 0 4635
mp 776 4636 859
spec 1699 8 1712
mp 776 4638 859
mp 1694 4639 1723
mp 4610 4637 4640
= 12 764
= 4511 1589
+ 1589 0
= 4566 4644
imp 1063 4645
imp 4643 4646
= 4528 8
+ 4528 54
= 4649 11
imp 1063 4650
imp 4648 4651
all 4652
= 4546 8
+ 4546 20
= 4655 11
imp 221 4656
imp 4654 4657
all 4658
all 4659
spec 228 12 690
spec 4660 54 4661
spec 4653 764 4662
spec 4647 950 4663
= 4511 0
+ 54 11
+ 54 21
= 4667 0
+ 58 770
+ 950 4669
+ 58 779
+ 959 4671
= 4672 786
imp 782 4673
imp 862 4674
+ 58 793
+ 968 4676
= 4677 799
imp 795 4678
imp 862 4679
all 4680
+ 58 808
+ 978 4682
= 4683 251
imp 810 4684
imp 875 4685
all 4686
all 4687
spec 993 770 994
spec 4688 54 4689
spec 4681 763 4690
spec 4675 0 4691
mp 862 4692 918
mp 774 4693 920
= 11 4669
= 21 0
= 4667 1047
imp 4696 4697
imp 1046 4698
= 222 0
+ 54 222
= 4701 11
imp 4700 4702
imp 1051 4703
all 4704
spec 1057 11 1058
spec 4705 950 4706
spec 4699 4669 4707
mp 1044 4708 1083
+ 771 952
+ 784 960
= 4711 4671
imp 1307 4712
imp 862 4713
+ 797 969
= 4715 799
imp 1314 4716
imp 862 4717
all 4718
+ 812 979
= 4720 251
imp 1322 4721
imp 875 4722
all 4723
all 4724
+ 1333 883
= 4726 251
imp 1332 4727
imp 875 4728
all 4729
all 4730
all 4731
spec 899 770 912
spec 4732 951 4733
spec 4725 54 4734
spec 4719 770 4735
spec 4714 0 4736
mp 862 4737 918
mp 1305 4738 1376
= 21 1381
imp 101 4740
imp 1379 4741
spec 1394 0 1395
spec 226 771 4743
spec 4742 952 4744
mp 922 4745 1147
mp 1043 4746 1113
subst 4696 4710 4669 4739 4747
mp 4695 4709 4748
subst 4668 4670 764 4694 4749
spec 231 11 690
subst 4665 4666 764 4750 4751
mp 4642 4664 4752
mp 1044 4753 1083
subst 4567 4608 4180 4641 4754
subst 4567 4180 4559 4607 4755
mp 4564 4565 4756
intro 4757
mp 4527 4562 4758
= 4535 132
imp 4760 86
all 4761
imp 4762 86
imp 2721 4763
imp 337 4764
spec 1445 9 1461
spec 4765 0 4766
mp 216 4767 690
mp 183 4768 690
mp 4523 4759 4769
mp 4516 4517 4770
intro 4771
mp 262 4510 4772
intro 4773
gen 4774
gen 4775
mp 553 690 4776
+ 132 165
+ 4778 0
= 4779 21
imp 4780 86
all 4781
imp 4782 86
= 4512 4778
imp 4784 86
all 4785
imp 4786 86
+ 130 294
= 4529 4788
imp 4789 86
all 4790
imp 4791 86
+ 4788 0
= 4793 8
imp 4794 86
all 4795
imp 4796 86
imp 4797 4543
imp 4792 4798
+ 28 9
spec 4558 4800 4560
spec 4799 11 4801
+ 12 20
= 4803 4800
spec 4785 20 690
+ 4511 109
= 4806 0
+ 58 1589
= 0 4778
= 4778 0
+ 58 1119
+ 4811 1755
+ 58 1759
+ 4813 1764
+ 58 1595
= 4814 4815
imp 1762 4816
imp 776 4817
+ 58 1769
+ 4819 1774
= 4820 799
imp 1772 4821
imp 776 4822
all 4823
+ 58 1780
+ 4825 1785
= 4826 251
imp 1783 4827
imp 804 4828
all 4829
all 4830
+ 58 1793
+ 4832 824
= 4833 251
imp 1795 4834
imp 804 4835
all 4836
all 4837
all 4838
spec 840 1119 853
spec 4839 924 4840
spec 4831 54 4841
spec 4824 1589 4842
spec 4818 0 4843
mp 776 4844 859
mp 1758 4845 1869
= 28 4811
+ 762 1759
= 132 4848
+ 4848 0
= 4778 4850
imp 1736 4851
imp 4849 4852
= 130 8
= 4788 11
imp 1879 4855
imp 4854 4856
all 4857
+ 241 109
= 4859 8
+ 4859 20
= 4861 11
imp 221 4862
imp 4860 4863
all 4864
all 4865
spec 228 28 690
spec 4866 9 4867
spec 4858 4811 4868
spec 4853 1755 4869
= 132 0
+ 1754 2106
+ 1119 2105
= 4873 1119
+ 1759 2110
= 4875 1759
+ 1763 2113
= 4877 4813
imp 4876 4878
imp 862 4879
+ 1769 2118
= 4881 8
+ 1773 2121
= 4883 799
imp 4882 4884
imp 862 4885
all 4886
+ 1780 2127
= 4888 8
+ 1784 2130
= 4890 251
imp 4889 4891
imp 875 4892
all 4893
all 4894
spec 2958 2105 2959
spec 4895 54 4896
spec 4887 1119 4897
spec 4880 0 4898
mp 862 4899 918
= 1313 793
= 1316 797
imp 4901 4902
imp 1001 4903
= 1324 1007
imp 1322 4905
imp 1001 4906
all 4907
+ 1330 1961
= 4909 8
+ 1333 2159
= 4911 251
imp 4910 4912
imp 1012 4913
all 4914
all 4915
spec 2986 956 2987
spec 4916 1 4917
spec 4908 779 4918
spec 4904 8 4919
mp 1001 4920 1039
spec 1350 20 1373
mp 776 4922 859
mp 1001 4923 1039
mp 1307 4921 4924
mp 4874 4900 4925
= 132 1875
imp 101 4927
imp 1874 4928
spec 1890 0 1891
spec 1393 1754 4930
spec 4929 2106 4931
mp 1872 4932 1934
mp 2181 4933 2217
subst 4871 4872 4811 4926 4934
mp 4847 4870 4935
mp 1871 4936 2101
subst 4810 4812 4808 4846 4937
refl 4800
law 4939
subst 4809 4800 4808 4938 4940
+ 58 924
+ 4942 1754
+ 924 1119
= 4944 1589
+ 1760 1759
= 4946 1595
+ 58 1760
+ 4948 1763
= 4949 4815
imp 4947 4950
imp 776 4951
+ 1770 1769
= 4953 8
+ 58 1770
+ 4955 1773
= 4956 799
imp 4954 4957
imp 776 4958
all 4959
+ 1781 1780
= 4961 8
+ 58 1781
+ 4963 1784
= 4964 251
imp 4962 4965
imp 804 4966
all 4967
all 4968
+ 1183 1974
+ 4970 109
= 4971 8
+ 58 4970
+ 4973 824
= 4974 251
imp 4972 4975
imp 804 4976
all 4977
all 4978
all 4979
spec 840 924 853
spec 4980 1119 4981
spec 4969 54 4982
spec 4960 1589 4983
spec 4952 0 4984
mp 776 4985 859
= 798 1654
imp 2609 4987
imp 776 4988
= 813 799
imp 810 4990
imp 776 4991
all 4992
+ 823 1333
= 4994 251
imp 2618 4995
imp 804 4996
all 4997
all 4998
+ 58 1974
+ 5000 824
= 5001 251
imp 2010 5002
imp 804 5003
all 5004
all 5005
all 5006
spec 840 777 853
spec 5007 779 5008
spec 4999 54 5009
spec 4993 781 5010
spec 4989 8 5011
mp 776 5012 859
mp 782 5013 2632
mp 4945 4986 5014
= 12 4942
+ 762 1760
= 4511 5017
+ 5017 0
= 4806 5019
imp 931 5020
imp 5018 5021
+ 4528 124
= 5023 11
imp 2638 5024
imp 4648 5025
all 5026
spec 4660 20 4661
spec 5027 4942 5028
spec 5022 1754 5029
+ 58 1085
+ 1937 5031
+ 58 1942
+ 1945 5033
= 5034 4948
imp 1944 5035
imp 862 5036
+ 58 1951
+ 1954 5038
= 5039 799
imp 1953 5040
imp 862 5041
all 5042
+ 58 1962
+ 1965 5044
= 5045 251
imp 1964 5046
imp 875 5047
all 5048
all 5049
spec 2143 1085 2144
spec 5050 54 5051
spec 5043 924 5052
spec 5037 0 5053
mp 862 5054 918
mp 1941 5055 2028
= 11 5031
= 4667 2034
imp 4696 5058
imp 2033 5059
spec 4705 1937 4706
spec 5060 5031 5061
mp 2031 5062 2059
+ 1938 2106
+ 1085 2105
= 5065 1085
+ 1942 2110
= 5067 1942
+ 1946 2113
= 5069 5033
imp 5068 5070
imp 862 5071
+ 1951 2118
= 5073 8
+ 1955 2121
= 5075 799
imp 5074 5076
imp 862 5077
all 5078
+ 1962 2127
= 5080 8
+ 1966 2130
= 5082 251
imp 5081 5083
imp 875 5084
all 5085
all 5086
+ 1973 1
+ 1183 5088
+ 5089 109
= 5090 8
+ 51 5089
+ 5092 883
= 5093 251
imp 5091 5094
imp 875 5095
all 5096
all 5097
all 5098
spec 899 1085 912
spec 5099 2105 5100
spec 5087 54 5101
spec 5079 1085 5102
spec 5072 0 5103
mp 862 5104 918
+ 956 956
= 5106 956
+ 965 965
= 5108 965
+ 969 1315
= 5110 969
imp 5109 5111
imp 776 5112
+ 975 975
= 5114 8
+ 979 1323
= 5116 799
imp 5115 5117
imp 776 5118
all 5119
+ 1961 1961
= 5121 8
+ 2002 2159
= 5123 251
imp 5122 5124
imp 804 5125
all 5126
all 5127
+ 5088 109
= 5129 8
+ 58 5088
+ 5131 824
= 5132 251
imp 5130 5133
imp 804 5134
all 5135
all 5136
all 5137
spec 840 956 853
spec 5138 956 5139
spec 5128 54 5140
spec 5120 956 5141
spec 5113 8 5142
mp 776 5143 859
+ 1002 1002
= 5145 1002
imp 1001 5146
imp 1001 5147
= 5145 1007
imp 1351 5149
imp 1001 5150
all 5151
= 5145 251
imp 1351 5153
imp 1012 5154
all 5155
all 5156
+ 1002 824
= 5158 251
imp 1362 5159
imp 1012 5160
all 5161
all 5162
all 5163
spec 1032 1 1033
spec 5164 1 5165
spec 5157 1 5166
spec 5152 1 5167
spec 5148 20 5168
mp 1001 5169 1039
mp 1001 5170 1039
mp 5107 5144 5171
mp 5066 5105 5172
= 20 2061
+ 2061 0
= 21 5175
imp 101 5176
imp 5174 5177
spec 226 1938 4743
spec 5178 2106 5179
mp 2030 5180 2097
mp 2181 5181 2217
subst 4696 5064 5031 5173 5182
mp 5057 5063 5183
subst 4668 5032 4942 5056 5184
subst 4665 4666 4942 5185 4751
mp 5016 5030 5186
mp 1872 5187 1934
subst 4807 4943 4808 5015 5188
subst 4807 4808 4800 4941 5189
mp 4804 4805 5190
intro 5191
mp 4787 4802 5192
= 156 20
imp 5194 86
all 5195
imp 5196 86
= 131 109
imp 5198 86
all 5199
imp 5200 86
= 4793 132
imp 5202 86
all 5203
imp 5204 86
imp 2721 5205
imp 5201 5206
+ 4859 0
= 5208 124
imp 5209 86
all 5210
imp 5211 86
+ 4861 0
= 5213 1438
imp 5214 86
all 5215
imp 5216 86
imp 105 5217
imp 5212 5218
all 5219
+ 240 124
+ 5221 0
= 5222 109
imp 5223 86
all 5224
imp 5225 86
+ 5221 20
+ 5227 0
= 5228 132
imp 5229 86
all 5230
imp 5231 86
imp 105 5232
imp 5226 5233
all 5234
all 5235
spec 141 28 690
spec 5236 8 5237
spec 5220 9 5238
spec 5207 0 5239
= 131 8
imp 5241 86
all 5242
imp 5243 86
imp 4871 5244
spec 107 28 690
spec 5245 8 5246
mp 102 5247 690
mp 5197 5240 5248
mp 183 5249 690
mp 4783 5193 5250
mp 4516 4517 5251
intro 5252
mp 262 2772 5253
intro 5254
gen 5255
gen 5256
gen 5257
mp 557 690 5258
+ 2782 20
+ 5260 0
= 5261 21
imp 5262 86
all 5263
imp 5264 86
= 4512 5260
imp 5266 86
all 5267
imp 5268 86
+ 2796 109
= 4529 5270
imp 5271 86
all 5272
imp 5273 86
+ 5270 0
= 5275 8
imp 5276 86
all 5277
imp 5278 86
imp 5279 4543
imp 5274 5280
+ 558 8
spec 4558 5282 4560
spec 5281 11 5283
= 4803 5282
spec 5267 20 690
= 0 5260
= 5260 0
+ 2839 1938
+ 2845 1946
= 5290 4815
imp 2479 5291
imp 776 5292
+ 2852 1955
= 5294 799
imp 2487 5295
imp 776 5296
all 5297
+ 2860 1966
= 5299 251
imp 2496 5300
imp 804 5301
all 5302
all 5303
spec 2874 1085 2875
spec 5304 54 5305
spec 5298 1589 5306
spec 5293 0 5307
mp 776 5308 859
mp 2476 5309 2554
= 5260 2906
imp 221 5311
imp 2905 5312
= 5270 11
imp 931 5314
imp 2910 5315
all 5316
spec 2922 8 2923
spec 5317 2839 5318
spec 5313 1938 5319
mp 2903 5320 3007
mp 2030 5321 2097
subst 5288 5289 4808 5310 5322
refl 5282
law 5324
subst 5287 5282 4808 5323 5325
subst 4807 4808 5282 5326 5189
mp 5285 5286 5327
intro 5328
mp 5269 5284 5329
= 3282 20
imp 5331 86
all 5332
imp 5333 86
= 3287 109
imp 5335 86
all 5336
imp 5337 86
= 5275 132
imp 5339 86
all 5340
imp 5341 86
imp 118 5342
imp 5338 5343
= 3298 124
imp 5345 86
all 5346
imp 5347 86
= 3303 1438
imp 5349 86
all 5350
imp 5351 86
imp 105 5352
imp 5348 5353
all 5354
spec 3326 8 3327
spec 5355 8 5356
spec 5344 0 5357
= 3287 8
imp 5359 86
all 5360
imp 5361 86
imp 2927 5362
spec 107 558 690
spec 5363 8 5364
mp 559 5365 690
mp 5334 5358 5366
mp 105 5367 690
mp 5265 5330 5368
mp 4516 4517 5369
intro 5370
mp 197 4117 5371
intro 5372
gen 5373
gen 5374
gen 5375
mp 563 690 5376
imp 170 86
spec 2770 190 2771
s 1573
+ 5380 0
= 5381 1573
imp 5382 86
all 5383
imp 5384 86
+ 8 190
spec 178 5386 690
= 2784 1573
imp 5388 86
all 5389
imp 5390 86
= 5381 2783
imp 5392 86
all 5393
imp 5394 86
s 1527
+ 5396 0
= 5397 2797
imp 5398 86
all 5399
imp 5400 86
= 5397 8
imp 5402 86
all 5403
imp 5404 86
imp 2806 5405
imp 5401 5406
s 1542
+ 5408 0
= 5409 20
imp 5410 86
all 5411
imp 5412 86
= 5409 8
imp 5414 86
all 5415
imp 5416 86
imp 105 5417
imp 5413 5418
all 5419
s 5386
spec 122 5421 690
spec 5420 2827 5422
spec 5407 5386 5423
+ 5421 20
= 5425 2827
spec 5393 20 690
+ 5380 109
= 5428 0
+ 58 4237
+ 5430 1754
+ 4237 1119
= 5432 1585
+ 778 4196
+ 5434 1759
= 5435 1599
+ 58 5434
+ 5437 1763
= 5438 1604
imp 5436 5439
imp 776 5440
+ 792 4205
+ 5442 1769
= 5443 8
+ 58 5442
+ 5445 1773
= 5446 799
imp 5444 5447
imp 776 5448
all 5449
+ 807 4215
+ 5451 1780
= 5452 8
+ 58 5451
+ 5454 1784
= 5455 251
imp 5453 5456
imp 804 5457
all 5458
all 5459
+ 1973 520
+ 1183 5461
+ 5462 109
= 5463 8
+ 58 5462
+ 5465 824
= 5466 251
imp 5464 5467
imp 804 5468
all 5469
all 5470
all 5471
spec 840 4237 853
spec 5472 1119 5473
spec 5460 54 5474
spec 5450 1585 5475
spec 5441 0 5476
mp 776 5477 859
= 4197 1598
= 4200 1656
imp 5479 5480
imp 776 5481
= 4209 799
imp 4207 5483
imp 776 5484
all 5485
+ 4215 1330
= 5487 8
+ 4218 1333
= 5489 251
imp 5488 5490
imp 804 5491
all 5492
all 5493
+ 5461 109
= 5495 8
+ 58 5461
+ 5497 824
= 5498 251
imp 5496 5499
imp 804 5500
all 5501
all 5502
all 5503
spec 840 4187 853
spec 5504 779 5505
spec 5494 54 5506
spec 5486 1584 5507
spec 5482 8 5508
mp 776 5509 859
spec 3410 20 3430
mp 862 5511 918
mp 2318 5512 2348
mp 4189 5510 5513
mp 5433 5478 5514
= 5421 5430
+ 762 5434
= 5380 5517
+ 5517 0
= 5428 5519
imp 931 5520
imp 5518 5521
= 5396 8
+ 5396 124
= 5524 11
imp 2638 5525
imp 5523 5526
all 5527
= 5408 8
+ 5408 20
= 5530 11
imp 221 5531
imp 5529 5532
all 5533
all 5534
spec 228 5421 690
spec 5535 20 5536
spec 5528 5430 5537
spec 5522 1754 5538
= 5380 0
+ 54 5386
+ 54 1573
= 5542 0
+ 1937 4942
+ 1045 924
= 5545 4237
+ 1596 1760
= 5547 5434
+ 1945 4948
= 5549 5437
imp 5548 5550
imp 862 5551
+ 1609 1770
= 5553 8
+ 1954 4955
= 5555 799
imp 5554 5556
imp 862 5557
all 5558
+ 1620 1781
= 5560 8
+ 1965 4963
= 5562 251
imp 5561 5563
imp 875 5564
all 5565
all 5566
spec 2143 924 2144
spec 5567 54 5568
spec 5559 4237 5569
spec 5552 0 5570
mp 862 5571 918
= 4270 4196
= 4272 4199
imp 5573 5574
imp 862 5575
= 4279 799
imp 4278 5577
imp 862 5578
all 5579
+ 820 820
= 5581 8
+ 986 823
= 5583 251
imp 5582 5584
imp 875 5585
all 5586
all 5587
spec 2018 777 2019
spec 5588 54 5589
spec 5580 4187 5590
spec 5576 8 5591
mp 862 5592 918
spec 3861 20 3873
mp 1001 5594 1039
mp 1694 5595 1723
mp 4265 5593 5596
mp 5546 5572 5597
= 5386 4942
= 1573 0
= 5542 2034
imp 5600 5601
imp 2033 5602
+ 54 1527
= 5604 11
imp 1753 5605
imp 1051 5606
all 5607
spec 1057 5386 1058
spec 5608 1937 5609
spec 5603 4942 5610
mp 2031 5611 2059
+ 1938 1591
+ 1085 1045
= 5614 924
+ 1942 1596
= 5616 1760
+ 1946 1602
= 5618 4948
imp 5617 5619
imp 862 5620
+ 1951 1609
= 5622 8
+ 1955 1613
= 5624 799
imp 5623 5625
imp 862 5626
all 5627
+ 1962 1620
= 5629 8
+ 1966 1624
= 5631 251
imp 5630 5632
imp 875 5633
all 5634
all 5635
spec 5099 1045 5100
spec 5636 54 5637
spec 5628 924 5638
spec 5621 0 5639
mp 862 5640 918
+ 956 777
= 5642 777
+ 965 791
= 5644 791
+ 969 968
= 5646 796
imp 5645 5647
imp 776 5648
+ 975 806
= 5650 8
+ 979 978
= 5652 799
imp 5651 5653
imp 776 5654
all 5655
+ 1961 820
= 5657 8
+ 2002 986
= 5659 251
imp 5658 5660
imp 804 5661
all 5662
all 5663
spec 5138 777 5139
spec 5664 54 5665
spec 5656 777 5666
spec 5649 8 5667
mp 776 5668 859
+ 1002 863
= 5670 863
imp 862 5671
imp 1001 5672
= 5670 1007
imp 1853 5674
imp 1001 5675
all 5676
= 5670 251
imp 1853 5678
imp 1012 5679
all 5680
all 5681
spec 5164 54 5165
spec 5682 1 5683
spec 5677 54 5684
spec 5673 20 5685
mp 1001 5686 1039
mp 862 5687 918
mp 5643 5669 5688
mp 5615 5641 5689
= 1573 5175
imp 947 5691
imp 5174 5692
= 1527 11
imp 1736 5694
imp 220 5695
all 5696
spec 1394 190 1395
spec 5697 1938 5698
spec 5693 1591 5699
mp 2030 5700 2097
mp 1727 5701 2220
subst 5600 5613 4942 5690 5702
mp 5599 5612 5703
subst 5543 5544 5430 5598 5704
spec 231 5386 690
subst 5540 5541 5430 5705 5706
mp 5516 5539 5707
mp 1872 5708 1934
subst 5429 5431 1586 5515 5709
subst 5429 1586 2827 3013 5710
mp 5426 5427 5711
intro 5712
mp 5395 5424 5713
= 2802 132
imp 5715 86
all 5716
imp 5717 86
imp 2721 5718
imp 5338 5719
spec 5355 9 5356
spec 5720 190 5721
mp 5334 5722 5366
mp 170 5723 690
mp 5391 5714 5724
mp 5385 5387 5725
intro 5726
mp 5378 5379 5727
intro 5728
gen 5729
gen 5730
gen 5731
mp 563 690 5732
= 8 8
imp 327 5734
= 339 20
imp 5736 86
all 5737
imp 5738 86
imp 5739 86
imp 337 5740
imp 5741 86
imp 333 5742
imp 5743 86
imp 5735 5744
imp 5745 86
= 109 1
= 8 20
imp 5747 5748
= 230 124
imp 5750 86
all 5751
imp 5752 86
= 166 124
imp 5754 86
all 5755
imp 5756 86
* 124 0
+ 5758 20
= 5759 109
imp 5760 86
all 5761
imp 5762 86
imp 5763 86
imp 5757 5764
imp 5765 86
imp 5753 5766
imp 5767 86
imp 5749 5768
imp 5769 86
imp 5747 617
+ 5758 8
= 5772 109
imp 5773 86
all 5774
imp 5775 86
imp 5776 86
imp 464 5777
imp 5778 86
imp 5753 5779
imp 5780 86
imp 5771 5781
imp 5782 86
imp 5783 101
imp 5770 5784
= 124 1
imp 5786 328
= 230 241
imp 5788 86
all 5789
imp 5790 86
= 166 241
imp 5792 86
all 5793
imp 5794 86
+ 248 20
= 5796 124
imp 5797 86
all 5798
imp 5799 86
imp 5800 86
imp 5795 5801
imp 5802 86
imp 5791 5803
imp 5804 86
imp 5787 5805
imp 5806 86
imp 5786 351
+ 248 8
= 5809 124
imp 5810 86
all 5811
imp 5812 86
imp 5813 86
imp 309 5814
imp 5815 86
imp 5791 5816
imp 5817 86
imp 5808 5818
imp 5819 86
imp 5820 101
imp 5807 5821
all 5822
= 8 124
imp 327 5824
= 339 241
imp 5826 86
all 5827
imp 5828 86
imp 5829 86
imp 337 5830
imp 5831 86
imp 333 5832
imp 5833 86
imp 5825 5834
imp 5835 86
= 0 124
imp 327 5837
= 357 241
imp 5839 86
all 5840
imp 5841 86
imp 5842 86
imp 356 5843
imp 5844 86
imp 333 5845
imp 5846 86
imp 5838 5847
imp 5848 86
imp 5849 101
imp 5836 5850
all 5851
all 5852
spec 373 8 690
spec 5853 20 5854
spec 5823 0 5855
spec 5785 8 5856
mp 576 5857 690
refl 8
law 5859
intro 5860
mp 5735 690 5861
mp 337 690 690
* 20 1
+ 5864 8
= 5865 8
spec 5737 1 690
* 109 1
+ 5868 20
= 5869 0
= 5869 45
mul0 20
law 5872
refl 5865
law 5874
subst 5871 5864 1 5873 5875
subst 5870 1122 8 1123 5876
mp 5866 5867 5877
intro 5878
mp 5739 5863 5879
intro 5880
intro 5881
mp 5743 5862 5882
intro 5883
mp 5746 5858 5884
intro 5885
intro 5886
gen 5887
gen 5888
gen 5889
mp 581 690 5890
= 1 8
imp 459 5892
+ 73 1
= 5894 20
imp 5895 86
all 5896
imp 5897 86
imp 5898 86
imp 487 5899
imp 5900 86
imp 487 5901
imp 5902 86
imp 5893 5903
imp 5904 86
imp 327 5748
= 339 109
imp 5907 86
all 5908
imp 5909 86
imp 5910 86
imp 337 5911
imp 5912 86
imp 333 5913
imp 5914 86
imp 5906 5915
imp 5916 86
imp 327 617
= 357 109
imp 5919 86
all 5920
imp 5921 86
imp 5922 86
imp 356 5923
imp 5924 86
imp 333 5925
imp 5926 86
imp 5918 5927
imp 5928 86
imp 5929 101
imp 5917 5930
imp 5747 328
= 5759 124
imp 5933 86
all 5934
imp 5935 86
imp 5936 86
imp 5757 5937
imp 5938 86
imp 5753 5939
imp 5940 86
imp 5932 5941
imp 5942 86
imp 5747 351
= 5772 124
imp 5945 86
all 5946
imp 5947 86
imp 5948 86
imp 464 5949
imp 5950 86
imp 5753 5951
imp 5952 86
imp 5944 5953
imp 5954 86
imp 5955 101
imp 5943 5956
all 5957
spec 5853 8 5854
spec 5958 0 5959
spec 5931 1 5960
mp 593 5961 690
subst 617 8 1 690 5860
intro 5963
mp 5893 690 5964
mp 487 690 690
* 8 54
+ 5967 1
= 5968 8
spec 5896 54 690
* 20 54
+ 5971 1
= 5972 0
= 5972 2
spec 56 8 690
refl 5968
law 5976
subst 5974 5967 8 5975 5977
subst 5973 707 8 1129 5978
mp 5969 5970 5979
intro 5980
mp 5898 5966 5981
intro 5982
intro 5983
mp 5902 5965 5984
intro 5985
mp 5905 5962 5986
intro 5987
intro 5988
gen 5989
gen 5990
mp 597 690 5991
imp 459 1405
= 5894 1
imp 5994 86
all 5995
imp 5996 86
imp 5997 86
imp 487 5998
imp 5999 86
imp 487 6000
imp 6001 86
imp 5993 6002
imp 6003 86
= 339 1
imp 6005 86
all 6006
imp 6007 86
imp 6008 86
imp 337 6009
imp 6010 86
imp 333 6011
imp 6012 86
imp 460 6013
imp 6014 86
imp 327 188
= 357 1
imp 6017 86
all 6018
imp 6019 86
imp 6020 86
imp 356 6021
imp 6022 86
imp 333 6023
imp 6024 86
imp 6016 6025
imp 6026 86
imp 6027 101
imp 6015 6028
imp 5747 459
= 5759 1
imp 6031 86
all 6032
imp 6033 86
imp 6034 86
imp 5757 6035
imp 6036 86
imp 5753 6037
imp 6038 86
imp 6030 6039
imp 6040 86
imp 5747 188
= 5772 1
imp 6043 86
all 6044
imp 6045 86
imp 6046 86
imp 464 6047
imp 6048 86
imp 5753 6049
imp 6050 86
imp 6042 6051
imp 6052 86
imp 6053 101
imp 6041 6054
all 6055
all 6029
all 6057
spec 373 1 690
spec 6058 8 6059
spec 6056 0 6060
spec 6029 1 6061
mp 608 6062 690
intro 1411
mp 5993 690 6064
* 8 1
+ 6066 1
= 6067 1
spec 5995 1 690
+ 5864 1
= 6070 0
= 6070 2
mul0 8
law 6073
refl 6067
law 6075
subst 6072 6066 1 6074 6076
subst 6071 1000 1 1095 6077
mp 6068 6069 6078
intro 6079
mp 5997 5966 6080
intro 6081
intro 6082
mp 6001 6065 6083
intro 6084
mp 6004 6063 6085
intro 6086
gen 6087
gen 6088
mp 611 690 6089
+ 20 310
+ 1 5758
= 6091 6092
imp 6093 86
all 6094
imp 6095 86
imp 6096 86
all 6097
imp 6098 86
imp 6099 392
spec 417 8 690
spec 6100 0 6101
mp 416 690 6102
imp 392 6099
spec 420 8 690
spec 6104 0 6105
mp 419 6103 6106
intro 6107
gen 6108
gen 6109
mp 616 690 6110
+ 145 0
= 6112 124
imp 6113 86
imp 464 6114
imp 6115 86
imp 6116 86
all 6117
imp 6118 86
imp 333 6119
imp 6120 86
imp 6016 6121
imp 6122 86
imp 6123 86
all 6124
= 445 241
imp 6126 86
imp 356 6127
imp 6128 86
imp 6129 86
all 6130
imp 6131 86
imp 487 6132
imp 6133 86
imp 483 6134
imp 6135 86
imp 6136 86
all 6137
imp 6138 86
spec 495 20 690
spec 6139 8 6140
+ 109 310
+ 241 5758
= 6142 6143
imp 6144 86
all 6145
imp 6146 86
imp 6147 86
all 6148
imp 6149 86
spec 6148 0 690
+ 8 73
+ 109 5864
= 6152 6153
spec 632 1 690
= 403 0
+ 145 20
= 6157 0
+ 124 5868
= 0 6159
= 6159 0
add0 109
law 6162
= 6159 125
refl 6153
law 6165
subst 6164 5864 1 5873 6166
subst 6161 719 109 6163 6167
subst 6160 6153 109 6168 6166
= 144 241
imp 6170 86
imp 309 6171
imp 6172 86
imp 6173 86
all 6174
imp 6175 86
imp 5753 6176
imp 6177 86
imp 6030 6178
imp 6179 86
imp 5747 5837
= 5772 241
imp 6182 86
all 6183
imp 6184 86
imp 6185 86
imp 464 6186
imp 6187 86
imp 5753 6188
imp 6189 86
imp 6181 6190
imp 6191 86
imp 6192 6113
imp 6180 6193
imp 5786 459
= 10 240
imp 6196 86
all 6197
imp 6198 86
* 241 20
+ 6200 0
= 6201 240
imp 6202 86
imp 6199 6203
imp 6204 86
imp 6205 86
all 6206
imp 6207 86
imp 5791 6208
imp 6209 86
imp 6195 6210
imp 6211 86
= 0 241
imp 5786 6213
= 5809 240
imp 6215 86
all 6216
imp 6217 86
imp 6218 86
imp 309 6219
imp 6220 86
imp 5791 6221
imp 6222 86
imp 6214 6223
imp 6224 86
imp 6225 312
imp 6212 6226
all 6227
v n7
= 466 6229
imp 6230 86
imp 464 6231
imp 6232 86
imp 6233 86
all 6234
imp 6235 86
imp 333 6236
imp 6237 86
imp 460 6238
imp 6239 86
= 0 240
imp 327 6241
= 357 6229
imp 6243 86
all 6244
imp 6245 86
imp 6246 86
imp 356 6247
imp 6248 86
imp 333 6249
imp 6250 86
imp 6242 6251
imp 6252 86
= 445 240
imp 6253 6254
imp 6240 6255
all 6256
all 6257
spec 508 109 690
spec 6258 20 6259
spec 6228 0 6260
spec 6194 8 6261
mp 6123 6262 690
mp 350 6263 690
subst 6158 109 6153 6169 6264
* 0 20
+ 6266 8
= 0 6157
= 6157 45
* 0 109
= 338 6270
spec 69 20 690
spec 6271 0 6272
refl 251
law 6274
subst 6269 73 6266 6273 6275
subst 6268 251 6267 6276 6275
+ 8 6266
= 28 45
spec 18 8 690
spec 6279 6266 6280
= 403 28
refl 6152
law 6283
subst 6282 73 6266 6273 6284
subst 6156 6278 6267 6281 6285
subst 6156 6267 251 6277 6286
subst 6156 251 6153 6265 6287
mp 6154 6155 6288
intro 6289
mp 634 6151 6290
intro 6291
mp 6150 690 6292
intro 6293
gen 6294
mp 6125 6141 6295
intro 6296
dne 6297
intro 6298
gen 6299
gen 6300
gen 6301
mp 641 6111 6302
intro 6303
mp 644 6090 6304
intro 6305
mp 647 5992 6306
intro 6307
mp 650 5891 6308
intro 6309
mp 653 5733 6310
intro 6311
mp 656 5377 6312
intro 6313
mp 659 5259 6314
intro 6315
mp 662 4777 6316
intro 6317
mp 665 4507 6318
intro 6319
mp 668 4116 6320
intro 6321
mp 671 3730 6322
intro 6323
mp 674 3585 6324
intro 6325
mp 677 3354 6326
intro 6327
mp 680 1510 6328
intro 6329
mp 683 1484 6330
intro 6331
mp 686 1473 6332
intro 6333
intro 6334
imp 327 86
imp 5747 327
+ 300 0
= 6338 241
imp 6339 86
imp 309 6340
imp 6341 86
imp 6342 86
all 6343
imp 6344 86
imp 5753 6345
imp 6346 86
imp 6337 6347
imp 6348 86
imp 6192 470
imp 6349 6350
imp 5753 6351
imp 6225 315
imp 6212 6353
imp 5791 6354
all 6355
imp 6254 86
imp 356 6357
imp 6358 86
imp 6253 6359
imp 6240 6360
imp 333 6361
all 6362
all 6363
spec 502 109 690
spec 6364 20 6365
spec 6356 8 6366
spec 6352 0 6367
= 1 20
imp 6369 86
= 5 109
imp 6371 86
all 6372
imp 6373 86
imp 1380 86
imp 6375 269
imp 99 6376
spec 207 1 690
spec 6377 20 6378
spec 99 20 690
mp 6374 6379 6380
subst 188 1 20 690 1411
mp 327 690 6382
intro 6383
mp 6370 6381 6384
mp 333 6368 6385
mp 477 6386 690
mp 368 6387 690
mp 446 690 690
intro 6389
intro 6390
mp 448 6388 6391
intro 6392
dne 6393
mp 446 690 6394
intro 6395
+ 465 8
= 6397 0
mp 352 690 690
intro 6399
intro 6400
mp 367 690 6401
intro 6402
dne 6403
mp 327 6404 690
spec 6 0 690
= 6397 16
= 465 0
= 465 6266
refl 72
law 6410
subst 6409 20 1 690 6411
subst 6408 767 1 1097 6412
refl 445
law 6414
subst 6407 72 1 6413 6415
subst 6398 5 0 6406 6416
subst 6398 0 109 6405 6417
mp 446 690 6418
intro 6419
mp 6336 6396 6420
intro 6421
dne 6422
intro 6423
intro 6424
gen 6425
gen 6426
gen 6427
gen 6428
mp 509 6335 6429
intro 6430
mp 474 690 690
intro 6432
intro 6433
mp 476 690 6434
intro 6435
dne 6436
mp 333 6437 690
= 6397 124
imp 6439 86
imp 5757 6440
imp 6441 86
= 5759 241
imp 6443 86
all 6444
imp 6445 86
imp 6446 86
imp 5757 6447
imp 6448 86
imp 299 6444
imp 6450 86
* 241 124
+ 6452 0
= 6453 240
imp 6454 86
imp 6199 6455
imp 6456 86
imp 5748 86
imp 931 6458
+ 300 8
= 6460 241
imp 6461 86
imp 5795 6462
imp 6463 86
= 295 240
imp 6465 86
all 6466
imp 6467 86
+ 6452 20
= 6469 240
imp 6470 86
imp 6468 6471
imp 6472 86
* 241 8
+ 6474 0
= 6475 240
imp 6476 86
imp 6199 6477
imp 6478 86
imp 1389 316
imp 6480 86
imp 6479 6481
imp 6473 6482
= 273 6229
imp 6484 86
all 6485
imp 6486 86
* 240 241
+ 6488 109
= 6489 6229
imp 6490 86
imp 6487 6491
imp 6492 86
= 10 6229
imp 6494 86
all 6495
imp 6496 86
* 240 8
+ 6498 0
= 6499 6229
imp 6500 86
imp 6497 6501
imp 6502 86
imp 931 86
imp 1884 6504
imp 6505 86
imp 6503 6506
imp 6493 6507
all 6508
v n8
= 295 6510
imp 6511 86
all 6512
imp 6513 86
* 6229 240
+ 6515 20
= 6516 6510
imp 6517 86
imp 6514 6518
imp 6519 86
= 10 6510
imp 6521 86
all 6522
imp 6523 86
* 6229 8
+ 6525 0
= 6526 6510
imp 6527 86
imp 6524 6528
imp 6529 86
= 240 8
imp 6531 316
imp 6532 86
imp 6530 6533
imp 6520 6534
all 6535
all 6536
v n9
= 295 6538
imp 6539 86
all 6540
imp 6541 86
* 6510 109
+ 6543 20
= 6544 6538
imp 6545 86
imp 6542 6546
imp 6547 86
= 10 6538
imp 6549 86
all 6550
imp 6551 86
* 6510 8
+ 6553 0
= 6554 6538
imp 6555 86
imp 6552 6556
imp 6557 86
imp 6558 318
imp 6548 6559
all 6560
all 6561
all 6562
v n10
= 301 6564
imp 6565 86
imp 299 6566
imp 6567 86
= 311 6564
imp 6569 86
imp 309 6570
imp 6571 86
imp 6572 318
imp 6568 6573
all 6574
all 6575
all 6576
all 6577
spec 325 241 690
spec 6578 124 6579
spec 6563 109 6580
spec 6537 8 6581
spec 6509 0 6582
spec 6483 20 6583
mp 6464 6584 690
mp 6451 6585 690
mp 5748 690 690
intro 6587
intro 6588
mp 6459 6586 6589
intro 6590
dne 6591
subst 6457 8 20 6592 690
intro 6593
mp 299 690 690
mp 6443 6595 690
intro 6596
mp 6451 6594 6597
mp 305 690 6598
intro 6599
gen 6600
mp 6445 690 6601
intro 6602
dne 6603
intro 6604
mp 6446 690 690
intro 6606
intro 6607
mp 6448 690 6608
intro 6609
dne 6610
mp 6446 6605 6611
intro 6612
mp 5757 690 690
intro 6614
intro 6615
mp 6448 690 6616
intro 6617
dne 6618
mp 5757 6613 6619
intro 6620
imp 5747 5824
imp 5753 6449
imp 6623 86
imp 6622 6624
mp 6623 690 690
intro 6626
intro 6627
mp 6625 690 6628
intro 6629
dne 6630
mp 5753 6631 690
mp 6449 6621 6632
intro 6633
mp 467 690 690
intro 6635
intro 6636
mp 469 690 6637
intro 6638
dne 6639
mp 467 6634 6640
intro 6641
mp 464 690 690
intro 6643
intro 6644
mp 469 690 6645
intro 6646
dne 6647
mp 464 6642 6648
intro 6649
mp 470 6650 690
mp 6442 690 6651
intro 6652
gen 6653
mp 472 6438 6654
intro 6655
dne 6656
intro 6657
intro 6658
intro 6659
gen 6660
gen 6661
gen 6662
gen 6663
mp 503 6431 6664
intro 6665
= 445 124
imp 6667 86
imp 356 6668
imp 6669 86
imp 6670 86
all 6671
imp 6672 86
imp 6673 86
all 6674
imp 6675 86
imp 269 6676
spec 457 8 690
spec 6677 0 6678
spec 6377 0 6378
spec 99 0 690
mp 99 6680 6681
subst 188 1 0 690 1411
mp 188 690 6683
intro 6684
mp 6375 6682 6685
mp 269 6679 6686
imp 6125 86
imp 315 86
all 6689
imp 6690 86
imp 5753 6691
imp 6692 86
imp 6042 6693
imp 6694 86
imp 6695 86
all 6696
imp 6697 86
spec 6696 8 690
imp 470 6349
imp 315 6212
all 6701
imp 6359 6240
all 6703
all 6704
spec 481 109 690
spec 6705 20 6706
spec 6702 8 6707
spec 6700 0 6708
mp 449 6709 690
mp 477 6699 6710
intro 6711
mp 6698 690 6712
intro 6713
gen 6714
mp 451 690 6715
intro 6716
dne 6717
mp 6688 690 6718
intro 6719
gen 6720
mp 454 6687 6721
intro 6722
dne 6723
mp 494 690 6724
intro 6725
imp 188 1405
+ 6066 0
= 6728 20
imp 6729 86
imp 216 6730
imp 6731 86
imp 6732 86
all 6733
imp 6734 86
imp 269 6735
imp 6736 86
imp 6727 6737
imp 6738 86
spec 492 1 690
mp 6727 690 6064
imp 269 6375
spec 186 1 690
spec 6742 0 6743
mp 269 6744 690
subst 564 0 1 690 1501
mp 1380 6745 6746
intro 6747
dne 6748
intro 6749
mp 6736 6741 6750
intro 6751
mp 6739 6740 6752
intro 6753
mp 494 690 6754
intro 6755
mp 189 6726 6756
intro 6757
dne 6758
gen 6759
gen 6760
mp 496 6666 6761
intro 6762
spec 6742 20 6743
= 230 165
imp 6765 86
all 6766
imp 6767 86
imp 183 269
imp 6768 6769
imp 105 269
imp 487 6771
all 6772
spec 122 54 690
spec 6773 190 6774
spec 6770 20 6775
imp 99 425
spec 172 1 690
spec 6777 0 6778
mp 99 6779 6681
mp 425 6776 6780
mp 356 690 690
intro 6782
intro 6783
mp 448 690 6784
intro 6785
dne 6786
mp 356 6781 6787
mp 333 6764 6788
refl 20
law 6790
subst 351 20 1 690 6791
mp 6369 6789 6792
intro 6793
dne 6794
intro 6795
mp 460 690 6796
spec 471 0 690
mp 449 6798 690
intro 6799
intro 6800
mp 474 6797 6801
intro 6802
intro 6803
gen 6804
gen 6805
gen 6806
gen 6807
mp 482 6763 6808
intro 6809
spec 270 0 690
mp 269 6811 690
imp 6119 86
all 6813
imp 6814 86
imp 6132 86
all 6816
imp 6817 86
subst 617 8 190 690 5860
* 165 0
+ 6820 8
= 6821 124
imp 6822 86
all 6823
imp 6824 86
imp 6825 86
imp 550 6826
imp 6827 86
imp 6828 86
all 6829
spec 443 0 690
spec 442 20 6831
= 10 272
imp 6833 86
all 6834
imp 6835 86
* 294 8
+ 6837 0
= 6838 241
imp 6839 86
imp 6836 6840
imp 6841 86
imp 6842 86
all 6843
imp 6844 86
imp 6845 86
all 6846
imp 6847 86
= 10 274
imp 6849 86
all 6850
imp 6851 86
+ 279 0
= 6853 240
imp 6854 86
imp 6852 6855
imp 6856 86
imp 6857 86
all 6858
imp 6859 86
imp 6860 86
all 6861
imp 6862 86
spec 6861 0 690
= 166 294
imp 6865 86
all 6866
imp 6867 86
imp 6868 6823
imp 6869 86
spec 6843 8 690
mp 6868 690 690
mp 6822 6872 690
intro 6873
mp 6870 6871 6874
intro 6875
mp 6845 6864 6876
intro 6877
mp 6863 690 6878
intro 6879
gen 6880
mp 6824 690 6881
intro 6882
dne 6883
intro 6884
mp 6825 690 690
intro 6886
intro 6887
mp 6827 690 6888
intro 6889
dne 6890
mp 6825 6885 6891
intro 6892
mp 550 690 690
intro 6894
intro 6895
mp 6827 690 6896
intro 6897
dne 6898
mp 550 6893 6899
intro 6900
mp 6828 6901 690
mp 6848 690 6902
intro 6903
gen 6904
mp 6830 6832 6905
intro 6906
dne 6907
subst 6818 190 8 6819 6908
mp 6815 690 6909
intro 6910
gen 6911
mp 193 6812 6912
intro 6913
dne 6914
intro 6915
gen 6916
gen 6917
mp 458 6810 6918
intro 6919
= 432 165
imp 6921 86
all 6922
imp 6923 86
imp 6924 86
imp 430 6925
imp 6926 86
imp 6927 86
all 6928
imp 6929 86
imp 442 6930
all 6931
= 6821 1
imp 6933 86
all 6934
imp 6935 86
imp 6936 86
imp 550 6937
imp 6938 86
imp 6939 86
all 6940
imp 6941 86
ind 442
+ 61 1
= 6944 1
imp 6945 86
all 6946
imp 6947 86
imp 6948 86
imp 425 6949
imp 6950 86
spec 6940 1 690
spec 425 0 690
mp 425 690 6953
* 190 1
+ 6955 1
= 6956 1
spec 6946 1 690
* 9 1
+ 6959 1
= 6960 0
mul0 190
law 6962
add0 6955
law 6964
subst 6961 6955 1 6963 6965
mp 6957 6958 6966
intro 6967
mp 6948 6954 6968
intro 6969
mp 6951 6952 6970
intro 6971
mp 6942 6943 6972
+ 282 8
= 6974 294
imp 6975 86
all 6976
imp 6977 86
imp 6978 86
imp 6836 6979
imp 6980 86
imp 6981 86
all 6982
imp 6983 86
mp 436 690 690
intro 6985
intro 6986
mp 438 690 6987
intro 6988
dne 6989
* 274 0
+ 6991 8
= 6992 272
imp 6993 86
all 6994
imp 6995 86
imp 6996 86
imp 6852 6997
imp 6998 86
imp 6999 86
all 7000
imp 7001 86
= 9 294
imp 7003 86
= 4452 272
imp 7005 86
all 7006
imp 7007 86
+ 282 165
= 7009 294
imp 7010 86
all 7011
imp 7012 86
imp 7013 86
imp 7008 7014
imp 7015 86
spec 7000 9 690
= 166 272
imp 7018 86
all 7019
imp 7020 86
imp 1736 86
= 4464 8
imp 7023 86
all 7024
imp 7025 86
imp 7022 7026
imp 2721 7027
spec 207 9 690
spec 7028 294 7029
mp 7021 7030 690
mp 7004 7031 690
mp 7008 690 7032
+ 431 9
= 7034 165
spec 7011 0 690
+ 279 165
= 7037 0
s 432
+ 279 20
s 7040
= 7041 190
refl 7039
law 7043
subst 7042 432 20 690 7044
addS 431 8
law 7046
subst 7038 7039 165 7045 7047
mp 7035 7036 7048
intro 7049
mp 7013 7033 7050
intro 7051
mp 7016 7017 7052
intro 7053
mp 7002 690 7054
intro 7055
= 230 272
imp 7057 86
all 7058
imp 7059 86
+ 282 1
= 7061 294
imp 7062 86
all 7063
imp 7064 86
imp 7065 86
imp 7060 7066
imp 7067 86
spec 7000 1 690
spec 425 109 690
mp 7060 690 7070
* 294 190
+ 7072 1
= 7073 165
spec 7063 190 690
* 272 9
+ 7076 1
= 7077 0
+ 431 294
+ 279 272
= 7080 0
+ 67 0
+ 67 165
= 7082 7083
= 0 272
= 0 165
refl 9
law 7087
subst 7086 9 294 690 7088
refl 294
law 7090
subst 7085 294 9 7089 7091
+ 61 9
refl 7093
law 7094
subst 7084 9 294 7092 7095
subst 7081 7034 165 7048 7096
mulS 294 0
law 7098
add0 7072
law 7100
subst 7078 7072 7079 7099 7101
subst 7078 7079 165 7097 7102
mp 7074 7075 7103
intro 7104
mp 7065 7071 7105
intro 7106
mp 7068 7069 7107
intro 7108
mp 7002 690 7109
intro 7110
mp 7004 7056 7111
intro 7112
dne 7113
mp 7002 690 7114
intro 7115
gen 7116
mp 435 6990 7117
intro 7118
dne 7119
intro 7120
mp 430 690 690
intro 7122
intro 7123
mp 438 690 7124
intro 7125
dne 7126
mp 430 7121 7127
mp 6984 690 7128
intro 7129
gen 7130
mp 441 690 7131
intro 7132
dne 7133
intro 7134
gen 7135
mp 6932 6973 7136
gen 7137
mp 444 6920 7138
intro 7139
gen 6780
mp 426 7140 7141
intro 7142
= 6142 6092
imp 7144 86
all 7145
imp 7146 86
imp 7147 86
all 7148
imp 7149 86
+ 20 5868
= 7151 404
imp 7152 86
all 7153
imp 7154 86
spec 7148 1 690
+ 8 5864
+ 1 73
= 7157 7158
spec 7153 0 690
= 7151 0
= 145 0
+ 1 145
= 0 7163
= 7163 0
+ 1 6266
spec 6 6266 690
= 7163 5
refl 7158
law 7169
subst 7168 73 6266 6273 7170
subst 7165 7166 6266 7167 7171
subst 7164 7158 6266 7172 7170
subst 7162 6266 7158 7173 6273
= 0 145
refl 73
law 7176
subst 7175 73 8 690 7177
subst 221 73 7158 7174 7178
= 7151 28
refl 7157
law 7181
subst 7180 5864 1 5873 7182
subst 7161 707 8 1129 7183
subst 7161 8 7158 7179 7184
mp 7159 7160 7185
intro 7186
mp 7155 7156 7187
intro 7188
mp 7150 690 7189
intro 7190
gen 7191
mp 414 690 7192
intro 7193
dne 7194
intro 7195
gen 7196
gen 7197
mp 421 7143 7198
intro 7199
= 5758 109
imp 7201 86
all 7202
imp 7203 86
+ 109 143
= 5758 7205
imp 7206 86
all 7207
imp 7208 86
= 5758 143
imp 7210 86
all 7211
imp 7212 86
= 248 8
imp 7214 86
all 7215
imp 7216 86
= 248 1438
imp 7218 86
all 7219
imp 7220 86
= 248 124
imp 7222 86
all 7223
imp 7224 86
imp 7221 7225
imp 7217 7226
= 246 8
imp 7228 86
all 7229
imp 7230 86
= 246 21
imp 7232 86
all 7233
imp 7234 86
= 246 20
imp 7236 86
all 7237
imp 7238 86
imp 7235 7239
imp 7231 7240
all 7241
spec 401 109 690
spec 7242 20 7243
spec 7227 145 7244
= 145 145
spec 7211 8 690
refl 145
law 7248
mp 7246 7247 7249
intro 7250
mp 7213 7245 7251
= 338 403
spec 7207 0 690
= 310 0
= 0 7205
refl 403
law 7257
subst 7256 403 404 690 7258
+ 1 310
= 0 7260
= 7260 0
+ 1 6270
spec 6 6270 690
= 7260 5
* 0 124
= 5758 7266
spec 69 109 690
spec 7267 0 7268
refl 404
law 7270
subst 7265 338 6270 7269 7271
subst 7262 7263 6270 7264 7272
subst 7261 404 6270 7273 7271
subst 7255 6270 404 7274 7269
subst 7255 404 403 7259 7275
mp 7253 7254 7276
intro 7277
mp 7209 7252 7278
mp 7204 690 7279
intro 7280
gen 7281
mp 407 690 7282
intro 7283
dne 7284
mp 384 690 7285
intro 7286
gen 7287
mp 410 690 7288
intro 7289
dne 7290
intro 7291
gen 7292
gen 7293
mp 418 7200 7294
intro 7295
+ 8 20
= 338 7297
imp 7298 86
all 7299
imp 7300 86
= 5758 20
imp 7302 86
all 7303
imp 7304 86
= 5758 21
imp 7306 86
all 7307
imp 7308 86
= 5758 8
imp 7310 86
all 7311
imp 7312 86
imp 7309 7313
imp 7305 7314
= 248 20
imp 7316 86
all 7317
imp 7318 86
= 248 21
imp 7320 86
all 7321
imp 7322 86
imp 7323 7217
imp 7319 7324
all 7325
spec 396 20 690
spec 7326 0 7327
spec 7315 8 7328
mp 392 7329 690
spec 6279 0 6280
subst 7313 11 16 7331 690
mp 7301 7330 7332
intro 7333
intro 7334
gen 7335
gen 7336
gen 7337
mp 402 7296 7338
intro 7339
= 5758 222
imp 7341 86
all 7342
= 248 109
imp 7344 86
all 7345
imp 7346 86
+ 244 0
= 7348 124
imp 7349 86
all 7350
imp 7351 86
spec 89 124 690
subst 7231 1 20 6792 7353
intro 7354
= 110 1
imp 7356 86
all 7357
imp 7358 86
spec 379 20 690
+ 109 124
+ 7361 0
+ 1 124
= 7362 7363
imp 7364 86
all 7365
imp 7366 86
+ 1438 0
= 7368 1122
imp 7369 86
all 7370
imp 7371 86
= 125 1
imp 7373 86
all 7374
imp 7375 86
imp 7372 7376
+ 241 8
+ 7378 0
= 7379 21
imp 7380 86
all 7381
imp 7382 86
= 2728 20
imp 7384 86
all 7385
imp 7386 86
imp 7383 7387
all 7388
spec 163 20 690
spec 7389 1 7390
spec 7377 109 7391
= 7348 7363
imp 7393 86
all 7394
imp 7395 86
= 7362 244
imp 7397 86
all 7398
imp 7399 86
+ 124 241
+ 7401 0
+ 241 124
= 7402 7403
imp 7404 86
all 7405
imp 7406 86
+ 7403 0
= 7408 8
imp 7409 86
all 7410
imp 7411 86
= 7402 8
imp 7413 86
all 7414
imp 7415 86
imp 7412 7416
imp 7407 7417
+ 241 240
+ 7419 0
= 7420 20
imp 7421 86
all 7422
imp 7423 86
= 7420 8
imp 7425 86
all 7426
imp 7427 86
imp 105 7428
imp 7424 7429
all 7430
+ 20 109
spec 122 7432 690
spec 7431 222 7433
spec 7418 1361 7434
= 7432 222
= 7361 0
imp 7437 7416
spec 107 7432 690
spec 7438 222 7439
= 0 244
+ 0 124
= 125 7442
spec 18 109 690
spec 7443 20 7444
refl 222
law 7446
subst 7441 222 7432 7445 7447
mp 7436 7440 7448
mp 7400 7435 7449
= 125 7363
imp 7451 86
all 7452
imp 7453 86
= 7408 241
imp 7455 86
all 7456
imp 7457 86
= 2728 8
imp 7459 86
all 7460
imp 7461 86
imp 7462 7412
imp 7458 7463
+ 242 0
= 7465 20
imp 7466 86
all 7467
imp 7468 86
= 7465 8
imp 7470 86
all 7471
imp 7472 86
imp 105 7473
imp 7469 7474
all 7475
spec 122 222 690
spec 7476 109 7477
spec 7464 1361 7478
mp 7352 7479 690
= 109 1361
imp 2638 7462
spec 107 109 690
spec 7482 1361 7483
= 0 7363
spec 6 109 690
refl 1361
law 7487
subst 7485 1361 109 7486 7488
mp 7481 7484 7489
mp 7454 7480 7490
mp 7396 7450 7491
mp 7367 7392 7492
mp 7359 7360 7493
mp 327 7355 7494
intro 7495
= 6475 124
imp 7497 86
all 7498
imp 7499 86
= 7348 6474
imp 7501 86
all 7502
imp 7503 86
* 240 20
= 7408 7505
imp 7506 86
all 7507
imp 7508 86
+ 7505 0
= 7510 8
imp 7511 86
all 7512
imp 7513 86
imp 7514 7412
imp 7509 7515
spec 7476 5758 7477
spec 7516 109 7517
= 222 5758
= 244 0
imp 7520 7412
spec 107 222 690
spec 7521 5758 7522
= 0 6474
refl 5758
law 7525
subst 7524 5758 222 690 7526
mp 7519 7523 7527
mp 7504 7518 7528
= 6201 124
imp 7530 86
all 7531
imp 7532 86
= 6475 6200
imp 7534 86
all 7535
imp 7536 86
* 240 109
= 7510 7538
imp 7539 86
all 7540
imp 7541 86
+ 7538 0
= 7543 8
imp 7544 86
all 7545
imp 7546 86
imp 7547 7514
imp 7542 7548
* 6229 109
+ 7550 0
= 7551 20
imp 7552 86
all 7553
imp 7554 86
= 7551 8
imp 7556 86
all 7557
imp 7558 86
imp 105 7559
imp 7555 7560
all 7561
spec 122 5758 690
spec 7562 310 7563
spec 7549 109 7564
= 2728 241
imp 7566 86
all 7567
imp 7568 86
= 2741 240
imp 7570 86
all 7571
imp 7572 86
= 7510 6498
imp 7574 86
all 7575
imp 7576 86
imp 105 7577
imp 7573 7578
+ 6229 0
= 7580 6229
imp 7581 86
all 7582
imp 7583 86
* 6229 20
+ 7585 0
= 7586 6525
imp 7587 86
all 7588
imp 7589 86
imp 105 7590
imp 7584 7591
all 7592
+ 6510 0
= 7594 109
imp 7595 86
all 7596
imp 7597 86
* 6510 20
+ 7599 0
= 7600 145
imp 7601 86
all 7602
imp 7603 86
imp 105 7604
imp 7598 7605
all 7606
all 7607
spec 154 124 690
spec 7608 124 7609
spec 7593 0 7610
spec 7579 8 7611
spec 94 124 690
mp 7569 7612 7613
mp 201 7614 1495
mp 7537 7565 7615
= 310 109
= 6200 0
imp 7618 7547
spec 107 310 690
spec 7619 109 7620
mp 7617 7621 690
mp 7533 7616 7622
mp 7500 7529 7623
mp 7352 7496 7624
mp 7347 690 7625
intro 7626
= 246 124
imp 7628 86
all 7629
imp 7630 86
spec 7629 0 690
+ 124 248
= 7633 244
+ 0 6498
= 7635 7442
= 6498 124
imp 7636 7637
+ 0 7585
= 7639 16
= 7585 8
imp 7640 7641
all 7642
spec 49 248 690
spec 7643 109 7644
spec 7638 124 7645
+ 241 6498
= 7647 0
+ 6200 248
+ 7538 6498
= 7650 0
* 241 28
* 240 132
= 7653 0
= 7653 246
refl 7652
law 7656
subst 7655 28 8 690 7657
subst 7654 6474 244 690 7658
= 0 7653
* 240 110
+ 7538 246
= 7661 7662
* 6229 11
* 6229 0
+ 6525 7665
= 7664 7666
all 7667
spec 77 241 690
spec 7668 20 7669
spec 7663 0 7670
subst 7660 7652 7649 7671 7657
subst 7651 7652 244 7659 7672
= 7647 7635
= 0 7538
refl 6200
law 7676
subst 7675 6200 124 690 7677
refl 7633
law 7679
subst 7674 124 6200 7678 7680
subst 7648 7649 244 7673 7681
mp 7634 7646 7682
mp 7344 7632 7683
intro 7684
mp 7631 690 7685
intro 7686
gen 7687
mp 104 690 7688
intro 7689
dne 7690
mp 7347 690 7691
intro 7692
mp 197 7627 7693
intro 7694
dne 7695
mp 7347 690 7696
intro 7697
gen 7698
mp 7343 690 7699
intro 7700
dne 7701
mp 7305 690 7702
intro 7703
gen 7704
mp 383 690 7705
intro 7706
dne 7707
intro 7708
intro 7709
gen 7710
gen 7711
gen 7712
mp 397 7340 7713
intro 7714
spec 210 1 3731
mp 378 7716 690
mp 99 7717 6681
intro 7718
gen 7719
mp 380 7715 7720
intro 7721
imp 1436 341
imp 7723 86
= 109 20
imp 7725 86
imp 101 7726
= 273 241
imp 7728 86
all 7729
imp 7730 86
+ 310 109
= 7732 241
imp 7733 86
imp 7731 7734
imp 7735 86
+ 274 0
= 7737 240
imp 7738 86
all 7739
imp 7740 86
+ 6200 124
= 7742 240
imp 7743 86
imp 7741 7744
imp 7745 86
imp 2638 86
imp 40 7747
imp 7748 86
imp 6479 7749
imp 7746 7750
s 240
+ 7752 0
= 7753 6229
imp 7754 86
all 7755
imp 7756 86
+ 7538 241
= 7758 6229
imp 7759 86
imp 7757 7760
imp 7761 86
= 241 0
imp 7763 86
imp 220 7764
imp 7765 86
imp 6503 7766
imp 7762 7767
all 7768
* 6229 124
+ 7770 20
= 7771 6510
imp 7772 86
imp 6514 7773
imp 7774 86
imp 6530 6481
imp 7775 7776
all 7777
all 7778
spec 6563 8 6580
spec 7779 109 7780
spec 7769 0 7781
spec 7751 20 7782
mp 7736 7783 690
mp 6451 7784 690
mp 7725 690 690
intro 7786
intro 7787
mp 7727 7785 7788
intro 7789
dne 7790
intro 7791
mp 6451 7792 6597
mp 7725 690 7793
intro 7794
gen 7795
mp 6445 690 7796
intro 7797
dne 7798
intro 7799
mp 6446 7800 6611
intro 7801
mp 5757 7802 6619
intro 7803
= 1 109
imp 7805 86
= 5 124
imp 7807 86
all 7808
imp 7809 86
spec 6377 109 6378
spec 99 109 690
mp 7810 7811 7812
subst 188 1 109 690 1411
mp 5747 690 7814
intro 7815
mp 7806 7813 7816
mp 5753 6631 7817
mp 6449 7804 7818
intro 7819
mp 1436 690 690
mp 340 7821 690
intro 7822
mp 7724 7820 7823
mp 40 690 7824
intro 7825
gen 7826
mp 342 690 7827
intro 7828
dne 7829
intro 7830
mp 343 690 690
intro 7832
intro 7833
mp 345 690 7834
intro 7835
dne 7836
mp 343 7831 7837
intro 7838
intro 5863
intro 7840
mp 345 690 7841
intro 7842
dne 7843
mp 337 7839 7844
intro 7845
mp 347 690 690
intro 7847
intro 7848
mp 349 690 7849
intro 7850
dne 7851
mp 333 7852 6385
mp 346 7846 7853
mp 101 690 7854
intro 7855
subst 564 0 109 6405 1501
mp 329 690 690
intro 7858
intro 7859
mp 349 690 7860
intro 7861
dne 7862
mp 327 7863 690
subst 221 109 0 7857 7864
mp 101 690 7865
intro 7866
mp 6336 7856 7867
intro 7868
dne 7869
intro 7870
intro 7871
gen 7872
gen 7873
gen 7874
gen 7875
mp 374 7722 7876
intro 7877
= 241 190
imp 7879 86
all 7880
spec 270 124 690
= 230 294
imp 7883 86
all 7884
imp 7885 86
= 273 8
imp 7887 86
all 7888
imp 7889 86
imp 7890 269
imp 7060 7891
spec 6773 165 6774
spec 7892 124 7893
spec 6777 20 6778
mp 6374 7895 6380
mp 7886 7894 7896
intro 6595
intro 7898
mp 304 690 7899
intro 7900
dne 7901
mp 299 7897 7902
mp 5791 7882 7903
= 124 20
imp 220 86
imp 7905 7906
imp 7907 86
= 273 9
imp 7909 86
all 7910
imp 7911 86
* 190 124
+ 7913 109
= 7914 240
imp 7915 86
imp 7912 7916
imp 7917 86
* 190 20
+ 7919 8
= 7920 240
imp 7921 86
imp 170 7922
imp 7923 86
= 110 241
imp 7925 86
all 7926
imp 7927 86
= 2728 109
imp 7929 86
all 7930
imp 7931 86
= 2741 8
imp 7933 86
all 7934
imp 7935 86
= 11 240
imp 7937 86
all 7938
imp 7939 86
imp 7940 7763
imp 7936 7941
spec 211 124 690
spec 7942 20 7943
= 295 165
imp 7945 86
all 7946
imp 7947 86
* 9 109
+ 7949 20
= 7950 6229
+ 61 124
= 7952 6229
= 11 124
imp 7954 86
all 7955
imp 7956 86
imp 7953 7957
imp 7951 7958
imp 7948 7959
= 273 294
imp 7961 86
all 7962
imp 7963 86
* 165 8
+ 7965 109
= 7966 6510
+ 6820 241
= 7968 6510
imp 7969 201
imp 7967 7970
imp 7964 7971
all 7972
= 7737 272
imp 7974 86
all 7975
imp 7976 86
+ 6837 124
= 7978 6538
+ 431 20
= 7980 6538
imp 7981 201
imp 7979 7982
imp 7977 7983
all 7984
all 7985
= 280 6564
= 283 6564
imp 7988 201
imp 7987 7989
imp 278 7990
all 7991
all 7992
all 7993
v n11
= 280 7995
= 283 7995
imp 7997 201
imp 7996 7998
imp 278 7999
all 8000
all 8001
all 8002
all 8003
spec 292 240 690
spec 8004 0 8005
spec 7994 8 8006
spec 7986 109 8007
spec 7973 20 8008
spec 7960 124 8009
mp 170 8010 690
mp 7921 8011 690
mp 7915 8012 690
mp 7932 7944 8013
= 7737 165
imp 8015 86
all 8016
imp 8017 86
* 9 241
+ 8019 124
= 8020 6229
+ 61 20
= 8022 6229
imp 8023 7940
imp 8021 8024
imp 8018 8025
= 7753 294
imp 8027 86
all 8028
imp 8029 86
+ 7965 241
= 8031 6510
+ 6820 109
= 8033 6510
imp 8034 201
imp 8032 8035
imp 8030 8036
all 8037
s 6229
+ 8039 0
= 8040 272
imp 8041 86
all 8042
imp 8043 86
+ 6837 240
= 8045 6538
imp 8046 7982
imp 8044 8047
all 8048
all 8049
spec 7994 109 8006
spec 8050 8 8051
spec 8038 124 8052
spec 8026 20 8053
mp 7912 8054 690
mp 7915 8055 690
mp 7921 8056 690
mp 7928 8014 8057
mp 7905 690 8058
+ 7913 8
= 7914 8060
= 7442 45
imp 8062 7905
+ 0 241
= 8064 16
imp 8065 1884
all 8066
spec 49 109 690
spec 8067 8 8068
spec 8063 7913 8069
= 8020 0
= 6229 0
= 7950 8022
refl 124
law 8074
subst 6213 124 20 8058 8075
refl 7920
law 8077
subst 8073 20 124 8076 8078
= 0 7950
subst 8080 7920 240 690 8078
subst 8072 7920 8060 8079 8081
subst 8071 240 8060 8082 690
mp 8061 8070 8083
mp 220 8059 8084
intro 8085
intro 8086
mp 7921 690 690
intro 8088
intro 8089
mp 7923 690 8090
intro 8091
dne 8092
mp 7921 8087 8093
intro 8094
mp 170 690 690
intro 8096
intro 8097
mp 7923 690 8098
intro 8099
dne 8100
mp 170 8095 8101
intro 8102
+ 6270 20
= 8104 6229
imp 8105 86
imp 2721 8106
imp 8107 86
subst 8108 241 190 690 690
mp 7924 8103 8109
intro 8110
mp 7915 690 690
intro 8112
intro 8113
mp 7917 690 8114
intro 8115
dne 8116
mp 7915 8111 8117
intro 8118
mp 7912 690 690
intro 8120
intro 8121
mp 7917 690 8122
intro 8123
dne 8124
mp 7912 8119 8125
intro 8126
= 7737 8
imp 8128 86
all 8129
imp 8130 86
* 0 241
+ 8132 124
= 8133 6229
imp 8134 86
imp 8131 8135
imp 8136 86
subst 8137 241 190 690 690
mp 7918 8127 8138
mp 7908 690 8139
intro 8140
gen 8141
mp 7881 7904 8142
intro 8143
dne 8144
intro 8145
intro 8146
gen 8147
gen 8148
gen 8149
gen 8150
gen 8151
gen 8152
mp 326 7878 8153
intro 8154
* 274 20
+ 8156 124
s 8157
+ 8158 0
= 8159 8157
imp 8160 86
all 8161
imp 8162 86
spec 178 280 690
* 274 8
+ 8165 109
+ 8166 0
= 8167 8157
imp 8168 86
all 8169
imp 8170 86
= 8159 8166
imp 8172 86
all 8173
imp 8174 86
* 7752 109
+ 8176 241
s 8177
+ 8178 0
* 7752 20
+ 8180 124
= 8179 8181
imp 8182 86
all 8183
imp 8184 86
+ 8181 0
= 8186 8
imp 8187 86
all 8188
imp 8189 86
= 8179 8
imp 8191 86
all 8192
imp 8193 86
imp 8190 8194
imp 8185 8195
* 8039 124
+ 8197 240
s 8198
+ 8199 0
= 8200 20
imp 8201 86
all 8202
imp 8203 86
= 8200 8
imp 8205 86
all 8206
imp 8207 86
imp 105 8208
imp 8204 8209
all 8210
s 280
spec 122 8212 690
spec 8211 283 8213
spec 8196 280 8214
+ 8156 274
+ 8216 0
= 8217 8166
imp 8218 86
all 8219
imp 8220 86
= 8159 8216
imp 8222 86
all 8223
imp 8224 86
+ 8176 7752
= 8179 8226
imp 8227 86
all 8228
imp 8229 86
+ 8226 0
= 8231 8
imp 8232 86
all 8233
imp 8234 86
imp 8235 8194
imp 8230 8236
spec 8211 7080 8213
spec 8237 283 8238
+ 8156 272
+ 8240 0
= 8241 8216
imp 8242 86
all 8243
imp 8244 86
= 8159 8240
imp 8246 86
all 8247
imp 8248 86
+ 8176 274
= 8179 8250
imp 8251 86
all 8252
imp 8253 86
+ 8250 0
= 8255 8
imp 8256 86
all 8257
imp 8258 86
imp 8259 8194
imp 8254 8260
+ 279 294
spec 8211 8262 8213
spec 8261 7080 8263
= 8212 8262
= 8158 0
imp 8266 8194
spec 107 8212 690
spec 8267 8262 8268
= 0 8240
addS 279 109
law 8271
refl 8262
law 8273
subst 8270 8262 8212 8272 8274
mp 8265 8269 8275
mp 8249 8264 8276
+ 8156 0
= 8278 8156
imp 8279 86
all 8280
imp 8281 86
+ 8176 0
= 8283 8176
imp 8284 86
all 8285
imp 8286 86
+ 8176 8
= 8255 8288
imp 8289 86
all 8290
imp 8291 86
imp 8131 8292
imp 8287 8293
+ 8197 0
= 8295 8197
imp 8296 86
all 8297
imp 8298 86
+ 8197 20
+ 8300 0
+ 8197 8
= 8301 8302
imp 8303 86
all 8304
imp 8305 86
imp 105 8306
imp 8299 8307
all 8308
s 6510
* 8310 241
+ 8311 0
= 8312 109
imp 8313 86
all 8314
imp 8315 86
+ 8311 20
+ 8317 0
= 8318 132
imp 8319 86
all 8320
imp 8321 86
imp 105 8322
imp 8316 8323
all 8324
all 8325
spec 141 279 690
spec 8326 279 8327
spec 8309 294 8328
spec 8294 272 8329
spec 94 279 690
mp 8282 8330 8331
mp 278 8332 690
mp 8245 8277 8333
mp 8225 8239 8334
+ 8165 0
= 8336 8166
imp 8337 86
all 8338
imp 8339 86
= 8217 8165
imp 8341 86
all 8342
imp 8343 86
= 8231 8180
imp 8345 86
all 8346
imp 8347 86
+ 8180 0
= 8349 8
imp 8350 86
all 8351
imp 8352 86
imp 8353 8235
imp 8348 8354
+ 8197 8039
+ 8356 0
= 8357 20
imp 8358 86
all 8359
imp 8360 86
= 8357 8
imp 8362 86
all 8363
imp 8364 86
imp 105 8365
imp 8361 8366
all 8367
spec 122 7080 690
spec 8368 282 8369
spec 8355 283 8370
* 274 165
+ 8372 0
= 8373 8165
imp 8374 86
all 8375
imp 8376 86
= 8217 8372
imp 8378 86
all 8379
imp 8380 86
* 7752 294
= 8231 8382
imp 8383 86
all 8384
imp 8385 86
+ 8382 0
= 8387 8
imp 8388 86
all 8389
imp 8390 86
imp 8391 8235
imp 8386 8392
spec 8368 7076 8369
spec 8393 282 8394
= 7080 7076
= 8216 0
imp 8397 8235
spec 107 7080 690
spec 8398 7076 8399
= 0 8372
mulS 272 8
law 8402
refl 7076
law 8404
subst 8401 7076 7080 8403 8405
mp 8396 8400 8406
mp 8381 8395 8407
= 7737 274
imp 8409 86
all 8410
imp 8411 86
= 7753 7752
imp 8413 86
all 8414
imp 8415 86
* 7752 8
= 8387 8417
imp 8418 86
all 8419
imp 8420 86
imp 2721 8421
imp 8416 8422
= 8040 8039
imp 8424 86
all 8425
imp 8426 86
* 8039 20
+ 8428 0
* 8039 8
= 8429 8430
imp 8431 86
all 8432
imp 8433 86
imp 105 8434
imp 8427 8435
all 8436
+ 8310 0
= 8438 109
imp 8439 86
all 8440
imp 8441 86
* 8310 20
+ 8443 0
= 8444 145
imp 8445 86
all 8446
imp 8447 86
imp 105 8448
imp 8442 8449
all 8450
all 8451
spec 154 272 690
spec 8452 272 8453
spec 8437 9 8454
spec 8423 0 8455
spec 94 272 690
mp 8412 8456 8457
mp 183 8458 690
mp 8377 8408 8459
mp 8344 8371 8460
= 283 283
spec 8338 20 690
refl 283
law 8464
mp 8462 8463 8465
intro 8466
mp 8340 8461 8467
mp 8221 8335 8468
mp 8175 8215 8469
= 283 280
= 8166 0
imp 8472 8190
spec 107 283 690
spec 8473 280 8474
= 0 8157
refl 280
law 8477
subst 8476 280 241 690 8478
subst 8472 241 280 8479 690
mp 8471 8475 8480
mp 8171 8470 8481
mp 8163 8164 8482
intro 8483
mp 183 8484 1477
intro 8485
dne 8486
intro 8487
intro 8488
intro 8489
gen 8490
gen 8491
gen 8492
gen 8493
gen 8494
gen 8495
mp 293 8155 8496
intro 8497
spec 195 0 690
mp 189 8499 6748
intro 8500
gen 8501
mp 271 8498 8502
intro 8503
mp 265 8504 1483
intro 8505
+ 6525 241
+ 6498 124
+ 8507 8508
= 8509 0
* 242 0
+ 8511 244
+ 6229 240
* 8513 8
+ 8514 7403
= 8515 0
+ 73 244
+ 145 7403
= 8518 6112
refl 8517
law 8520
subst 8519 244 8 690 8521
+ 67 7403
= 8515 8523
refl 8512
law 8525
subst 8524 242 20 690 8526
subst 8516 8517 251 8522 8527
* 0 240
+ 8529 7361
+ 8132 8530
= 0 8515
+ 8132 8529
+ 8533 7361
* 8 240
* 8 6229
+ 8535 8536
+ 8537 0
+ 8536 0
+ 8535 8539
= 8538 8540
* 20 6229
+ 8542 8
+ 8543 0
+ 8542 11
= 8544 8545
all 8546
spec 26 8132 690
spec 8547 8529 8548
spec 8541 7361 8549
+ 8533 244
+ 8537 7403
= 8552 8538
= 2728 8064
spec 18 124 690
spec 8554 109 8555
refl 8551
law 8557
subst 8553 244 7361 8556 8558
+ 0 7403
= 8515 8560
= 8514 0
* 7419 0
+ 240 6229
* 8564 8
= 8565 0
+ 248 246
+ 6498 6525
= 8568 0
+ 8132 246
+ 8535 6525
+ 8535 0
= 8571 8572
* 0 6229
= 7665 8574
spec 69 240 690
spec 8575 0 8576
refl 8570
law 8578
subst 8573 246 8529 8577 8579
+ 0 6525
= 8568 8581
= 246 8529
spec 69 241 690
spec 8583 0 8584
refl 8567
law 8586
subst 8582 248 8132 8585 8587
subst 8569 8570 8533 8580 8588
* 8564 0
+ 246 7665
= 8590 8591
+ 6229 8
* 8593 0
+ 7665 62
= 8594 8595
all 8596
spec 83 241 690
spec 8597 240 8598
spec 8592 0 8599
subst 8566 8567 8533 8589 8600
= 8514 67
+ 0 6229
= 7580 8603
spec 18 240 690
spec 8604 241 8605
refl 8511
law 8607
subst 8602 242 7419 8606 8608
subst 8562 8563 8533 8601 8609
subst 8561 8511 8533 8610 8526
subst 8516 8551 8534 8559 8611
subst 8516 8534 8531 8550 8612
subst 8532 8512 8531 8613 8526
+ 8529 124
+ 8132 109
+ 8615 8616
+ 8536 241
+ 8535 124
+ 8618 8619
= 8620 0
+ 8132 7361
+ 8529 8622
+ 8536 8572
= 8624 8540
* 20 6510
+ 8626 11
+ 8626 0
+ 8 8628
= 8627 8629
all 8630
spec 37 8529 690
spec 8631 8132 8632
spec 8625 7361 8633
+ 124 8616
+ 8529 8635
+ 241 8619
+ 8536 8637
= 8638 8539
= 8637 0
+ 8132 244
+ 8535 7403
= 8642 8572
refl 8641
law 8644
subst 8643 244 7361 8556 8645
+ 241 8572
+ 8535 2728
= 8647 8648
+ 240 11
+ 8 2741
= 8650 8651
all 8652
spec 37 124 690
spec 8653 8132 8654
spec 8649 109 8655
subst 8640 8641 8622 8646 8656
refl 8636
law 8658
subst 8639 8635 8622 8657 8659
+ 8618 0
+ 8536 2728
= 8661 8662
+ 8626 8
+ 8664 0
= 8665 8627
all 8666
spec 26 8529 690
spec 8667 124 8668
spec 8663 8616 8669
subst 8621 8636 8623 8660 8670
subst 8621 8623 8531 8634 8671
+ 8615 249
+ 8618 8508
= 8674 8661
= 8508 7442
refl 249
law 8677
subst 8676 248 8132 8585 8678
refl 8673
law 8680
subst 8675 249 8616 8679 8681
+ 0 8508
= 8509 8683
= 8507 8064
refl 247
law 8686
subst 8685 246 8529 8577 8687
refl 250
law 8689
subst 8684 247 8615 8688 8690
subst 8510 8673 8617 8682 8691
subst 8510 8617 8531 8672 8692
subst 8510 8531 8512 8614 8693
subst 8510 8512 251 8528 8694
intro 8695
intro 8696
gen 8697
gen 8698
gen 8699
gen 8700
gen 8701
gen 8702
gen 8703
mp 261 8506 8704
intro 8705
+ 790 8
= 0 8707
= 8707 0
= 8707 16
refl 234
law 8711
subst 8710 233 1 2072 8712
subst 8709 5 0 6406 8713
subst 8708 234 0 8714 8712
subst 221 0 234 8715 690
intro 8716
gen 8717
gen 8718
gen 8719
mp 239 8706 8720
intro 8721
spec 18 0 690
spec 17 54 8723
= 0 3592
= 753 190
refl 3395
law 8727
subst 8726 2 0 1089 8728
addS 0 1
law 8730
subst 3680 3395 190 8729 8731
refl 3599
law 8733
subst 8725 3599 190 8732 8734
subst 947 3599 230 8724 8735
gen 8736
mp 232 8722 8737
intro 8738
= 7432 28
refl 7297
law 8741
subst 8740 20 0 690 8742
+ 0 109
= 244 8744
subst 8745 109 8 690 7447
subst 7520 7297 11 8743 8746
intro 8747
intro 8748
gen 8749
gen 8750
gen 8751
gen 8752
mp 229 8739 8753
intro 8754
mp 219 8755 1509
intro 8756
= 166 20
imp 8758 86
all 8759
imp 8760 86
spec 178 8 690
= 295 20
imp 8763 86
all 8764
imp 8765 86
imp 105 2721
imp 8766 8767
= 273 20
imp 8769 86
all 8770
imp 8771 86
imp 105 7890
imp 8772 8773
all 8774
spec 122 9 690
spec 8775 0 8776
spec 8768 8 8777
imp 316 2721
imp 118 8779
spec 207 8 690
spec 8780 0 8781
mp 105 8782 690
mp 184 8783 690
mp 183 8778 8784
mp 201 8785 690
mp 8761 8762 8786
intro 8787
dne 8788
intro 8789
intro 8790
gen 8791
gen 8792
mp 212 8757 8793
intro 8794
mp 189 8499 690
spec 1447 0 690
= 4470 0
= 0 130
refl 132
law 8800
subst 8799 132 20 690 8801
subst 351 20 132 8802 6791
= 4470 125
+ 54 8744
+ 109 190
+ 124 9
= 0 8807
= 8807 0
+ 109 230
+ 124 948
= 8811 0
+ 54 110
+ 54 1438
= 8814 230
spec 7443 0 7444
refl 8813
law 8817
subst 8815 110 8744 8816 8818
+ 124 230
+ 54 125
= 8820 8821
+ 241 11
+ 8 2728
= 8823 8824
all 8825
spec 37 109 690
spec 8826 54 8827
spec 8822 0 8828
subst 8812 8813 8805 8819 8829
= 8807 125
refl 8806
law 8832
subst 8831 190 230 8736 8833
subst 8809 8810 8805 8830 8834
subst 8808 8806 8805 8835 8833
+ 881 0
= 2673 0
+ 1538 0
= 8839 8821
+ 948 0
= 8841 4666
all 8842
spec 26 54 690
spec 8843 109 8844
spec 8840 0 8845
subst 8838 8813 8805 8819 8846
= 4470 16
= 272 0
spec 7443 54 7444
+ 124 54
= 0 8851
= 8851 0
= 739 190
refl 720
law 8855
subst 8854 719 109 6163 8856
addS 109 1
law 8858
subst 8853 720 294 8857 8859
refl 3622
law 8861
subst 8852 3622 294 8860 8862
subst 8849 3622 881 8850 8863
refl 295
law 8865
subst 8848 294 881 8864 8866
subst 8798 8837 8805 8847 8867
subst 8798 8805 8806 8836 8868
subst 8804 190 8 6819 8869
subst 8798 132 20 8803 8870
mp 8763 8797 8871
intro 8872
mp 1449 690 8873
intro 8874
gen 8875
mp 193 8796 8876
intro 8877
dne 8878
mp 8766 690 8879
intro 8880
= 109 110
= 0 719
refl 700
law 8884
subst 8883 700 20 1907 8885
subst 8882 1 0 6746 8886
subst 931 28 8 690 8887
mp 40 690 8888
intro 8889
dne 8890
mp 8766 690 8891
intro 8892
mp 189 8881 8893
intro 8894
dne 8895
mp 8766 690 8896
intro 8897
gen 8898
mp 104 690 8899
intro 8900
dne 8901
intro 8902
intro 8903
gen 8904
gen 8905
mp 208 8795 8906
intro 8907
= 11 165
imp 8909 86
all 8910
imp 8911 86
imp 262 8912
all 8913
imp 203 8914
all 8915
imp 99 86
imp 8917 378
all 8918
ind 203
mp 99 690 6681
intro 8921
dne 8922
intro 8923
gen 8924
mp 8919 8920 8925
= 28 294
imp 8927 86
all 8928
imp 8929 86
= 11 272
imp 8931 86
all 8932
imp 8933 86
spec 172 0 690
spec 171 20 8935
= 125 8
imp 8937 86
all 8938
imp 8939 86
imp 8940 86
imp 8941 7957
spec 8942 0 690
imp 8940 7912
spec 172 20 690
spec 8944 0 8945
mp 118 8946 690
subst 7890 190 8 6819 8947
mp 8766 690 8948
intro 8949
mp 696 8943 8950
mp 1491 8936 8951
subst 8934 190 8 6819 8952
mp 8930 690 8953
intro 8954
gen 8955
mp 193 8796 8956
intro 8957
dne 8958
mp 8912 690 8959
intro 8960
= 11 294
imp 8962 86
all 8963
imp 8964 86
spec 99 9 690
subst 8965 1 0 6746 8966
mp 8912 690 8967
intro 8968
mp 189 8961 8969
intro 8970
dne 8971
intro 8972
gen 8973
intro 8974
gen 8975
mp 8916 8926 8976
mp 204 8908 8977
intro 8978
= 190 1
imp 8980 86
= 9 190
imp 8982 86
all 8983
imp 8984 86
imp 8981 8985
imp 195 8986
all 8987
imp 1405 86
= 1 190
imp 8990 86
all 8991
imp 8992 86
imp 8989 8993
ind 195
mp 1405 690 1411
intro 8996
dne 8997
intro 8998
mp 8994 8995 8999
= 190 190
spec 8983 0 690
refl 190
law 9003
mp 9001 9002 9004
intro 9005
intro 9006
intro 9007
gen 9008
mp 8988 9000 9009
mp 196 8979 9010
intro 9011
mp 183 8778 690
spec 107 0 690
spec 106 8 9014
subst 617 8 0 690 5860
mp 564 9015 9016
mp 201 9013 9017
mp 8761 8762 9018
intro 9019
intro 9020
gen 9021
gen 9022
mp 187 9012 9023
intro 9024
nz 0
law 9026
= 5386 707
+ 0 9
= 9029 2
= 9 1
imp 9030 9031
+ 0 165
= 9033 16
imp 9034 930
all 9035
spec 49 190 690
spec 9036 1 9037
spec 9032 8 9038
= 0 700
refl 707
law 9041
subst 9040 707 8 1129 9042
subst 4400 8 707 9043 690
+ 54 16
= 0 4118
= 1525 0
= 4667 230
refl 4666
law 9049
subst 9048 11 16 7331 9050
+ 54 28
= 2780 9052
spec 8843 8 8844
spec 9053 0 9054
subst 9047 4666 9045 9051 9055
= 4118 16
spec 6279 54 6280
= 0 3609
= 701 190
refl 753
law 9061
subst 9060 707 8 1129 9062
addS 8 1
law 9064
subst 3684 753 9 9063 9065
refl 3592
law 9067
subst 9059 3592 9 9066 9068
subst 1736 3592 948 9058 9069
refl 10
law 9071
subst 9057 9 948 9070 9072
subst 4400 8841 9045 9056 9073
subst 9046 10 9045 9074 9072
+ 8 230
+ 20 948
= 9077 0
+ 20 230
= 9079 9052
+ 109 11
+ 8 110
= 9081 9082
all 9083
spec 37 8 690
spec 9084 54 9085
spec 9080 0 9086
subst 9078 4666 9045 9051 9087
= 1573 28
refl 5386
law 9090
subst 9089 190 230 8736 9091
subst 5600 9076 9045 9088 9092
subst 5600 9045 10 9075 9093
subst 5600 10 707 9044 9094
mp 9028 9039 9095
mp 8980 9027 9096
mp 86 690 9097
intro 9098
gen 9099
mp 176 690 9100
intro 9101
dne 9102
intro 9103
gen 9104
mp 179 9025 9105
intro 9106
spec 7946 0 690
= 4457 190
= 0 132
refl 28
law 9111
subst 9110 28 8 690 9112
subst 617 8 28 9113 5860
= 4457 0
+ 54 45
s 28
s 132
= 0 9118
= 9118 0
+ 45 54
+ 8 109
+ 9122 54
= 9123 0
+ 0 1052
= 9076 4666
spec 37 0 690
spec 36 54 9127
spec 9126 20 9128
+ 0 3609
+ 8 3622
= 9131 11
= 110 8744
spec 18 20 690
spec 9133 54 9134
refl 9130
law 9136
subst 9132 3609 1052 9135 9137
+ 9122 0
= 9139 9082
spec 26 0 690
spec 25 20 9141
spec 9140 54 9142
subst 9124 9130 9125 9138 9143
subst 9124 9125 9116 9129 9144
s 45
= 0 9123
+ 45 1
s 9148
+ 9122 1
s 9150
= 9151 190
add0 45
law 9153
refl 9149
law 9155
subst 9152 9148 45 9154 9156
addS 45 1
law 9158
subst 9124 9149 9146 9157 9159
refl 9121
law 9161
subst 9147 9121 9146 9160 9162
= 9118 190
spec 9133 0 9134
refl 9117
law 9166
subst 9164 28 45 9165 9167
subst 9120 9146 9121 9163 9168
subst 9120 9121 9116 9145 9169
subst 9119 9117 9116 9170 9167
+ 54 132
= 9172 230
refl 9052
law 9174
subst 9173 28 45 9165 9175
= 8837 8813
spec 8843 20 8844
spec 9177 0 9178
subst 3177 9052 9116 9176 9179
= 4457 16
= 0 3622
= 3622 0
= 720 190
refl 701
law 9185
subst 9184 700 20 1907 9186
addS 20 1
law 9188
subst 9183 701 165 9187 9189
refl 3609
law 9191
subst 9182 3609 165 9190 9192
subst 1879 3609 1052 9135 9193
refl 166
law 9195
subst 9181 165 1052 9194 9196
subst 9115 2780 9116 9180 9197
subst 9115 9116 9117 9171 9198
subst 9109 28 8 9114 9199
mp 167 9108 9200
intro 9201
mp 7948 690 9202
intro 9203
gen 9204
mp 104 690 9205
intro 9206
dne 9207
intro 9208
gen 9209
gen 9210
mp 173 9107 9211
intro 9212
spec 127 0 690
+ 110 8
= 9215 21
= 7368 110
= 1438 109
imp 9217 9218
= 2733 11
= 1885 8
imp 9220 9221
all 9222
spec 43 110 690
spec 9223 20 9224
spec 9219 8 9225
+ 1438 20
= 9227 0
+ 0 9122
+ 130 8
= 0 9230
= 9230 0
+ 20 124
+ 9233 8
= 9234 0
+ 8 8744
spec 9084 0 9085
spec 35 109 9237
+ 20 1438
= 9239 28
refl 9082
law 9241
subst 9240 110 8744 8816 9242
+ 9233 0
+ 20 125
= 9244 9245
= 156 9081
all 9247
spec 26 8 690
spec 9248 109 9249
spec 9246 0 9250
subst 9235 9082 9236 9243 9251
subst 9235 9236 9229 9238 9252
= 9230 16
spec 7443 8 7444
refl 156
law 9256
subst 9254 132 9122 9255 9257
subst 9232 9139 9229 9253 9258
subst 9231 156 9229 9259 9257
+ 8744 8
+ 8 124
+ 9262 20
= 9263 0
+ 0 132
+ 8 130
= 9266 11
refl 9265
law 9268
subst 9267 132 9122 9255 9269
+ 9262 0
+ 8 125
= 9271 9272
spec 25 109 9141
spec 9273 8 9274
subst 9264 9265 9229 9270 9275
= 9227 45
refl 9215
law 9278
subst 9277 110 8744 8816 9279
subst 9228 9261 9229 9276 9280
subst 9228 9229 156 9260 9281
subst 9228 156 21 690 9282
mp 9216 9226 9283
mp 111 9214 9284
intro 9285
mp 129 690 9286
intro 9287
gen 9288
mp 159 690 9289
intro 9290
dne 9291
intro 9292
gen 9293
gen 9294
gen 9295
mp 164 9213 9296
intro 9297
* 241 109
+ 9299 0
= 9300 143
imp 9301 86
all 9302
imp 9303 86
* 240 124
+ 9305 0
= 9306 9299
imp 9307 86
all 9308
imp 9309 86
* 8 109
+ 9311 5758
+ 9299 9312
= 9313 143
spec 9308 9312 690
* 20 124
+ 9316 67
+ 9305 9317
= 9318 6270
= 0 2746
refl 7378
law 9321
subst 9320 7378 124 690 9322
subst 6213 124 7378 9323 8075
* 2746 8
+ 9316 9325
+ 9305 9326
* 2746 0
= 9327 9328
= 0 1438
refl 110
law 9331
subst 9330 110 20 690 9332
subst 351 20 110 9333 6791
= 9327 0
* 109 241
+ 9311 9336
+ 8132 9337
+ 67 9338
* 7378 110
* 2746 1438
= 0 9341
= 9341 0
+ 8 241
* 9344 8744
+ 20 240
* 9346 9262
= 9347 0
+ 67 9311
+ 8132 9336
+ 9349 9350
* 8 20
+ 9352 9316
* 124 240
+ 8535 9354
+ 9353 9355
= 9356 0
+ 9311 9350
+ 67 9358
+ 9316 9355
+ 9352 9360
+ 9352 0
= 9361 9362
+ 9316 8572
+ 9316 0
+ 8535 9365
= 9364 9366
+ 9336 11
+ 9336 0
+ 8 9369
= 9368 9370
all 9371
spec 37 9311 690
spec 9372 8132 9373
spec 9367 9336 9374
refl 9359
law 9376
subst 9363 9358 9338 9375 9377
+ 9353 0
+ 9352 9365
= 9379 9380
* 20 109
+ 9382 8
+ 9383 0
+ 9382 11
= 9384 9385
all 9386
spec 26 67 690
spec 9387 9311 9388
spec 9381 9350 9389
subst 9357 9359 9339 9378 9390
* 8 8744
* 241 8744
+ 9392 9393
* 20 9262
* 240 9262
+ 9395 9396
= 9397 0
+ 9349 9393
+ 9353 9396
= 9400 9379
= 9396 0
+ 248 9299
+ 6498 9305
= 9404 0
+ 8132 9299
+ 8535 9305
= 9407 8572
spec 8583 109 8584
refl 9406
law 9410
subst 9408 9299 9336 9409 9411
+ 0 9305
= 9404 9413
refl 9403
law 9415
subst 9414 248 8132 8585 9416
subst 9405 9406 9350 9412 9417
* 240 11
+ 6498 246
= 9419 9420
spec 7668 0 7669
spec 9421 109 9422
subst 9402 9403 9350 9418 9423
refl 9399
law 9425
subst 9401 9393 9350 9424 9426
+ 0 9396
= 9397 9428
= 9395 0
+ 62 9311
+ 72 9316
+ 0 9316
= 9432 9433
= 73 6266
spec 69 8 690
spec 9435 0 9436
refl 9431
law 9438
subst 9434 62 67 9437 9439
* 109 11
+ 145 338
= 9441 9442
all 9443
spec 77 8 690
spec 9444 0 9445
spec 75 109 9446
subst 9430 9431 9349 9440 9447
refl 9394
law 9449
subst 9429 9392 9349 9448 9450
subst 9398 9399 9351 9427 9451
* 9346 0
+ 73 246
= 9453 9454
* 132 0
+ 338 62
= 9456 9457
all 9458
spec 83 8 690
spec 9459 241 9460
spec 9455 8744 9461
subst 9348 9394 9351 9452 9462
subst 9348 9351 9339 9391 9463
* 9344 110
* 9346 1438
= 9466 9453
refl 9465
law 9468
subst 9467 110 8744 8816 9469
* 0 1438
= 9341 9471
+ 0 240
= 2741 9473
spec 18 241 690
spec 9474 8 9475
refl 9340
law 9477
subst 9472 7378 9344 9476 9478
subst 9343 9465 9345 9470 9479
subst 9343 9345 9339 9464 9480
subst 9342 9340 9339 9481 9478
+ 8132 9311
+ 67 9483
+ 9336 9484
+ 8535 9316
+ 9352 9486
+ 9354 9487
= 9488 0
+ 9336 9483
+ 67 9490
+ 9354 9486
+ 9352 9492
= 9493 9362
= 9492 0
+ 9336 9311
+ 8132 9496
+ 9354 9316
+ 8535 9498
= 9499 8572
+ 9354 0
+ 0 9354
= 9501 9502
spec 18 9336 690
spec 9503 9311 9504
refl 9497
law 9506
subst 9500 9496 9337 9505 9507
+ 9354 8572
+ 8535 9501
= 9509 9510
* 241 6229
+ 9512 11
+ 9512 0
+ 8 9514
= 9513 9515
all 9516
spec 37 9336 690
spec 9517 8132 9518
spec 9511 9311 9519
subst 9495 9497 9338 9508 9520
refl 9491
law 9522
subst 9494 9490 9338 9521 9523
+ 9354 9362
+ 9352 9501
= 9525 9526
spec 9517 67 9518
spec 9527 9483 9528
subst 9489 9491 9339 9524 9529
* 7378 0
+ 9311 9531
+ 9336 9532
+ 9354 9326
= 9534 9501
= 9326 0
+ 67 8132
+ 9311 9537
+ 9352 8535
+ 9316 9539
= 9540 0
+ 9311 8132
+ 67 9542
+ 9316 8535
+ 9352 9544
= 9545 9362
= 9365 9433
spec 18 9311 690
spec 9547 8132 9548
refl 9543
law 9550
subst 9546 9542 9483 9549 9551
+ 9316 9362
= 9553 9380
spec 9372 67 9373
spec 9554 8132 9555
subst 9541 9543 9484 9552 9556
= 9326 9365
= 9325 0
* 9344 0
* 9346 8
= 9561 0
+ 62 248
+ 72 6498
= 9564 0
+ 67 248
+ 9352 6498
= 9567 9362
refl 9566
law 9569
subst 9568 248 8132 8585 9570
= 9564 7635
refl 9563
law 9573
subst 9572 62 67 9437 9574
subst 9565 9566 9537 9571 9575
spec 9455 0 9461
subst 9562 9563 9537 9576 9577
= 9325 67
refl 9531
law 9580
subst 9579 7378 9344 9476 9581
subst 9559 9560 9537 9578 9582
refl 9532
law 9584
subst 9558 9531 9537 9583 9585
subst 9536 9538 9484 9557 9586
refl 9533
law 9588
subst 9535 9532 9484 9587 9589
+ 0 9326
= 9327 9591
+ 9299 9532
refl 9593
law 9594
subst 9592 9299 9336 9409 9595
subst 9335 9533 9485 9590 9596
subst 9335 9485 9339 9530 9597
subst 9335 9339 9340 9482 9598
subst 9329 110 20 9334 9599
subst 9319 7378 124 9324 9600
mp 9314 9315 9601
intro 9602
mp 9310 690 9603
intro 9604
gen 9605
mp 113 690 9606
intro 9607
dne 9608
mp 9304 690 9609
intro 9610
gen 9611
mp 128 690 9612
intro 9613
dne 9614
intro 9615
intro 9616
gen 9617
gen 9618
gen 9619
gen 9620
mp 155 9298 9621
intro 9622
= 5208 130
imp 9624 86
all 9625
imp 9626 86
= 5222 4859
imp 9628 86
all 9629
imp 9630 86
+ 4859 11
= 9632 130
spec 9629 11 690
+ 5221 21
= 9635 8744
= 9635 2747
= 9635 0
+ 109 241
+ 8 9639
+ 0 9640
+ 7378 110
+ 2746 1438
= 0 9643
= 9643 0
+ 9344 8744
+ 9346 9262
= 9647 0
+ 0 9639
+ 8 9649
spec 35 9639 9237
+ 241 8744
+ 8 9652
+ 240 9262
+ 20 9654
= 9655 28
= 9654 0
+ 0 4859
+ 8 5221
= 9659 11
spec 9474 109 9475
refl 9658
law 9662
subst 9660 4859 9639 9661 9663
+ 6229 11
+ 8 7580
= 9665 9666
all 9667
spec 37 241 690
spec 9668 0 9669
spec 8652 109 9670
subst 9657 9658 9649 9664 9671
refl 9653
law 9673
subst 9656 9652 9649 9672 9674
+ 9346 0
+ 20 2741
= 9676 9677
spec 9248 241 9249
spec 9678 8744 9679
subst 9648 9653 9650 9675 9680
subst 9648 9650 9641 9651 9681
+ 9344 110
+ 9346 1438
= 9684 9676
refl 9683
law 9686
subst 9685 110 8744 8816 9687
+ 0 1438
= 9643 9689
refl 9642
law 9691
subst 9690 7378 9344 9476 9692
subst 9645 9683 9646 9688 9693
subst 9645 9646 9641 9682 9694
subst 9644 9642 9641 9695 9692
+ 9639 16
+ 124 240
+ 9698 7297
= 9699 0
+ 0 9344
+ 109 9701
+ 8 9346
+ 124 9703
= 9704 0
+ 109 9344
+ 0 9706
+ 124 9346
+ 8 9708
= 9709 11
+ 124 28
= 9711 9245
spec 8826 8 8827
spec 9712 241 9713
refl 9707
law 9715
subst 9710 9706 9640 9714 9716
+ 124 11
= 9718 9272
spec 8826 0 8827
spec 9719 9344 9720
subst 9705 9707 9641 9717 9721
+ 241 16
+ 109 9723
+ 240 7297
+ 124 9725
= 9726 125
= 9725 0
+ 0 7378
+ 8 2746
= 9730 11
refl 9729
law 9732
subst 9731 7378 9344 9476 9733
spec 8652 8 9670
subst 9728 9729 9701 9734 9735
refl 9724
law 9737
subst 9727 9723 9701 9736 9738
+ 9698 0
+ 124 2741
= 9740 9741
= 7379 8823
all 9743
spec 26 109 690
spec 9744 241 9745
spec 9742 16 9746
subst 9700 9724 9702 9739 9747
subst 9700 9702 9641 9722 9748
+ 9639 11
+ 9698 21
= 9751 9740
refl 9750
law 9753
subst 9752 11 16 7331 9754
+ 0 21
= 9635 9756
refl 9632
law 9758
subst 9757 4859 9639 9661 9759
subst 9638 9750 9697 9755 9760
subst 9638 9697 9641 9749 9761
subst 9638 9641 9642 9696 9762
subst 9637 110 20 9334 9763
subst 9636 7378 124 9324 9764
mp 9633 9634 9765
intro 9766
mp 9631 690 9767
intro 9768
gen 9769
mp 113 690 9770
intro 9771
dne 9772
mp 9627 690 9773
intro 9774
gen 9775
mp 128 690 9776
intro 9777
dne 9778
intro 9779
intro 9780
gen 9781
gen 9782
gen 9783
gen 9784
mp 142 9623 9785
intro 9786
= 125 20
imp 9788 86
all 9789
imp 9790 86
= 9718 20
spec 7930 11 690
+ 241 21
= 9794 0
= 9794 16
= 0 1885
refl 1438
law 9798
subst 9797 1438 109 690 9799
refl 109
law 9801
subst 5837 109 1438 9800 9802
+ 0 9262
+ 1885 8
= 0 9805
= 9805 0
+ 20 241
+ 9808 8
= 9809 0
+ 8 7442
spec 35 124 9237
+ 20 7378
= 9813 28
spec 8554 0 8555
refl 9272
law 9816
subst 9814 125 7442 9815 9817
+ 9808 0
+ 20 2728
= 9819 9820
spec 9248 124 9249
spec 9821 0 9822
subst 9810 9272 9811 9818 9823
subst 9810 9811 9804 9812 9824
= 9805 16
spec 8554 8 8555
refl 7368
law 9828
subst 9826 1438 9262 9827 9829
subst 9807 9271 9804 9825 9830
subst 9806 7368 9804 9831 9829
+ 124 16
+ 241 7297
= 9834 0
+ 8 1885
= 9836 11
refl 9689
law 9838
subst 9837 1438 9262 9827 9839
spec 8653 0 8654
spec 8825 8 9841
subst 9835 9689 9804 9840 9842
= 9794 2728
refl 9718
law 9845
subst 9844 11 16 7331 9846
subst 9795 9833 9804 9843 9847
subst 9795 9804 7368 9832 9848
subst 9796 1438 109 9803 9849
subst 9795 110 20 9334 9850
mp 9792 9793 9851
intro 9852
mp 7932 690 9853
intro 9854
gen 9855
mp 113 690 9856
intro 9857
dne 9858
mp 9791 690 9859
intro 9860
gen 9861
mp 113 690 9862
intro 9863
dne 9864
intro 9865
intro 9866
gen 9867
gen 9868
gen 9869
mp 123 9787 9870
intro 9871
spec 103 1 690
subst 1288 8 0 690 1129
mp 3503 9873 9874
intro 9875
intro 9876
gen 9877
gen 9878
mp 108 9872 9879
intro 9880
spec 97 0 690
mp 6 9882 6406
intro 9883
gen 9884
mp 100 9881 9885
intro 9886
spec 92 1 690
mp 3 9888 1089
intro 9889
gen 9890
mp 95 9887 9891
intro 9892
* 0 1
= 9894 1
spec 87 1 690
mul0 0
law 9897
mp 9895 9896 9898
intro 9899
gen 9900
mp 90 9893 9901
intro 9902
* 222 8
= 9904 0
* 0 21
* 8 222
= 9907 0
+ 6266 67
+ 9311 9352
= 9910 0
+ 73 67
+ 145 9352
= 9913 6112
spec 69 0 690
spec 68 8 9915
refl 9912
law 9917
subst 9914 67 62 9916 9918
+ 0 9352
= 9910 9920
spec 68 20 9915
refl 9909
law 9923
subst 9921 6266 73 9922 9924
subst 9911 9912 80 9919 9925
* 8 110
+ 9311 62
= 9927 9928
spec 77 0 690
spec 76 20 9930
spec 9929 8 9931
subst 9908 9909 80 9926 9932
* 222 0
* 0 222
= 9934 9935
spec 69 21 690
spec 9936 0 9937
subst 9905 9906 80 9933 9938
gen 9939
gen 9940
gen 9941
mp 84 9903 9942
intro 9943
* 20 5386
* 20 190
+ 72 9946
= 9945 9947
imp 75 9948
all 9949
* 8 2
+ 62 6066
= 9951 9952
ind 75
* 20 707
= 9955 0
= 72 0
+ 62 1
+ 72 1
= 9959 445
= 0 5864
refl 6066
law 9962
subst 9961 6066 1 6074 9963
refl 9958
law 9965
subst 9960 1 6066 9964 9966
= 0 9959
add0 62
law 9969
subst 9968 9958 62 9970 9966
subst 9957 9958 9952 9967 9971
= 9955 73
refl 9951
law 9974
subst 9973 2 0 1089 9975
subst 9956 62 9952 9972 9976
mp 9953 9954 9977
* 109 1573
= 9979 0
* 20 12
* 109 4511
= 9982 0
+ 71 20
* 109 21
+ 9985 109
= 9986 0
+ 74 20
+ 465 145
+ 9989 109
= 9990 0
+ 73 20
+ 72 9992
+ 145 109
+ 465 9994
= 9995 466
* 109 9
= 0 9997
mulS 20 0
law 9999
refl 9946
law 10001
subst 9998 9946 9992 10000 10002
refl 9993
law 10004
subst 9996 9992 9946 10003 10005
+ 9989 0
+ 465 6112
= 10007 10008
+ 6460 0
+ 300 11
= 10010 10011
all 10012
spec 26 72 690
spec 10013 73 10014
spec 10009 20 10015
subst 9991 9993 9947 10006 10016
= 9986 8744
refl 9984
law 10019
subst 10018 71 74 690 10020
subst 9987 9988 9947 10017 10021
mulS 20 11
law 10023
subst 9983 9984 9947 10022 10024
= 9979 338
addS 8 0
law 10027
refl 9945
law 10029
subst 10026 5386 12 10028 10030
subst 9980 9981 9947 10025 10031
intro 10032
gen 10033
mp 9950 9978 10034
gen 10035
gen 10036
mp 78 9944 10037
intro 10038
* 8 190
* 190 8
= 10040 10041
imp 68 10042
all 10043
= 9894 51
ind 68
= 6066 0
= 0 767
refl 51
law 10049
subst 10048 51 1 1141 10050
subst 10047 1 51 10051 9898
mp 10045 10046 10052
* 20 9
= 10054 0
+ 62 8
+ 72 20
= 10057 0
+ 67 8
* 9 20
= 0 10060
spec 65 0 690
spec 64 8 10062
refl 10041
law 10064
subst 10061 10041 10059 10063 10065
= 10057 45
refl 10056
law 10068
subst 10067 62 67 690 10069
subst 10058 10059 10041 10066 10070
mulS 8 0
law 10072
subst 10055 10056 10041 10071 10073
intro 10074
gen 10075
mp 10044 10053 10076
gen 10077
mp 70 10039 10078
intro 10079
* 9 190
+ 10040 190
= 10081 10082
imp 64 10083
all 10084
+ 9894 1
= 6955 10086
ind 64
= 6959 0
= 0 6067
add0 9894
law 10091
refl 10086
law 10093
subst 10090 10086 9894 10092 10094
= 0 6066
refl 9894
law 10097
subst 10096 9894 1 9898 10098
subst 1380 9894 10086 10095 10099
subst 10089 1 10086 10100 6963
mp 10087 10088 10101
* 165 9
= 10103 0
+ 7965 165
= 10105 0
+ 63 9
+ 72 8
+ 10108 165
= 10109 0
+ 63 8
s 10111
+ 10108 20
s 10113
= 10114 0
+ 10056 0
s 10116
+ 10057 8
s 10118
= 10119 0
+ 10056 190
+ 10057 9
= 10122 9029
= 0 10054
refl 10040
law 10125
subst 10124 10040 10056 10073 10126
refl 10121
law 10128
subst 10123 10056 10040 10127 10129
= 0 10122
addS 10056 0
law 10132
subst 10131 10121 10117 10133 10129
subst 10120 10121 10082 10130 10134
= 10114 190
+ 10108 0
+ 445 8
= 10137 10138
+ 6397 0
+ 466 8
= 10140 10141
all 10142
spec 32 62 690
spec 10143 0 10144
spec 10139 8 10145
refl 10112
law 10147
subst 10136 10111 10116 10146 10148
subst 10115 10117 10082 10135 10149
addS 63 8
law 10151
subst 10110 10112 10082 10150 10152
= 10105 9033
subst 10154 61 63 690 7095
subst 10106 10107 10082 10153 10155
mulS 9 0
law 10157
subst 10104 7093 10082 10156 10158
intro 10159
gen 10160
mp 10085 10102 10161
gen 10162
mp 66 10080 10163
intro 10164
* 54 190
= 10166 190
imp 59 10167
all 10168
* 54 1
= 10170 1
ind 59
mul0 54
law 10173
mp 10171 10172 10174
* 54 9
= 10176 0
= 763 0
s 864
s 770
= 10180 0
s 58
s 762
= 10183 190
refl 10182
law 10185
subst 10184 58 0 690 10186
= 10180 190
add0 58
law 10189
refl 10179
law 10191
subst 10188 864 58 10190 10192
subst 10181 10182 190 10187 10193
addS 58 1
law 10195
subst 10178 10179 190 10194 10196
mulS 54 0
law 10198
subst 10177 866 190 10197 10199
intro 10200
gen 10201
mp 10169 10175 10202
mp 60 10165 10203
intro 10204
= 5967 0
+ 9894 0
+ 6066 8
= 10208 0
= 10208 16
refl 10207
law 10211
subst 10210 9894 1 9898 10212
subst 10209 5 0 6406 10213
mulS 0 1
law 10215
subst 10206 10207 0 10214 10216
gen 10217
mp 57 10205 10218
intro 10219
* 1 190
= 10221 1
imp 52 10222
all 10223
* 1 1
= 10225 1
ind 52
mul0 1
law 10228
mp 10226 10227 10229
* 1 9
= 10231 0
= 951 0
add0 51
law 10234
subst 10233 51 1 690 10235
mulS 1 0
law 10237
subst 10232 1002 1 10236 10238
intro 10239
gen 10240
mp 10224 10230 10241
mp 53 10220 10242
intro 10243
= 110 28
imp 10245 7725
= 125 11
imp 10247 1389
all 10248
spec 43 20 690
spec 10249 8 10250
spec 10246 0 10251
= 9122 0
spec 17 8 8723
subst 10253 16 11 10254 690
subst 4871 45 11 10255 9165
mp 39 10252 10256
intro 10257
gen 10258
gen 10259
gen 10260
mp 50 10244 10261
intro 10262
= 558 5386
imp 10264 40
imp 41 10265
all 10266
= 707 2
imp 10268 101
ind 41
subst 1288 2 0 1089 690
subst 221 707 0 10271 9043
intro 10272
mp 10269 10270 10273
= 9117 12
inj 28 11
law 10276
subst 2927 5386 12 10028 690
= 0 2782
addS 20 0
law 10280
refl 558
law 10282
subst 10279 558 9117 10281 10283
subst 9120 558 12 10278 10284
mp 10275 10277 10285
mp 39 690 10286
intro 10287
intro 10288
gen 10289
mp 10267 10274 10290
gen 10291
gen 10292
mp 44 10263 10293
intro 10294
+ 109 21
= 10296 0
+ 222 8
= 10298 0
+ 7297 0
+ 7432 0
+ 20 110
= 10301 10302
spec 9248 20 9249
spec 10303 0 10304
= 10298 16
spec 9133 8 9134
refl 22
law 10308
subst 10306 21 7297 10307 10309
subst 10299 10300 34 10305 10310
= 0 10298
+ 222 0
+ 109 28
= 10313 10314
= 7368 9718
all 10316
spec 26 20 690
spec 10317 8 10318
spec 10315 0 10319
subst 10312 22 23 10320 10309
subst 10297 22 34 10311 10321
gen 10322
gen 10323
gen 10324
mp 38 10295 10325
intro 10326
+ 20 16
+ 132 20
= 0 10329
spec 10317 0 10318
spec 9247 8 10331
refl 29
law 10333
subst 10330 29 10328 10332 10334
= 10296 110
refl 23
law 10337
subst 10336 11 16 7331 10338
subst 10297 10328 29 10335 10339
subst 10299 23 29 10340 10320
gen 10341
gen 10342
gen 10343
mp 33 10327 10344
intro 10345
+ 21 190
+ 20 5386
= 10347 10348
imp 24 10349
all 10350
+ 11 1
+ 8 2
= 10352 10353
ind 24
+ 21 1
= 10356 0
= 21 28
= 0 707
refl 2
law 10360
subst 10359 2 0 1089 10361
refl 11
law 10363
subst 10358 0 2 10362 10364
add0 11
law 10366
subst 10357 11 10353 10365 10367
mp 10354 10355 10368
+ 222 9
= 10370 0
s 22
s 10298
= 10373 0
s 23
s 10296
= 10376 0
+ 20 12
+ 109 4511
= 10379 110
= 0 1573
subst 10381 5386 12 10028 9091
refl 10378
law 10383
subst 10380 12 5386 10382 10384
= 0 10379
addS 20 11
law 10387
subst 10386 10378 10375 10388 10384
subst 10377 10378 10348 10385 10389
= 10373 190
refl 10372
law 10392
subst 10391 22 23 690 10393
subst 10374 10375 10348 10390 10394
addS 21 0
law 10396
subst 10371 10372 10348 10395 10397
intro 10398
gen 10399
mp 10351 10369 10400
gen 10401
gen 10402
mp 27 10346 10403
intro 10404
= 5386 752
imp 17 10406
all 10407
= 2 5
ind 17
= 0 1122
refl 5
law 10412
subst 10411 5 0 6406 10413
subst 3503 0 5 10414 1089
mp 10409 10410 10415
s 16
spec 14 0 690
spec 13 8 10418
subst 765 752 10417 10419 1151
= 4511 190
refl 12
law 10422
subst 10421 11 16 690 10423
subst 4665 10417 752 10420 10424
subst 5600 12 752 10425 10028
intro 10426
gen 10427
mp 10408 10416 10428
gen 10429
mp 19 10405 10430
intro 10431
+ 9 190
= 10433 5421
imp 13 10434
all 10435
+ 190 1
= 10437 3395
ind 13
+ 9 1
= 10440 0
subst 8982 0 2 10362 9004
add0 190
law 10443
subst 10441 190 3395 10442 10444
mp 10438 10439 10445
+ 165 9
= 10447 0
s 12
s 4511
= 10450 190
refl 10449
law 10452
subst 10451 12 5386 10382 10453
= 4119 190
refl 4171
law 10456
subst 10455 10 12 690 10457
subst 4369 10449 5421 10454 10458
addS 9 0
law 10460
subst 10448 4171 5421 10459 10461
intro 10462
gen 10463
mp 10436 10446 10464
gen 10465
mp 15 10432 10466
intro 10467
+ 1 190
= 10469 190
imp 6 10470
all 10471
ind 6
mp 1001 10473 1095
+ 1 9
= 10475 0
s 5
s 1122
= 10478 190
refl 10477
law 10480
subst 10479 5 0 690 10481
addS 1 0
law 10483
subst 10476 10477 190 10482 10484
intro 10485
gen 10486
mp 10472 10474 10487
mp 7 10468 10488
intro 10489
gen 1089
mp 4 10490 10491"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 5 result3 bodyOk))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → False) → ((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → False) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (n1 = n2))))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (n0 = (Nat.succ 0))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ n0)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n2) = n1) → ((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + (Nat.succ n2)) = n1) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + (Nat.succ n2)) = n1) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → (n2 = n1)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((n0 * n3) + n2) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = n1)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((n0 = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((n0 * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (n1 = 0))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((n0 = 0) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((n0 * n2) + n1) = 0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = 0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + (n0 * n2)) = (0 + (n0 * n3))) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False)) → ((((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + (n0 * n2)) = (0 + (n0 * n3))) → False)) → False) → False)) → False)) → False)) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n2 + (n1 * n3)) = (n0 + (n1 * n4))) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = n0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → False) → (∃ n2 : Nat, ((n1 + n2) = n0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, ((n0 + n2) = n1)) → False) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → (n1 = n2))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0)))) → ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (n0 = (Nat.succ 0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0))) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n2) = n1) → (∃ n3 : Nat, ((n2 + n3) = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + (Nat.succ n2)) = n1) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + (Nat.succ n2)) = n1) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = 0) → (n2 = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((n0 * n3) + n2) = n1))))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) ∧ (∃ n2 : Nat, (((n0 * n2) + n1) = n0))))) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (n1 = 0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 = 0) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) ∧ (∃ n2 : Nat, (((n0 * n2) + n1) = 0))))) → (n1 = 0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (∃ n3 : Nat, ((n1 + (n0 * n2)) = (0 + (n0 * n3))))) → (∃ n2 : Nat, ((n0 * n2) = n1))) ∧ ((∃ n2 : Nat, ((n0 * n2) = n1)) → (∃ n2 : Nat, (∃ n3 : Nat, ((n1 + (n0 * n2)) = (0 + (n0 * n3))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → (∃ n3 : Nat, (∃ n4 : Nat, ((n2 + (n1 * n3)) = (n0 + (n1 * n4))))))))))))))))))))))))) :=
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
