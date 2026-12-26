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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n1
s 0
v n0
+ 1 2
z
s 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
= 2 4
imp 12 8
= 2 5
imp 13 14
imp 11 15
all 16
= 4 5
imp 18 8
s 2
= 20 4
imp 21 8
all 22
v n2
+ 24 2
= 25 0
imp 26 8
all 27
imp 28 8
= 0 4
imp 30 8
imp 31 13
imp 29 32
all 33
all 34
= 4 4
+ 5 2
= 37 5
imp 38 8
all 39
imp 40 8
imp 41 8
imp 36 42
imp 43 8
imp 44 8
imp 35 45
imp 46 8
imp 47 8
imp 23 48
imp 49 8
imp 50 8
imp 19 51
imp 52 8
imp 53 8
imp 17 54
imp 55 8"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
v n0
+ 0 1
= 2 1
all 3
v n1
s 5
+ 6 1
+ 5 1
s 8
= 7 9
all 10
all 11
+ 1 5
= 8 13
all 14
all 15
v n2
+ 17 5
+ 18 1
+ 17 8
= 19 20
all 21
all 22
all 23
+ 17 1
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
= 2 5
bot
imp 43 44
all 45
imp 46 44
all 47
= 5 1
= 25 5
imp 50 44
all 51
imp 52 44
imp 49 53
all 54
all 55
v n3
+ 57 1
= 58 17
imp 59 44
all 60
imp 61 44
= 58 5
imp 63 44
all 64
imp 65 44
imp 53 66
imp 62 67
all 68
all 69
all 70
+ 57 5
+ 72 1
= 73 18
imp 74 44
all 75
imp 76 44
imp 77 62
all 78
all 79
all 80
s 17
+ 82 1
= 83 6
imp 84 44
all 85
imp 86 44
imp 53 87
all 88
all 89
= 7 5
imp 91 44
all 92
imp 93 44
imp 94 44
all 95
= 83 5
imp 97 44
all 98
imp 99 44
imp 49 44
imp 100 101
all 102
all 103
= 1 0
imp 105 44
s 1
= 5 107
imp 108 44
all 109
imp 110 44
imp 106 111
all 112
imp 101 100
imp 53 114
all 115
all 116
= 8 17
imp 118 44
all 119
imp 120 44
imp 121 49
imp 53 122
all 123
all 124
imp 87 53
all 126
all 127
s 0
+ 129 1
= 130 6
imp 131 44
all 132
imp 133 44
all 134
= 8 0
imp 136 44
all 137
imp 138 44
imp 139 105
all 140
= 0 129
imp 142 44
= 107 0
imp 144 44
all 145
= 5 0
imp 147 44
imp 148 106
imp 53 149
all 150
all 151
= 0 0
= 130 129
imp 154 44
all 155
imp 156 44
imp 157 44
imp 153 158
imp 159 44
imp 160 44
imp 152 161
imp 162 44
imp 163 44
imp 146 164
imp 165 44
imp 166 44
imp 143 167
imp 168 44
s 129
= 7 170
imp 171 44
all 172
imp 173 44
= 1 129
imp 106 175
imp 174 176
all 177
hyp
= 130 5
imp 180 44
all 181
imp 182 44
= 8 129
imp 184 44
all 185
imp 186 44
spec 124 1 179
spec 123 129 188
spec 127 1 179
spec 126 129 190
mp 174 191 179
mp 187 189 192
= 0 1
imp 194 44
imp 195 183
imp 47 196
spec 116 0 179
spec 197 1 198
spec 47 1 179
mp 47 199 200
refl 0
law 202
subst 105 0 1 179 203
mp 105 179 204
intro 205
mp 195 201 206
mp 183 193 207
intro 208
intro 209
gen 210
mp 178 179 211
imp 183 195
spec 103 0 179
spec 213 129 214
spec 134 0 179
mp 157 215 216
mp 143 179 217
= 0 107
spec 213 107 214
spec 134 1 179
mp 134 220 221
= 1 6
refl 107
law 224
subst 223 107 0 179 225
mp 219 222 226
intro 227
gen 228
mp 146 179 229
= 25 0
imp 231 44
all 232
imp 233 44
spec 140 5 179
subst 66 1 0 179 179
mp 234 235 236
mp 147 179 237
intro 238
intro 239
intro 240
gen 241
gen 242
mp 152 179 243
mp 153 179 203
mp 157 245 216
intro 246
mp 160 244 247
intro 248
mp 163 230 249
intro 250
mp 166 218 251
intro 252
mp 169 212 253
intro 254
intro 255
spec 123 0 188
mp 139 257 179
mp 47 258 200
intro 259
gen 260
mp 141 256 261
intro 262
imp 47 134
spec 89 0 179
spec 264 1 265
mp 47 266 200
gen 267
mp 135 263 268
intro 269
+ 17 129
+ 271 1
+ 5 129
= 272 273
imp 274 44
all 275
imp 276 44
v n4
+ 278 5
+ 279 1
= 280 18
imp 281 44
all 282
imp 283 44
+ 278 1
= 285 17
imp 286 44
all 287
imp 288 44
imp 284 289
all 290
spec 80 5 179
spec 291 1 292
spec 78 129 293
= 83 273
imp 295 44
all 296
imp 297 44
= 272 82
imp 299 44
all 300
imp 301 44
+ 57 129
+ 303 1
s 57
= 304 305
imp 306 44
all 307
imp 308 44
+ 305 1
= 310 5
imp 311 44
all 312
imp 313 44
= 304 5
imp 315 44
all 316
imp 317 44
imp 314 318
imp 309 319
+ 1 129
+ 278 129
+ 322 1
= 323 17
imp 324 44
all 325
imp 326 44
= 323 5
imp 328 44
all 329
imp 330 44
imp 53 331
imp 327 332
all 333
spec 70 273 179
spec 334 6 335
spec 320 321 336
= 273 6
= 271 1
imp 339 318
spec 55 273 179
spec 340 6 341
+ 129 5
= 1 82
= 82 1
= 25 37
spec 15 5 179
spec 346 129 347
= 1 271
+ 5 0
s 350
+ 17 0
s 352
= 353 107
add0 5
law 355
refl 351
law 357
subst 354 350 5 356 358
addS 5 0
law 360
subst 339 351 6 359 361
refl 273
law 363
subst 349 273 6 362 364
subst 345 273 343 348 365
refl 6
law 367
subst 344 6 343 366 368
subst 339 343 6 369 348
mp 338 342 370
mp 302 337 371
= 7 273
imp 373 44
all 374
imp 375 44
= 310 82
imp 377 44
all 378
imp 379 44
imp 100 314
imp 380 381
s 278
+ 383 1
= 384 17
imp 385 44
all 386
imp 387 44
= 384 5
imp 389 44
all 390
imp 391 44
imp 53 392
imp 388 393
all 394
spec 70 6 179
spec 395 107 396
spec 382 321 397
mp 87 398 179
= 107 321
= 6 1
imp 401 100
spec 55 107 179
spec 402 321 403
= 1 273
spec 15 1 179
spec 14 129 406
refl 321
law 408
subst 405 321 130 407 409
= 273 1
+ 1 0
s 412
= 351 107
add0 1
law 415
refl 413
law 417
subst 414 412 1 416 418
addS 1 0
law 420
subst 411 413 107 419 421
subst 405 321 107 422 409
subst 401 321 130 407 423
subst 401 130 321 410 424
mp 400 404 425
mp 376 399 426
mp 298 372 427
mp 277 294 428
intro 429
gen 430
gen 431
mp 128 270 432
intro 433
= 83 17
imp 435 44
all 436
imp 437 44
spec 95 5 179
= 310 17
imp 440 44
all 441
imp 442 44
imp 53 314
imp 443 444
spec 395 1 396
spec 445 5 446
= 17 1
imp 448 44
imp 449 314
imp 66 450
spec 116 5 179
spec 451 1 452
mp 53 453 179
mp 101 454 179
mp 100 447 455
mp 121 456 179
mp 438 439 457
intro 458
dne 459
intro 460
intro 461
gen 462
gen 463
mp 125 434 464
intro 465
spec 112 1 179
mp 106 467 179
= 384 57
imp 469 44
all 470
imp 471 44
spec 470 1 179
+ 383 5
= 474 1
= 1 57
+ 278 17
= 1 477
refl 72
law 479
subst 478 72 17 179 480
refl 17
law 482
subst 476 17 72 481 483
= 474 285
= 1 17
refl 5
law 487
subst 486 5 107 179 488
+ 1 57
+ 129 490
+ 57 107
+ 278 6
= 1 493
= 493 1
+ 57 130
+ 278 343
= 497 1
+ 129 58
+ 129 279
= 500 130
+ 1 278
= 285 502
spec 15 57 179
spec 503 1 504
refl 499
law 506
subst 501 58 490 505 507
+ 278 130
+ 129 285
= 509 510
v n5
+ 512 8
+ 512 1
+ 5 514
= 513 515
all 516
spec 29 57 179
spec 517 129 518
spec 511 1 519
subst 498 499 491 508 520
= 493 285
refl 492
law 523
subst 522 107 130 424 524
subst 495 496 491 521 525
subst 494 492 491 526 524
+ 129 57
+ 528 1
+ 129 278
+ 530 5
= 531 1
+ 530 1
= 533 510
+ 343 1
+ 129 8
= 535 536
all 537
spec 23 129 179
spec 538 57 539
spec 534 1 540
subst 532 499 491 508 541
= 474 13
= 383 1
spec 503 129 504
= 1 322
= 322 1
+ 57 0
s 548
+ 278 0
s 550
= 551 107
add0 57
law 553
refl 549
law 555
subst 552 548 57 554 556
addS 57 0
law 558
subst 547 549 305 557 559
refl 303
law 561
subst 546 303 305 560 562
subst 544 303 528 545 563
refl 310
law 565
subst 543 305 528 564 566
subst 475 529 491 542 567
subst 475 491 492 527 568
subst 485 107 5 489 569
subst 475 72 17 484 570
mp 440 473 571
intro 572
mp 472 179 573
intro 574
gen 575
mp 110 468 576
intro 577
dne 578
mp 443 179 579
intro 580
= 57 1
= 57 58
= 1 5
refl 1
law 585
subst 584 1 0 179 586
= 1 548
add0 17
law 589
refl 352
law 591
subst 588 352 17 590 592
subst 583 0 1 587 593
subst 582 25 5 179 594
mp 32 179 595
intro 596
dne 597
mp 443 179 598
intro 599
mp 106 581 600
intro 601
dne 602
mp 443 179 603
intro 604
gen 605
mp 52 179 606
intro 607
dne 608
intro 609
intro 610
gen 611
gen 612
mp 117 466 613
intro 614
= 6 107
imp 616 44
all 617
imp 618 44
imp 145 619
imp 112 620
all 621
imp 153 44
imp 219 44
all 624
imp 625 44
imp 623 626
ind 112
intro 245
dne 629
intro 630
mp 627 628 631
= 107 107
spec 617 1 179
mp 633 634 225
intro 635
intro 636
intro 637
gen 638
mp 622 632 639
mp 113 615 640
intro 641
mp 100 447 179
spec 55 1 179
spec 54 5 644
subst 486 5 1 179 488
mp 584 645 646
mp 121 643 647
mp 438 439 648
intro 649
intro 650
gen 651
gen 652
mp 104 642 653
intro 654
nz 1
law 656
+ 5 107
= 658 350
+ 1 6
= 660 412
= 6 0
imp 661 662
+ 1 82
= 664 13
= 82 5
imp 665 666
all 667
spec 41 107 179
spec 668 0 669
spec 663 5 670
+ 17 6
= 672 1
+ 82 5
= 674 1
= 1 352
refl 350
law 677
subst 676 350 5 356 678
subst 675 5 350 679 179
+ 129 13
= 1 674
+ 129 17
+ 683 5
= 684 1
+ 129 18
= 686 130
spec 346 1 347
refl 536
law 689
subst 687 8 13 688 690
+ 683 1
+ 129 25
= 692 693
spec 538 5 539
spec 694 1 695
subst 685 536 681 691 696
= 674 13
refl 7
law 699
subst 698 6 343 366 700
subst 675 535 681 697 701
subst 682 7 681 702 700
+ 5 130
+ 17 343
= 705 1
+ 17 130
= 707 693
+ 57 8
+ 5 58
= 709 710
all 711
spec 29 5 179
spec 712 129 713
spec 708 1 714
subst 706 536 681 691 715
= 672 25
refl 658
law 718
subst 717 107 130 424 719
subst 673 704 681 716 720
subst 673 681 7 703 721
subst 673 7 350 680 722
mp 659 671 723
mp 144 657 724
mp 44 179 725
intro 726
gen 727
mp 93 179 728
intro 729
dne 730
intro 731
gen 732
mp 96 655 733
intro 734
spec 378 1 179
+ 305 5
= 737 107
= 1 72
refl 25
law 740
subst 739 25 5 179 741
subst 486 5 25 742 488
= 737 1
+ 129 37
s 25
s 72
= 1 747
= 747 1
+ 37 129
+ 5 57
+ 751 129
= 752 1
+ 1 683
= 704 536
spec 29 1 179
spec 28 129 756
spec 755 17 757
+ 1 271
+ 5 303
= 760 8
= 58 490
spec 15 17 179
spec 762 129 763
refl 759
law 765
subst 761 271 683 764 766
+ 751 1
= 768 710
spec 23 1 179
spec 22 17 770
spec 769 129 771
subst 753 759 754 767 772
subst 753 754 745 758 773
s 37
= 1 752
+ 37 0
s 777
+ 751 0
s 779
= 780 107
add0 37
law 782
refl 778
law 784
subst 781 777 37 783 785
addS 37 0
law 787
subst 753 778 775 786 788
refl 750
law 790
subst 776 750 775 789 791
= 747 107
spec 762 1 763
refl 746
law 795
subst 793 25 37 794 796
subst 749 775 750 792 797
subst 749 750 745 774 798
subst 748 746 745 799 796
+ 528 5
= 801 1
+ 129 72
= 803 130
refl 693
law 805
subst 804 25 37 794 806
= 529 499
spec 538 17 539
spec 808 1 809
subst 802 693 745 807 810
= 737 13
= 305 1
= 1 303
= 303 1
= 549 107
refl 353
law 817
subst 816 352 17 590 818
addS 17 0
law 820
subst 815 353 82 819 821
refl 271
law 823
subst 814 271 82 822 824
subst 813 271 683 764 825
refl 83
law 827
subst 812 82 683 826 828
subst 744 692 745 811 829
subst 744 745 746 800 830
subst 738 25 5 743 831
mp 84 736 832
intro 833
mp 380 179 834
intro 835
gen 836
mp 52 179 837
intro 838
dne 839
intro 840
gen 841
gen 842
mp 90 735 843
intro 844
= 285 57
imp 846 44
all 847
imp 848 44
spec 847 1 179
+ 58 5
= 851 18
= 280 58
= 279 57
imp 853 854
+ 512 17
+ 856 1
= 857 8
= 856 5
imp 858 859
all 860
spec 35 58 179
spec 861 17 862
spec 855 5 863
+ 279 17
= 865 1
+ 1 751
+ 477 5
= 1 868
= 868 1
+ 17 278
+ 871 5
= 872 1
+ 5 490
spec 712 1 713
spec 27 57 875
+ 17 279
= 877 25
refl 710
law 879
subst 878 58 490 505 880
+ 871 1
+ 17 285
= 882 883
= 73 709
all 885
spec 23 5 179
spec 886 57 887
spec 884 1 888
subst 873 710 874 881 889
subst 873 874 867 876 890
= 868 13
spec 503 5 504
refl 73
law 894
subst 892 72 751 893 895
subst 870 768 867 891 896
subst 869 73 867 897 895
+ 490 5
+ 5 278
+ 900 17
= 901 1
+ 1 72
+ 5 477
= 904 8
refl 903
law 906
subst 905 72 751 893 907
+ 900 1
+ 5 285
= 909 910
spec 22 57 770
spec 911 5 912
subst 902 903 867 908 913
= 865 37
refl 851
law 916
subst 915 58 490 505 917
subst 866 899 867 914 918
subst 866 867 73 898 919
subst 866 73 18 179 920
mp 852 864 921
mp 59 850 922
intro 923
mp 849 179 924
intro 925
gen 926
mp 76 179 927
intro 928
dne 929
intro 930
gen 931
gen 932
gen 933
mp 81 845 934
intro 935
= 514 57
imp 937 44
all 938
imp 939 44
+ 278 8
= 941 17
spec 938 8 179
+ 512 18
= 944 1
= 1 279
refl 58
law 947
subst 946 58 17 179 948
subst 476 17 58 949 483
= 944 13
= 1 278
= 1 856
refl 279
law 954
subst 953 279 57 179 955
refl 57
law 957
subst 952 57 279 956 958
+ 1 900
+ 856 5
= 1 961
= 961 1
+ 17 512
+ 964 5
= 965 1
+ 5 502
spec 27 278 875
+ 512 5
+ 17 969
= 970 25
+ 1 512
= 514 972
spec 15 278 179
spec 973 1 974
refl 910
law 976
subst 971 285 502 975 977
+ 964 1
+ 17 514
= 979 980
spec 886 278 887
spec 981 1 982
subst 966 910 967 978 983
subst 966 967 960 968 984
= 961 13
spec 973 5 974
refl 280
law 988
subst 986 279 900 987 989
subst 963 909 960 985 990
subst 962 280 960 991 989
+ 278 13
+ 5 17
+ 512 994
= 995 1
+ 1 279
+ 5 856
= 998 8
refl 997
law 1000
subst 999 279 900 987 1001
v n6
+ 1003 8
+ 1003 1
+ 5 1005
= 1004 1006
all 1007
spec 29 278 179
spec 1008 1 1009
spec 516 5 1010
subst 996 997 960 1002 1011
= 944 514
refl 941
law 1014
subst 1013 8 13 688 1015
subst 945 993 960 1012 1016
subst 945 960 280 992 1017
subst 951 279 57 959 1018
subst 945 58 17 950 1019
mp 942 943 1020
intro 1021
mp 940 179 1022
intro 1023
gen 1024
mp 61 179 1025
intro 1026
dne 1027
mp 289 179 1028
intro 1029
gen 1030
mp 61 179 1031
intro 1032
dne 1033
intro 1034
intro 1035
gen 1036
gen 1037
gen 1038
mp 71 936 1039
intro 1040
= 350 1
spec 51 0 179
= 352 1
subst 1044 5 1 179 356
mp 1042 1043 1045
intro 1046
intro 1047
gen 1048
gen 1049
mp 56 1041 1050
intro 1051
spec 45 1 179
spec 3 1 179
mp 3 1053 1054
intro 1055
gen 1056
mp 48 1052 1057
intro 1058
= 58 25
= 57 17
imp 1060 1061
= 285 8
= 278 5
imp 1063 1064
all 1065
spec 35 17 179
spec 1066 5 1067
spec 1062 1 1068
= 72 1
= 751 1
spec 14 5 406
subst 1071 13 8 1072 179
subst 1070 37 8 1073 794
mp 31 1069 1074
intro 1075
gen 1076
gen 1077
gen 1078
mp 42 1059 1079
intro 1080
+ 17 107
= 1082 658
imp 1083 32
imp 33 1084
all 1085
= 350 412
imp 1087 49
ind 33
subst 1044 412 1 416 179
subst 448 350 1 1090 679
intro 1091
mp 1088 1089 1092
= 746 9
inj 25 8
law 1095
+ 57 6
= 1097 1
addS 5 1
law 1099
subst 1098 658 9 1100 179
= 1 1097
addS 17 1
law 1103
refl 1082
law 1105
subst 1102 1082 746 1104 1106
subst 749 1082 9 1101 1107
mp 1094 1096 1108
mp 31 179 1109
intro 1110
intro 1111
gen 1112
mp 1086 1093 1113
gen 1114
gen 1115
mp 36 1081 1116
intro 1117
+ 57 18
= 1119 1
+ 57 17
+ 1121 5
= 1122 1
+ 994 1
+ 17 57
+ 1125 1
+ 17 58
= 1126 1127
spec 886 17 887
spec 1128 1 1129
= 1122 13
spec 762 5 763
refl 19
law 1133
subst 1131 18 994 1132 1134
subst 1123 1124 26 1130 1135
= 1 1122
+ 1121 1
+ 57 25
= 1138 1139
= 280 941
all 1141
spec 23 17 179
spec 1142 5 1143
spec 1140 1 1144
subst 1137 19 20 1145 1134
subst 1120 19 26 1136 1146
gen 1147
gen 1148
gen 1149
mp 30 1118 1150
intro 1151
+ 18 107
+ 17 658
= 1153 1154
imp 21 1155
all 1156
+ 8 0
+ 5 412
= 1158 1159
ind 21
+ 18 0
= 1162 1
= 18 25
= 1 350
refl 412
law 1166
subst 1165 412 1 416 1167
refl 8
law 1169
subst 1164 1 412 1168 1170
add0 8
law 1172
subst 1163 8 1159 1171 1173
mp 1160 1161 1174
+ 1121 6
= 1176 1
s 19
s 1122
= 1179 1
s 20
s 1119
= 1182 1
+ 17 9
s 18
+ 57 1185
= 1186 58
= 1 672
subst 1188 658 9 1100 719
refl 1184
law 1190
subst 1187 9 658 1189 1191
= 1 1186
addS 17 8
law 1194
subst 1193 1184 1181 1195 1191
subst 1183 1184 1154 1192 1196
= 1179 107
refl 1178
law 1199
subst 1198 19 20 179 1200
subst 1180 1181 1154 1197 1201
addS 18 1
law 1203
subst 1177 1178 1154 1202 1204
intro 1205
gen 1206
mp 1157 1175 1207
gen 1208
gen 1209
mp 24 1152 1210
intro 1211
+ 107 5
= 658 1213
imp 14 1214
all 1215
= 412 2
ind 14
+ 0 5
= 1 1219
refl 2
law 1221
subst 1220 2 1 1054 1222
subst 1042 1 2 1223 416
mp 1217 1218 1224
= 1185 1
s 13
+ 6 17
= 1 1228
spec 11 1 179
spec 10 5 1230
refl 1213
law 1232
subst 1229 1213 1227 1231 1233
= 1185 107
refl 9
law 1236
subst 1235 8 13 179 1237
subst 1226 1227 1213 1234 1238
subst 673 9 1213 1239 1100
intro 1240
gen 1241
mp 1216 1225 1242
gen 1243
mp 16 1212 1244
intro 1245
+ 6 107
s 658
= 1247 1248
imp 10 1249
all 1250
+ 107 0
= 1252 413
ind 10
+ 6 0
= 1255 1
subst 616 1 412 1168 225
add0 107
law 1258
subst 1256 107 413 1257 1259
mp 1253 1254 1260
+ 82 6
= 1262 1
s 7
s 674
= 1265 1
s 9
s 1185
= 1268 107
refl 1267
law 1270
subst 1269 9 658 1189 1271
= 1265 107
refl 1264
law 1274
subst 1273 7 9 179 1275
subst 1266 1267 1248 1272 1276
addS 6 1
law 1278
subst 1263 1264 1248 1277 1279
intro 1280
gen 1281
mp 1251 1261 1282
gen 1283
mp 12 1246 1284
intro 1285
+ 0 107
= 1287 107
imp 3 1288
all 1289
+ 0 0
= 1291 0
ind 3
add0 0
law 1294
mp 1292 1293 1295
+ 0 6
= 1297 1
s 2
s 1219
= 1300 107
refl 1299
law 1302
subst 1301 2 1 179 1303
addS 0 1
law 1305
subst 1298 1299 107 1304 1306
intro 1307
gen 1308
mp 1290 1296 1309
mp 4 1286 1310"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 = 0) → False) → (n0 = (Nat.succ 0))))) → (((((0 = (Nat.succ 0)) → False) → ((((∀ n0 : Nat, (((Nat.succ n0) = 0) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (((n0 = 0) → False) → ((n1 = 0) → False))))) → ((((0 = 0) → (((∀ n0 : Nat, ((((Nat.succ 0) + n0) = (Nat.succ 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0)))) → (((n0 = 0) → False) → (n0 = (Nat.succ 0))))) ∧ (((0 = (Nat.succ 0)) → False) ∧ ((∀ n0 : Nat, (((Nat.succ n0) = 0) → False)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → (((n0 = 0) → False) → ((n1 = 0) → False))))) ∧ ((0 = 0) ∧ (∃ n0 : Nat, (((Nat.succ 0) + n0) = (Nat.succ 0)))))))) :=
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
