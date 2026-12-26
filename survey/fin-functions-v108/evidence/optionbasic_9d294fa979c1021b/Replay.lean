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
v n3
s 20
+ 21 2
= 22 6
imp 23 8
all 24
imp 25 8
v n2
= 27 4
= 2 0
imp 28 29
= 27 5
imp 31 14
imp 32 8
imp 30 33
imp 34 8
imp 12 28
imp 35 36
imp 26 37
all 38
all 39
all 40
= 0 4
imp 12 42
imp 35 43
imp 26 44
all 45
all 46
all 47
imp 42 12
imp 28 49
imp 35 50
all 51
all 52
all 53
imp 54 8
imp 48 55
imp 56 8
imp 57 8
imp 41 58
imp 59 8
imp 60 8
imp 19 61
imp 62 8
imp 63 8
imp 17 64
imp 65 8"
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
s 129
= 7 136
imp 137 44
all 138
imp 139 44
= 1 129
imp 106 141
imp 140 142
all 143
s 57
+ 145 1
= 146 136
imp 147 44
all 148
imp 149 44
= 17 0
= 1 5
imp 151 152
= 17 129
imp 154 141
imp 155 44
imp 153 156
imp 157 44
imp 105 151
imp 158 159
imp 150 160
all 161
all 162
all 163
= 0 129
imp 165 44
= 5 0
imp 105 167
imp 158 168
imp 150 169
all 170
all 171
all 172
imp 167 105
imp 151 174
imp 158 175
all 176
all 177
all 178
imp 179 44
imp 173 180
imp 181 44
imp 182 44
imp 164 183
imp 184 44
imp 185 44
imp 166 186
imp 187 44
hyp
= 130 5
imp 190 44
all 191
imp 192 44
= 8 129
imp 194 44
all 195
imp 196 44
spec 124 1 189
spec 123 129 198
spec 127 1 189
spec 126 129 200
mp 140 201 189
mp 197 199 202
= 0 1
imp 204 44
imp 205 193
imp 47 206
spec 116 0 189
spec 207 1 208
spec 47 1 189
mp 47 209 210
refl 0
law 212
subst 105 0 1 189 213
mp 105 189 214
intro 215
mp 205 211 216
mp 193 203 217
intro 218
intro 219
gen 220
mp 144 189 221
= 130 129
imp 223 44
all 224
imp 225 44
imp 193 205
spec 103 0 189
spec 227 129 228
spec 134 0 189
mp 226 229 230
mp 166 189 231
imp 151 44
mp 155 189 189
intro 234
intro 235
mp 157 189 236
intro 237
dne 238
spec 143 17 189
mp 150 240 189
mp 233 241 189
mp 154 239 242
refl 1
law 244
subst 152 1 0 189 245
subst 204 1 129 243 246
mp 165 231 247
intro 248
dne 249
mp 151 189 250
intro 251
mp 151 189 189
intro 253
mp 233 252 254
intro 255
dne 256
intro 257
intro 258
intro 259
gen 260
gen 261
gen 262
mp 164 189 263
= 17 1
mp 153 189 189
intro 266
intro 267
mp 157 189 268
intro 269
dne 270
mp 151 271 189
subst 152 1 5 272 245
subst 265 1 0 189 273
intro 274
v n4
s 276
+ 277 1
= 278 136
imp 279 44
all 280
imp 281 44
= 57 0
= 1 17
imp 283 284
= 57 129
imp 286 141
imp 287 44
imp 285 288
imp 289 44
imp 105 283
imp 290 291
imp 282 292
v n5
s 294
+ 295 1
= 296 136
imp 297 44
all 298
imp 299 44
= 276 0
imp 301 152
= 276 129
imp 303 141
imp 304 44
imp 302 305
imp 306 44
imp 105 301
imp 307 308
imp 300 309
all 310
spec 163 17 189
spec 311 5 312
spec 293 1 313
mp 150 314 189
mp 158 315 189
mp 105 316 189
mp 151 275 317
intro 318
intro 319
intro 320
gen 321
gen 322
gen 323
mp 173 189 324
subst 49 5 0 189 272
intro 326
intro 327
intro 328
gen 329
gen 330
gen 331
mp 179 325 332
intro 333
mp 182 264 334
intro 335
mp 185 232 336
intro 337
mp 188 222 338
intro 339
intro 340
mp 164 341 263
intro 342
mp 144 343 221
intro 344
imp 47 134
spec 89 0 189
spec 346 1 347
mp 47 348 210
gen 349
mp 135 345 350
intro 351
+ 17 129
+ 353 1
+ 5 129
= 354 355
imp 356 44
all 357
imp 358 44
+ 276 5
+ 360 1
= 361 18
imp 362 44
all 363
imp 364 44
+ 276 1
= 366 17
imp 367 44
all 368
imp 369 44
imp 365 370
all 371
spec 80 5 189
spec 372 1 373
spec 78 129 374
= 83 355
imp 376 44
all 377
imp 378 44
= 354 82
imp 380 44
all 381
imp 382 44
+ 57 129
+ 384 1
= 385 145
imp 386 44
all 387
imp 388 44
= 146 5
imp 390 44
all 391
imp 392 44
= 385 5
imp 394 44
all 395
imp 396 44
imp 393 397
imp 389 398
+ 1 129
+ 276 129
+ 401 1
= 402 17
imp 403 44
all 404
imp 405 44
= 402 5
imp 407 44
all 408
imp 409 44
imp 53 410
imp 406 411
all 412
spec 70 355 189
spec 413 6 414
spec 399 400 415
= 355 6
= 353 1
imp 418 397
spec 55 355 189
spec 419 6 420
+ 129 5
= 1 82
= 82 1
= 25 37
spec 15 5 189
spec 425 129 426
= 1 353
+ 5 0
s 429
+ 17 0
s 431
= 432 107
add0 5
law 434
refl 430
law 436
subst 433 429 5 435 437
addS 5 0
law 439
subst 418 430 6 438 440
refl 355
law 442
subst 428 355 6 441 443
subst 424 355 422 427 444
refl 6
law 446
subst 423 6 422 445 447
subst 418 422 6 448 427
mp 417 421 449
mp 383 416 450
= 7 355
imp 452 44
all 453
imp 454 44
= 146 82
imp 456 44
all 457
imp 458 44
imp 100 393
imp 459 460
= 278 17
imp 462 44
all 463
imp 464 44
= 278 5
imp 466 44
all 467
imp 468 44
imp 53 469
imp 465 470
all 471
spec 70 6 189
spec 472 107 473
spec 461 400 474
mp 87 475 189
= 107 400
= 6 1
imp 478 100
spec 55 107 189
spec 479 400 480
= 1 355
spec 15 1 189
spec 14 129 483
refl 400
law 485
subst 482 400 130 484 486
= 355 1
+ 1 0
s 489
= 430 107
add0 1
law 492
refl 490
law 494
subst 491 489 1 493 495
addS 1 0
law 497
subst 488 490 107 496 498
subst 482 400 107 499 486
subst 478 400 130 484 500
subst 478 130 400 487 501
mp 477 481 502
mp 455 476 503
mp 379 451 504
mp 359 375 505
intro 506
gen 507
gen 508
mp 128 352 509
intro 510
= 83 17
imp 512 44
all 513
imp 514 44
spec 95 5 189
= 146 17
imp 517 44
all 518
imp 519 44
imp 53 393
imp 520 521
spec 472 1 473
spec 522 5 523
imp 265 44
imp 525 393
imp 66 526
spec 116 5 189
spec 527 1 528
mp 53 529 189
mp 101 530 189
mp 100 524 531
mp 121 532 189
mp 515 516 533
intro 534
dne 535
intro 536
intro 537
gen 538
gen 539
mp 125 511 540
intro 541
spec 112 1 189
mp 106 543 189
= 278 57
imp 545 44
all 546
imp 547 44
spec 546 1 189
+ 277 5
= 550 1
= 1 57
+ 276 17
= 1 553
refl 72
law 555
subst 554 72 17 189 556
refl 17
law 558
subst 552 17 72 557 559
= 550 366
refl 5
law 562
subst 284 5 107 189 563
+ 1 57
+ 129 565
+ 57 107
+ 276 6
= 1 568
= 568 1
+ 57 130
+ 276 422
= 572 1
+ 129 58
+ 129 360
= 575 130
+ 1 276
= 366 577
spec 15 57 189
spec 578 1 579
refl 574
law 581
subst 576 58 565 580 582
+ 276 130
+ 129 366
= 584 585
+ 294 8
+ 294 1
+ 5 588
= 587 589
all 590
spec 29 57 189
spec 591 129 592
spec 586 1 593
subst 573 574 566 583 594
= 568 366
refl 567
law 597
subst 596 107 130 501 598
subst 570 571 566 595 599
subst 569 567 566 600 598
+ 129 57
+ 602 1
+ 129 276
+ 604 5
= 605 1
+ 604 1
= 607 585
+ 422 1
+ 129 8
= 609 610
all 611
spec 23 129 189
spec 612 57 613
spec 608 1 614
subst 606 574 566 583 615
= 550 13
= 277 1
spec 578 129 579
= 1 401
= 401 1
+ 57 0
s 622
+ 276 0
s 624
= 625 107
add0 57
law 627
refl 623
law 629
subst 626 622 57 628 630
addS 57 0
law 632
subst 621 623 145 631 633
refl 384
law 635
subst 620 384 145 634 636
subst 618 384 602 619 637
refl 146
law 639
subst 617 145 602 638 640
subst 551 603 566 616 641
subst 551 566 567 601 642
subst 561 107 5 564 643
subst 551 72 17 560 644
mp 517 549 645
intro 646
mp 548 189 647
intro 648
gen 649
mp 110 544 650
intro 651
dne 652
mp 520 189 653
intro 654
= 57 1
= 57 58
= 1 622
add0 17
law 659
refl 431
law 661
subst 658 431 17 660 662
subst 657 0 1 246 663
subst 656 25 5 189 664
mp 32 189 665
intro 666
dne 667
mp 520 189 668
intro 669
mp 106 655 670
intro 671
dne 672
mp 520 189 673
intro 674
gen 675
mp 52 189 676
intro 677
dne 678
intro 679
intro 680
gen 681
gen 682
mp 117 542 683
intro 684
= 107 0
imp 686 44
= 6 107
imp 688 44
all 689
imp 690 44
imp 687 691
imp 112 692
all 693
= 0 0
imp 695 44
= 0 107
imp 697 44
all 698
imp 699 44
imp 696 700
ind 112
mp 695 189 213
intro 703
dne 704
intro 705
mp 701 702 706
= 107 107
spec 689 1 189
refl 107
law 710
mp 708 709 711
intro 712
intro 713
intro 714
gen 715
mp 694 707 716
mp 113 685 717
intro 718
mp 100 524 189
spec 55 1 189
spec 54 5 721
subst 284 5 1 189 563
mp 152 722 723
mp 121 720 724
mp 515 516 725
intro 726
intro 727
gen 728
gen 729
mp 104 719 730
intro 731
nz 1
law 733
+ 5 107
= 735 429
+ 1 6
= 737 489
= 6 0
imp 738 739
+ 1 82
= 741 13
= 82 5
imp 742 743
all 744
spec 41 107 189
spec 745 0 746
spec 740 5 747
+ 17 6
= 749 1
+ 82 5
= 751 1
= 1 431
refl 429
law 754
subst 753 429 5 435 755
subst 752 5 429 756 189
+ 129 13
= 1 751
+ 129 17
+ 760 5
= 761 1
+ 129 18
= 763 130
spec 425 1 426
refl 610
law 766
subst 764 8 13 765 767
+ 760 1
+ 129 25
= 769 770
spec 612 5 613
spec 771 1 772
subst 762 610 758 768 773
= 751 13
refl 7
law 776
subst 775 6 422 445 777
subst 752 609 758 774 778
subst 759 7 758 779 777
+ 5 130
+ 17 422
= 782 1
+ 17 130
= 784 770
+ 57 8
+ 5 58
= 786 787
all 788
spec 29 5 189
spec 789 129 790
spec 785 1 791
subst 783 610 758 768 792
= 749 25
refl 735
law 795
subst 794 107 130 501 796
subst 750 781 758 793 797
subst 750 758 7 780 798
subst 750 7 429 757 799
mp 736 748 800
mp 686 734 801
mp 44 189 802
intro 803
gen 804
mp 93 189 805
intro 806
dne 807
intro 808
gen 809
mp 96 732 810
intro 811
spec 457 1 189
+ 145 5
= 814 107
= 1 72
refl 25
law 817
subst 816 25 5 189 818
subst 284 5 25 819 563
= 814 1
+ 129 37
s 25
s 72
= 1 824
= 824 1
+ 37 129
+ 5 57
+ 828 129
= 829 1
+ 1 760
= 781 610
spec 29 1 189
spec 28 129 833
spec 832 17 834
+ 1 353
+ 5 384
= 837 8
= 58 565
spec 15 17 189
spec 839 129 840
refl 836
law 842
subst 838 353 760 841 843
+ 828 1
= 845 787
spec 23 1 189
spec 22 17 847
spec 846 129 848
subst 830 836 831 844 849
subst 830 831 822 835 850
s 37
= 1 829
+ 37 0
s 854
+ 828 0
s 856
= 857 107
add0 37
law 859
refl 855
law 861
subst 858 854 37 860 862
addS 37 0
law 864
subst 830 855 852 863 865
refl 827
law 867
subst 853 827 852 866 868
= 824 107
spec 839 1 840
refl 823
law 872
subst 870 25 37 871 873
subst 826 852 827 869 874
subst 826 827 822 851 875
subst 825 823 822 876 873
+ 602 5
= 878 1
+ 129 72
= 880 130
refl 770
law 882
subst 881 25 37 871 883
= 603 574
spec 612 17 613
spec 885 1 886
subst 879 770 822 884 887
= 814 13
= 145 1
= 1 384
= 384 1
= 623 107
refl 432
law 894
subst 893 431 17 660 895
addS 17 0
law 897
subst 892 432 82 896 898
refl 353
law 900
subst 891 353 82 899 901
subst 890 353 760 841 902
refl 83
law 904
subst 889 82 760 903 905
subst 821 769 822 888 906
subst 821 822 823 877 907
subst 815 25 5 820 908
mp 84 813 909
intro 910
mp 459 189 911
intro 912
gen 913
mp 52 189 914
intro 915
dne 916
intro 917
gen 918
gen 919
mp 90 812 920
intro 921
= 366 57
imp 923 44
all 924
imp 925 44
spec 924 1 189
+ 58 5
= 928 18
= 361 58
= 360 57
imp 930 931
+ 294 17
+ 933 1
= 934 8
= 933 5
imp 935 936
all 937
spec 35 58 189
spec 938 17 939
spec 932 5 940
+ 360 17
= 942 1
+ 1 828
+ 553 5
= 1 945
= 945 1
+ 17 276
+ 948 5
= 949 1
+ 5 565
spec 789 1 790
spec 27 57 952
+ 17 360
= 954 25
refl 787
law 956
subst 955 58 565 580 957
+ 948 1
+ 17 366
= 959 960
= 73 786
all 962
spec 23 5 189
spec 963 57 964
spec 961 1 965
subst 950 787 951 958 966
subst 950 951 944 953 967
= 945 13
spec 578 5 579
refl 73
law 971
subst 969 72 828 970 972
subst 947 845 944 968 973
subst 946 73 944 974 972
+ 565 5
+ 5 276
+ 977 17
= 978 1
+ 1 72
+ 5 553
= 981 8
refl 980
law 983
subst 982 72 828 970 984
+ 977 1
+ 5 366
= 986 987
spec 22 57 847
spec 988 5 989
subst 979 980 944 985 990
= 942 37
refl 928
law 993
subst 992 58 565 580 994
subst 943 976 944 991 995
subst 943 944 73 975 996
subst 943 73 18 189 997
mp 929 941 998
mp 59 927 999
intro 1000
mp 926 189 1001
intro 1002
gen 1003
mp 76 189 1004
intro 1005
dne 1006
intro 1007
gen 1008
gen 1009
gen 1010
mp 81 922 1011
intro 1012
= 588 57
imp 1014 44
all 1015
imp 1016 44
+ 276 8
= 1018 17
spec 1015 8 189
+ 294 18
= 1021 1
= 1 360
refl 58
law 1024
subst 1023 58 17 189 1025
subst 552 17 58 1026 559
= 1021 13
= 1 276
= 1 933
refl 360
law 1031
subst 1030 360 57 189 1032
refl 57
law 1034
subst 1029 57 360 1033 1035
+ 1 977
+ 933 5
= 1 1038
= 1038 1
+ 17 294
+ 1041 5
= 1042 1
+ 5 577
spec 27 276 952
+ 294 5
+ 17 1046
= 1047 25
+ 1 294
= 588 1049
spec 15 276 189
spec 1050 1 1051
refl 987
law 1053
subst 1048 366 577 1052 1054
+ 1041 1
+ 17 588
= 1056 1057
spec 963 276 964
spec 1058 1 1059
subst 1043 987 1044 1055 1060
subst 1043 1044 1037 1045 1061
= 1038 13
spec 1050 5 1051
refl 361
law 1065
subst 1063 360 977 1064 1066
subst 1040 986 1037 1062 1067
subst 1039 361 1037 1068 1066
+ 276 13
+ 5 17
+ 294 1071
= 1072 1
+ 1 360
+ 5 933
= 1075 8
refl 1074
law 1077
subst 1076 360 977 1064 1078
v n6
+ 1080 8
+ 1080 1
+ 5 1082
= 1081 1083
all 1084
spec 29 276 189
spec 1085 1 1086
spec 590 5 1087
subst 1073 1074 1037 1079 1088
= 1021 588
refl 1018
law 1091
subst 1090 8 13 765 1092
subst 1022 1070 1037 1089 1093
subst 1022 1037 361 1069 1094
subst 1028 360 57 1036 1095
subst 1022 58 17 1027 1096
mp 1019 1020 1097
intro 1098
mp 1017 189 1099
intro 1100
gen 1101
mp 61 189 1102
intro 1103
dne 1104
mp 370 189 1105
intro 1106
gen 1107
mp 61 189 1108
intro 1109
dne 1110
intro 1111
intro 1112
gen 1113
gen 1114
gen 1115
mp 71 1013 1116
intro 1117
= 429 1
spec 51 0 189
= 431 1
subst 1121 5 1 189 435
mp 1119 1120 1122
intro 1123
intro 1124
gen 1125
gen 1126
mp 56 1118 1127
intro 1128
spec 45 1 189
spec 3 1 189
mp 3 1130 1131
intro 1132
gen 1133
mp 48 1129 1134
intro 1135
= 58 25
= 57 17
imp 1137 1138
= 366 8
= 276 5
imp 1140 1141
all 1142
spec 35 17 189
spec 1143 5 1144
spec 1139 1 1145
= 72 1
= 828 1
spec 14 5 483
subst 1148 13 8 1149 189
subst 1147 37 8 1150 871
mp 31 1146 1151
intro 1152
gen 1153
gen 1154
gen 1155
mp 42 1136 1156
intro 1157
+ 17 107
= 1159 735
imp 1160 32
imp 33 1161
all 1162
= 429 489
imp 1164 49
ind 33
subst 1121 489 1 493 189
subst 265 429 1 1167 756
intro 1168
mp 1165 1166 1169
= 823 9
inj 25 8
law 1172
+ 57 6
= 1174 1
addS 5 1
law 1176
subst 1175 735 9 1177 189
= 1 1174
addS 17 1
law 1180
refl 1159
law 1182
subst 1179 1159 823 1181 1183
subst 826 1159 9 1178 1184
mp 1171 1173 1185
mp 31 189 1186
intro 1187
intro 1188
gen 1189
mp 1163 1170 1190
gen 1191
gen 1192
mp 36 1158 1193
intro 1194
+ 57 18
= 1196 1
+ 57 17
+ 1198 5
= 1199 1
+ 1071 1
+ 17 57
+ 1202 1
+ 17 58
= 1203 1204
spec 963 17 964
spec 1205 1 1206
= 1199 13
spec 839 5 840
refl 19
law 1210
subst 1208 18 1071 1209 1211
subst 1200 1201 26 1207 1212
= 1 1199
+ 1198 1
+ 57 25
= 1215 1216
= 361 1018
all 1218
spec 23 17 189
spec 1219 5 1220
spec 1217 1 1221
subst 1214 19 20 1222 1211
subst 1197 19 26 1213 1223
gen 1224
gen 1225
gen 1226
mp 30 1195 1227
intro 1228
+ 18 107
+ 17 735
= 1230 1231
imp 21 1232
all 1233
+ 8 0
+ 5 489
= 1235 1236
ind 21
+ 18 0
= 1239 1
= 18 25
= 1 429
refl 489
law 1243
subst 1242 489 1 493 1244
refl 8
law 1246
subst 1241 1 489 1245 1247
add0 8
law 1249
subst 1240 8 1236 1248 1250
mp 1237 1238 1251
+ 1198 6
= 1253 1
s 19
s 1199
= 1256 1
s 20
s 1196
= 1259 1
+ 17 9
s 18
+ 57 1262
= 1263 58
= 1 749
subst 1265 735 9 1177 796
refl 1261
law 1267
subst 1264 9 735 1266 1268
= 1 1263
addS 17 8
law 1271
subst 1270 1261 1258 1272 1268
subst 1260 1261 1231 1269 1273
= 1256 107
refl 1255
law 1276
subst 1275 19 20 189 1277
subst 1257 1258 1231 1274 1278
addS 18 1
law 1280
subst 1254 1255 1231 1279 1281
intro 1282
gen 1283
mp 1234 1252 1284
gen 1285
gen 1286
mp 24 1229 1287
intro 1288
+ 107 5
= 735 1290
imp 14 1291
all 1292
= 489 2
ind 14
+ 0 5
= 1 1296
refl 2
law 1298
subst 1297 2 1 1131 1299
subst 1119 1 2 1300 493
mp 1294 1295 1301
= 1262 1
s 13
+ 6 17
= 1 1305
spec 11 1 189
spec 10 5 1307
refl 1290
law 1309
subst 1306 1290 1304 1308 1310
= 1262 107
refl 9
law 1313
subst 1312 8 13 189 1314
subst 1303 1304 1290 1311 1315
subst 750 9 1290 1316 1177
intro 1317
gen 1318
mp 1293 1302 1319
gen 1320
mp 16 1289 1321
intro 1322
+ 6 107
s 735
= 1324 1325
imp 10 1326
all 1327
+ 107 0
= 1329 490
ind 10
+ 6 0
= 1332 1
subst 688 1 489 1245 711
add0 107
law 1335
subst 1333 107 490 1334 1336
mp 1330 1331 1337
+ 82 6
= 1339 1
s 7
s 751
= 1342 1
s 9
s 1262
= 1345 107
refl 1344
law 1347
subst 1346 9 735 1266 1348
= 1342 107
refl 1341
law 1351
subst 1350 7 9 189 1352
subst 1343 1344 1325 1349 1353
addS 6 1
law 1355
subst 1340 1341 1325 1354 1356
intro 1357
gen 1358
mp 1328 1338 1359
gen 1360
mp 12 1323 1361
intro 1362
+ 0 107
= 1364 107
imp 3 1365
all 1366
+ 0 0
= 1368 0
ind 3
add0 0
law 1371
mp 1369 1370 1372
+ 0 6
= 1374 1
s 2
s 1296
= 1377 107
refl 1376
law 1379
subst 1378 2 1 189 1380
addS 0 1
law 1382
subst 1375 1376 107 1381 1383
intro 1384
gen 1385
mp 1367 1373 1386
mp 4 1363 1387"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 = 0) → False) → (n0 = (Nat.succ 0))))) → (((((0 = (Nat.succ 0)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((n0 = 0) → (n2 = n1)) → (((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) → False)) → False) → ((n2 = 0) → (n0 = 0))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((n0 = 0) → (n2 = n1)) → (((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) → False)) → False) → ((n2 = 0) → (n1 = 0))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → (n2 = n1)) → (((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) → False)) → False) → ((n0 = 0) → ((n1 = 0) → (n2 = 0))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0)))) → (((n0 = 0) → False) → (n0 = (Nat.succ 0))))) ∧ (((0 = (Nat.succ 0)) → False) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ (Nat.succ 0)))) → ((((n0 = 0) → (n2 = n1)) ∧ ((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0)))) → ((n2 = 0) → (n0 = 0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ (Nat.succ 0)))) → ((((n0 = 0) → (n2 = n1)) ∧ ((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0)))) → ((n2 = 0) → (n1 = 0))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = 0) → (n2 = n1)) ∧ ((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0)))) → ((n0 = 0) → ((n1 = 0) → (n2 = 0))))))))))) :=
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
