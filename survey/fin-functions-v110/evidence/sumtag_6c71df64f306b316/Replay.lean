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
+ 5 2
= 20 5
imp 21 8
all 22
imp 23 8
= 20 4
imp 25 8
all 26
imp 27 8
imp 28 8
+ 6 2
= 30 4
imp 31 8
all 32
imp 33 8
imp 34 8
v n2
+ 36 0
= 37 5
+ 0 2
= 39 5
= 2 36
imp 40 41
imp 38 42
all 43
all 44
all 45
imp 46 8
imp 35 47
imp 48 8
imp 49 8
imp 29 50
imp 51 8
imp 52 8
imp 24 53
imp 54 8
imp 55 8
imp 19 56
imp 57 8
imp 58 8
imp 17 59
imp 60 8"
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
+ 119 0
= 130 21
imp 131 83
all 132
imp 133 83
imp 134 101
all 135
all 136
all 137
s 20
+ 139 0
= 140 9
imp 141 83
all 142
imp 143 83
imp 92 144
all 145
all 146
= 10 8
imp 148 83
all 149
imp 150 83
imp 151 83
all 152
= 140 8
imp 154 83
all 155
imp 156 83
imp 88 83
imp 157 158
all 159
all 160
= 0 1
imp 162 83
s 0
= 8 164
imp 165 83
all 166
imp 167 83
imp 163 168
all 169
imp 92 83
= 11 20
imp 172 83
all 173
imp 174 83
imp 171 175
all 176
all 177
imp 158 157
imp 92 179
all 180
all 181
imp 175 88
imp 92 183
all 184
all 185
imp 144 92
all 187
all 188
+ 54 0
= 190 9
imp 191 83
all 192
imp 193 83
all 194
= 10 20
imp 196 83
all 197
imp 198 83
imp 171 199
all 200
all 201
imp 157 83
imp 203 175
all 204
all 205
= 96 8
= 20 0
+ 96 20
= 209 11
imp 208 210
imp 207 211
all 212
all 213
all 214
all 215
= 164 190
all 217
* 1 20
+ 219 0
= 8 220
imp 88 221
all 222
all 223
all 224
v n6
v n5
+ 226 227
= 228 20
+ 111 96
= 230 8
* 226 0
+ 232 111
* 227 0
+ 234 96
+ 233 235
+ 70 8
= 236 237
imp 231 238
imp 229 239
all 240
all 241
all 242
all 243
all 244
all 245
all 246
= 1 54
imp 248 83
= 190 54
imp 250 83
all 251
imp 252 83
= 190 1
imp 254 83
all 255
imp 256 83
imp 257 83
s 54
+ 259 0
= 260 1
imp 261 83
all 262
imp 263 83
imp 264 83
= 21 54
= 11 54
= 0 20
imp 267 268
imp 266 269
all 270
all 271
all 272
imp 273 83
imp 265 274
imp 275 83
imp 276 83
imp 258 277
imp 278 83
imp 279 83
imp 253 280
imp 281 83
imp 282 83
imp 249 283
imp 284 83
= 10 259
imp 286 83
all 287
imp 288 83
= 0 54
imp 163 290
imp 289 291
all 292
hyp
= 190 8
imp 295 83
all 296
imp 297 83
imp 267 83
all 299
imp 300 83
spec 185 0 294
spec 184 54 302
spec 188 0 294
spec 187 54 304
mp 289 305 294
mp 301 303 306
= 1 0
imp 308 83
imp 309 298
imp 86 310
spec 181 1 294
spec 311 0 312
spec 86 0 294
mp 86 313 314
refl 1
law 316
subst 162 1 0 294 317
mp 162 294 318
intro 319
mp 309 315 320
mp 298 307 321
intro 322
intro 323
gen 324
mp 293 294 325
imp 298 309
spec 160 1 294
spec 327 54 328
spec 194 1 294
mp 253 329 330
mp 249 294 331
mp 253 294 330
spec 152 1 294
imp 298 298
imp 253 335
= 190 20
imp 337 83
all 338
imp 339 83
imp 92 298
imp 340 341
all 342
spec 109 54 294
spec 343 54 344
spec 336 1 345
mp 253 346 330
mp 257 347 294
mp 257 334 348
intro 349
mp 258 294 350
= 260 54
imp 352 83
all 353
imp 354 83
spec 152 54 294
= 5 54
imp 357 83
all 358
imp 359 83
= 260 8
imp 361 83
all 362
imp 363 83
imp 86 364
imp 264 365
= 260 20
imp 367 83
all 368
imp 369 83
imp 92 364
imp 370 371
all 372
spec 109 259 294
spec 373 1 374
spec 366 54 375
mp 264 376 294
spec 86 54 294
mp 360 377 378
mp 355 356 379
intro 380
mp 265 294 381
= 11 96
imp 383 83
all 384
imp 385 83
spec 184 20 302
s 96
+ 388 0
= 389 8
imp 390 83
all 391
imp 392 83
imp 393 83
s 111
+ 395 0
= 396 8
imp 397 83
all 398
imp 399 83
imp 400 83
= 11 111
imp 402 83
all 403
imp 404 83
imp 401 405
spec 205 20 294
spec 406 0 407
+ 209 54
+ 409 8
s 410
+ 411 0
= 412 410
imp 413 83
all 414
imp 415 83
+ 21 54
+ 417 0
spec 152 418 294
+ 54 21
+ 420 388
+ 421 0
= 422 410
imp 423 83
all 424
imp 425 83
= 412 421
imp 427 83
all 428
imp 429 83
+ 230 54
+ 431 20
s 432
+ 433 0
+ 54 209
+ 435 395
= 434 436
imp 437 83
all 438
imp 439 83
+ 436 0
= 441 8
imp 442 83
all 443
imp 444 83
= 434 8
imp 446 83
all 447
imp 448 83
imp 445 449
imp 440 450
+ 227 111
+ 452 54
+ 453 96
s 454
+ 455 0
= 456 20
imp 457 83
all 458
imp 459 83
= 456 8
imp 461 83
all 462
imp 463 83
imp 92 464
imp 460 465
all 466
+ 54 11
+ 468 139
s 418
spec 109 470 294
spec 467 469 471
spec 451 418 472
+ 470 1
= 474 469
spec 428 1 294
+ 411 1
= 477 0
* 54 8
* 54 20
+ 480 259
+ 479 481
+ 55 482
= 0 421
= 421 0
+ 219 54
+ 479 486
+ 55 487
* 1 8
+ 480 54
+ 489 490
+ 51 491
+ 488 492
+ 487 491
= 494 482
+ 54 1
= 496 54
* 1 96
+ 498 54
+ 480 499
* 54 96
+ 501 54
+ 219 502
+ 500 503
+ 501 259
+ 480 505
= 504 506
+ 55 500
+ 51 503
+ 508 509
+ 55 506
= 510 511
imp 507 512
imp 497 513
* 1 111
+ 515 54
+ 501 516
* 54 111
+ 518 54
+ 498 519
+ 517 520
= 521 8
+ 55 517
+ 51 520
+ 523 524
+ 55 8
= 525 526
imp 522 527
imp 497 528
all 529
= 496 20
* 1 227
+ 532 54
+ 518 533
* 54 227
+ 535 54
+ 515 536
+ 534 537
= 538 8
+ 55 534
+ 51 537
+ 540 541
= 542 237
imp 539 543
imp 531 544
all 545
all 546
* 1 226
+ 548 54
+ 535 549
+ 550 96
= 551 8
+ 55 550
+ 51 96
+ 553 554
= 555 237
imp 552 556
imp 531 557
all 558
all 559
all 560
+ 55 111
+ 562 554
= 563 237
imp 231 564
imp 531 565
all 566
all 567
all 568
all 569
+ 54 227
= 571 20
+ 562 235
= 573 237
imp 231 574
imp 572 575
all 576
all 577
all 578
all 579
all 580
spec 246 54 294
spec 581 1 582
spec 570 487 583
spec 561 491 584
spec 547 54 585
spec 530 482 586
spec 514 0 587
spec 3 54 294
mp 497 588 589
+ 486 490
= 591 481
+ 499 502
= 593 505
+ 55 499
+ 51 502
+ 595 596
+ 55 505
= 597 598
imp 594 599
imp 497 600
+ 516 519
= 602 8
+ 55 516
+ 51 519
+ 604 605
= 606 526
imp 603 607
imp 497 608
all 609
+ 533 536
= 611 8
+ 55 533
+ 51 536
+ 613 614
= 615 237
imp 612 616
imp 531 617
all 618
all 619
+ 549 96
= 621 8
+ 55 549
+ 623 554
= 624 237
imp 622 625
imp 531 626
all 627
all 628
all 629
spec 570 486 583
spec 630 490 631
spec 620 54 632
spec 610 481 633
spec 601 8 634
mp 497 635 589
+ 54 54
= 637 259
+ 1 54
= 639 54
+ 51 54
+ 55 54
+ 641 642
+ 55 259
= 643 644
imp 638 645
imp 640 646
= 637 8
= 643 526
imp 648 649
imp 640 650
all 651
= 639 20
= 643 237
imp 648 654
imp 653 655
all 656
all 657
+ 54 96
= 659 8
+ 55 96
+ 641 661
= 662 237
imp 660 663
imp 653 664
all 665
all 666
all 667
+ 51 111
+ 669 661
= 670 237
imp 231 671
imp 653 672
all 673
all 674
all 675
all 676
+ 1 227
= 678 20
+ 669 235
= 680 237
imp 231 681
imp 679 682
all 683
all 684
all 685
all 686
all 687
spec 246 1 294
spec 688 54 689
spec 677 54 690
spec 668 54 691
spec 658 54 692
spec 652 259 693
spec 647 20 694
spec 6 54 294
mp 640 695 696
= 637 0
s 496
= 699 164
refl 699
law 701
subst 700 496 54 589 702
addS 54 1
law 704
subst 698 699 259 703 705
mp 638 697 706
mp 592 636 707
mp 495 590 708
= 139 492
= 468 488
+ 479 500
= 420 712
= 388 0
+ 712 0
= 421 715
imp 714 716
imp 713 717
= 435 8
= 395 0
= 436 11
imp 720 721
imp 719 722
all 723
+ 54 230
= 725 8
+ 725 20
= 727 11
imp 208 728
imp 726 729
all 730
all 731
spec 215 468 294
spec 732 139 733
spec 724 488 734
spec 718 492 735
= 420 0
+ 489 486
+ 51 738
+ 219 1
+ 479 740
+ 55 741
+ 739 742
+ 738 741
= 744 487
+ 219 499
+ 498 1
+ 480 747
+ 746 748
= 749 500
+ 51 746
+ 55 748
+ 751 752
= 753 508
imp 750 754
imp 640 755
+ 498 516
+ 515 1
+ 501 758
+ 757 759
= 760 8
+ 51 757
+ 55 759
+ 762 763
= 764 526
imp 761 765
imp 640 766
all 767
+ 515 533
+ 532 1
+ 518 770
+ 769 771
= 772 8
+ 51 769
+ 55 771
+ 774 775
= 776 237
imp 773 777
imp 653 778
all 779
all 780
+ 532 549
+ 782 96
= 783 8
+ 51 782
+ 785 661
= 786 237
imp 784 787
imp 653 788
all 789
all 790
all 791
spec 677 738 690
spec 792 741 793
spec 781 54 794
spec 768 487 795
spec 756 0 796
mp 640 797 696
+ 486 740
= 799 486
+ 499 747
= 801 499
+ 51 499
+ 55 747
+ 803 804
= 805 595
imp 802 806
imp 640 807
+ 516 758
= 809 8
+ 51 516
+ 55 758
+ 811 812
= 813 526
imp 810 814
imp 640 815
all 816
+ 533 770
= 818 8
+ 51 533
+ 55 770
+ 820 821
= 822 237
imp 819 823
imp 653 824
all 825
all 826
+ 51 549
+ 828 661
= 829 237
imp 622 830
imp 653 831
all 832
all 833
all 834
spec 677 486 690
spec 835 740 836
spec 827 54 837
spec 817 486 838
spec 808 8 839
mp 640 840 696
+ 1 1
= 842 1
+ 51 1
+ 641 844
= 845 641
imp 497 846
imp 843 847
= 496 8
+ 51 8
= 845 850
imp 849 851
imp 843 852
all 853
= 842 20
= 845 237
imp 849 856
imp 855 857
all 858
all 859
+ 641 554
= 861 237
imp 660 862
imp 855 863
all 864
all 865
all 866
+ 669 554
= 868 237
imp 231 869
imp 855 870
all 871
all 872
all 873
all 874
spec 688 1 689
spec 875 54 876
spec 867 1 877
spec 860 1 878
spec 854 54 879
spec 848 20 880
spec 3 1 294
mp 843 881 882
mp 497 883 589
mp 800 841 884
mp 745 798 885
= 11 742
= 54 739
+ 489 746
= 54 889
= 21 0
+ 889 0
= 420 892
imp 891 893
imp 890 894
= 54 8
= 209 0
= 435 11
imp 897 898
imp 896 899
all 900
+ 54 20
= 902 11
imp 208 903
imp 896 904
all 905
all 906
spec 215 54 294
spec 907 11 908
spec 901 739 909
spec 895 742 910
= 54 738
= 54 0
+ 489 0
= 54 914
imp 913 915
spec 224 0 294
spec 223 54 917
spec 916 738 918
= 54 486
= 54 220
imp 913 921
+ 498 0
= 8 923
imp 88 924
all 925
spec 224 8 294
spec 926 54 927
spec 922 486 928
= 54 54
= 54 923
imp 913 931
+ 515 0
= 8 933
imp 88 934
all 935
spec 224 20 294
spec 936 54 937
spec 932 54 938
refl 54
law 940
mp 930 939 941
mp 920 929 942
mp 912 919 943
mp 888 911 944
+ 51 741
+ 489 740
+ 55 947
+ 946 948
+ 741 947
= 950 741
+ 219 747
+ 748 952
= 953 748
+ 51 748
+ 55 952
+ 955 956
= 957 752
imp 954 958
imp 640 959
+ 498 758
+ 759 961
= 962 8
+ 51 759
+ 55 961
+ 964 965
= 966 526
imp 963 967
imp 640 968
all 969
+ 515 770
+ 771 971
= 972 8
+ 51 771
+ 55 971
+ 974 975
= 976 237
imp 973 977
imp 653 978
all 979
all 980
+ 548 1
+ 535 982
+ 983 96
= 984 8
+ 51 983
+ 986 661
= 987 237
imp 985 988
imp 653 989
all 990
all 991
all 992
spec 677 741 690
spec 993 947 994
spec 981 54 995
spec 970 741 996
spec 960 0 997
mp 640 998 696
+ 740 740
= 1000 740
+ 747 747
= 1002 747
+ 51 747
+ 804 1004
= 1005 804
imp 1003 1006
imp 497 1007
+ 758 758
= 1009 8
+ 51 758
+ 812 1011
= 1012 526
imp 1010 1013
imp 497 1014
all 1015
+ 770 770
= 1017 8
+ 51 770
+ 821 1019
= 1020 237
imp 1018 1021
imp 531 1022
all 1023
all 1024
+ 982 96
= 1026 8
+ 55 982
+ 1028 554
= 1029 237
imp 1027 1030
imp 531 1031
all 1032
all 1033
all 1034
spec 570 740 583
spec 1035 740 1036
spec 1025 54 1037
spec 1016 740 1038
spec 1008 8 1039
mp 497 1040 589
+ 844 844
= 1042 844
imp 843 1043
imp 843 1044
= 842 8
= 1042 850
imp 1046 1047
imp 843 1048
all 1049
= 1042 237
imp 1046 1051
imp 855 1052
all 1053
all 1054
+ 1 96
= 1056 8
+ 844 554
= 1058 237
imp 1057 1059
imp 855 1060
all 1061
all 1062
all 1063
spec 875 1 876
spec 1064 1 1065
spec 1055 1 1066
spec 1050 1 1067
spec 1045 20 1068
mp 843 1069 882
mp 843 1070 882
mp 1001 1041 1071
mp 951 999 1072
= 0 948
= 8 946
+ 489 748
= 20 1076
+ 1076 0
= 21 1078
imp 88 1079
imp 1077 1080
= 111 8
= 117 11
imp 208 1083
imp 1082 1084
all 1085
all 1086
spec 215 8 294
spec 1087 0 1088
spec 213 946 1089
spec 1081 948 1090
= 0 1076
= 1076 0
+ 1 8
spec 6 8 294
+ 1 741
+ 1 748
= 1097 5
= 748 0
+ 8 1
add0 8
law 1101
+ 8 740
+ 20 747
= 1104 28
= 747 0
add0 1
law 1107
= 747 2
spec 52 20 294
refl 740
law 1111
subst 1109 219 1 1110 1112
subst 1106 842 1 1108 1113
refl 1103
law 1115
subst 1105 740 1 1114 1116
+ 0 747
= 748 1118
spec 56 8 294
refl 741
law 1121
subst 1119 479 8 1120 1122
subst 1099 1103 1100 1117 1123
subst 1099 1100 8 1102 1124
refl 1096
law 1126
subst 1098 741 8 1125 1127
+ 0 748
= 1076 1129
spec 52 0 294
refl 946
law 1132
subst 1130 51 1 1131 1133
subst 1093 1096 1094 1128 1134
subst 1093 1094 8 1095 1135
subst 1092 946 8 1136 1133
mp 1075 1091 1137
+ 479 952
= 0 1139
= 1139 0
add0 0
law 1142
+ 0 947
+ 8 952
= 1145 11
= 952 0
+ 1 740
+ 1 747
= 1149 5
refl 1148
law 1151
subst 1150 740 1 1114 1152
= 952 1118
spec 52 8 294
refl 947
law 1156
subst 1154 489 1 1155 1157
subst 1147 1148 842 1153 1158
subst 1147 842 1 1108 1159
refl 1144
law 1161
subst 1146 947 1 1160 1162
+ 0 952
= 1139 1164
spec 56 0 294
refl 948
law 1167
subst 1165 55 0 1166 1168
subst 1141 1144 2 1163 1169
subst 1141 2 0 1143 1170
subst 1140 948 0 1171 1168
mp 1074 1138 1172
subst 891 949 742 1073 1173
mp 887 945 1174
subst 737 743 488 886 1175
mp 711 736 1176
= 659 0
+ 480 1
+ 489 1179
+ 51 1180
+ 739 1181
+ 738 1180
= 1183 491
+ 501 1
+ 219 1185
+ 746 1186
= 1187 503
+ 51 1186
+ 751 1189
= 1190 509
imp 1188 1191
imp 843 1192
+ 518 1
+ 498 1194
+ 757 1195
= 1196 8
+ 51 1195
+ 762 1198
= 1199 850
imp 1197 1200
imp 843 1201
all 1202
+ 535 1
+ 515 1204
+ 769 1205
= 1206 8
+ 51 1205
+ 774 1208
= 1209 237
imp 1207 1210
imp 855 1211
all 1212
all 1213
+ 785 554
= 1215 237
imp 784 1216
imp 855 1217
all 1218
all 1219
all 1220
spec 875 738 876
spec 1221 1180 1222
spec 1214 1 1223
spec 1203 491 1224
spec 1193 0 1225
mp 843 1226 882
+ 486 1179
= 1228 490
+ 499 1185
= 1230 502
+ 51 1185
+ 803 1232
= 1233 596
imp 1231 1234
imp 843 1235
+ 516 1194
= 1237 8
+ 51 1194
+ 811 1239
= 1240 850
imp 1238 1241
imp 843 1242
all 1243
+ 533 1204
= 1245 8
+ 51 1204
+ 820 1247
= 1248 237
imp 1246 1249
imp 855 1250
all 1251
all 1252
+ 828 554
= 1254 237
imp 622 1255
imp 855 1256
all 1257
all 1258
all 1259
spec 875 486 876
spec 1260 1179 1261
spec 1253 1 1262
spec 1244 490 1263
spec 1236 8 1264
mp 843 1265 882
+ 55 1
+ 641 1267
= 1268 642
imp 497 1269
imp 640 1270
= 1268 526
imp 849 1272
imp 640 1273
all 1274
= 1268 237
imp 849 1276
imp 653 1277
all 1278
all 1279
spec 668 1 691
spec 1280 54 1281
spec 1275 54 1282
spec 1271 20 1283
mp 640 1284 696
mp 497 1285 589
mp 1229 1266 1286
mp 1184 1227 1287
= 20 1181
= 96 0
= 659 892
imp 1290 1291
imp 890 1292
= 111 0
+ 54 111
= 1295 11
imp 1294 1296
imp 896 1297
all 1298
spec 907 20 908
spec 1299 739 1300
spec 1293 1181 1301
mp 888 1302 944
+ 489 1186
= 0 1304
= 1304 0
+ 1 20
spec 6 20 294
+ 1 1180
+ 1 1186
= 1310 5
= 1186 0
+ 1 1179
+ 1 1185
= 1314 5
= 1185 0
+ 20 1
add0 20
law 1318
= 1185 2
spec 56 20 294
refl 1179
law 1322
subst 1320 480 20 1321 1323
subst 1316 1317 20 1319 1324
refl 1313
law 1326
subst 1315 1179 20 1325 1327
+ 0 1185
= 1186 1329
refl 1180
law 1331
subst 1330 489 1 1155 1332
subst 1312 1313 1307 1328 1333
subst 1312 1307 20 1308 1334
refl 1309
law 1336
subst 1311 1180 20 1335 1337
+ 0 1186
= 1304 1339
refl 1181
law 1341
subst 1340 51 1 1131 1342
subst 1306 1309 1307 1338 1343
subst 1306 1307 20 1308 1344
subst 1305 1181 20 1345 1342
mp 1289 1303 1346
subst 1178 1182 492 1288 1347
spec 217 20 294
subst 714 902 492 1348 1349
mp 710 1177 1350
subst 485 493 483 709 1351
refl 469
law 1353
subst 484 469 483 1352 1354
+ 51 947
+ 483 1356
+ 482 947
= 1358 482
+ 506 952
= 1360 506
+ 51 952
+ 511 1362
= 1363 511
imp 1361 1364
imp 497 1365
+ 518 259
+ 501 1367
+ 1368 961
= 1369 8
+ 55 1368
+ 51 961
+ 1371 1372
= 1373 526
imp 1370 1374
imp 497 1375
all 1376
+ 535 259
+ 518 1378
+ 1379 971
= 1380 8
+ 55 1379
+ 51 971
+ 1382 1383
= 1384 237
imp 1381 1385
imp 531 1386
all 1387
all 1388
* 54 226
+ 1390 259
+ 535 1391
+ 1392 96
= 1393 8
+ 55 1392
+ 1395 554
= 1396 237
imp 1394 1397
imp 531 1398
all 1399
all 1400
all 1401
spec 570 482 583
spec 1402 947 1403
spec 1389 54 1404
spec 1377 482 1405
spec 1366 0 1406
mp 497 1407 589
+ 481 740
= 1409 481
+ 505 747
= 1411 505
+ 598 1004
= 1413 598
imp 1412 1414
imp 497 1415
+ 1367 758
= 1417 8
+ 55 1367
+ 1419 1011
= 1420 526
imp 1418 1421
imp 497 1422
all 1423
+ 1378 770
= 1425 8
+ 55 1378
+ 1427 1019
= 1428 237
imp 1426 1429
imp 531 1430
all 1431
all 1432
+ 1391 96
= 1434 8
+ 55 1391
+ 1436 554
= 1437 237
imp 1435 1438
imp 531 1439
all 1440
all 1441
all 1442
spec 570 481 583
spec 1443 740 1444
spec 1433 54 1445
spec 1424 481 1446
spec 1416 8 1447
mp 497 1448 589
+ 259 1
= 1450 259
+ 644 844
= 1452 644
imp 1451 1453
imp 497 1454
= 1450 8
= 1452 526
imp 1456 1457
imp 497 1458
all 1459
= 1452 237
imp 1456 1461
imp 531 1462
all 1463
all 1464
+ 259 96
= 1466 8
+ 644 554
= 1468 237
imp 1467 1469
imp 531 1470
all 1471
all 1472
all 1473
spec 570 259 583
spec 1474 1 1475
spec 1465 54 1476
spec 1460 259 1477
spec 1455 20 1478
mp 497 1479 589
spec 3 259 294
mp 1451 1480 1481
mp 1410 1449 1482
mp 1359 1408 1483
= 1 1356
= 470 483
+ 479 506
= 411 1487
+ 1487 0
= 477 1489
imp 308 1490
imp 1488 1491
= 433 8
+ 433 1
= 1494 11
imp 308 1495
imp 1493 1496
all 1497
= 455 8
+ 455 20
= 1500 11
imp 208 1501
imp 1499 1502
all 1503
all 1504
spec 215 470 294
spec 1505 1 1506
spec 1498 483 1507
spec 1492 1356 1508
= 411 0
+ 54 418
+ 54 410
= 1512 0
+ 479 490
+ 55 1514
+ 739 1515
+ 738 1514
= 1517 482
+ 480 502
+ 746 1519
= 1520 506
+ 55 1519
+ 751 1522
= 1523 511
imp 1521 1524
imp 640 1525
+ 501 519
+ 757 1527
= 1528 8
+ 55 1527
+ 762 1530
= 1531 526
imp 1529 1532
imp 640 1533
all 1534
+ 518 536
+ 769 1536
= 1537 8
+ 55 1536
+ 774 1539
= 1540 237
imp 1538 1541
imp 653 1542
all 1543
all 1544
spec 792 1514 793
spec 1545 54 1546
spec 1535 482 1547
spec 1526 0 1548
mp 640 1549 696
+ 55 502
+ 803 1551
= 1552 598
imp 594 1553
imp 640 1554
+ 55 519
+ 811 1556
= 1557 526
imp 603 1558
imp 640 1559
all 1560
+ 55 536
+ 820 1562
= 1563 237
imp 612 1564
imp 653 1565
all 1566
all 1567
spec 835 490 836
spec 1568 54 1569
spec 1561 481 1570
spec 1555 8 1571
mp 640 1572 696
mp 592 1573 707
mp 1518 1550 1574
= 418 1515
= 410 0
= 1512 892
imp 1577 1578
imp 890 1579
= 432 0
+ 54 432
= 1582 11
imp 1581 1583
imp 896 1584
all 1585
spec 907 418 908
spec 1586 739 1587
spec 1580 1515 1588
mp 888 1589 944
+ 51 1514
+ 1591 948
+ 1514 947
= 1593 1514
+ 1519 952
= 1595 1519
+ 51 1519
+ 1597 956
= 1598 1522
imp 1596 1599
imp 640 1600
+ 1527 961
= 1602 8
+ 51 1527
+ 1604 965
= 1605 526
imp 1603 1606
imp 640 1607
all 1608
+ 1536 971
= 1610 8
+ 51 1536
+ 1612 975
= 1613 237
imp 1611 1614
imp 653 1615
all 1616
all 1617
+ 1390 54
+ 535 1619
+ 1620 96
= 1621 8
+ 51 1620
+ 1623 661
= 1624 237
imp 1622 1625
imp 653 1626
all 1627
all 1628
all 1629
spec 677 1514 690
spec 1630 947 1631
spec 1618 54 1632
spec 1609 1514 1633
spec 1601 0 1634
mp 640 1635 696
+ 490 740
= 1637 490
+ 502 747
= 1639 502
+ 1551 1004
= 1641 1551
imp 1640 1642
imp 497 1643
+ 519 758
= 1645 8
+ 1556 1011
= 1647 526
imp 1646 1648
imp 497 1649
all 1650
+ 536 770
= 1652 8
+ 1562 1019
= 1654 237
imp 1653 1655
imp 531 1656
all 1657
all 1658
+ 1619 96
= 1660 8
+ 55 1619
+ 1662 554
= 1663 237
imp 1661 1664
imp 531 1665
all 1666
all 1667
all 1668
spec 570 490 583
spec 1669 740 1670
spec 1659 54 1671
spec 1651 490 1672
spec 1644 8 1673
mp 497 1674 589
+ 642 844
= 1676 642
imp 497 1677
imp 497 1678
= 1676 526
imp 849 1680
imp 497 1681
all 1682
= 1676 237
imp 849 1684
imp 531 1685
all 1686
all 1687
+ 642 554
= 1689 237
imp 660 1690
imp 531 1691
all 1692
all 1693
all 1694
spec 570 54 583
spec 1695 1 1696
spec 1688 54 1697
spec 1683 54 1698
spec 1679 20 1699
mp 497 1700 589
mp 497 1701 589
mp 1638 1675 1702
mp 1594 1636 1703
= 417 1591
+ 489 1519
= 409 1706
+ 1706 0
= 410 1708
imp 88 1709
imp 1707 1710
= 431 8
= 432 11
imp 208 1713
imp 1712 1714
all 1715
= 453 8
+ 453 20
= 1718 11
imp 208 1719
imp 1717 1720
all 1721
all 1722
spec 215 417 294
spec 1723 0 1724
spec 1716 1591 1725
spec 1711 948 1726
= 409 0
+ 479 1179
+ 51 1729
+ 1730 739
+ 1729 738
= 1732 1514
+ 480 1185
+ 1734 746
= 1735 1519
+ 51 1734
+ 1737 751
= 1738 1597
imp 1736 1739
imp 843 1740
+ 501 1194
+ 1742 757
= 1743 8
+ 51 1742
+ 1745 762
= 1746 850
imp 1744 1747
imp 843 1748
all 1749
+ 518 1204
+ 1751 769
= 1752 8
+ 51 1751
+ 1754 774
= 1755 237
imp 1753 1756
imp 855 1757
all 1758
all 1759
+ 1390 1
+ 535 1761
+ 1762 96
= 1763 8
+ 51 1762
+ 1765 554
= 1766 237
imp 1764 1767
imp 855 1768
all 1769
all 1770
all 1771
spec 875 1729 876
spec 1772 738 1773
spec 1760 1 1774
spec 1750 1514 1775
spec 1741 0 1776
mp 843 1777 882
+ 1179 486
= 1779 490
+ 1185 499
= 1781 502
+ 55 1185
+ 1783 803
= 1784 1551
imp 1782 1785
imp 497 1786
+ 1194 516
= 1788 8
+ 55 1194
+ 1790 811
= 1791 526
imp 1789 1792
imp 497 1793
all 1794
+ 1204 533
= 1796 8
+ 55 1204
+ 1798 820
= 1799 237
imp 1797 1800
imp 531 1801
all 1802
all 1803
+ 1761 96
= 1805 8
+ 55 1761
+ 1807 554
= 1808 237
imp 1806 1809
imp 531 1810
all 1811
all 1812
all 1813
spec 570 1179 583
spec 1814 486 1815
spec 1804 54 1816
spec 1795 490 1817
spec 1787 8 1818
mp 497 1819 589
+ 1267 641
= 1821 642
imp 640 1822
imp 497 1823
= 639 8
= 1821 526
imp 1825 1826
imp 497 1827
all 1828
= 1821 237
imp 1825 1830
imp 531 1831
all 1832
all 1833
+ 1267 554
= 1835 237
imp 1057 1836
imp 531 1837
all 1838
all 1839
all 1840
spec 570 1 583
spec 1841 54 1842
spec 1834 54 1843
spec 1829 54 1844
spec 1824 20 1845
mp 497 1846 589
mp 640 1847 696
mp 1780 1820 1848
mp 1733 1778 1849
= 21 1730
+ 489 1734
= 209 1852
+ 1852 0
= 409 1854
imp 913 1855
imp 1853 1856
= 431 11
imp 913 1858
imp 231 1859
all 1860
= 452 8
+ 452 20
= 1863 11
imp 208 1864
imp 1862 1865
all 1866
all 1867
spec 215 21 294
spec 1868 54 1869
spec 1861 1730 1870
spec 1857 739 1871
+ 1181 946
+ 1180 741
= 1874 1729
+ 1186 748
= 1876 1734
+ 1189 955
= 1878 1737
imp 1877 1879
imp 843 1880
+ 1195 759
= 1882 8
+ 1198 964
= 1884 850
imp 1883 1885
imp 843 1886
all 1887
+ 1205 771
= 1889 8
+ 1208 974
= 1891 237
imp 1890 1892
imp 855 1893
all 1894
all 1895
+ 532 1761
+ 1897 96
= 1898 8
+ 51 1897
+ 1900 554
= 1901 237
imp 1899 1902
imp 855 1903
all 1904
all 1905
all 1906
spec 875 1180 876
spec 1907 741 1908
spec 1896 1 1909
spec 1888 1729 1910
spec 1881 0 1911
mp 843 1912 882
+ 1179 740
= 1914 1179
+ 1185 747
= 1916 1185
+ 1232 804
= 1918 1783
imp 1917 1919
imp 640 1920
+ 1194 758
= 1922 8
+ 1239 812
= 1924 526
imp 1923 1925
imp 640 1926
all 1927
+ 1204 770
= 1929 8
+ 1247 821
= 1931 237
imp 1930 1932
imp 653 1933
all 1934
all 1935
+ 51 1761
+ 1937 661
= 1938 237
imp 1806 1939
imp 653 1940
all 1941
all 1942
all 1943
spec 677 1179 690
spec 1944 740 1945
spec 1936 54 1946
spec 1928 1179 1947
spec 1921 8 1948
mp 640 1949 696
+ 1267 844
= 1951 1267
imp 843 1952
imp 497 1953
= 1951 526
imp 1046 1955
imp 497 1956
all 1957
= 1951 237
imp 1046 1959
imp 531 1960
all 1961
all 1962
spec 1841 1 1842
spec 1963 54 1964
spec 1958 1 1965
spec 1954 20 1966
mp 497 1967 589
mp 843 1968 882
mp 1915 1950 1969
mp 1875 1913 1970
= 96 1304
+ 1304 0
= 209 1973
imp 208 1974
imp 1972 1975
= 230 11
imp 1290 1977
imp 1082 1978
all 1979
= 227 8
+ 227 20
= 1982 11
imp 208 1983
imp 1981 1984
all 1985
all 1986
spec 215 20 294
spec 1987 8 1988
spec 1980 1181 1989
spec 1976 946 1990
mp 1289 1991 1346
mp 1075 1992 1137
subst 897 1873 1730 1971 1993
mp 1851 1872 1994
mp 888 1995 944
subst 1728 1731 1591 1850 1996
mp 1705 1727 1997
mp 1074 1998 1172
subst 1577 1592 1515 1704 1999
mp 1576 1590 2000
subst 1513 1516 483 1575 2001
spec 217 418 294
subst 1510 1511 483 2002 2003
mp 1486 1509 2004
= 1 947
= 1 914
imp 308 2007
spec 223 1 917
spec 2008 947 2009
= 1 740
= 1 220
imp 308 2012
spec 926 1 927
spec 2013 740 2014
= 1 1
= 1 923
imp 308 2017
spec 936 1 937
spec 2018 1 2019
mp 2016 2020 317
mp 2011 2015 2021
mp 2006 2010 2022
mp 1485 2005 2023
subst 478 1357 483 1484 2024
subst 478 483 469 1355 2025
mp 475 476 2026
intro 2027
mp 430 473 2028
+ 420 0
= 2030 409
imp 2031 83
all 2032
imp 2033 83
+ 435 0
= 2035 431
imp 2036 83
all 2037
imp 2038 83
+ 431 8
= 441 2040
imp 2041 83
all 2042
imp 2043 83
imp 400 2044
imp 2039 2045
+ 725 0
= 2047 453
imp 2048 83
all 2049
imp 2050 83
+ 727 0
+ 453 8
= 2052 2053
imp 2054 83
all 2055
imp 2056 83
imp 92 2057
imp 2051 2058
all 2059
+ 54 452
+ 2061 0
= 2062 96
imp 2063 83
all 2064
imp 2065 83
+ 2061 20
+ 2067 0
= 2068 119
imp 2069 83
all 2070
imp 2071 83
imp 92 2072
imp 2066 2073
all 2074
all 2075
spec 128 468 294
spec 2076 417 2077
spec 2060 139 2078
spec 2046 0 2079
= 22 54
imp 2081 83
all 2082
imp 2083 83
= 190 209
imp 2085 83
all 2086
imp 2087 83
= 190 230
imp 2089 83
all 2090
imp 2091 83
+ 209 0
= 2093 8
imp 2094 83
all 2095
imp 2096 83
+ 230 8
= 2035 2098
imp 2099 83
all 2100
imp 2101 83
imp 2097 2102
imp 2092 2103
= 190 452
imp 2105 83
all 2106
imp 2107 83
+ 902 0
+ 452 8
= 2109 2110
imp 2111 83
all 2112
imp 2113 83
imp 92 2114
imp 2108 2115
all 2116
= 190 96
imp 2118 83
all 2119
imp 2120 83
= 2109 119
imp 2122 83
all 2123
imp 2124 83
imp 92 2125
imp 2121 2126
all 2127
all 2128
spec 128 54 294
spec 2129 21 2130
spec 2117 11 2131
spec 2104 54 2132
= 54 21
imp 913 298
spec 94 54 294
spec 2135 21 2136
= 0 209
refl 21
law 2139
subst 2138 21 54 294 2140
mp 2134 2137 2141
mp 2088 2133 2142
imp 891 2097
spec 94 11 294
spec 2144 54 2145
mp 267 2146 294
mp 2084 2143 2147
mp 2034 2080 2148
mp 393 2149 294
mp 426 2029 2150
mp 416 419 2151
intro 2152
mp 394 408 2153
mp 386 387 2154
= 10 96
imp 2156 83
all 2157
imp 2158 83
imp 2159 83
spec 205 0 294
spec 204 20 2161
+ 420 96
s 2163
+ 2164 0
= 2165 2163
imp 2166 83
all 2167
imp 2168 83
+ 468 20
spec 152 2170 294
+ 409 9
+ 2172 0
= 2173 2163
imp 2174 83
all 2175
imp 2176 83
= 2165 2172
imp 2178 83
all 2179
imp 2180 83
+ 435 111
s 2182
+ 2183 0
+ 431 139
= 2184 2185
imp 2186 83
all 2187
imp 2188 83
+ 2185 0
= 2190 8
imp 2191 83
all 2192
imp 2193 83
= 2184 8
imp 2195 83
all 2196
imp 2197 83
imp 2194 2198
imp 2189 2199
+ 725 227
s 2201
+ 2202 0
= 2203 20
imp 2204 83
all 2205
imp 2206 83
= 2203 8
imp 2208 83
all 2209
imp 2210 83
imp 92 2211
imp 2207 2212
all 2213
+ 417 164
s 2170
spec 109 2216 294
spec 2214 2215 2217
spec 2200 2170 2218
+ 2216 1
= 2220 2215
spec 2179 1 294
+ 2164 1
= 2223 0
= 0 2172
= 2172 0
+ 55 738
+ 1591 2227
+ 1514 738
= 2229 482
+ 1519 746
= 2231 506
+ 55 746
+ 1597 2233
= 2234 511
imp 2232 2235
imp 640 2236
+ 1527 757
= 2238 8
+ 55 757
+ 1604 2240
= 2241 526
imp 2239 2242
imp 640 2243
all 2244
+ 1536 769
= 2246 8
+ 55 769
+ 1612 2248
= 2249 237
imp 2247 2250
imp 653 2251
all 2252
all 2253
spec 1630 738 1631
spec 2254 54 2255
spec 2245 482 2256
spec 2237 0 2257
mp 640 2258 696
+ 490 486
= 2260 481
+ 502 499
= 2262 505
+ 1551 803
= 2264 598
imp 2263 2265
imp 497 2266
+ 519 516
= 2268 8
+ 1556 811
= 2270 526
imp 2269 2271
imp 497 2272
all 2273
+ 536 533
= 2275 8
+ 1562 820
= 2277 237
imp 2276 2278
imp 531 2279
all 2280
all 2281
spec 1669 486 1670
spec 2282 54 2283
spec 2274 481 2284
spec 2267 8 2285
mp 497 2286 589
+ 642 641
= 2288 644
imp 638 2289
imp 497 2290
= 2288 526
imp 648 2292
imp 497 2293
all 2294
= 2288 237
imp 648 2296
imp 531 2297
all 2298
all 2299
spec 1695 54 1696
spec 2300 54 2301
spec 2295 259 2302
spec 2291 20 2303
mp 497 2304 589
mp 638 2305 706
mp 2261 2287 2306
mp 2230 2259 2307
= 164 2227
= 9 0
= 2172 1708
imp 2310 2311
imp 1707 2312
= 139 0
= 2185 11
imp 2314 2315
imp 1712 2316
all 2317
spec 1723 164 1724
spec 2318 1591 2319
spec 2313 2227 2320
mp 1705 2321 1997
+ 54 8
= 2323 0
+ 739 948
+ 738 947
= 2326 738
+ 746 952
= 2328 746
+ 751 956
= 2330 2233
imp 2329 2331
imp 640 2332
+ 757 961
= 2334 8
+ 762 965
= 2336 526
imp 2335 2337
imp 640 2338
all 2339
+ 769 971
= 2341 8
+ 774 975
= 2343 237
imp 2342 2344
imp 653 2345
all 2346
all 2347
spec 792 947 793
spec 2348 54 2349
spec 2340 738 2350
spec 2333 0 2351
mp 640 2352 696
+ 803 1004
= 2354 803
imp 802 2355
imp 843 2356
+ 811 1011
= 2358 850
imp 810 2359
imp 843 2360
all 2361
+ 820 1019
= 2363 237
imp 819 2364
imp 855 2365
all 2366
all 2367
spec 1260 740 1261
spec 2368 1 2369
spec 2362 486 2370
spec 2357 8 2371
mp 843 2372 882
mp 800 2373 884
mp 2327 2353 2374
= 2323 892
imp 88 2376
imp 890 2377
spec 907 0 908
spec 906 739 2379
spec 2378 948 2380
mp 888 2381 944
mp 1074 2382 1172
subst 2324 2325 2227 2375 2383
spec 217 0 294
subst 2310 190 2227 2384 2385
mp 2309 2322 2386
subst 2226 2228 483 2308 2387
refl 2215
law 2389
subst 2225 2215 483 2388 2390
= 2216 483
= 2164 1487
= 2223 1489
imp 308 2394
imp 2393 2395
= 2183 8
+ 2183 1
= 2398 11
imp 308 2399
imp 2397 2400
all 2401
= 2202 8
+ 2202 20
= 2404 11
imp 208 2405
imp 2403 2406
all 2407
all 2408
spec 215 2216 294
spec 2409 1 2410
spec 2402 483 2411
spec 2396 1356 2412
= 2164 0
+ 54 2170
+ 54 2163
= 2416 0
= 2170 1515
= 2163 0
= 2416 892
imp 2419 2420
imp 890 2421
= 2182 0
+ 54 2182
= 2424 11
imp 2423 2425
imp 896 2426
all 2427
spec 907 2170 908
spec 2428 739 2429
spec 2422 1515 2430
mp 888 2431 944
+ 488 1181
+ 487 1180
= 2434 1514
+ 500 1186
= 2436 1519
+ 508 1189
= 2438 1522
imp 2437 2439
imp 497 2440
+ 517 1195
= 2442 8
+ 523 1198
= 2444 526
imp 2443 2445
imp 497 2446
all 2447
+ 534 1205
= 2449 8
+ 540 1208
= 2451 237
imp 2450 2452
imp 531 2453
all 2454
all 2455
spec 561 1180 584
spec 2456 54 2457
spec 2448 1514 2458
spec 2441 0 2459
mp 497 2460 589
+ 595 1232
= 2462 1551
imp 1231 2463
imp 497 2464
+ 604 1239
= 2466 526
imp 1238 2467
imp 497 2468
all 2469
+ 613 1247
= 2471 237
imp 1246 2472
imp 531 2473
all 2474
all 2475
spec 630 1179 631
spec 2476 54 2477
spec 2470 490 2478
spec 2465 8 2479
mp 497 2480 589
mp 1229 2481 1286
mp 2435 2461 2482
= 2163 715
imp 1290 2484
imp 713 2485
= 2182 11
imp 1294 2487
imp 719 2488
all 2489
spec 732 20 733
spec 2490 488 2491
spec 2486 1181 2492
mp 711 2493 1176
mp 1289 2494 1346
subst 2419 2433 1515 2483 2495
mp 2418 2432 2496
subst 2417 1516 483 1575 2497
spec 217 2170 294
subst 2414 2415 483 2498 2499
mp 2392 2413 2500
mp 1485 2501 2023
subst 2224 1357 483 1484 2502
subst 2224 483 2215 2391 2503
mp 2221 2222 2504
intro 2505
mp 2181 2219 2506
+ 409 0
= 2508 420
imp 2509 83
all 2510
imp 2511 83
+ 431 0
= 2513 435
imp 2514 83
all 2515
imp 2516 83
+ 435 8
= 2190 2518
imp 2519 83
all 2520
imp 2521 83
imp 157 2522
imp 2517 2523
+ 453 0
= 2525 725
imp 2526 83
all 2527
imp 2528 83
+ 1718 0
+ 725 8
= 2530 2531
imp 2532 83
all 2533
imp 2534 83
imp 92 2535
imp 2529 2536
all 2537
+ 228 54
+ 2539 0
= 2540 96
imp 2541 83
all 2542
imp 2543 83
+ 2539 20
+ 2545 0
= 2546 119
imp 2547 83
all 2548
imp 2549 83
imp 92 2550
imp 2544 2551
all 2552
all 2553
spec 128 417 294
spec 2554 468 2555
spec 2538 164 2556
spec 2524 20 2557
= 190 21
imp 2559 83
all 2560
imp 2561 83
= 2093 54
imp 2563 83
all 2564
imp 2565 83
+ 230 0
= 2567 54
imp 2568 83
all 2569
imp 2570 83
= 2513 2323
imp 2572 83
all 2573
imp 2574 83
imp 298 2575
imp 2571 2576
+ 452 0
= 2578 54
imp 2579 83
all 2580
imp 2581 83
+ 1863 0
= 2583 2323
imp 2584 83
all 2585
imp 2586 83
imp 92 2587
imp 2582 2588
all 2589
+ 228 0
= 2591 96
imp 2592 83
all 2593
imp 2594 83
+ 228 20
+ 2596 0
= 2597 119
imp 2598 83
all 2599
imp 2600 83
imp 92 2601
imp 2595 2602
all 2603
all 2604
spec 128 21 294
spec 2605 54 2606
spec 2590 54 2607
spec 2577 11 2608
= 2567 8
imp 2610 83
all 2611
imp 2612 83
imp 897 2613
spec 94 21 294
spec 2614 54 2615
mp 266 2616 294
mp 2566 2609 2617
= 54 11
spec 2135 11 2136
= 0 21
refl 11
law 2622
subst 2621 11 54 294 2623
mp 2619 2620 2624
mp 2562 2618 2625
mp 2512 2558 2626
mp 2159 2627 294
mp 2177 2507 2628
mp 2169 2171 2629
intro 2630
mp 2160 2162 2631
mp 105 2155 2632
intro 2633
intro 2634
gen 2635
gen 2636
gen 2637
mp 273 382 2638
intro 2639
mp 276 351 2640
intro 2641
mp 279 333 2642
intro 2643
mp 282 332 2644
intro 2645
mp 285 326 2646
intro 2647
intro 2648
v n7
* 2650 8
+ 2651 227
* 226 8
+ 2653 111
+ 2652 2654
= 2655 0
* 228 0
+ 2657 230
+ 2650 226
* 2659 8
+ 2660 452
= 2661 0
+ 70 230
* 96 8
+ 2664 452
+ 2664 0
= 2665 2666
refl 2663
law 2668
subst 2667 230 8 294 2669
+ 64 452
= 2661 2671
refl 2658
law 2673
subst 2672 228 20 294 2674
subst 2662 2663 237 2670 2675
* 0 227
* 0 226
+ 96 111
+ 2678 2679
+ 2677 2680
= 0 2661
+ 2677 2678
+ 2683 2679
* 8 226
* 8 2650
+ 2685 2686
+ 2687 0
+ 2686 0
+ 2685 2689
= 2688 2690
* 20 2650
+ 2692 8
+ 2693 0
+ 2692 11
= 2694 2695
all 2696
spec 26 2677 294
spec 2697 2678 2698
spec 2691 2679 2699
+ 2683 230
+ 2687 452
= 2702 2688
+ 227 0
+ 0 227
= 2704 2705
spec 18 111 294
spec 2706 96 2707
refl 2701
law 2709
subst 2703 230 2679 2708 2710
+ 0 452
= 2661 2712
= 2660 0
+ 227 226
* 2715 0
+ 226 2650
* 2717 8
= 2718 0
+ 234 232
+ 2653 2651
= 2721 0
+ 2677 232
+ 2685 2651
+ 2685 0
= 2724 2725
* 2650 0
* 0 2650
= 2727 2728
spec 66 226 294
spec 2729 0 2730
refl 2723
law 2732
subst 2726 232 2678 2731 2733
+ 0 2651
= 2721 2735
= 232 2678
spec 66 227 294
spec 2737 0 2738
refl 2720
law 2740
subst 2736 234 2677 2739 2741
subst 2722 2723 2683 2734 2742
* 2717 0
+ 232 2727
= 2744 2745
+ 2650 8
* 2747 0
+ 2727 59
= 2748 2749
all 2750
spec 80 227 294
spec 2751 226 2752
spec 2746 0 2753
subst 2719 2720 2683 2743 2754
= 2660 64
+ 2650 0
+ 0 2650
= 2757 2758
spec 18 226 294
spec 2759 227 2760
refl 2657
law 2762
subst 2756 228 2715 2761 2763
subst 2714 2716 2683 2755 2764
subst 2713 2657 2683 2765 2674
subst 2662 2701 2684 2711 2766
subst 2662 2684 2681 2700 2767
subst 2682 2658 2681 2768 2674
+ 2678 111
+ 2677 96
+ 2770 2771
+ 2686 227
+ 2685 111
+ 2773 2774
= 2775 0
+ 2677 2679
+ 2678 2777
+ 2686 2725
= 2779 2690
v n8
* 20 2781
+ 2782 11
+ 2782 0
+ 8 2784
= 2783 2785
all 2786
spec 37 2678 294
spec 2787 2677 2788
spec 2780 2679 2789
+ 111 2771
+ 2678 2791
+ 227 2774
+ 2686 2793
= 2794 2689
= 2793 0
+ 2677 230
+ 2685 452
= 2798 2725
refl 2797
law 2800
subst 2799 230 2679 2708 2801
+ 227 2725
+ 2685 2704
= 2803 2804
+ 226 11
+ 226 0
+ 8 2807
= 2806 2808
all 2809
spec 37 111 294
spec 2810 2677 2811
spec 2805 96 2812
subst 2796 2797 2777 2802 2813
refl 2792
law 2815
subst 2795 2791 2777 2814 2816
+ 2773 0
+ 2686 2704
= 2818 2819
+ 2782 8
+ 2821 0
= 2822 2783
all 2823
spec 26 2678 294
spec 2824 111 2825
spec 2820 2771 2826
subst 2776 2792 2778 2817 2827
subst 2776 2778 2681 2790 2828
+ 2770 235
+ 2773 2654
= 2831 2818
+ 0 111
= 2654 2833
refl 235
law 2835
subst 2834 234 2677 2739 2836
refl 2830
law 2838
subst 2832 235 2771 2837 2839
+ 0 2654
= 2655 2841
= 2652 2705
refl 233
law 2844
subst 2843 232 2678 2731 2845
refl 236
law 2847
subst 2842 233 2770 2846 2848
subst 2656 2830 2772 2840 2849
subst 2656 2772 2681 2829 2850
subst 2656 2681 2658 2769 2851
subst 2656 2658 237 2676 2852
intro 2853
intro 2854
gen 2855
gen 2856
gen 2857
gen 2858
gen 2859
gen 2860
gen 2861
mp 247 2649 2862
intro 2863
+ 498 8
= 0 2865
= 2865 0
spec 6 0 294
= 2865 16
refl 220
law 2870
subst 2869 219 1 1110 2871
subst 2867 5 0 2868 2872
subst 2866 220 0 2873 2871
subst 208 0 220 2874 294
intro 2875
gen 2876
gen 2877
gen 2878
mp 225 2864 2879
intro 2880
+ 0 54
spec 18 0 294
spec 17 54 2883
+ 8 54
= 0 2885
= 2885 0
s 2
s 1100
= 2889 164
refl 2888
law 2891
subst 2890 2 0 1143 2892
addS 0 1
law 2894
subst 2887 2888 164 2893 2895
refl 2882
law 2897
subst 2886 2882 164 2896 2898
subst 2310 2882 190 2884 2899
gen 2900
mp 218 2881 2901
intro 2902
= 230 0
+ 8 20
+ 20 96
= 2906 28
refl 2905
law 2908
subst 2907 20 0 294 2909
+ 0 96
= 230 2911
refl 209
law 2913
subst 2912 96 8 294 2914
subst 2904 2905 11 2910 2915
intro 2916
intro 2917
gen 2918
gen 2919
gen 2920
gen 2921
mp 216 2903 2922
intro 2923
imp 175 83
spec 201 0 294
spec 200 8 2926
mp 2925 2927 294
mp 157 294 2928
intro 2929
dne 2930
intro 2931
gen 2932
gen 2933
mp 206 2924 2934
intro 2935
= 0 8
imp 2937 83
spec 181 0 294
spec 180 8 2939
imp 105 83
imp 2941 386
spec 177 8 294
spec 2942 0 2943
mp 171 2944 294
mp 175 2940 2945
imp 208 105
spec 94 8 294
spec 2947 0 2948
refl 0
law 2950
subst 2937 0 8 294 2951
mp 88 2949 2952
mp 92 294 2953
intro 2954
mp 2938 2946 2955
intro 2956
gen 2957
gen 2958
mp 202 2936 2959
intro 2960
imp 86 194
spec 146 1 294
spec 2962 0 2963
mp 86 2964 314
gen 2965
mp 195 2961 2966
intro 2967
+ 20 54
+ 2969 0
= 2970 2885
imp 2971 83
all 2972
imp 2973 83
+ 111 8
+ 2975 0
= 2976 21
imp 2977 83
all 2978
imp 2979 83
= 112 20
imp 2981 83
all 2982
imp 2983 83
imp 2980 2984
all 2985
spec 137 8 294
spec 2986 0 2987
spec 135 54 2988
= 140 2885
imp 2990 83
all 2991
imp 2992 83
= 2970 139
imp 2994 83
all 2995
imp 2996 83
+ 96 54
+ 2998 0
= 2999 388
imp 3000 83
all 3001
imp 3002 83
= 2999 8
imp 3004 83
all 3005
imp 3006 83
imp 393 3007
imp 3003 3008
+ 111 54
+ 3010 0
= 3011 20
imp 3012 83
all 3013
imp 3014 83
= 3011 8
imp 3016 83
all 3017
imp 3018 83
imp 92 3019
imp 3015 3020
all 3021
spec 109 2885 294
spec 3022 9 3023
spec 3009 2882 3024
= 2885 9
= 2969 0
imp 3027 3007
spec 94 2885 294
spec 3028 9 3029
= 0 139
= 28 45
spec 18 8 294
spec 3032 54 3033
= 0 2969
s 1317
= 3036 164
refl 2889
law 3038
subst 3037 1100 8 1102 3039
addS 8 1
law 3041
subst 3027 2889 9 3040 3042
refl 2885
law 3044
subst 3035 2885 9 3043 3045
subst 2314 2885 2323 3034 3046
refl 9
law 3048
subst 3031 9 2323 3047 3049
subst 3027 2323 9 3050 3034
mp 3026 3030 3051
mp 2997 3025 3052
= 10 2885
imp 3054 83
all 3055
imp 3056 83
= 389 139
imp 3058 83
all 3059
imp 3060 83
imp 157 393
imp 3061 3062
= 396 20
imp 3064 83
all 3065
imp 3066 83
imp 92 400
imp 3067 3068
all 3069
spec 109 9 294
spec 3070 164 3071
spec 3063 2882 3072
mp 144 3073 294
= 164 2882
imp 2310 157
spec 94 164 294
spec 3076 2882 3077
subst 2886 2882 190 2884 2898
subst 2310 190 2882 3079 2900
mp 3075 3078 3080
mp 3057 3074 3081
mp 2993 3053 3082
mp 2974 2989 3083
intro 3084
gen 3085
gen 3086
mp 189 2968 3087
intro 3088
= 140 20
imp 3090 83
all 3091
imp 3092 83
spec 152 8 294
= 389 20
imp 3095 83
all 3096
imp 3097 83
imp 92 393
imp 3098 3099
spec 3070 0 3071
spec 3100 8 3101
imp 208 83
imp 3103 393
imp 105 3104
spec 181 8 294
spec 3105 0 3106
mp 92 3107 294
mp 158 3108 294
mp 157 3102 3109
mp 175 3110 294
mp 3093 3094 3111
intro 3112
dne 3113
intro 3114
intro 3115
gen 3116
gen 3117
mp 186 3089 3118
intro 3119
spec 169 0 294
mp 163 3121 294
= 396 96
imp 3123 83
all 3124
imp 3125 83
spec 3124 0 294
+ 395 8
= 3128 0
= 0 96
= 0 117
refl 119
law 3132
subst 3131 119 20 294 3133
refl 20
law 3135
subst 3130 20 119 3134 3136
= 3128 112
refl 8
law 3139
subst 268 8 164 294 3140
+ 54 2911
+ 96 164
+ 111 9
= 0 3144
= 3144 0
+ 96 190
+ 111 2323
= 3148 0
+ 54 97
+ 54 2975
= 3151 190
= 112 2833
spec 18 96 294
spec 3153 0 3154
refl 3150
law 3156
subst 3152 97 2911 3155 3157
+ 111 190
+ 54 112
= 3159 3160
+ 227 11
+ 8 2704
= 3162 3163
all 3164
spec 37 96 294
spec 3165 54 3166
spec 3161 0 3167
subst 3149 3150 3142 3158 3168
= 3144 112
refl 3143
law 3171
subst 3170 164 190 2900 3172
subst 3146 3147 3142 3169 3173
subst 3145 3143 3142 3174 3172
+ 659 0
+ 1295 8
= 3177 0
+ 1295 0
= 3179 3160
+ 2323 0
= 3181 468
all 3182
spec 26 54 294
spec 3183 96 3184
spec 3180 0 3185
subst 3178 3150 3142 3158 3186
= 3128 16
spec 3153 54 3154
= 0 3010
= 3010 0
+ 96 1
s 3192
+ 111 1
s 3194
= 3195 164
add0 96
law 3197
refl 3193
law 3199
subst 3196 3192 96 3198 3200
addS 96 1
law 3202
subst 3191 3193 388 3201 3203
refl 2998
law 3205
subst 3190 2998 388 3204 3206
subst 720 2998 659 3189 3207
refl 389
law 3209
subst 3188 388 659 3208 3210
subst 3129 3176 3142 3187 3211
subst 3129 3142 3143 3175 3212
subst 3138 164 8 3141 3213
subst 3129 119 20 3137 3214
mp 3095 3127 3215
intro 3216
mp 3126 294 3217
intro 3218
gen 3219
mp 167 3122 3220
intro 3221
dne 3222
mp 3098 294 3223
intro 3224
= 96 97
subst 2937 0 1 294 2951
= 0 3192
refl 1317
law 3229
subst 3228 1317 20 1319 3230
subst 3226 1 0 3227 3231
subst 1290 28 8 294 3232
mp 40 294 3233
intro 3234
dne 3235
mp 3098 294 3236
intro 3237
mp 163 3225 3238
intro 3239
dne 3240
mp 3098 294 3241
intro 3242
gen 3243
mp 91 294 3244
intro 3245
dne 3246
intro 3247
intro 3248
gen 3249
gen 3250
mp 182 3120 3251
intro 3252
= 11 139
imp 3254 83
all 3255
imp 3256 83
imp 203 3257
all 3258
imp 177 3259
all 3260
imp 86 83
= 11 1
imp 3263 83
all 3264
imp 3265 83
imp 3262 3266
all 3267
ind 177
mp 86 294 314
intro 3270
dne 3271
intro 3272
gen 3273
mp 3268 3269 3274
= 28 388
imp 3276 83
all 3277
imp 3278 83
= 11 395
imp 3280 83
all 3281
imp 3282 83
spec 146 0 294
spec 145 20 3284
= 112 8
imp 3286 83
all 3287
imp 3288 83
imp 3289 83
imp 3290 405
spec 3291 0 294
= 396 9
imp 3293 83
all 3294
imp 3295 83
imp 3289 3296
spec 146 20 294
spec 3297 0 3298
mp 105 3299 294
subst 400 164 8 3141 3300
mp 3098 294 3301
intro 3302
mp 2941 3292 3303
mp 386 3285 3304
subst 3283 164 8 3141 3305
mp 3279 294 3306
intro 3307
gen 3308
mp 167 3122 3309
intro 3310
dne 3311
mp 3257 294 3312
intro 3313
= 11 388
imp 3315 83
all 3316
imp 3317 83
spec 86 9 294
subst 3318 1 0 3227 3319
mp 3257 294 3320
intro 3321
mp 163 3314 3322
intro 3323
dne 3324
intro 3325
gen 3326
intro 3327
gen 3328
mp 3261 3275 3329
mp 178 3253 3330
intro 3331
= 164 1
imp 3333 83
= 9 164
imp 3335 83
all 3336
imp 3337 83
imp 3334 3338
imp 169 3339
all 3340
imp 2016 83
= 1 164
imp 3343 83
all 3344
imp 3345 83
imp 3342 3346
ind 169
mp 2016 294 317
intro 3349
dne 3350
intro 3351
mp 3347 3348 3352
= 164 164
spec 3336 0 294
refl 164
law 3356
mp 3354 3355 3357
intro 3358
intro 3359
intro 3360
gen 3361
mp 3341 3353 3362
mp 170 3332 3363
intro 3364
mp 157 3102 294
spec 94 0 294
spec 93 8 3367
subst 268 8 0 294 3140
mp 2937 3368 3369
mp 175 3366 3370
mp 3093 3094 3371
intro 3372
intro 3373
gen 3374
gen 3375
mp 161 3365 3376
intro 3377
nz 0
law 3379
+ 8 164
= 3381 1100
+ 0 9
= 3383 2
= 9 1
imp 3384 3385
+ 0 139
= 3387 16
= 139 8
imp 3388 3389
all 3390
spec 49 164 294
spec 3391 1 3392
spec 3386 8 3393
+ 20 9
= 3395 0
+ 139 8
= 3397 0
= 0 1317
refl 1100
law 3400
subst 3399 1100 8 1102 3401
subst 3398 8 1100 3402 294
+ 54 16
= 0 3397
+ 902 8
= 3406 0
= 420 190
spec 3032 0 3033
refl 468
law 3410
subst 3408 11 16 3409 3411
+ 54 28
= 2109 3413
spec 3183 8 3184
spec 3414 0 3415
subst 3407 468 3404 3412 3416
= 3397 16
refl 10
law 3419
subst 3418 9 2323 3047 3420
subst 3398 3181 3404 3417 3421
subst 3405 10 3404 3422 3420
+ 8 190
+ 20 2323
= 3425 0
+ 20 190
= 3427 3413
+ 96 11
+ 8 97
= 3429 3430
all 3431
spec 37 8 294
spec 3432 54 3433
spec 3428 0 3434
subst 3426 468 3404 3412 3435
= 3395 28
refl 3381
law 3438
subst 3437 164 190 2900 3439
subst 3396 3424 3404 3436 3440
subst 3396 3404 10 3423 3441
subst 3396 10 1100 3403 3442
mp 3382 3394 3443
mp 3333 3380 3444
mp 83 294 3445
intro 3446
gen 3447
mp 150 294 3448
intro 3449
dne 3450
intro 3451
gen 3452
mp 153 3378 3453
intro 3454
spec 3059 0 294
+ 388 8
= 3457 164
= 0 119
refl 28
law 3460
subst 3459 28 8 294 3461
subst 268 8 28 3462 3140
= 3457 0
+ 54 45
s 28
s 119
= 0 3467
= 3467 0
+ 45 54
+ 8 96
+ 3471 54
= 3472 0
+ 0 902
= 3424 468
spec 37 0 294
spec 36 54 3476
spec 3475 20 3477
+ 0 2969
+ 8 2998
= 3480 11
= 97 2911
spec 18 20 294
spec 3482 54 3483
refl 3479
law 3485
subst 3481 2969 902 3484 3486
+ 3471 0
= 3488 3430
spec 26 0 294
spec 25 20 3490
spec 3489 54 3491
subst 3473 3479 3474 3487 3492
subst 3473 3474 3465 3478 3493
s 45
= 0 3472
+ 45 1
s 3497
+ 3471 1
s 3499
= 3500 164
add0 45
law 3502
refl 3498
law 3504
subst 3501 3497 45 3503 3505
addS 45 1
law 3507
subst 3473 3498 3495 3506 3508
refl 3470
law 3510
subst 3496 3470 3495 3509 3511
= 3467 164
spec 3482 0 3483
refl 3466
law 3515
subst 3513 28 45 3514 3516
subst 3469 3495 3470 3512 3517
subst 3469 3470 3465 3494 3518
subst 3468 3466 3465 3519 3516
+ 659 8
= 3521 0
+ 54 119
= 3523 190
refl 3413
law 3525
subst 3524 28 45 3514 3526
= 3176 3150
spec 3183 20 3184
spec 3528 0 3529
subst 3522 3413 3465 3527 3530
= 3457 16
= 0 2998
= 2998 0
= 3193 164
refl 3036
law 3536
subst 3535 1317 20 1319 3537
addS 20 1
law 3539
subst 3534 3036 139 3538 3540
refl 2969
law 3542
subst 3533 2969 139 3541 3543
subst 714 2969 902 3484 3544
refl 140
law 3546
subst 3532 139 902 3545 3547
subst 3464 2109 3465 3531 3548
subst 3464 3465 3466 3520 3549
subst 3458 28 8 3463 3550
mp 141 3456 3551
intro 3552
mp 3061 294 3553
intro 3554
gen 3555
mp 91 294 3556
intro 3557
dne 3558
intro 3559
gen 3560
gen 3561
mp 147 3455 3562
intro 3563
spec 114 0 294
+ 97 8
= 3566 21
= 2976 97
= 2975 96
imp 3568 3569
+ 1982 0
= 3571 11
= 1982 8
imp 3572 3573
all 3574
spec 43 97 294
spec 3575 20 3576
spec 3570 8 3577
+ 2975 20
= 3579 0
+ 0 3471
+ 117 8
= 0 3582
= 3582 0
+ 20 111
+ 3585 8
= 3586 0
+ 8 2911
spec 3432 0 3433
spec 35 96 3589
+ 20 2975
= 3591 28
refl 3430
law 3593
subst 3592 97 2911 3155 3594
+ 3585 0
+ 20 112
= 3596 3597
= 130 3429
all 3599
spec 26 8 294
spec 3600 96 3601
spec 3598 0 3602
subst 3587 3430 3588 3595 3603
subst 3587 3588 3581 3590 3604
= 3582 16
spec 3153 8 3154
refl 130
law 3608
subst 3606 119 3471 3607 3609
subst 3584 3488 3581 3605 3610
subst 3583 130 3581 3611 3609
+ 2911 8
+ 8 111
+ 3614 20
= 3615 0
+ 0 119
+ 8 117
= 3618 11
refl 3617
law 3620
subst 3619 119 3471 3607 3621
+ 3614 0
+ 8 112
= 3623 3624
spec 25 96 3490
spec 3625 8 3626
subst 3616 3617 3581 3622 3627
= 3579 45
refl 3566
law 3630
subst 3629 97 2911 3155 3631
subst 3580 3613 3581 3628 3632
subst 3580 3581 130 3612 3633
subst 3580 130 21 294 3634
mp 3567 3578 3635
mp 98 3565 3636
intro 3637
mp 116 294 3638
intro 3639
gen 3640
mp 133 294 3641
intro 3642
dne 3643
intro 3644
gen 3645
gen 3646
gen 3647
mp 138 3564 3648
intro 3649
+ 227 96
+ 3651 0
= 3652 117
imp 3653 83
all 3654
imp 3655 83
+ 226 111
+ 3657 0
= 3658 3651
imp 3659 83
all 3660
imp 3661 83
+ 3651 11
= 3663 117
spec 3660 11 294
+ 3657 21
= 3666 2911
+ 227 8
= 0 227
+ 226 20
= 0 3670
refl 3668
law 3672
subst 3671 3668 111 294 3673
refl 111
law 3675
subst 3669 111 3668 3674 3676
+ 3670 0
= 3666 3678
= 0 2975
refl 97
law 3681
subst 3680 97 20 294 3682
subst 3130 20 97 3683 3136
= 3666 0
+ 96 227
+ 8 3686
+ 0 3687
+ 3668 97
+ 3670 2975
= 0 3690
= 3690 0
+ 8 227
+ 3693 2911
+ 20 226
+ 3695 3614
= 3696 0
+ 0 3686
+ 8 3698
spec 35 3686 3589
+ 227 2911
+ 8 3701
+ 226 3614
+ 20 3703
= 3704 28
= 3703 0
+ 0 3651
+ 8 3657
= 3708 11
+ 0 226
= 2807 3710
spec 18 227 294
spec 3711 96 3712
refl 3707
law 3714
subst 3709 3651 3686 3713 3715
+ 2650 11
+ 8 2757
= 3717 3718
all 3719
spec 37 227 294
spec 3720 0 3721
spec 2809 96 3722
subst 3706 3707 3698 3716 3723
refl 3702
law 3725
subst 3705 3701 3698 3724 3726
+ 3695 0
+ 20 2807
= 3728 3729
spec 3600 227 3601
spec 3730 2911 3731
subst 3697 3702 3699 3727 3732
subst 3697 3699 3688 3700 3733
+ 3693 97
+ 3695 2975
= 3736 3728
refl 3735
law 3738
subst 3737 97 2911 3155 3739
+ 0 2975
= 3690 3741
spec 3711 8 3712
refl 3689
law 3744
subst 3742 3668 3693 3743 3745
subst 3692 3735 3694 3740 3746
subst 3692 3694 3688 3734 3747
subst 3691 3689 3688 3748 3745
+ 3686 16
+ 111 226
+ 3751 2905
= 3752 0
+ 0 3693
+ 96 3754
+ 8 3695
+ 111 3756
= 3757 0
+ 96 3693
+ 0 3759
+ 111 3695
+ 8 3761
= 3762 11
+ 111 28
= 3764 3597
spec 3165 8 3166
spec 3765 227 3766
refl 3760
law 3768
subst 3763 3759 3687 3767 3769
+ 111 11
= 3771 3624
spec 3165 0 3166
spec 3772 3693 3773
subst 3758 3760 3688 3770 3774
+ 227 16
+ 96 3776
+ 226 2905
+ 111 3778
= 3779 112
= 3778 0
+ 0 3668
+ 8 3670
= 3783 11
refl 3782
law 3785
subst 3784 3668 3693 3743 3786
spec 2809 8 3722
subst 3781 3782 3754 3787 3788
refl 3777
law 3790
subst 3780 3776 3754 3789 3791
+ 3751 0
+ 111 2807
= 3793 3794
+ 3668 0
= 3796 3162
all 3797
spec 26 96 294
spec 3798 227 3799
spec 3795 16 3800
subst 3753 3777 3755 3792 3801
subst 3753 3755 3688 3775 3802
+ 3686 11
+ 3751 21
= 3805 3793
refl 3804
law 3807
subst 3806 11 16 3409 3808
+ 0 21
= 3666 3810
refl 3663
law 3812
subst 3811 3651 3686 3713 3813
subst 3685 3804 3750 3809 3814
subst 3685 3750 3688 3803 3815
subst 3685 3688 3689 3749 3816
subst 3679 97 20 3684 3817
subst 3667 3668 111 3677 3818
mp 3664 3665 3819
intro 3820
mp 3662 294 3821
intro 3822
gen 3823
mp 100 294 3824
intro 3825
dne 3826
mp 3656 294 3827
intro 3828
gen 3829
mp 115 294 3830
intro 3831
dne 3832
intro 3833
intro 3834
gen 3835
gen 3836
gen 3837
gen 3838
mp 129 3650 3839
intro 3840
= 2704 96
imp 3842 83
all 3843
imp 3844 83
= 3771 20
spec 3843 11 294
+ 227 21
= 3848 0
= 3848 16
= 0 111
= 0 1982
refl 2975
law 3853
subst 3852 2975 96 294 3854
refl 96
law 3856
subst 3851 96 2975 3855 3857
+ 0 3614
+ 1982 8
= 0 3860
= 3860 0
+ 20 227
+ 3863 8
= 3864 0
+ 8 2833
spec 35 111 3589
+ 20 3668
= 3868 28
spec 2706 0 2707
refl 3624
law 3871
subst 3869 112 2833 3870 3872
+ 3863 0
+ 20 2704
= 3874 3875
spec 3600 111 3601
spec 3876 0 3877
subst 3865 3624 3866 3873 3878
subst 3865 3866 3859 3867 3879
= 3860 16
spec 2706 8 2707
refl 2976
law 3883
subst 3881 2975 3614 3882 3884
subst 3862 3623 3859 3880 3885
subst 3861 2976 3859 3886 3884
+ 111 16
+ 227 2905
= 3889 0
+ 8 1982
= 3891 11
refl 3741
law 3893
subst 3892 2975 3614 3882 3894
spec 2810 0 2811
spec 3164 8 3896
subst 3890 3741 3859 3895 3897
= 3848 2704
refl 3771
law 3900
subst 3899 11 16 3409 3901
subst 3849 3888 3859 3898 3902
subst 3849 3859 2976 3887 3903
subst 3850 2975 96 3858 3904
subst 3849 97 20 3684 3905
mp 3846 3847 3906
intro 3907
mp 3845 294 3908
intro 3909
gen 3910
mp 100 294 3911
intro 3912
dne 3913
mp 2984 294 3914
intro 3915
gen 3916
mp 100 294 3917
intro 3918
dne 3919
intro 3920
intro 3921
gen 3922
gen 3923
gen 3924
mp 110 3841 3925
intro 3926
= 1100 0
spec 90 1 294
= 1317 0
subst 3930 8 0 294 1102
mp 3928 3929 3931
intro 3932
intro 3933
gen 3934
gen 3935
mp 95 3927 3936
intro 3937
spec 84 0 294
mp 6 3939 2868
intro 3940
gen 3941
mp 87 3938 3942
intro 3943
* 209 8
= 3945 0
* 0 21
* 8 209
= 3948 0
* 0 20
+ 3950 64
* 8 96
* 8 20
+ 3952 3953
= 3954 0
+ 70 64
+ 2664 3953
= 3957 2666
spec 66 0 294
spec 65 8 3959
refl 3956
law 3961
subst 3958 64 59 3960 3962
+ 0 3953
= 3954 3964
spec 65 20 3959
refl 3951
law 3967
subst 3965 3950 70 3966 3968
subst 3955 3956 77 3963 3969
* 8 97
+ 3952 59
= 3971 3972
spec 74 0 294
spec 73 20 3974
spec 3973 8 3975
subst 3949 3951 77 3970 3976
* 209 0
* 0 209
= 3978 3979
spec 66 21 294
spec 3980 0 3981
subst 3946 3947 77 3977 3982
gen 3983
gen 3984
gen 3985
mp 81 3944 3986
intro 3987
* 20 3381
* 20 164
+ 69 3990
= 3989 3991
imp 72 3992
all 3993
* 8 2
* 8 1
+ 59 3996
= 3995 3997
ind 72
* 20 1100
= 4000 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 4004 4005
* 20 1
= 0 4007
mul0 8
law 4009
refl 3996
law 4011
subst 4008 3996 1 4010 4012
refl 4003
law 4014
subst 4006 1 3996 4013 4015
= 0 4004
add0 59
law 4018
subst 4017 4003 59 4019 4015
subst 4002 4003 3997 4016 4020
= 4000 70
refl 3995
law 4023
subst 4022 2 0 1143 4024
subst 4001 59 3997 4021 4025
mp 3998 3999 4026
* 96 3395
= 4028 0
* 20 12
s 21
* 96 4031
= 4032 0
+ 68 20
* 96 21
+ 4035 96
= 4036 0
+ 71 20
* 96 20
+ 4039 2664
+ 4040 96
= 4041 0
+ 70 20
+ 69 4043
+ 2664 96
+ 4039 4045
+ 4039 0
= 4046 4047
* 96 9
= 0 4049
mulS 20 0
law 4051
refl 3990
law 4053
subst 4050 3990 4043 4052 4054
refl 4044
law 4056
subst 4048 4043 3990 4055 4057
+ 4040 0
+ 4039 2666
= 4059 4060
* 111 96
+ 4062 8
+ 4063 0
+ 4062 11
= 4064 4065
all 4066
spec 26 69 294
spec 4067 70 4068
spec 4061 20 4069
subst 4042 4044 3991 4058 4070
= 4036 2911
refl 4034
law 4073
subst 4072 68 71 294 4074
subst 4037 4038 3991 4071 4075
mulS 20 11
law 4077
subst 4033 4034 3991 4076 4078
* 96 0
= 4028 4080
addS 8 0
law 4082
refl 3989
law 4084
subst 4081 3381 12 4083 4085
subst 4029 4030 3991 4079 4086
intro 4087
gen 4088
mp 3994 4027 4089
gen 4090
gen 4091
mp 75 3988 4092
intro 4093
* 8 164
* 164 8
= 4095 4096
imp 65 4097
all 4098
* 0 1
= 4100 51
ind 65
= 3996 0
= 0 489
refl 51
law 4105
subst 4104 51 1 1131 4106
mul0 0
law 4108
subst 4103 1 51 4107 4109
mp 4101 4102 4110
* 20 9
= 4112 0
+ 59 8
+ 69 20
= 4115 0
+ 64 8
* 9 20
= 0 4118
spec 62 0 294
spec 61 8 4120
refl 4096
law 4122
subst 4119 4096 4117 4121 4123
= 4115 45
refl 4114
law 4126
subst 4125 59 64 294 4127
subst 4116 4117 4096 4124 4128
mulS 8 0
law 4130
subst 4113 4114 4096 4129 4131
intro 4132
gen 4133
mp 4099 4111 4134
gen 4135
mp 67 4094 4136
intro 4137
* 9 164
+ 4095 164
= 4139 4140
imp 61 4141
all 4142
* 164 1
+ 4100 1
= 4144 4145
ind 61
* 9 1
= 4148 0
+ 3996 1
= 0 4150
add0 4100
law 4152
refl 4145
law 4154
subst 4151 4145 4100 4153 4155
= 0 3996
refl 4100
law 4158
subst 4157 4100 1 4109 4159
subst 308 4100 4145 4156 4160
mul0 164
law 4162
subst 4149 1 4145 4161 4163
mp 4146 4147 4164
* 139 9
= 4166 0
+ 58 9
* 139 8
+ 4169 139
= 4170 0
+ 60 9
+ 69 8
+ 4173 139
= 4174 0
+ 60 8
s 4176
+ 4173 20
s 4178
= 4179 0
+ 4114 0
s 4181
+ 4115 8
s 4183
= 4184 0
+ 4114 164
+ 4115 9
= 4187 3383
= 0 4112
refl 4095
law 4190
subst 4189 4095 4114 4131 4191
refl 4186
law 4193
subst 4188 4114 4095 4192 4194
= 0 4187
addS 4114 0
law 4197
subst 4196 4186 4182 4198 4194
subst 4185 4186 4140 4195 4199
= 4179 164
+ 4173 0
+ 4005 8
= 4202 4203
+ 4039 8
+ 4205 0
+ 4047 8
= 4206 4207
all 4208
spec 32 59 294
spec 4209 0 4210
spec 4204 8 4211
refl 4177
law 4213
subst 4201 4176 4181 4212 4214
subst 4180 4182 4140 4200 4215
addS 60 8
law 4217
subst 4175 4177 4140 4216 4218
= 4170 3387
refl 4168
law 4221
subst 4220 58 60 294 4222
subst 4171 4172 4140 4219 4223
mulS 9 0
law 4225
subst 4167 4168 4140 4224 4226
intro 4227
gen 4228
mp 4143 4165 4229
gen 4230
mp 63 4138 4231
intro 4232
* 54 164
= 4234 164
imp 56 4235
all 4236
* 54 1
= 4238 1
ind 56
mul0 54
law 4241
mp 4239 4240 4242
* 54 9
= 4244 0
+ 479 54
= 4246 0
s 1267
+ 479 1
s 4249
= 4250 0
s 55
s 479
= 4253 164
refl 4252
law 4255
subst 4254 55 0 294 4256
= 4250 164
add0 55
law 4259
refl 4248
law 4261
subst 4258 1267 55 4260 4262
subst 4251 4252 164 4257 4263
addS 55 1
law 4265
subst 4247 4248 164 4264 4266
mulS 54 0
law 4268
subst 4245 642 164 4267 4269
intro 4270
gen 4271
mp 4237 4243 4272
mp 57 4233 4273
intro 4274
* 1 164
= 4276 1
imp 52 4277
all 4278
* 1 1
= 4280 1
ind 52
mul0 1
law 4283
mp 4281 4282 4284
* 1 9
= 4286 0
+ 489 1
= 4288 0
add0 51
law 4290
subst 4289 51 1 294 4291
mulS 1 0
law 4293
subst 4287 844 1 4292 4294
intro 4295
gen 4296
mp 4279 4285 4297
mp 53 4275 4298
intro 4299
= 97 28
= 96 20
imp 4301 4302
= 112 11
imp 4304 1082
all 4305
spec 43 20 294
spec 4306 8 4307
spec 4303 0 4308
= 119 0
= 3471 0
spec 17 8 2883
subst 4311 16 11 4312 294
subst 4310 45 11 4313 3514
mp 39 4309 4314
intro 4315
gen 4316
gen 4317
gen 4318
mp 50 4300 4319
intro 4320
+ 20 164
= 4322 3381
imp 4323 40
imp 41 4324
all 4325
= 1100 2
imp 4327 88
ind 41
subst 3930 2 0 1143 294
subst 208 1100 0 4330 3402
intro 4331
mp 4328 4329 4332
= 3466 12
inj 28 11
law 4335
+ 96 9
= 4337 0
subst 4338 3381 12 4083 294
= 0 4337
addS 20 0
law 4341
refl 4322
law 4343
subst 4340 4322 3466 4342 4344
subst 3469 4322 12 4339 4345
mp 4334 4336 4346
mp 39 294 4347
intro 4348
intro 4349
gen 4350
mp 4326 4333 4351
gen 4352
gen 4353
mp 44 4321 4354
intro 4355
+ 96 21
= 4357 0
+ 209 8
= 4359 0
+ 2905 0
+ 2906 0
+ 20 97
= 4362 4363
spec 3600 20 3601
spec 4364 0 4365
= 4359 16
spec 3482 8 3483
refl 22
law 4369
subst 4367 21 2905 4368 4370
subst 4360 4361 34 4366 4371
= 0 4359
+ 96 28
= 2093 4374
= 2976 3771
all 4376
spec 26 20 294
spec 4377 8 4378
spec 4375 0 4379
subst 4373 22 23 4380 4370
subst 4358 22 34 4372 4381
gen 4382
gen 4383
gen 4384
mp 38 4356 4385
intro 4386
+ 20 16
+ 119 20
= 0 4389
spec 4377 0 4378
spec 3599 8 4391
refl 29
law 4393
subst 4390 29 4388 4392 4394
= 4357 97
refl 23
law 4397
subst 4396 11 16 3409 4398
subst 4358 4388 29 4395 4399
subst 4360 23 29 4400 4380
gen 4401
gen 4402
gen 4403
mp 33 4387 4404
intro 4405
+ 21 164
+ 20 3381
= 4407 4408
imp 24 4409
all 4410
+ 11 1
+ 8 2
= 4412 4413
ind 24
+ 21 1
= 4416 0
= 21 28
= 0 1100
refl 2
law 4420
subst 4419 2 0 1143 4421
subst 4418 0 2 4422 2623
add0 11
law 4424
subst 4417 11 4413 4423 4425
mp 4414 4415 4426
+ 209 9
= 4428 0
s 22
s 4359
= 4431 0
s 23
s 4357
= 4434 0
+ 20 12
+ 96 4031
= 4437 97
= 0 3395
subst 4439 3381 12 4083 3439
refl 4436
law 4441
subst 4438 12 3381 4440 4442
= 0 4437
addS 20 11
law 4445
subst 4444 4436 4433 4446 4442
subst 4435 4436 4408 4443 4447
= 4431 164
refl 4430
law 4450
subst 4449 22 23 294 4451
subst 4432 4433 4408 4448 4452
addS 21 0
law 4454
subst 4429 4430 4408 4453 4455
intro 4456
gen 4457
mp 4411 4427 4458
gen 4459
gen 4460
mp 27 4406 4461
intro 4462
+ 164 8
= 3381 4464
imp 17 4465
all 4466
= 2 5
ind 17
= 0 1094
refl 5
law 4471
subst 4470 5 0 2868 4472
subst 3928 0 5 4473 1143
mp 4468 4469 4474
= 4031 0
s 16
+ 9 20
= 0 4478
spec 14 0 294
spec 13 8 4480
refl 4464
law 4482
subst 4479 4464 4477 4481 4483
= 4031 164
refl 12
law 4486
subst 4485 11 16 294 4487
subst 4476 4477 4464 4484 4488
subst 3396 12 4464 4489 4083
intro 4490
gen 4491
mp 4467 4475 4492
gen 4493
mp 19 4463 4494
intro 4495
+ 9 164
s 3381
= 4497 4498
imp 13 4499
all 4500
+ 164 1
= 4502 2888
ind 13
+ 9 1
= 4505 0
subst 3335 0 2 4422 3357
add0 164
law 4508
subst 4506 164 2888 4507 4509
mp 4503 4504 4510
+ 139 9
= 4512 0
s 10
s 3397
= 4515 0
s 12
s 4031
= 4518 164
refl 4517
law 4520
subst 4519 12 3381 4440 4521
= 4515 164
refl 4514
law 4524
subst 4523 10 12 294 4525
subst 4516 4517 4498 4522 4526
addS 9 0
law 4528
subst 4513 4514 4498 4527 4529
intro 4530
gen 4531
mp 4501 4511 4532
gen 4533
mp 15 4496 4534
intro 4535
+ 1 164
= 4537 164
imp 6 4538
all 4539
ind 6
mp 843 4541 1108
+ 1 9
= 4543 0
s 5
s 1094
= 4546 164
refl 4545
law 4548
subst 4547 5 0 294 4549
addS 1 0
law 4551
subst 4544 4545 164 4550 4552
intro 4553
gen 4554
mp 4540 4542 4555
mp 7 4536 4556
intro 4557
gen 1143
mp 4 4558 4559"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1 bodyOk))
theorem exportedNegative :
    (((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 = 0) → False) → (n0 = (Nat.succ 0))))) → (((((0 = (Nat.succ 0)) → False) → (((((∀ n0 : Nat, ((((Nat.succ 0) + n0) = (Nat.succ 0)) → False)) → False) → ((((((∀ n0 : Nat, ((((Nat.succ 0) + n0) = 0) → False)) → False) → False) → ((((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = 0) → False)) → False) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) = (Nat.succ 0)) → (((n1 + n2) = (Nat.succ 0)) → (n2 = n0)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0)))) → (((n0 = 0) → False) → (n0 = (Nat.succ 0))))) ∧ (((0 = (Nat.succ 0)) → False) ∧ ((∃ n0 : Nat, (((Nat.succ 0) + n0) = (Nat.succ 0))) ∧ (((∃ n0 : Nat, (((Nat.succ 0) + n0) = 0)) → False) ∧ (((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = 0)) → False) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) = (Nat.succ 0)) → (((n1 + n2) = (Nat.succ 0)) → (n2 = n0))))))))))) :=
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
