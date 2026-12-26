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
z
s 1
+ 0 2
v n0
+ 3 4
v n1
= 5 6
bot
imp 7 8
all 9
imp 10 8
s 0
+ 12 4
= 13 6
imp 14 8
all 15
imp 16 8
imp 11 17
all 18
all 19
s 3
+ 21 4
+ 6 2
= 22 23
imp 24 8
all 25
imp 26 8
imp 27 17
all 28
all 29
imp 30 8
imp 20 31
imp 32 8"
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
= 10 20
imp 171 83
all 172
imp 173 83
imp 154 174
all 175
all 176
= 96 8
= 20 0
+ 96 20
= 180 11
imp 179 181
imp 178 182
all 183
all 184
all 185
all 186
+ 54 0
= 147 188
all 189
* 1 20
+ 191 0
= 8 192
imp 88 193
all 194
all 195
all 196
v n6
v n5
+ 198 199
= 200 20
+ 111 96
= 202 8
* 198 0
+ 204 111
* 199 0
+ 206 96
+ 205 207
+ 70 8
= 208 209
imp 203 210
imp 201 211
all 212
all 213
all 214
all 215
all 216
all 217
all 218
+ 20 54
s 220
+ 221 0
+ 8 54
= 222 223
imp 224 83
all 225
imp 226 83
imp 227 166
all 228
all 229
+ 220 0
= 231 8
imp 232 83
all 233
imp 234 83
imp 235 166
all 236
all 237
hyp
imp 158 83
spec 176 0 239
spec 175 8 241
+ 8 20
s 243
+ 244 0
= 245 243
imp 246 83
all 247
imp 248 83
spec 143 16 239
+ 220 8
+ 251 0
= 252 243
imp 253 83
all 254
imp 255 83
= 245 251
imp 257 83
all 258
imp 259 83
+ 20 96
s 261
+ 262 0
+ 96 54
+ 264 20
= 263 265
imp 266 83
all 267
imp 268 83
+ 265 0
= 270 8
imp 271 83
all 272
imp 273 83
= 263 8
imp 275 83
all 276
imp 277 83
imp 274 278
imp 269 279
+ 96 111
s 281
+ 282 0
= 283 20
imp 284 83
all 285
imp 286 83
= 283 8
imp 288 83
all 289
imp 290 83
imp 92 291
imp 287 292
all 293
+ 223 0
s 16
spec 109 296 239
spec 294 295 297
spec 280 16 298
+ 296 1
= 300 295
spec 258 1 239
+ 244 1
= 303 0
* 54 8
+ 305 54
+ 55 306
= 0 251
= 251 0
+ 51 306
* 1 8
+ 311 1
+ 55 312
+ 310 313
+ 306 312
= 315 306
+ 1 54
= 317 54
* 54 20
+ 319 54
+ 191 1
+ 320 321
= 322 320
+ 51 320
+ 55 321
+ 324 325
+ 55 320
= 326 327
imp 323 328
imp 318 329
* 54 96
+ 331 54
* 1 96
+ 333 1
+ 332 334
= 335 8
+ 51 332
+ 55 334
+ 337 338
+ 55 8
= 339 340
imp 336 341
imp 318 342
all 343
= 317 20
* 54 111
+ 346 54
* 1 111
+ 348 1
+ 347 349
= 350 8
+ 51 347
+ 55 349
+ 352 353
= 354 209
imp 351 355
imp 345 356
all 357
all 358
* 54 199
+ 360 54
+ 361 96
= 362 8
+ 51 361
+ 55 96
+ 364 365
= 366 209
imp 363 367
imp 345 368
all 369
all 370
all 371
+ 51 111
+ 373 365
= 374 209
imp 203 375
imp 345 376
all 377
all 378
all 379
all 380
+ 1 199
= 382 20
+ 373 207
= 384 209
imp 203 385
imp 383 386
all 387
all 388
all 389
all 390
all 391
spec 218 1 239
spec 392 54 393
spec 381 306 394
spec 372 312 395
spec 359 54 396
spec 344 306 397
spec 330 0 398
spec 6 54 239
mp 318 399 400
+ 54 1
= 402 54
+ 55 54
+ 51 1
+ 404 405
= 406 404
imp 403 407
imp 403 408
= 402 8
= 406 340
imp 410 411
imp 403 412
all 413
= 402 20
= 406 209
imp 410 416
imp 415 417
all 418
all 419
+ 54 96
= 421 8
+ 51 96
+ 404 423
= 424 209
imp 422 425
imp 415 426
all 427
all 428
all 429
+ 55 111
+ 431 423
= 432 209
imp 203 433
imp 415 434
all 435
all 436
all 437
all 438
+ 54 199
= 440 20
+ 431 207
= 442 209
imp 203 443
imp 441 444
all 445
all 446
all 447
all 448
all 449
spec 218 54 239
spec 450 1 451
spec 439 54 452
spec 430 1 453
spec 420 54 454
spec 414 54 455
spec 409 8 456
spec 3 54 239
mp 403 457 458
mp 403 459 458
mp 316 401 460
= 0 313
= 223 310
+ 311 320
= 220 464
+ 464 0
= 251 466
imp 88 467
imp 465 468
= 264 8
= 265 11
imp 179 471
imp 470 472
all 473
+ 111 54
= 475 8
+ 475 20
= 477 11
imp 179 478
imp 476 479
all 480
all 481
spec 186 223 239
spec 482 0 483
spec 474 310 484
spec 469 313 485
= 220 0
+ 305 1
+ 51 488
+ 311 54
+ 51 490
+ 489 491
+ 488 490
= 493 306
+ 1 1
= 495 1
+ 319 1
+ 191 54
+ 497 498
= 499 320
+ 51 497
+ 51 498
+ 501 502
= 503 324
imp 500 504
imp 496 505
+ 331 1
+ 333 54
+ 507 508
= 509 8
+ 51 507
+ 51 508
+ 511 512
+ 51 8
= 513 514
imp 510 515
imp 496 516
all 517
= 495 20
+ 346 1
+ 348 54
+ 520 521
= 522 8
+ 51 520
+ 51 521
+ 524 525
= 526 209
imp 523 527
imp 519 528
all 529
all 530
+ 360 1
+ 532 96
= 533 8
+ 51 532
+ 535 423
= 536 209
imp 534 537
imp 519 538
all 539
all 540
all 541
+ 373 423
= 543 209
imp 203 544
imp 519 545
all 546
all 547
all 548
all 549
spec 392 1 393
spec 550 488 551
spec 542 490 552
spec 531 1 553
spec 518 306 554
spec 506 0 555
spec 3 1 239
mp 496 556 557
+ 55 1
+ 51 54
+ 559 560
= 561 404
imp 318 562
imp 403 563
= 317 8
= 561 340
imp 565 566
imp 403 567
all 568
= 561 209
imp 565 570
imp 415 571
all 572
all 573
+ 1 96
= 575 8
+ 559 423
= 577 209
imp 576 578
imp 415 579
all 580
all 581
all 582
spec 439 1 452
spec 583 54 584
spec 574 54 585
spec 569 54 586
spec 564 8 587
mp 403 588 458
mp 318 589 400
mp 494 558 590
= 54 491
= 8 489
+ 311 497
= 20 594
= 54 0
+ 594 0
= 220 597
imp 596 598
imp 595 599
= 264 11
imp 596 601
imp 178 602
all 603
= 111 8
= 117 11
imp 179 606
imp 605 607
all 608
all 609
spec 186 8 239
spec 610 54 611
spec 604 489 612
spec 600 491 613
= 0 594
= 594 0
+ 1 8
spec 6 8 239
+ 1 488
+ 1 497
= 620 5
= 497 0
+ 8 1
add0 8
law 624
= 497 2
spec 56 8 239
refl 488
law 628
subst 626 305 8 627 629
subst 622 623 8 625 630
refl 619
law 632
subst 621 488 8 631 633
+ 0 497
= 594 635
spec 52 0 239
refl 489
law 638
subst 636 51 1 637 639
subst 616 619 617 634 640
subst 616 617 8 618 641
subst 615 489 8 642 639
mp 593 614 643
= 54 490
+ 311 0
= 54 646
imp 596 647
spec 196 0 239
spec 195 54 649
spec 648 490 650
= 54 54
= 54 192
imp 596 653
+ 333 0
= 8 655
imp 88 656
all 657
spec 196 8 239
spec 658 54 659
spec 654 54 660
refl 54
law 662
mp 652 661 663
mp 645 651 664
mp 592 644 665
subst 487 492 310 591 666
mp 463 486 667
+ 305 321
= 0 669
= 669 0
add0 0
law 672
+ 0 312
+ 8 321
= 675 11
= 321 0
add0 1
law 678
= 321 2
spec 52 8 239
refl 312
law 682
subst 680 311 1 681 683
subst 677 495 1 679 684
refl 674
law 686
subst 676 312 1 685 687
+ 0 321
= 669 689
spec 56 0 239
refl 313
law 692
subst 690 55 0 691 693
subst 671 674 2 688 694
subst 671 2 0 673 695
subst 670 313 0 696 693
mp 462 668 697
subst 309 314 307 461 698
refl 295
law 700
subst 308 295 307 699 701
+ 51 312
+ 307 703
+ 51 321
+ 327 705
= 706 327
imp 323 707
imp 403 708
+ 55 332
+ 51 334
+ 710 711
= 712 340
imp 336 713
imp 403 714
all 715
+ 55 347
+ 51 349
+ 717 718
= 719 209
imp 351 720
imp 415 721
all 722
all 723
+ 55 361
+ 725 423
= 726 209
imp 363 727
imp 415 728
all 729
all 730
all 731
spec 439 306 452
spec 732 312 733
spec 724 54 734
spec 716 306 735
spec 709 0 736
mp 403 737 458
mp 316 738 460
= 1 703
= 296 307
+ 305 320
= 244 742
= 1 0
+ 742 0
= 303 745
imp 744 746
imp 743 747
= 262 8
+ 262 1
= 750 11
imp 744 751
imp 749 752
all 753
= 282 8
+ 282 20
= 756 11
imp 179 757
imp 755 758
all 759
all 760
spec 186 296 239
spec 761 1 762
spec 754 307 763
spec 748 703 764
= 244 0
+ 54 16
+ 54 243
= 768 0
+ 55 488
+ 491 770
+ 490 488
= 772 306
+ 498 497
= 774 320
+ 55 497
+ 502 776
= 777 327
imp 775 778
imp 318 779
+ 508 507
= 781 8
+ 55 507
+ 512 783
= 784 340
imp 782 785
imp 318 786
all 787
+ 521 520
= 789 8
+ 55 520
+ 525 791
= 792 209
imp 790 793
imp 345 794
all 795
all 796
* 1 199
+ 798 54
+ 799 96
= 800 8
+ 51 799
+ 802 365
= 803 209
imp 801 804
imp 345 805
all 806
all 807
all 808
spec 381 490 394
spec 809 488 810
spec 797 54 811
spec 788 306 812
spec 780 0 813
mp 318 814 400
+ 560 559
= 816 404
imp 403 817
imp 318 818
= 816 340
imp 410 820
imp 318 821
all 822
= 816 209
imp 410 824
imp 345 825
all 826
all 827
+ 560 365
= 829 209
imp 422 830
imp 345 831
all 832
all 833
all 834
spec 381 54 394
spec 835 1 836
spec 828 54 837
spec 823 54 838
spec 819 8 839
mp 318 840 400
mp 403 841 458
mp 773 815 842
= 16 770
+ 311 498
= 54 845
= 243 0
+ 845 0
= 768 848
imp 847 849
imp 846 850
= 54 8
= 261 0
+ 54 261
= 854 11
imp 853 855
imp 852 856
all 857
+ 54 20
= 859 11
imp 179 860
imp 852 861
all 862
all 863
spec 186 54 239
spec 864 16 865
spec 858 491 866
spec 851 770 867
mp 592 868 665
+ 313 489
+ 312 488
= 871 488
+ 321 497
= 873 497
+ 325 501
= 875 776
imp 874 876
imp 403 877
+ 334 507
= 879 8
+ 338 511
= 881 340
imp 880 882
imp 403 883
all 884
+ 349 520
= 886 8
+ 353 524
= 888 209
imp 887 889
imp 415 890
all 891
all 892
+ 798 1
+ 894 96
= 895 8
+ 55 894
+ 897 423
= 898 209
imp 896 899
imp 415 900
all 901
all 902
all 903
spec 439 312 452
spec 904 488 905
spec 893 54 906
spec 885 488 907
spec 878 0 908
mp 403 909 458
+ 405 559
= 911 559
imp 496 912
imp 318 913
= 495 8
= 911 340
imp 915 916
imp 318 917
all 918
= 911 209
imp 915 920
imp 345 921
all 922
all 923
+ 405 365
= 925 209
imp 576 926
imp 345 927
all 928
all 929
all 930
spec 381 1 394
spec 931 1 932
spec 924 54 933
spec 919 1 934
spec 914 8 935
mp 318 936 400
mp 496 937 557
mp 872 910 938
= 8 669
+ 669 0
= 243 941
imp 179 942
imp 940 943
= 96 0
= 261 11
imp 945 946
imp 40 947
all 948
spec 186 0 239
spec 185 8 950
spec 949 313 951
spec 944 489 952
mp 462 953 697
mp 593 954 643
subst 847 870 770 939 955
mp 844 869 956
subst 769 771 307 843 957
spec 189 16 239
subst 766 767 307 958 959
mp 741 765 960
= 1 312
= 1 646
imp 744 963
spec 195 1 649
spec 964 312 965
= 1 1
= 1 192
imp 744 968
spec 658 1 659
spec 969 1 970
refl 1
law 972
mp 967 971 973
mp 962 966 974
mp 740 961 975
subst 304 704 307 739 976
subst 304 307 295 702 977
mp 301 302 978
intro 979
mp 260 299 980
+ 264 0
= 982 20
imp 983 83
all 984
imp 985 83
= 270 21
imp 987 83
all 988
imp 989 83
imp 92 990
imp 986 991
+ 475 0
= 993 96
imp 994 83
all 995
imp 996 83
+ 477 0
= 998 119
imp 999 83
all 1000
imp 1001 83
imp 92 1002
imp 997 1003
all 1004
+ 199 54
+ 1006 0
= 1007 96
imp 1008 83
all 1009
imp 1010 83
+ 1006 20
+ 1012 0
= 1013 119
imp 1014 83
all 1015
imp 1016 83
imp 92 1017
imp 1011 1018
all 1019
all 1020
spec 128 223 239
spec 1021 0 1022
spec 1005 0 1023
spec 992 8 1024
mp 235 1025 239
mp 158 1026 239
mp 256 981 1027
mp 249 250 1028
intro 1029
mp 240 242 1030
intro 1031
gen 1032
gen 1033
mp 238 239 1034
+ 223 20
s 1036
+ 1037 0
= 1038 1036
imp 1039 83
all 1040
imp 1041 83
+ 0 54
+ 1043 8
spec 143 1044 239
+ 221 8
+ 1046 0
= 1047 1036
imp 1048 83
all 1049
imp 1050 83
= 1038 1046
imp 1052 83
all 1053
imp 1054 83
+ 220 96
s 1056
+ 1057 0
s 264
+ 1059 20
= 1058 1060
imp 1061 83
all 1062
imp 1063 83
+ 1060 0
= 1065 8
imp 1066 83
all 1067
imp 1068 83
= 1058 8
imp 1070 83
all 1071
imp 1072 83
imp 1069 1073
imp 1064 1074
+ 264 111
s 1076
+ 1077 0
= 1078 20
imp 1079 83
all 1080
imp 1081 83
= 1078 8
imp 1083 83
all 1084
imp 1085 83
imp 92 1086
imp 1082 1087
all 1088
s 223
+ 1090 0
s 1044
spec 109 1092 239
spec 1089 1091 1093
spec 1075 1044 1094
+ 1092 1
= 1096 1091
spec 1053 1 239
+ 1037 1
= 1099 0
s 54
+ 305 1101
+ 55 1102
= 0 1046
= 1046 0
+ 51 1102
+ 1106 313
+ 1102 312
= 1108 1102
+ 319 1101
+ 1110 321
= 1111 1110
+ 51 1110
+ 1113 325
+ 55 1110
= 1114 1115
imp 1112 1116
imp 318 1117
+ 331 1101
+ 1119 334
= 1120 8
+ 51 1119
+ 1122 338
= 1123 340
imp 1121 1124
imp 318 1125
all 1126
+ 346 1101
+ 1128 349
= 1129 8
+ 51 1128
+ 1131 353
= 1132 209
imp 1130 1133
imp 345 1134
all 1135
all 1136
+ 360 1101
+ 1138 96
= 1139 8
+ 51 1138
+ 1141 365
= 1142 209
imp 1140 1143
imp 345 1144
all 1145
all 1146
all 1147
spec 381 1102 394
spec 1148 312 1149
spec 1137 54 1150
spec 1127 1102 1151
spec 1118 0 1152
mp 318 1153 400
+ 1101 1
= 1155 1101
+ 55 1101
+ 1157 405
= 1158 1157
imp 1156 1159
imp 403 1160
= 1155 8
= 1158 340
imp 1162 1163
imp 403 1164
all 1165
= 1158 209
imp 1162 1167
imp 415 1168
all 1169
all 1170
+ 1101 96
= 1172 8
+ 1157 423
= 1174 209
imp 1173 1175
imp 415 1176
all 1177
all 1178
all 1179
spec 439 1101 452
spec 1180 1 1181
spec 1171 54 1182
spec 1166 1101 1183
spec 1161 8 1184
mp 403 1185 458
spec 3 1101 239
mp 1156 1186 1187
mp 1109 1154 1188
= 1090 1106
+ 311 1110
= 221 1191
+ 1191 0
= 1046 1193
imp 88 1194
imp 1192 1195
= 1059 8
= 1060 11
imp 179 1198
imp 1197 1199
all 1200
s 475
= 1202 8
+ 1202 20
= 1204 11
imp 179 1205
imp 1203 1206
all 1207
all 1208
spec 186 1090 239
spec 1209 0 1210
spec 1201 1106 1211
spec 1196 313 1212
= 221 0
+ 54 223
+ 54 220
= 1216 0
+ 491 310
+ 490 306
= 1219 1102
+ 498 320
= 1221 1110
+ 502 324
= 1223 1113
imp 1222 1224
imp 496 1225
+ 508 332
= 1227 8
+ 512 337
= 1229 514
imp 1228 1230
imp 496 1231
all 1232
+ 521 347
= 1234 8
+ 525 352
= 1236 209
imp 1235 1237
imp 519 1238
all 1239
all 1240
+ 802 423
= 1242 209
imp 801 1243
imp 519 1244
all 1245
all 1246
all 1247
spec 550 490 551
spec 1248 306 1249
spec 1241 1 1250
spec 1233 1102 1251
spec 1226 0 1252
mp 496 1253 557
+ 54 54
= 1255 1101
+ 560 404
= 1257 1157
imp 1256 1258
imp 318 1259
= 1255 8
= 1257 340
imp 1261 1262
imp 318 1263
all 1264
= 1257 209
imp 1261 1266
imp 345 1267
all 1268
all 1269
spec 835 54 836
spec 1270 54 1271
spec 1265 1101 1272
spec 1260 8 1273
mp 318 1274 400
= 1255 0
s 402
= 1277 147
refl 1277
law 1279
subst 1278 402 54 458 1280
addS 54 1
law 1282
subst 1276 1277 1101 1281 1283
mp 1256 1275 1284
mp 1220 1254 1285
= 1216 848
imp 487 1287
imp 846 1288
= 264 0
+ 54 264
= 1291 11
imp 1290 1292
imp 852 1293
all 1294
spec 864 223 865
spec 1295 491 1296
spec 1289 310 1297
mp 592 1298 665
mp 463 1299 667
subst 1217 1218 1106 1286 1300
spec 189 223 239
subst 1214 1215 1106 1301 1302
mp 1190 1213 1303
mp 462 1304 697
subst 1105 1107 1103 1189 1305
refl 1091
law 1307
subst 1104 1091 1103 1306 1308
+ 1103 703
+ 1115 705
= 1311 1115
imp 1112 1312
imp 403 1313
+ 55 1119
+ 1315 711
= 1316 340
imp 1121 1317
imp 403 1318
all 1319
+ 55 1128
+ 1321 718
= 1322 209
imp 1130 1323
imp 415 1324
all 1325
all 1326
+ 55 1138
+ 1328 423
= 1329 209
imp 1140 1330
imp 415 1331
all 1332
all 1333
all 1334
spec 439 1102 452
spec 1335 312 1336
spec 1327 54 1337
spec 1320 1102 1338
spec 1314 0 1339
mp 403 1340 458
mp 1109 1341 1188
= 1092 1103
+ 305 1110
= 1037 1344
+ 1344 0
= 1099 1346
imp 744 1347
imp 1345 1348
= 1057 8
+ 1057 1
= 1351 11
imp 744 1352
imp 1350 1353
all 1354
= 1077 8
+ 1077 20
= 1357 11
imp 179 1358
imp 1356 1359
all 1360
all 1361
spec 186 1092 239
spec 1362 1 1363
spec 1355 1103 1364
spec 1349 703 1365
= 1037 0
+ 54 1044
+ 54 1036
= 1369 0
+ 491 307
+ 502 327
= 1372 1115
imp 1222 1373
imp 318 1374
+ 512 710
= 1376 340
imp 1228 1377
imp 318 1378
all 1379
+ 525 717
= 1381 209
imp 1235 1382
imp 345 1383
all 1384
all 1385
spec 809 306 810
spec 1386 54 1387
spec 1380 1102 1388
spec 1375 0 1389
mp 318 1390 400
mp 1220 1391 1285
= 1044 307
= 1036 0
= 1369 848
imp 1394 1395
imp 846 1396
= 1056 0
+ 54 1056
= 1399 11
imp 1398 1400
imp 852 1401
all 1402
spec 864 1044 865
spec 1403 491 1404
spec 1397 307 1405
mp 592 1406 665
+ 55 490
+ 1408 489
+ 55 498
+ 1410 501
= 1411 327
imp 775 1412
imp 403 1413
+ 55 508
+ 1415 511
= 1416 340
imp 782 1417
imp 403 1418
all 1419
+ 55 521
+ 1421 524
= 1422 209
imp 790 1423
imp 415 1424
all 1425
all 1426
+ 55 799
+ 1428 423
= 1429 209
imp 801 1430
imp 415 1431
all 1432
all 1433
all 1434
spec 439 490 452
spec 1435 488 1436
spec 1427 54 1437
spec 1420 306 1438
spec 1414 0 1439
mp 403 1440 458
mp 773 1441 842
= 1043 1408
+ 305 498
= 223 1444
+ 1444 0
= 1036 1446
imp 179 1447
imp 1445 1448
= 220 8
= 1056 11
imp 945 1451
imp 1450 1452
all 1453
all 474
spec 186 1043 239
spec 1455 8 1456
spec 1454 1408 1457
spec 1449 489 1458
= 223 0
+ 313 491
+ 312 490
= 1462 490
+ 321 498
= 1464 498
+ 325 502
= 1466 1410
imp 1465 1467
imp 403 1468
+ 334 508
= 1470 8
+ 338 512
= 1472 340
imp 1471 1473
imp 403 1474
all 1475
+ 349 521
= 1477 8
+ 353 525
= 1479 209
imp 1478 1480
imp 415 1481
all 1482
all 1483
spec 904 490 905
spec 1484 54 1485
spec 1476 490 1486
spec 1469 0 1487
mp 403 1488 458
+ 405 560
= 1490 560
imp 318 1491
imp 496 1492
= 1490 514
imp 565 1494
imp 496 1495
all 1496
= 1490 209
imp 565 1498
imp 519 1499
all 1500
all 1501
+ 405 423
= 1503 209
imp 576 1504
imp 519 1505
all 1506
all 1507
all 1508
spec 550 1 551
spec 1509 54 1510
spec 1502 1 1511
spec 1497 54 1512
spec 1493 8 1513
mp 496 1514 557
mp 318 1515 400
mp 1463 1489 1516
= 223 941
imp 596 1518
imp 940 1519
= 220 11
imp 596 1521
imp 40 1522
all 1523
spec 185 54 950
spec 1524 313 1525
spec 1520 491 1526
mp 462 1527 697
mp 592 1528 665
subst 1460 1461 1408 1517 1529
mp 1443 1459 1530
mp 593 1531 643
subst 1394 1409 307 1442 1532
mp 1393 1407 1533
subst 1370 1371 1103 1392 1534
spec 189 1044 239
subst 1367 1368 1103 1535 1536
mp 1343 1366 1537
mp 740 1538 975
subst 1100 1310 1103 1342 1539
subst 1100 1103 1091 1309 1540
mp 1097 1098 1541
intro 1542
mp 1055 1095 1543
+ 1059 0
= 1545 220
imp 1546 83
all 1547
imp 1548 83
= 1065 251
imp 1550 83
all 1551
imp 1552 83
imp 92 1553
imp 1549 1554
+ 1202 0
= 1556 264
imp 1557 83
all 1558
imp 1559 83
+ 1204 0
+ 264 8
= 1561 1562
imp 1563 83
all 1564
imp 1565 83
imp 92 1566
imp 1560 1567
all 1568
s 1006
+ 1570 0
= 1571 96
imp 1572 83
all 1573
imp 1574 83
+ 1570 20
+ 1576 0
= 1577 119
imp 1578 83
all 1579
imp 1580 83
imp 92 1581
imp 1575 1582
all 1583
all 1584
spec 128 1090 239
spec 1585 1043 1586
spec 1569 0 1587
spec 1555 8 1588
mp 227 1589 239
mp 158 1590 239
mp 1051 1544 1591
mp 1042 1045 1592
intro 1593
mp 240 242 1594
intro 1595
gen 1596
gen 1597
mp 230 1035 1598
intro 1599
intro 1600
v n7
* 1602 8
+ 1603 199
* 198 8
+ 1605 111
+ 1604 1606
= 1607 0
* 200 0
+ 1609 202
+ 1602 198
* 1611 8
+ 199 111
+ 1612 1613
= 1614 0
+ 70 202
* 96 8
+ 1617 1613
+ 1617 0
= 1618 1619
refl 1616
law 1621
subst 1620 202 8 239 1622
+ 64 1613
= 1614 1624
refl 1610
law 1626
subst 1625 200 20 239 1627
subst 1615 1616 209 1623 1628
* 0 199
* 0 198
+ 1631 281
+ 1630 1632
= 0 1614
+ 1630 1631
+ 1635 281
* 8 198
* 8 1602
+ 1637 1638
+ 1639 0
+ 1638 0
+ 1637 1641
= 1640 1642
* 20 1602
+ 1644 8
+ 1645 0
+ 1644 11
= 1646 1647
all 1648
spec 26 1630 239
spec 1649 1631 1650
spec 1643 281 1651
+ 1635 202
+ 1639 1613
= 1654 1640
+ 199 0
+ 0 199
= 1656 1657
spec 18 111 239
spec 1658 96 1659
refl 1653
law 1661
subst 1655 202 281 1660 1662
+ 0 1613
= 1614 1664
= 1612 0
+ 199 198
* 1667 0
+ 198 1602
* 1669 8
= 1670 0
+ 206 204
+ 1605 1603
= 1673 0
+ 1630 204
+ 1637 1603
+ 1637 0
= 1676 1677
* 1602 0
* 0 1602
= 1679 1680
spec 66 198 239
spec 1681 0 1682
refl 1675
law 1684
subst 1678 204 1631 1683 1685
+ 0 1603
= 1673 1687
= 204 1631
spec 66 199 239
spec 1689 0 1690
refl 1672
law 1692
subst 1688 206 1630 1691 1693
subst 1674 1675 1635 1686 1694
* 1669 0
+ 204 1679
= 1696 1697
+ 1602 8
* 1699 0
+ 1679 59
= 1700 1701
all 1702
spec 80 199 239
spec 1703 198 1704
spec 1698 0 1705
subst 1671 1672 1635 1695 1706
= 1612 64
+ 1602 0
+ 0 1602
= 1709 1710
spec 18 198 239
spec 1711 199 1712
refl 1609
law 1714
subst 1708 200 1667 1713 1715
subst 1666 1668 1635 1707 1716
subst 1665 1609 1635 1717 1627
subst 1615 1653 1636 1663 1718
subst 1615 1636 1633 1652 1719
subst 1634 1610 1633 1720 1627
+ 1631 111
+ 1630 96
+ 1722 1723
+ 1638 199
+ 1637 111
+ 1725 1726
= 1727 0
+ 1630 281
+ 1631 1729
+ 1638 1677
= 1731 1642
v n8
* 20 1733
+ 1734 11
+ 1734 0
+ 8 1736
= 1735 1737
all 1738
spec 37 1631 239
spec 1739 1630 1740
spec 1732 281 1741
+ 111 1723
+ 1631 1743
+ 199 1726
+ 1638 1745
= 1746 1641
= 1745 0
+ 1630 202
+ 1637 1613
= 1750 1677
refl 1749
law 1752
subst 1751 202 281 1660 1753
+ 199 1677
+ 1637 1656
= 1755 1756
+ 198 11
+ 198 0
+ 8 1759
= 1758 1760
all 1761
spec 37 111 239
spec 1762 1630 1763
spec 1757 96 1764
subst 1748 1749 1729 1754 1765
refl 1744
law 1767
subst 1747 1743 1729 1766 1768
+ 1725 0
+ 1638 1656
= 1770 1771
+ 1734 8
+ 1773 0
= 1774 1735
all 1775
spec 26 1631 239
spec 1776 111 1777
spec 1772 1723 1778
subst 1728 1744 1730 1769 1779
subst 1728 1730 1633 1742 1780
+ 1722 207
+ 1725 1606
= 1783 1770
+ 0 111
= 1606 1785
refl 207
law 1787
subst 1786 206 1630 1691 1788
refl 1782
law 1790
subst 1784 207 1723 1789 1791
+ 0 1606
= 1607 1793
= 1604 1657
refl 205
law 1796
subst 1795 204 1631 1683 1797
refl 208
law 1799
subst 1794 205 1722 1798 1800
subst 1608 1782 1724 1792 1801
subst 1608 1724 1633 1781 1802
subst 1608 1633 1610 1721 1803
subst 1608 1610 209 1629 1804
intro 1805
intro 1806
gen 1807
gen 1808
gen 1809
gen 1810
gen 1811
gen 1812
gen 1813
mp 219 1601 1814
intro 1815
+ 333 8
= 0 1817
= 1817 0
spec 6 0 239
= 1817 16
spec 52 20 239
refl 192
law 1823
subst 1821 191 1 1822 1824
subst 1819 5 0 1820 1825
subst 1818 192 0 1826 1824
subst 179 0 192 1827 239
intro 1828
gen 1829
gen 1830
gen 1831
mp 197 1816 1832
intro 1833
= 9 0
spec 18 0 239
spec 17 54 1836
= 0 223
s 2
s 623
= 1840 147
refl 1839
law 1842
subst 1841 2 0 673 1843
addS 0 1
law 1845
subst 1460 1839 147 1844 1846
refl 1043
law 1848
subst 1838 1043 147 1847 1849
subst 1835 1043 188 1837 1850
gen 1851
mp 190 1834 1852
intro 1853
= 202 0
= 261 28
refl 243
law 1857
subst 1856 20 0 239 1858
+ 0 96
= 202 1860
refl 180
law 1862
subst 1861 96 8 239 1863
subst 1855 243 11 1859 1864
intro 1865
intro 1866
gen 1867
gen 1868
gen 1869
gen 1870
mp 187 1854 1871
intro 1872
= 0 8
imp 1874 83
spec 169 0 239
spec 168 8 1876
imp 105 83
= 11 96
imp 1879 83
all 1880
imp 1881 83
imp 1878 1882
spec 160 8 239
spec 1883 0 1884
mp 154 1885 239
mp 158 1877 1886
imp 179 105
spec 94 8 239
spec 1888 0 1889
refl 0
law 1891
subst 1874 0 8 239 1892
mp 88 1890 1893
mp 92 239 1894
intro 1895
mp 1875 1887 1896
intro 1897
gen 1898
gen 1899
mp 177 1873 1900
intro 1901
s 96
+ 1903 0
= 1904 20
imp 1905 83
all 1906
imp 1907 83
spec 152 0 239
mp 146 1909 239
s 111
+ 1911 0
= 1912 96
imp 1913 83
all 1914
imp 1915 83
spec 1914 0 239
+ 1911 8
= 1918 0
= 0 96
= 0 117
refl 119
law 1922
subst 1921 119 20 239 1923
refl 20
law 1925
subst 1920 20 119 1924 1926
= 1918 112
= 0 20
refl 8
law 1930
subst 1929 8 147 239 1931
+ 54 1860
+ 96 147
+ 111 9
= 0 1935
= 1935 0
+ 96 188
+ 54 8
+ 111 1939
= 1940 0
+ 54 97
+ 111 8
+ 54 1943
= 1944 188
= 112 1785
spec 18 96 239
spec 1946 0 1947
refl 1942
law 1949
subst 1945 97 1860 1948 1950
+ 111 188
+ 54 112
= 1952 1953
+ 199 11
+ 8 1656
= 1955 1956
all 1957
spec 37 96 239
spec 1958 54 1959
spec 1954 0 1960
subst 1941 1942 1933 1951 1961
= 1935 112
refl 1934
law 1964
subst 1963 147 188 1851 1965
subst 1937 1938 1933 1962 1966
subst 1936 1934 1933 1967 1965
+ 421 0
+ 54 111
+ 1970 8
= 1971 0
+ 1970 0
= 1973 1953
+ 1939 0
+ 54 11
= 1975 1976
all 1977
spec 26 54 239
spec 1978 96 1979
spec 1974 0 1980
subst 1972 1942 1933 1951 1981
= 1918 16
= 1911 0
spec 1946 54 1947
= 0 475
= 475 0
+ 96 1
s 1988
+ 111 1
s 1990
= 1991 147
add0 96
law 1993
refl 1989
law 1995
subst 1992 1988 96 1994 1996
addS 96 1
law 1998
subst 1987 1989 1903 1997 1999
refl 264
law 2001
subst 1986 264 1903 2000 2002
subst 1984 264 421 1985 2003
refl 1904
law 2005
subst 1983 1903 421 2004 2006
subst 1919 1969 1933 1982 2007
subst 1919 1933 1934 1968 2008
subst 1928 147 8 1932 2009
subst 1919 119 20 1927 2010
mp 1905 1917 2011
intro 2012
mp 1916 239 2013
intro 2014
gen 2015
mp 150 1910 2016
intro 2017
dne 2018
mp 1908 239 2019
intro 2020
= 96 97
subst 1874 0 1 239 1892
= 0 1988
+ 20 1
add0 20
law 2026
refl 2025
law 2028
subst 2024 2025 20 2027 2029
subst 2022 1 0 2023 2030
subst 945 28 8 239 2031
mp 40 239 2032
intro 2033
dne 2034
mp 1908 239 2035
intro 2036
mp 146 2021 2037
intro 2038
dne 2039
mp 1908 239 2040
intro 2041
gen 2042
mp 91 239 2043
intro 2044
dne 2045
intro 2046
intro 2047
gen 2048
gen 2049
mp 170 1902 2050
intro 2051
imp 166 83
= 11 130
imp 2054 83
all 2055
imp 2056 83
imp 2053 2057
all 2058
imp 160 2059
all 2060
imp 86 83
= 11 1
imp 2063 83
all 2064
imp 2065 83
imp 2062 2066
all 2067
ind 160
spec 86 0 239
mp 86 239 2070
intro 2071
dne 2072
intro 2073
gen 2074
mp 2068 2069 2075
= 28 1903
imp 2077 83
all 2078
imp 2079 83
= 11 1911
imp 2081 83
all 2082
imp 2083 83
spec 137 0 239
spec 136 20 2085
= 112 8
imp 2087 83
all 2088
imp 2089 83
imp 2090 83
= 11 111
imp 2092 83
all 2093
imp 2094 83
imp 2091 2095
spec 2096 0 239
= 1912 8
imp 2098 83
all 2099
imp 2100 83
= 1912 9
imp 2102 83
all 2103
imp 2104 83
imp 2090 2105
spec 137 20 239
spec 2106 0 2107
mp 105 2108 239
subst 2101 147 8 1932 2109
mp 1908 239 2110
intro 2111
mp 1878 2097 2112
mp 1882 2086 2113
subst 2084 147 8 1932 2114
mp 2080 239 2115
intro 2116
gen 2117
mp 150 1910 2118
intro 2119
dne 2120
mp 2057 239 2121
intro 2122
= 11 1903
imp 2124 83
all 2125
imp 2126 83
spec 86 9 239
subst 2127 1 0 2023 2128
mp 2057 239 2129
intro 2130
mp 146 2123 2131
intro 2132
dne 2133
intro 2134
gen 2135
intro 2136
gen 2137
mp 2061 2076 2138
mp 161 2052 2139
intro 2140
= 147 1
imp 2142 83
= 9 147
imp 2144 83
all 2145
imp 2146 83
imp 2143 2147
imp 152 2148
all 2149
imp 967 83
= 1 147
imp 2152 83
all 2153
imp 2154 83
imp 2151 2155
ind 152
mp 967 239 973
intro 2158
dne 2159
intro 2160
mp 2156 2157 2161
= 147 147
spec 2145 0 239
refl 147
law 2165
mp 2163 2164 2166
intro 2167
intro 2168
intro 2169
gen 2170
mp 2150 2162 2171
mp 153 2141 2172
intro 2173
nz 0
law 2175
+ 8 147
= 2177 623
+ 0 9
= 2179 2
= 9 1
imp 2180 2181
+ 0 130
= 2183 16
= 130 8
imp 2184 2185
all 2186
spec 49 147 239
spec 2187 1 2188
spec 2182 8 2189
+ 20 9
= 2191 0
+ 130 8
= 2193 0
= 0 2025
refl 623
law 2196
subst 2195 623 8 625 2197
subst 2194 8 623 2198 239
= 0 2193
+ 859 8
= 2201 0
+ 54 21
= 2203 188
= 28 45
spec 18 8 239
spec 2205 0 2206
refl 1976
law 2208
subst 2204 11 16 2207 2209
+ 859 0
+ 54 28
= 2211 2212
spec 1978 8 1979
spec 2213 0 2214
subst 2202 1976 767 2210 2215
= 2193 16
= 130 0
spec 2205 54 2206
= 0 220
s 2025
= 2221 147
refl 1840
law 2223
subst 2222 623 8 625 2224
addS 8 1
law 2226
subst 487 1840 9 2225 2227
refl 223
law 2229
subst 2220 223 9 2228 2230
subst 2218 223 1939 2219 2231
refl 10
law 2233
subst 2217 9 1939 2232 2234
subst 2194 1975 767 2216 2235
subst 2200 10 767 2236 2234
+ 8 188
+ 20 1939
= 2239 0
+ 20 188
= 2241 2212
+ 96 11
+ 8 97
= 2243 2244
all 2245
spec 37 8 239
spec 2246 54 2247
spec 2242 0 2248
subst 2240 1976 767 2210 2249
= 2191 28
refl 2177
law 2252
subst 2251 147 188 1851 2253
subst 2192 2238 767 2250 2254
subst 2192 767 10 2237 2255
subst 2192 10 623 2199 2256
mp 2178 2190 2257
mp 2142 2176 2258
mp 83 239 2259
intro 2260
gen 2261
mp 141 239 2262
intro 2263
dne 2264
intro 2265
gen 2266
mp 144 2174 2267
intro 2268
= 1904 130
imp 2270 83
all 2271
imp 2272 83
spec 2271 0 239
+ 1903 8
= 2275 147
= 0 119
refl 28
law 2278
subst 2277 28 8 239 2279
subst 1929 8 28 2280 1931
= 2275 0
+ 54 45
s 28
s 119
= 0 2285
= 2285 0
+ 45 54
+ 8 96
+ 2289 54
= 2290 0
+ 0 859
= 2238 1976
spec 37 0 239
spec 36 54 2294
spec 2293 20 2295
+ 0 220
+ 8 264
= 2298 11
= 97 1860
spec 18 20 239
spec 2300 54 2301
refl 2297
law 2303
subst 2299 220 859 2302 2304
+ 2289 0
= 2306 2244
spec 26 0 239
spec 25 20 2308
spec 2307 54 2309
subst 2291 2297 2292 2305 2310
subst 2291 2292 2283 2296 2311
s 45
= 0 2290
+ 45 1
s 2315
+ 2289 1
s 2317
= 2318 147
add0 45
law 2320
refl 2316
law 2322
subst 2319 2315 45 2321 2323
addS 45 1
law 2325
subst 2291 2316 2313 2324 2326
refl 2288
law 2328
subst 2314 2288 2313 2327 2329
= 2285 147
spec 2300 0 2301
refl 2284
law 2333
subst 2331 28 45 2332 2334
subst 2287 2313 2288 2330 2335
subst 2287 2288 2283 2312 2336
subst 2286 2284 2283 2337 2334
+ 421 8
= 2339 0
+ 54 119
= 2341 188
refl 2212
law 2343
subst 2342 28 45 2332 2344
= 1969 1942
spec 1978 20 1979
spec 2346 0 2347
subst 2340 2212 2283 2345 2348
= 2275 16
= 1903 0
= 0 264
= 1989 147
refl 2221
law 2354
subst 2353 2025 20 2027 2355
addS 20 1
law 2357
subst 1290 2221 130 2356 2358
refl 220
law 2360
subst 2352 220 130 2359 2361
subst 2351 220 859 2302 2362
refl 131
law 2364
subst 2350 130 859 2363 2365
subst 2282 2211 2283 2349 2366
subst 2282 2283 2284 2338 2367
subst 2276 28 8 2281 2368
mp 132 2274 2369
intro 2370
mp 2273 239 2371
intro 2372
gen 2373
mp 91 239 2374
intro 2375
dne 2376
intro 2377
gen 2378
gen 2379
mp 138 2269 2380
intro 2381
+ 199 96
+ 2383 0
= 2384 117
imp 2385 83
all 2386
imp 2387 83
+ 198 111
+ 2389 0
= 2390 2383
imp 2391 83
all 2392
imp 2393 83
+ 2383 11
= 2395 117
spec 2392 11 239
+ 2389 21
= 2398 1860
+ 199 8
= 0 199
+ 198 20
= 0 2402
refl 2400
law 2404
subst 2403 2400 111 239 2405
refl 111
law 2407
subst 2401 111 2400 2406 2408
+ 2402 0
= 2398 2410
= 0 1943
refl 97
law 2413
subst 2412 97 20 239 2414
subst 1920 20 97 2415 1926
= 2398 0
+ 96 199
+ 8 2418
+ 0 2419
+ 2400 97
+ 2402 1943
= 0 2422
= 2422 0
+ 8 199
+ 2425 1860
+ 20 198
+ 8 111
+ 2427 2428
= 2429 0
+ 0 2418
+ 8 2431
spec 2246 0 2247
spec 35 2418 2433
+ 199 1860
+ 8 2435
+ 198 2428
+ 20 2437
= 2438 28
= 2437 0
+ 0 2383
+ 8 2389
= 2442 11
+ 0 198
= 1759 2444
spec 18 199 239
spec 2445 96 2446
refl 2441
law 2448
subst 2443 2383 2418 2447 2449
+ 1602 11
+ 8 1709
= 2451 2452
all 2453
spec 37 199 239
spec 2454 0 2455
spec 1761 96 2456
subst 2440 2441 2431 2450 2457
refl 2436
law 2459
subst 2439 2435 2431 2458 2460
+ 2427 0
+ 20 1759
= 2462 2463
+ 119 0
= 2465 2243
all 2466
spec 26 8 239
spec 2467 199 2468
spec 2464 1860 2469
subst 2430 2436 2432 2461 2470
subst 2430 2432 2420 2434 2471
+ 2425 97
+ 2427 1943
= 2474 2462
refl 2473
law 2476
subst 2475 97 1860 1948 2477
+ 0 1943
= 2422 2479
spec 2445 8 2446
refl 2421
law 2482
subst 2480 2400 2425 2481 2483
subst 2424 2473 2426 2478 2484
subst 2424 2426 2420 2472 2485
subst 2423 2421 2420 2486 2483
+ 2418 16
+ 111 198
+ 2489 243
= 2490 0
+ 0 2425
+ 96 2492
+ 8 2427
+ 111 2494
= 2495 0
+ 96 2425
+ 0 2497
+ 111 2427
+ 8 2499
= 2500 11
+ 111 28
+ 20 112
= 2502 2503
spec 1958 8 1959
spec 2504 199 2505
refl 2498
law 2507
subst 2501 2497 2419 2506 2508
+ 111 11
+ 8 112
= 2510 2511
spec 1958 0 1959
spec 2512 2425 2513
subst 2496 2498 2420 2509 2514
+ 199 16
+ 96 2516
+ 198 243
+ 111 2518
= 2519 112
= 2518 0
+ 0 2400
+ 8 2402
= 2523 11
refl 2522
law 2525
subst 2524 2400 2425 2481 2526
spec 1761 8 2456
subst 2521 2522 2492 2527 2528
refl 2517
law 2530
subst 2520 2516 2492 2529 2531
+ 2489 0
+ 111 1759
= 2533 2534
+ 2400 0
= 2536 1955
all 2537
spec 26 96 239
spec 2538 199 2539
spec 2535 16 2540
subst 2491 2517 2493 2532 2541
subst 2491 2493 2420 2515 2542
+ 2418 11
+ 2489 21
= 2545 2533
refl 2544
law 2547
subst 2546 11 16 2207 2548
+ 0 21
= 2398 2550
refl 2395
law 2552
subst 2551 2383 2418 2447 2553
subst 2417 2544 2488 2549 2554
subst 2417 2488 2420 2543 2555
subst 2417 2420 2421 2487 2556
subst 2411 97 20 2416 2557
subst 2399 2400 111 2409 2558
mp 2396 2397 2559
intro 2560
mp 2394 239 2561
intro 2562
gen 2563
mp 100 239 2564
intro 2565
dne 2566
mp 2388 239 2567
intro 2568
gen 2569
mp 115 239 2570
intro 2571
dne 2572
intro 2573
intro 2574
gen 2575
gen 2576
gen 2577
gen 2578
mp 129 2382 2579
intro 2580
= 112 20
imp 2582 83
all 2583
imp 2584 83
= 1656 96
imp 2586 83
all 2587
imp 2588 83
= 2510 20
spec 2587 11 239
+ 199 21
= 2592 0
= 2592 16
= 0 111
+ 199 20
= 0 2596
refl 1943
law 2598
subst 2597 1943 96 239 2599
refl 96
law 2601
subst 2595 96 1943 2600 2602
+ 0 2428
+ 1943 0
+ 2596 8
= 0 2606
= 2606 0
+ 2428 0
+ 20 199
+ 2610 8
= 2611 0
+ 8 1785
spec 35 111 2433
+ 20 2400
= 2615 28
spec 1658 0 1659
refl 2511
law 2618
subst 2616 112 1785 2617 2619
+ 2610 0
+ 20 1656
= 2621 2622
spec 2467 111 2468
spec 2623 0 2624
subst 2612 2511 2613 2620 2625
subst 2612 2613 2604 2614 2626
= 2606 16
spec 1658 8 1659
refl 2605
law 2630
subst 2628 1943 2428 2629 2631
subst 2608 2609 2604 2627 2632
subst 2607 2605 2604 2633 2631
+ 111 16
+ 199 243
= 2636 0
+ 8 2596
= 2638 11
refl 2479
law 2640
subst 2639 1943 2428 2629 2641
spec 1762 0 1763
spec 1957 8 2643
subst 2637 2479 2604 2642 2644
= 2592 1656
refl 2510
law 2647
subst 2646 11 16 2207 2648
subst 2593 2635 2604 2645 2649
subst 2593 2604 2605 2634 2650
subst 2594 1943 96 2603 2651
subst 2593 97 20 2416 2652
mp 2590 2591 2653
intro 2654
mp 2589 239 2655
intro 2656
gen 2657
mp 100 239 2658
intro 2659
dne 2660
mp 2585 239 2661
intro 2662
gen 2663
mp 100 239 2664
intro 2665
dne 2666
intro 2667
intro 2668
gen 2669
gen 2670
gen 2671
mp 110 2581 2672
intro 2673
= 623 0
spec 90 1 239
= 2025 0
subst 2677 8 0 239 625
mp 2675 2676 2678
intro 2679
intro 2680
gen 2681
gen 2682
mp 95 2674 2683
intro 2684
spec 84 0 239
mp 6 2686 1820
intro 2687
gen 2688
mp 87 2685 2689
intro 2690
* 180 8
= 2692 0
* 0 21
* 8 180
= 2695 0
* 0 20
+ 2697 64
* 8 96
* 8 20
+ 2699 2700
= 2701 0
+ 70 64
+ 1617 2700
= 2704 1619
spec 66 0 239
spec 65 8 2706
refl 2703
law 2708
subst 2705 64 59 2707 2709
+ 0 2700
= 2701 2711
spec 65 20 2706
refl 2698
law 2714
subst 2712 2697 70 2713 2715
subst 2702 2703 77 2710 2716
* 8 97
+ 2699 59
= 2718 2719
spec 74 0 239
spec 73 20 2721
spec 2720 8 2722
subst 2696 2698 77 2717 2723
* 180 0
* 0 180
= 2725 2726
spec 66 21 239
spec 2727 0 2728
subst 2693 2694 77 2724 2729
gen 2730
gen 2731
gen 2732
mp 81 2691 2733
intro 2734
* 20 2177
* 20 147
+ 69 2737
= 2736 2738
imp 72 2739
all 2740
* 8 2
* 8 1
+ 59 2743
= 2742 2744
ind 72
* 20 623
= 2747 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2751 2752
* 20 1
= 0 2754
mul0 8
law 2756
refl 2743
law 2758
subst 2755 2743 1 2757 2759
refl 2750
law 2761
subst 2753 1 2743 2760 2762
= 0 2751
add0 59
law 2765
subst 2764 2750 59 2766 2762
subst 2749 2750 2744 2763 2767
= 2747 70
refl 2742
law 2770
subst 2769 2 0 673 2771
subst 2748 59 2744 2768 2772
mp 2745 2746 2773
* 96 2191
= 2775 0
* 20 12
s 21
* 96 2778
= 2779 0
+ 68 20
* 96 21
+ 2782 96
= 2783 0
+ 71 20
* 96 20
+ 2786 1617
+ 2787 96
= 2788 0
+ 70 20
+ 69 2790
+ 1617 96
+ 2786 2792
+ 2786 0
= 2793 2794
* 96 9
= 0 2796
mulS 20 0
law 2798
refl 2737
law 2800
subst 2797 2737 2790 2799 2801
refl 2791
law 2803
subst 2795 2790 2737 2802 2804
+ 2787 0
+ 2786 1619
= 2806 2807
* 111 96
+ 2809 8
+ 2810 0
+ 2809 11
= 2811 2812
all 2813
spec 26 69 239
spec 2814 70 2815
spec 2808 20 2816
subst 2789 2791 2738 2805 2817
= 2783 1860
refl 2781
law 2820
subst 2819 68 71 239 2821
subst 2784 2785 2738 2818 2822
mulS 20 11
law 2824
subst 2780 2781 2738 2823 2825
* 96 0
= 2775 2827
addS 8 0
law 2829
refl 2736
law 2831
subst 2828 2177 12 2830 2832
subst 2776 2777 2738 2826 2833
intro 2834
gen 2835
mp 2741 2774 2836
gen 2837
gen 2838
mp 75 2735 2839
intro 2840
* 8 147
* 147 8
= 2842 2843
imp 65 2844
all 2845
* 0 1
= 2847 51
ind 65
= 2743 0
= 0 311
refl 51
law 2852
subst 2851 51 1 637 2853
mul0 0
law 2855
subst 2850 1 51 2854 2856
mp 2848 2849 2857
* 20 9
= 2859 0
+ 59 8
+ 69 20
= 2862 0
+ 64 8
* 9 20
= 0 2865
spec 62 0 239
spec 61 8 2867
refl 2843
law 2869
subst 2866 2843 2864 2868 2870
= 2862 45
refl 2861
law 2873
subst 2872 59 64 239 2874
subst 2863 2864 2843 2871 2875
mulS 8 0
law 2877
subst 2860 2861 2843 2876 2878
intro 2879
gen 2880
mp 2846 2858 2881
gen 2882
mp 67 2841 2883
intro 2884
* 9 147
+ 2842 147
= 2886 2887
imp 61 2888
all 2889
* 147 1
+ 2847 1
= 2891 2892
ind 61
* 9 1
= 2895 0
+ 2743 1
= 0 2897
add0 2847
law 2899
refl 2892
law 2901
subst 2898 2892 2847 2900 2902
= 0 2743
refl 2847
law 2905
subst 2904 2847 1 2856 2906
subst 744 2847 2892 2903 2907
mul0 147
law 2909
subst 2896 1 2892 2908 2910
mp 2893 2894 2911
* 130 9
= 2913 0
+ 58 9
* 130 8
+ 2916 130
= 2917 0
+ 60 9
+ 69 8
+ 2920 130
= 2921 0
+ 60 8
s 2923
+ 2920 20
s 2925
= 2926 0
+ 2861 0
s 2928
+ 2862 8
s 2930
= 2931 0
+ 2861 147
+ 2862 9
= 2934 2179
= 0 2859
refl 2842
law 2937
subst 2936 2842 2861 2878 2938
refl 2933
law 2940
subst 2935 2861 2842 2939 2941
= 0 2934
addS 2861 0
law 2944
subst 2943 2933 2929 2945 2941
subst 2932 2933 2887 2942 2946
= 2926 147
+ 2920 0
+ 2752 8
= 2949 2950
+ 2786 8
+ 2952 0
+ 2794 8
= 2953 2954
all 2955
spec 32 59 239
spec 2956 0 2957
spec 2951 8 2958
refl 2924
law 2960
subst 2948 2923 2928 2959 2961
subst 2927 2929 2887 2947 2962
addS 60 8
law 2964
subst 2922 2924 2887 2963 2965
= 2917 2183
refl 2915
law 2968
subst 2967 58 60 239 2969
subst 2918 2919 2887 2966 2970
mulS 9 0
law 2972
subst 2914 2915 2887 2971 2973
intro 2974
gen 2975
mp 2890 2912 2976
gen 2977
mp 63 2885 2978
intro 2979
* 54 147
= 2981 147
imp 56 2982
all 2983
* 54 1
= 2985 1
ind 56
mul0 54
law 2988
mp 2986 2987 2989
* 54 9
= 2991 0
= 306 0
s 559
s 488
= 2995 0
s 55
s 305
= 2998 147
refl 2997
law 3000
subst 2999 55 0 239 3001
= 2995 147
add0 55
law 3004
refl 2994
law 3006
subst 3003 559 55 3005 3007
subst 2996 2997 147 3002 3008
addS 55 1
law 3010
subst 2993 2994 147 3009 3011
mulS 54 0
law 3013
subst 2992 404 147 3012 3014
intro 3015
gen 3016
mp 2984 2990 3017
mp 57 2980 3018
intro 3019
* 1 147
= 3021 1
imp 52 3022
all 3023
* 1 1
= 3025 1
ind 52
mul0 1
law 3028
mp 3026 3027 3029
* 1 9
= 3031 0
= 312 0
add0 51
law 3034
subst 3033 51 1 239 3035
mulS 1 0
law 3037
subst 3032 405 1 3036 3038
intro 3039
gen 3040
mp 3024 3030 3041
mp 53 3020 3042
intro 3043
= 97 28
= 96 20
imp 3045 3046
= 112 11
imp 3048 605
all 3049
spec 43 20 239
spec 3050 8 3051
spec 3047 0 3052
= 119 0
= 2289 0
spec 17 8 1836
subst 3055 16 11 3056 239
subst 3054 45 11 3057 2332
mp 39 3053 3058
intro 3059
gen 3060
gen 3061
gen 3062
mp 50 3044 3063
intro 3064
+ 20 147
= 3066 2177
imp 3067 40
imp 41 3068
all 3069
= 623 2
imp 3071 88
ind 41
subst 2677 2 0 673 239
subst 179 623 0 3074 2198
intro 3075
mp 3072 3073 3076
= 2284 12
inj 28 11
law 3079
+ 96 9
= 3081 0
subst 3082 2177 12 2830 239
= 0 3081
addS 20 0
law 3085
refl 3066
law 3087
subst 3084 3066 2284 3086 3088
subst 2287 3066 12 3083 3089
mp 3078 3080 3090
mp 39 239 3091
intro 3092
intro 3093
gen 3094
mp 3070 3077 3095
gen 3096
gen 3097
mp 44 3065 3098
intro 3099
+ 96 21
= 3101 0
+ 180 8
= 3103 0
+ 243 0
+ 261 0
+ 20 97
= 3106 3107
spec 2467 20 2468
spec 3108 0 3109
= 3103 16
spec 2300 8 2301
refl 22
law 3113
subst 3111 21 243 3112 3114
subst 3104 3105 34 3110 3115
= 0 3103
+ 180 0
+ 96 28
= 3118 3119
= 2605 2510
all 3121
spec 26 20 239
spec 3122 8 3123
spec 3120 0 3124
subst 3117 22 23 3125 3114
subst 3102 22 34 3116 3126
gen 3127
gen 3128
gen 3129
mp 38 3100 3130
intro 3131
+ 20 16
+ 119 20
= 0 3134
spec 3122 0 3123
spec 2466 8 3136
refl 29
law 3138
subst 3135 29 3133 3137 3139
= 3101 97
refl 23
law 3142
subst 3141 11 16 2207 3143
subst 3102 3133 29 3140 3144
subst 3104 23 29 3145 3125
gen 3146
gen 3147
gen 3148
mp 33 3132 3149
intro 3150
+ 21 147
+ 20 2177
= 3152 3153
imp 24 3154
all 3155
+ 11 1
+ 8 2
= 3157 3158
ind 24
+ 21 1
= 3161 0
= 21 28
= 0 623
refl 2
law 3165
subst 3164 2 0 673 3166
refl 11
law 3168
subst 3163 0 2 3167 3169
add0 11
law 3171
subst 3162 11 3158 3170 3172
mp 3159 3160 3173
+ 180 9
= 3175 0
s 22
s 3103
= 3178 0
s 23
s 3101
= 3181 0
+ 20 12
+ 96 2778
= 3184 97
= 0 2191
subst 3186 2177 12 2830 2253
refl 3183
law 3188
subst 3185 12 2177 3187 3189
= 0 3184
addS 20 11
law 3192
subst 3191 3183 3180 3193 3189
subst 3182 3183 3153 3190 3194
= 3178 147
refl 3177
law 3197
subst 3196 22 23 239 3198
subst 3179 3180 3153 3195 3199
addS 21 0
law 3201
subst 3176 3177 3153 3200 3202
intro 3203
gen 3204
mp 3156 3174 3205
gen 3206
gen 3207
mp 27 3151 3208
intro 3209
+ 147 8
= 2177 3211
imp 17 3212
all 3213
= 2 5
ind 17
= 0 617
refl 5
law 3218
subst 3217 5 0 1820 3219
subst 2675 0 5 3220 673
mp 3215 3216 3221
= 2778 0
+ 9 20
= 0 3224
spec 14 0 239
spec 13 8 3226
refl 3211
law 3228
subst 3225 3211 296 3227 3229
= 2778 147
refl 12
law 3232
subst 3231 11 16 239 3233
subst 3223 296 3211 3230 3234
subst 2192 12 3211 3235 2830
intro 3236
gen 3237
mp 3214 3222 3238
gen 3239
mp 19 3210 3240
intro 3241
+ 9 147
s 2177
= 3243 3244
imp 13 3245
all 3246
+ 147 1
= 3248 1839
ind 13
+ 9 1
= 3251 0
subst 2144 0 2 3167 2166
add0 147
law 3254
subst 3252 147 1839 3253 3255
mp 3249 3250 3256
+ 130 9
= 3258 0
s 10
s 2193
= 3261 0
s 12
s 2778
= 3264 147
refl 3263
law 3266
subst 3265 12 2177 3187 3267
= 3261 147
refl 3260
law 3270
subst 3269 10 12 239 3271
subst 3262 3263 3244 3268 3272
addS 9 0
law 3274
subst 3259 3260 3244 3273 3275
intro 3276
gen 3277
mp 3247 3257 3278
gen 3279
mp 15 3242 3280
intro 3281
+ 1 147
= 3283 147
imp 6 3284
all 3285
ind 6
mp 496 3287 679
+ 1 9
= 3289 0
s 5
s 617
= 3292 147
refl 3291
law 3294
subst 3293 5 0 239 3295
addS 1 0
law 3297
subst 3290 3291 147 3296 3298
intro 3299
gen 3300
mp 3286 3288 3301
mp 7 3282 3302
intro 3303
gen 673
mp 4 3304 3305"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 6 result1 bodyOk))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 + (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (n0 + (Nat.succ 0))) + n2) = (n1 + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False)))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((n0 + (Nat.succ 0)) + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (n0 + (Nat.succ 0))) + n2) = (n1 + (Nat.succ 0)))) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)))))) :=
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
